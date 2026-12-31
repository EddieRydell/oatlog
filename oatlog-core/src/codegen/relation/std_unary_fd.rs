use crate::{
    codegen::{
        ident,
        relation::{TableConfig, codegen_merge_stmt, find_col_expr, std_table::{StdUpdateCtx, StdUpdateOut}},
    },
    ids::ColumnId,
    lir::MergeTy,
};
use proc_macro2::TokenStream;
use quote::quote;

pub(crate) fn codegen_update(
    cfg: &TableConfig<'_>,
    uctx: &StdUpdateCtx<'_>,
    merge: &MergeTy,
    val_is_symbolic: bool,
) -> StdUpdateOut {
    let rel = cfg.rel;
    let theory = cfg.theory;
    let can_subsume = cfg.can_subsume;
    let can_delete = cfg.can_delete;
    let is_analysis_target = cfg.is_analysis_target;
    let is_analysis_source = cfg.is_analysis_source;
    let is_best_source = cfg.is_best_source;
    let ctx_ty = &cfg.ctx_ty;
    let table_name = rel.name;
    let reset_num_uprooted = &uctx.reset_num_uprooted;
    let sort_new_impl = &uctx.sort_new_impl;
    let debug_invariants = &uctx.debug_invariants;
    let no_fresh_uprooted = &uctx.no_fresh_uprooted;
    let update_num_uprooted = &uctx.update_num_uprooted;
    let secondary_deferred_flags = uctx.secondary_deferred_flags;
    let bump_sym = |c: ColumnId, expr: TokenStream| uctx.bump_sym(cfg, c, expr);
            let k_type = &theory.types[rel.columns[ColumnId(0)]];
            let k_ty = ident::type_ty(k_type);
            let k_uf = ident::type_uf(k_type);
            let k_sort = k_type.name;
            let find_v = find_col_expr(rel, theory, ColumnId(1));
            let has_union_merge = matches!(merge, MergeTy::Union);
            let sym_key_tagged = [quote! { runtime::explain::TaggedId::new(#k_sort, k.inner()) }];
            let merge_stmt = codegen_merge_stmt(rel, theory, ColumnId(1), merge, &sym_key_tagged);

            let occ_pat = if can_subsume {
                quote! { (y1, timestamp, _subsumed,) }
            } else {
                quote! { (y1, timestamp,) }
            };
            let vac_val = if can_subsume {
                quote! { (v, latest_timestamp, false,) }
            } else {
                quote! { (v, latest_timestamp,) }
            };
            let register_vacant_explain = if has_union_merge {
                quote! {
                    if let Some(__ex) = &mut uf.explain {
                        __ex.register_row(
                            #table_name,
                            runtime::explain::hash_key(&__canon_key),
                            vec![#(#sym_key_tagged,)*],
                            v.inner(),
                        );
                    }
                }
            } else {
                quote! {}
            };

            let push_tightened_on_merge = if is_analysis_target {
                quote! { self.tightened_keys.push(k); }
            } else {
                quote! {}
            };
            let push_source_occupied = if is_analysis_source {
                quote! { self.analysis_new.push((k, x1)); }
            } else {
                quote! {}
            };
            let push_source_vacant = if is_analysis_source {
                quote! { self.analysis_new.push((k, v)); }
            } else {
                quote! {}
            };

            let bump_k = bump_sym(ColumnId(0), quote!(k));
            let bump_v = bump_sym(ColumnId(1), quote!(v));
            let bump_y1 = bump_sym(ColumnId(1), quote!((*y1)));

            let has_best_parents = is_best_source && val_is_symbolic;
            let push_best_parent_vacant = if has_best_parents {
                quote! { self.child_parents.push(v.0, (k,)); }
            } else {
                quote! {}
            };
            let push_best_parent_occ = if has_best_parents {
                quote! { self.child_parents.push((*y1).0, (k,)); }
            } else {
                quote! {}
            };
            let push_best_parent_inplace = if has_best_parents {
                quote! { self.child_parents.push(x1_cur.0, (x0,)); }
            } else {
                quote! {}
            };
            let push_best_dirty_sub = if has_best_parents && can_subsume {
                quote! { self.best_dirty_roots.push(*__sub_val); }
            } else {
                quote! {}
            };
            let push_best_dirty_del = if has_best_parents && can_delete {
                quote! { self.best_dirty_roots.push(__del_val); }
            } else {
                quote! {}
            };

            let serde_skip = crate::codegen::serde_skip();
            let push_source_revived = if is_analysis_source {
                quote! { self.analysis_new.push((k, __revived_val)); }
            } else {
                quote! {}
            };
            let push_source_in_place = if is_analysis_source {
                quote! { self.analysis_new.push((x0, x1_cur)); }
            } else {
                quote! {}
            };

            let update_begin = if can_subsume {
                quote! {
                    for &(x0, mut x1) in insertions {
                        let k = uf.#k_uf.find(x0);
                        let __canon_key = (k,);
                        let k_idx = k.0 as usize;
                        if k_idx >= self.fd_vec.len() {
                            self.fd_vec.resize(k_idx + 1, None);
                        }
                        let mut __check_revive = false;
                        if let Some((y1, timestamp, subsumed,)) = &mut self.fd_vec[k_idx] {
                            let changed = false;
                            #merge_stmt
                            if changed {
                                #bump_y1
                                #push_best_parent_occ
                                *timestamp = latest_timestamp;
                                self.dirty = true;
                                self.all_needs_rebuild = true;
                                #push_tightened_on_merge
                                if !*subsumed {
                                    #push_source_occupied
                                }
                            }
                            if *subsumed && x0 != k && uf.#k_uf.num_uprooted() > 0 {
                                __check_revive = true;
                            }
                        } else {
                            let v = #find_v;
                            #register_vacant_explain
                            #bump_k
                            #bump_v
                            self.fd_vec[k_idx] = Some((v, latest_timestamp, false,));
                            self.live_keys.push(k);
                            #push_best_parent_vacant
                            if !self.all_needs_rebuild {
                                self.new.push((k, v));
                            }
                            #push_source_vacant
                            self.dirty = true;
                        }
                        if __check_revive {
                            let __raw_subsumed = self
                                .fd_vec
                                .get(x0.0 as usize)
                                .copied()
                                .flatten()
                                .is_some_and(|(_, _, s,)| s);
                            if !__raw_subsumed {
                                if let Some((y1, timestamp, subsumed,)) = &mut self.fd_vec[k_idx] {
                                    *subsumed = false;
                                    *timestamp = latest_timestamp;
                                    self.dirty = true;
                                    self.all_needs_rebuild = true;
                                    let __revived_val = *y1;
                                    #push_source_revived
                                }
                            }
                        }
                    }
                }
            } else {
                quote! {
                    for &(x0, mut x1) in insertions {
                        let k = uf.#k_uf.find(x0);
                        let __canon_key = (k,);
                        let k_idx = k.0 as usize;
                        if k_idx >= self.fd_vec.len() {
                            self.fd_vec.resize(k_idx + 1, None);
                        }
                        if let Some(#occ_pat) = &mut self.fd_vec[k_idx] {
                            let changed = false;
                            #merge_stmt
                            if changed {
                                #bump_y1
                                #push_best_parent_occ
                                *timestamp = latest_timestamp;
                                self.dirty = true;
                                self.all_needs_rebuild = true;
                                #push_tightened_on_merge
                                #push_source_occupied
                            }
                        } else {
                            let v = #find_v;
                            #register_vacant_explain
                            #bump_k
                            #bump_v
                            self.fd_vec[k_idx] = Some(#vac_val);
                            self.live_keys.push(k);
                            #push_best_parent_vacant
                            if !self.all_needs_rebuild {
                                self.new.push((k, v));
                            }
                            #push_source_vacant
                            self.dirty = true;
                        }
                    }
                }
            };

            let v_is_root = if val_is_symbolic {
                let v_uf = ident::type_uf(&theory.types[rel.columns[ColumnId(1)]]);
                quote! { uf.#v_uf.is_root_mut(&mut x1_cur) }
            } else {
                quote! { true }
            };
            let bump_x1_cur = bump_sym(ColumnId(1), quote!(x1_cur));

            let (capture_orig_hash, stage_uprooted_explain, clear_staged_explain) =
                if has_union_merge {
                    (
                        quote! {
                            let __orig_key_hash = if uf.explain.is_some() {
                                Some(runtime::explain::hash_key(&(x0,)))
                            } else {
                                None
                            };
                        },
                        quote! {
                            if let Some(__h) = __orig_key_hash {
                                if let Some(__ex) = &mut uf.explain {
                                    __ex.stage_uprooted(#table_name, __h, x1_cur.inner());
                                }
                            }
                        },
                        quote! {
                            if let Some(__ex) = &mut uf.explain {
                                __ex.clear_staged(#table_name);
                            }
                        },
                    )
                } else {
                    (quote! {}, quote! {}, quote! {})
                };

            let record_uproot_new_root = if is_analysis_target {
                quote! {
                    for &(k_uproot, _) in &insertions[offset..] {
                        let k_root = uf.#k_uf.find(k_uproot);
                        if self.fd_vec.get(k_root.0 as usize).copied().flatten().is_none() {
                            self.tightened_keys.push(k_root);
                        }
                    }
                }
            } else {
                quote! {}
            };

            let update = if can_subsume {
                let in_place_val = if val_is_symbolic {
                    quote! {
                        if let Some((x1_ref, _ts, subsumed,)) = &mut self.fd_vec[x0.0 as usize] {
                            let mut x1_cur = *x1_ref;
                            if !(#v_is_root) {
                                *x1_ref = x1_cur;
                                #bump_x1_cur
                                #push_best_parent_inplace
                                __any_val_uprooted = true;
                                if !*subsumed {
                                    #push_source_in_place
                                }
                            }
                        }
                    }
                } else {
                    quote! {}
                };
                quote! {
                    if #no_fresh_uprooted {
                        return false;
                    }
                    #(#update_num_uprooted)*
                    let mut __any_val_uprooted = false;
                    self.live_keys.retain(|&x0| {
                        let mut x0_cur = x0;
                        if uf.#k_uf.is_root_mut(&mut x0_cur) {
                            #in_place_val
                            true
                        } else {
                            let (mut x1_cur, _ts, subsumed,) = self.fd_vec[x0.0 as usize].take().unwrap();
                            #capture_orig_hash
                            let _ = #v_is_root;
                            #stage_uprooted_explain
                            self.uprooted_buf.push(((x0_cur, x1_cur), subsumed,));
                            false
                        }
                    });
                    if __any_val_uprooted {
                        self.dirty = true;
                        self.all_needs_rebuild = true;
                    }
                    if !self.uprooted_buf.is_empty() {
                        self.dirty = true;
                        self.all_needs_rebuild = true;
                        let mut __buf = std::mem::take(&mut self.uprooted_buf);
                        for ((x0, mut x1), was_subsumed,) in __buf.drain(..) {
                            let k = uf.#k_uf.find(x0);
                            let __canon_key = (k,);
                            let k_idx = k.0 as usize;
                            if k_idx >= self.fd_vec.len() {
                                self.fd_vec.resize(k_idx + 1, None);
                            }
                            if let Some((y1, timestamp, subsumed,)) = &mut self.fd_vec[k_idx] {
                                let changed = false;
                                #merge_stmt
                                let __revived = *subsumed && !was_subsumed;
                                if __revived {
                                    *subsumed = false;
                                }
                                if changed || __revived {
                                    #bump_y1
                                    #push_best_parent_occ
                                    *timestamp = latest_timestamp;
                                    self.dirty = true;
                                    self.all_needs_rebuild = true;
                                    #push_tightened_on_merge
                                    if !*subsumed {
                                        let __revived_val = *y1;
                                        #push_source_revived
                                    }
                                }
                            } else {
                                let v = #find_v;
                                #register_vacant_explain
                                #bump_k
                                #bump_v
                                self.fd_vec[k_idx] = Some((v, latest_timestamp, was_subsumed,));
                                self.live_keys.push(k);
                                #push_best_parent_vacant
                                if !was_subsumed {
                                    #push_source_vacant
                                }
                                self.dirty = true;
                            }
                        }
                        self.uprooted_buf = __buf;
                        #clear_staged_explain
                        true
                    } else {
                        false
                    }
                }
            } else {
                let retain_body = quote! {
                    let mut x0_cur = x0;
                    let (mut x1_cur, _ts,) = self.fd_vec[x0.0 as usize].unwrap();
                    #capture_orig_hash
                    if uf.#k_uf.is_root_mut(&mut x0_cur) & #v_is_root {
                        true
                    } else {
                        #stage_uprooted_explain
                        self.fd_vec[x0.0 as usize] = None;
                        insertions.push((x0_cur, x1_cur));
                        false
                    }
                };
                quote! {
                    if #no_fresh_uprooted {
                        return false;
                    }
                    let offset = insertions.len();
                    #(#update_num_uprooted)*
                    self.live_keys.retain(|&x0| { #retain_body });
                    if insertions.len() > offset {
                        self.dirty = true;
                        self.all_needs_rebuild = true;
                        #record_uproot_new_root
                        self.update_begin(&insertions[offset..], uf, ctx, latest_timestamp);
                        #clear_staged_explain
                        true
                    } else {
                        false
                    }
                }
            };

            let rebuild_body = if can_subsume {
                quote! {
                    for &x0 in &self.live_keys {
                        let (x1, timestamp, subsumed,) = self.fd_vec[x0.0 as usize].unwrap();
                        if !subsumed {
                            if timestamp == latest_timestamp {
                                self.new.push((x0, x1));
                            }
                            self.all.push((x0, x1, timestamp,));
                        }
                    }
                }
            } else {
                quote! {
                    for &x0 in &self.live_keys {
                        let (x1, timestamp,) = self.fd_vec[x0.0 as usize].unwrap();
                        if timestamp == latest_timestamp {
                            self.new.push((x0, x1));
                        }
                        self.all.push((x0, x1, timestamp,));
                    }
                }
            };

            let update_finalize = quote! {
                if !self.dirty {
                    insertions.clear();
                    #reset_num_uprooted
                    return;
                }
                self.dirty = false;
                if self.all_needs_rebuild {
                    self.all_needs_rebuild = false;
                    self.new.clear();
                    self.all.clear();
                    #rebuild_body
                    #sort_new_impl
                    self.all.sort_unstable_by_key(|&(_, _, ts,)| ts.0);
                    self.last_modified = self.all.last().map_or(TimeStamp(0), |&(_, _, ts,)| ts);
                    #(self.#secondary_deferred_flags = usize::MAX;)*
                } else {
                    #sort_new_impl
                    self.all.extend(self.new.iter().copied().map(|(x0, x1)| (x0, x1, latest_timestamp,)));
                    if !self.new.is_empty() {
                        self.last_modified = latest_timestamp;
                    }
                }
                insertions.clear();
                #debug_invariants
                #reset_num_uprooted
            };

            let (s_field, s_method) = if can_subsume {
                (
                    quote! {
                        #serde_skip
                        deferred_subsumes: Vec<(#k_ty,)>,
                        #serde_skip
                        uprooted_buf: Vec<(<Self as Relation>::Row, bool,)>,
                    },
                    quote! {
                        #[allow(unused_variables)]
                        #[inline(never)]
                        fn apply_subsumes_raw(&mut self, subsumes: &mut Vec<(#k_ty,)>) {
                            if !subsumes.is_empty() {
                                self.cp_touch();
                            }
                            for (x0,) in subsumes.drain(..) {
                                if let Some(Some((__sub_val, _timestamp, subsumed,))) =
                                    self.fd_vec.get_mut(x0.0 as usize)
                                {
                                    if !*subsumed {
                                        *subsumed = true;
                                        #push_best_dirty_sub
                                        self.dirty = true;
                                        self.all_needs_rebuild = true;
                                    }
                                } else {
                                    self.deferred_subsumes.push((x0,));
                                }
                            }
                        }
                        #[allow(unused_variables)]
                        #[inline(never)]
                        fn apply_subsumes_deferred(&mut self, uf: &mut Unification) {
                            for (x0,) in self.deferred_subsumes.drain(..) {
                                let k = uf.#k_uf.find(x0);
                                if let Some(Some((__sub_val, _timestamp, subsumed,))) =
                                    self.fd_vec.get_mut(k.0 as usize)
                                {
                                    if !*subsumed {
                                        *subsumed = true;
                                        #push_best_dirty_sub
                                        self.dirty = true;
                                        self.all_needs_rebuild = true;
                                    }
                                }
                            }
                        }
                    },
                )
            } else {
                (quote!(), quote!())
            };

            let (d_field, d_method) = if can_delete {
                (
                    quote! {},
                    quote! {
                        #[allow(unused_variables)]
                        #[inline(never)]
                        fn apply_deletes(
                            &mut self,
                            deletes: &mut Vec<(#k_ty,)>,
                            uf: &mut Unification,
                        ) -> bool {
                            if !deletes.is_empty() {
                                self.cp_touch();
                            }
                            let mut removed = false;
                            for (x0,) in deletes.drain(..) {
                                let k = uf.#k_uf.find(x0);
                                if let Some(slot) = self.fd_vec.get_mut(k.0 as usize) {
                                    if let Some((__del_val, ..)) = slot.take() {
                                        #push_best_dirty_del
                                        self.dirty = true;
                                        self.all_needs_rebuild = true;
                                        removed = true;
                                    }
                                }
                            }
                            if removed {
                                self.live_keys.retain(|&k| self.fd_vec[k.0 as usize].is_some());
                            }
                            removed
                        }
                    },
                )
            } else {
                (quote!(), quote!())
            };

            let mut extras = TokenStream::new();
            if is_analysis_target {
                let v_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(1)]]);
                extras.extend(quote! {
                    #[allow(dead_code)]
                    #[inline]
                    pub fn get_analysis(&self, k: #k_ty) -> Option<#v_ty> {
                        self.fd_vec
                            .get(k.0 as usize)
                            .copied()
                            .flatten()
                            .map(|(v, ..)| v)
                    }
                    #[allow(dead_code, unused_variables, clippy::panic, clippy::unwrap_used)]
                    #[inline(never)]
                    pub(crate) fn set_analysis(
                        &mut self,
                        k: #k_ty,
                        mut x1: #v_ty,
                        uf: &mut Unification,
                        ctx: &mut #ctx_ty,
                        latest_timestamp: TimeStamp,
                    ) -> (bool, bool) {
                        self.cp_touch();
                        let __canon_key = (k,);
                        let k_idx = k.0 as usize;
                        if k_idx >= self.fd_vec.len() {
                            self.fd_vec.resize(k_idx + 1, None);
                        }
                        if let Some(#occ_pat) = &mut self.fd_vec[k_idx] {
                            let changed = false;
                            #merge_stmt
                            if changed {
                                #bump_y1
                                *timestamp = latest_timestamp;
                                self.dirty = true;
                                self.all_needs_rebuild = true;
                                (true, true)
                            } else {
                                (false, false)
                            }
                        } else {
                            let v = #find_v;
                            #register_vacant_explain
                            #bump_k
                            #bump_v
                            self.fd_vec[k_idx] = Some(#vac_val);
                            self.live_keys.push(k);
                            if !self.all_needs_rebuild {
                                self.new.push((k, v));
                            }
                            self.dirty = true;
                            (true, false)
                        }
                    }
                });
            }
            if is_analysis_source {
                if can_subsume {
                    extras.extend(quote! {
                        #[allow(dead_code)]
                        pub(crate) fn iter_live_rows(&self) -> impl Iterator<Item = <Self as Relation>::Row> + '_ {
                            self.live_keys.iter().copied().filter_map(|x0| {
                                let (x1, _ts, subsumed,) = self.fd_vec[x0.0 as usize]?;
                                (!subsumed).then_some((x0, x1))
                            })
                        }
                    });
                } else {
                    extras.extend(quote! {
                        #[allow(dead_code)]
                        pub(crate) fn iter_live_rows(&self) -> impl Iterator<Item = <Self as Relation>::Row> + '_ {
                            self.live_keys.iter().copied().filter_map(|x0| {
                                let (x1, _ts,) = self.fd_vec[x0.0 as usize]?;
                                Some((x0, x1))
                            })
                        }
                    });
                }
            }

            if has_best_parents {
                let v_type = &theory.types[rel.columns[ColumnId(1)]];
                let v_ty = ident::type_ty(v_type);
                let v_uf = ident::type_uf(v_type);
                let sort_enode_ty = ident::sort_enode_ty(v_type);
                let rel_enode_ty = ident::rel_enode_ty(rel);
                let same_sort = rel.columns[ColumnId(0)] == rel.columns[ColumnId(1)];
                let live_check = if can_subsume {
                    quote! {
                        self.fd_vec
                            .get(x0.0 as usize)
                            .copied()
                            .flatten()
                            .is_some_and(|(_, _ts, subsumed,)| !subsumed)
                    }
                } else {
                    quote! {
                        self.fd_vec
                            .get(x0.0 as usize)
                            .copied()
                            .flatten()
                            .is_some()
                    }
                };
                let enode_of_root = if can_subsume {
                    quote! {
                        for (x0,) in self.child_parents.iter(root.0) {
                            if let Some((value, _ts, false,)) = self.fd_vec.get(x0.0 as usize).copied().flatten() {
                                if uf.#v_uf.find_imm(value) == root {
                                    f(value, #sort_enode_ty::#rel_enode_ty(x0));
                                }
                            }
                        }
                    }
                } else {
                    quote! {
                        for (x0,) in self.child_parents.iter(root.0) {
                            if let Some((value, _ts,)) = self.fd_vec.get(x0.0 as usize).copied().flatten() {
                                if uf.#v_uf.find_imm(value) == root {
                                    f(value, #sort_enode_ty::#rel_enode_ty(x0));
                                }
                            }
                        }
                    }
                };
                let parent_of_child = if same_sort {
                    if can_subsume {
                        quote! {
                            if let Some((value, _ts, false,)) = self.fd_vec.get(child_raw as usize).copied().flatten() {
                                f(uf.#v_uf.find_imm(value));
                            }
                        }
                    } else {
                        quote! {
                            if let Some((value, _ts,)) = self.fd_vec.get(child_raw as usize).copied().flatten() {
                                f(uf.#v_uf.find_imm(value));
                            }
                        }
                    }
                } else {
                    quote! {}
                };
                extras.extend(quote! {
                    #[allow(dead_code)]
                    #[inline]
                    pub(crate) fn is_key_live(&self, &(x0,): &(#k_ty,)) -> bool {
                        #live_check
                    }
                    #[allow(dead_code, unused_variables)]
                    pub(crate) fn for_each_live_enode_of_root(
                        &self,
                        root: #v_ty,
                        uf: &Unification,
                        mut f: impl FnMut(#v_ty, #sort_enode_ty),
                    ) {
                        #enode_of_root
                    }
                    #[allow(dead_code, unused_variables)]
                    pub(crate) fn for_each_parent_root_of(
                        &self,
                        child_raw: u32,
                        uf: &Unification,
                        mut f: impl FnMut(#v_ty),
                    ) {
                        #parent_of_child
                    }
                });
            }

    StdUpdateOut {
        update_begin,
        update,
        update_finalize,
        subsume_field: s_field,
        subsume_method: s_method,
        delete_field: d_field,
        delete_method: d_method,
        relation_extras: extras,
    }
}
