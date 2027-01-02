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
    let secondary_field_idents = uctx.secondary_field_idents;
    let secondary_catchup_fns = uctx.secondary_catchup_fns;
    let secondary_apply_diff_fns = uctx.secondary_apply_diff_fns;
    let bump_sym = |c: ColumnId, expr: TokenStream| uctx.bump_sym(cfg, c, expr);
            let emit_cp = theory.features.checkpoints;
            let emit_explain = theory.features.explanations;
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
            let canon_key_binding = if emit_explain && has_union_merge {
                quote! { let __canon_key = (k,); }
            } else {
                quote! {}
            };
            let register_vacant_explain = if emit_explain && has_union_merge {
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

            let cp_cap_old = if emit_cp {
                quote! { let __cp_old = if !self.cp_frames.is_empty() { self.fd_vec[k_idx] } else { None }; }
            } else {
                quote! {}
            };
            let cp_rec_old_k = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_vec.record(k_idx as u32, __cp_old);
                    }
                }
            } else {
                quote! {}
            };
            let cp_rec_none_k = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_vec.record(k_idx as u32, None);
                    }
                }
            } else {
                quote! {}
            };
            let cp_snapshot_live = if emit_cp {
                quote! {
                    if let Some(__frame) = self.cp_frames.last_mut() {
                        __frame.snapshot_live_keys(&self.live_keys);
                    }
                }
            } else {
                quote! {}
            };
            let cp_rec_revive = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_vec.record(k_idx as u32, Some((*y1, *timestamp, *subsumed,)));
                    }
                }
            } else {
                quote! {}
            };
            let cp_rec_replaced = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_replaced.push((__updated, __row));
                    }
                }
            } else {
                quote! {}
            };
            let cp_rec_all_removed = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_all.push(__row);
                    }
                }
            } else {
                quote! {}
            };
            let cp_mark_rebuilt = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_all_rebuilt = true;
                    }
                }
            } else {
                quote! {}
            };

            let (revive_init, occ_pat_begin, occ_push_source, occ_check_revive, revive_block) =
                if can_subsume {
                    (
                        quote! { let mut __check_revive = false; },
                        quote! { (y1, timestamp, subsumed,) },
                        quote! { if !*subsumed { #push_source_occupied } },
                        quote! {
                            if *subsumed && x0 != k && uf.#k_uf.num_uprooted() > 0 {
                                __check_revive = true;
                            }
                        },
                        quote! {
                            if __check_revive {
                                let __raw_subsumed = self
                                    .fd_vec
                                    .get(x0.0 as usize)
                                    .copied()
                                    .flatten()
                                    .is_some_and(|(_, _, s,)| s);
                                if !__raw_subsumed {
                                    if let Some((y1, timestamp, subsumed,)) = &mut self.fd_vec[k_idx] {
                                        #cp_rec_revive
                                        let __old_ts = *timestamp;
                                        if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                            self.dirty_since_ts = __old_ts;
                                        }
                                        *subsumed = false;
                                        *timestamp = latest_timestamp;
                                        self.dirty = true;
                                        self.all_needs_rebuild = true;
                                        let __revived_val = *y1;
                                        self.new.push((k, __revived_val));
                                        #push_source_revived
                                    }
                                }
                            }
                        },
                    )
                } else {
                    (quote! {}, occ_pat.clone(), push_source_occupied.clone(), quote! {}, quote! {})
                };

            let update_begin = quote! {
                for &(x0, mut x1) in insertions {
                    let k = uf.#k_uf.find(x0);
                    #canon_key_binding
                    let k_idx = k.0 as usize;
                    if k_idx >= self.fd_vec.len() {
                        self.fd_vec.resize(k_idx + 1, None);
                    }
                    #revive_init
                    #cp_cap_old
                    if let Some(#occ_pat_begin) = &mut self.fd_vec[k_idx] {
                        let changed = false;
                        #merge_stmt
                        if changed {
                            #cp_rec_old_k
                            #bump_y1
                            #push_best_parent_occ
                            let __old_ts = *timestamp;
                            if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                self.dirty_since_ts = __old_ts;
                            }
                            *timestamp = latest_timestamp;
                            self.dirty = true;
                            self.all_needs_rebuild = true;
                            self.new.push((k, *y1));
                            #push_tightened_on_merge
                            #occ_push_source
                        }
                        #occ_check_revive
                    } else {
                        let v = #find_v;
                        #register_vacant_explain
                        #bump_k
                        #bump_v
                        #cp_rec_none_k
                        self.fd_vec[k_idx] = Some(#vac_val);
                        self.live_keys.push(k);
                        #push_best_parent_vacant
                        self.new.push((k, v));
                        #push_source_vacant
                        self.dirty = true;
                    }
                    #revive_block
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
                if emit_explain && has_union_merge {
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
                let cp_rec_inplace = if emit_cp {
                    quote! {
                        if !self.cp_frames.is_empty() {
                            self.cp_undo_vec.record(x0.0, Some((*x1_ref, *__old_ts, *subsumed,)));
                        }
                    }
                } else {
                    quote! {}
                };
                let cp_rec_uproot_sub = if emit_cp {
                    quote! {
                        if !self.cp_frames.is_empty() {
                            self.cp_undo_vec.record(x0.0, Some((x1_cur, __old_ts, subsumed,)));
                        }
                    }
                } else {
                    quote! {}
                };
                let v_find = if val_is_symbolic {
                    let v_uf = ident::type_uf(&theory.types[rel.columns[ColumnId(1)]]);
                    quote! { x1_cur = uf.#v_uf.find(x1_cur); }
                } else {
                    quote! {}
                };
                let in_place_val = if val_is_symbolic {
                    quote! {
                        if let Some((x1_ref, __old_ts, subsumed,)) = &mut self.fd_vec[x0.0 as usize] {
                            let mut x1_cur = *x1_ref;
                            if !(#v_is_root) {
                                #cp_rec_inplace
                                #v_find
                                *x1_ref = x1_cur;
                                if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                    self.dirty_since_ts = *__old_ts;
                                }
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
                    #cp_snapshot_live
                    self.live_keys.retain(|&x0| {
                        let mut x0_cur = x0;
                        if uf.#k_uf.is_root_mut(&mut x0_cur) {
                            #in_place_val
                            true
                        } else {
                            let Some((mut x1_cur, __old_ts, subsumed,)) = self.fd_vec[x0.0 as usize].take() else {
                                return false;
                            };
                            #cp_rec_uproot_sub
                            if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                self.dirty_since_ts = __old_ts;
                            }
                            #capture_orig_hash
                            let _ = #v_is_root;
                            #stage_uprooted_explain
                            self.uprooted_buf.push(((x0_cur, x1_cur), subsumed,));
                            false
                        }
                    });
                    self.dead_keys = 0;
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
                            #canon_key_binding
                            let k_idx = k.0 as usize;
                            if k_idx >= self.fd_vec.len() {
                                self.fd_vec.resize(k_idx + 1, None);
                            }
                            #cp_cap_old
                            if let Some((y1, timestamp, subsumed,)) = &mut self.fd_vec[k_idx] {
                                let changed = false;
                                #merge_stmt
                                let __revived = *subsumed && !was_subsumed;
                                if __revived {
                                    *subsumed = false;
                                }
                                if changed || __revived {
                                    #cp_rec_old_k
                                    #bump_y1
                                    #push_best_parent_occ
                                    let __old_ts = *timestamp;
                                    if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                        self.dirty_since_ts = __old_ts;
                                    }
                                    *timestamp = latest_timestamp;
                                    self.dirty = true;
                                    self.all_needs_rebuild = true;
                                    #push_tightened_on_merge
                                    if !*subsumed {
                                        let __revived_val = *y1;
                                        self.new.push((k, __revived_val));
                                        #push_source_revived
                                    }
                                }
                            } else {
                                let v = #find_v;
                                #register_vacant_explain
                                #bump_k
                                #bump_v
                                #cp_rec_none_k
                                self.fd_vec[k_idx] = Some((v, latest_timestamp, was_subsumed,));
                                self.live_keys.push(k);
                                #push_best_parent_vacant
                                if !was_subsumed {
                                    self.new.push((k, v));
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
                let cp_cap_x1_orig = if emit_cp {
                    quote! { let __cp_x1_orig = x1_cur; }
                } else {
                    quote! {}
                };
                let cp_rec_retain = if emit_cp {
                    quote! {
                        if !self.cp_frames.is_empty() {
                            self.cp_undo_vec.record(x0.0, Some((__cp_x1_orig, __old_ts,)));
                        }
                    }
                } else {
                    quote! {}
                };
                let cp_rec_fast = if emit_cp {
                    quote! {
                        if !self.cp_frames.is_empty() {
                            self.cp_undo_vec.record(__raw_u, Some((x1_cur, __old_ts,)));
                        }
                    }
                } else {
                    quote! {}
                };
                let retain_body = quote! {
                    let Some((mut x1_cur, __old_ts,)) = self.fd_vec[x0.0 as usize] else {
                        return false;
                    };
                    #cp_cap_x1_orig
                    let mut x0_cur = x0;
                    #capture_orig_hash
                    if uf.#k_uf.is_root_mut(&mut x0_cur) & #v_is_root {
                        true
                    } else {
                        #stage_uprooted_explain
                        #cp_rec_retain
                        if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                            self.dirty_since_ts = __old_ts;
                        }
                        self.fd_vec[x0.0 as usize] = None;
                        insertions.push((x0_cur, x1_cur));
                        false
                    }
                };
                let fast_uproot_non_sym = if !val_is_symbolic {
                    quote! {
                        if uf.#k_uf.tick_uprooted().len().saturating_mul(8) < self.live_keys.len() {
                            let __tick_len = uf.#k_uf.tick_uprooted().len();
                            for __ti in 0..__tick_len {
                                let __raw_u = uf.#k_uf.tick_uprooted()[__ti];
                                if let Some(slot) = self.fd_vec.get_mut(__raw_u as usize) {
                                    if let Some((x1_cur, __old_ts,)) = slot.take() {
                                        let x0 = #k_ty::new(__raw_u);
                                        #capture_orig_hash
                                        #stage_uprooted_explain
                                        #cp_rec_fast
                                        if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                            self.dirty_since_ts = __old_ts;
                                        }
                                        let x0_cur = uf.#k_uf.find(x0);
                                        insertions.push((x0_cur, x1_cur));
                                        self.dead_keys += 1;
                                    }
                                }
                            }
                            if self.dead_keys.saturating_mul(2) > self.live_keys.len() {
                                #cp_snapshot_live
                                self.live_keys.retain(|&x0| self.fd_vec[x0.0 as usize].is_some());
                                self.dead_keys = 0;
                            }
                        } else {
                            #cp_snapshot_live
                            self.live_keys.retain(|&x0| { #retain_body });
                            self.dead_keys = 0;
                        }
                    }
                } else {
                    quote! {
                        #cp_snapshot_live
                        self.live_keys.retain(|&x0| { #retain_body });
                        self.dead_keys = 0;
                    }
                };
                quote! {
                    if #no_fresh_uprooted {
                        return false;
                    }
                    let offset = insertions.len();
                    #(#update_num_uprooted)*
                    #fast_uproot_non_sym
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
                        if let Some((x1, timestamp, subsumed,)) = self.fd_vec[x0.0 as usize] {
                            if !subsumed {
                                if timestamp == latest_timestamp {
                                    self.new.push((x0, x1));
                                }
                                self.all.push((x0, x1, timestamp,));
                            }
                        }
                    }
                }
            } else {
                quote! {
                    for &x0 in &self.live_keys {
                        if let Some((x1, timestamp,)) = self.fd_vec[x0.0 as usize] {
                            if timestamp == latest_timestamp {
                                self.new.push((x0, x1));
                            }
                            self.all.push((x0, x1, timestamp,));
                        }
                    }
                }
            };

            let fd_all_check = if can_subsume {
                quote! {
                    if let Some((cur_v, cur_ts, false,)) = self.fd_vec
                        .get(x0.0 as usize)
                        .copied()
                        .flatten()
                        .filter(|&(_, cur_ts, _)| cur_ts == ts)
                    {
                        if cur_v == x1 {
                            self.all[__write] = __row;
                            __write += 1;
                        } else {
                            let __updated = (x0, cur_v, ts,);
                            self.all[__write] = __updated;
                            __write += 1;
                            if __any_live_sec {
                                __removed.push(__row);
                                __readded.push(__updated);
                            }
                            #cp_rec_replaced
                        }
                    } else {
                        if __any_live_sec {
                            __removed.push(__row);
                        }
                        #cp_rec_all_removed
                    }
                }
            } else {
                quote! {
                    if let Some((cur_v, _cur_ts,)) = self.fd_vec
                        .get(x0.0 as usize)
                        .copied()
                        .flatten()
                        .filter(|&(_, cur_ts,)| cur_ts == ts)
                    {
                        if cur_v == x1 {
                            self.all[__write] = __row;
                            __write += 1;
                        } else {
                            let __updated = (x0, cur_v, ts,);
                            self.all[__write] = __updated;
                            __write += 1;
                            if __any_live_sec {
                                __removed.push(__row);
                                __readded.push(__updated);
                            }
                            #cp_rec_replaced
                        }
                    } else {
                        if __any_live_sec {
                            __removed.push(__row);
                        }
                        #cp_rec_all_removed
                    }
                }
            };
            let fd_new_retain_check = if can_subsume {
                quote! {
                    if let Some((cur_v, cur_ts, sub,)) = self.fd_vec.get(x0.0 as usize).copied().flatten() {
                        if !sub && cur_ts == latest_timestamp {
                            *x1 = cur_v;
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                }
            } else {
                quote! {
                    if let Some((cur_v, cur_ts,)) = self.fd_vec.get(x0.0 as usize).copied().flatten() {
                        if cur_ts == latest_timestamp {
                            *x1 = cur_v;
                            true
                        } else {
                            false
                        }
                    } else {
                        false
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
                    let __dirty_since = self.dirty_since_ts;
                    self.dirty_since_ts = TimeStamp(0);
                    if !self.all.is_empty() && __dirty_since.0 > 0 {
                        let __old_all_len = self.all.len();
                        let mut __any_live_sec = false;
                        #(__any_live_sec |= self.#secondary_catchup_fns(__old_all_len);)*
                        let __keep_prefix = self.all.partition_point(|&(_, _, ts,)| ts < __dirty_since);
                        let mut __removed = Vec::new();
                        let mut __readded = Vec::new();
                        let mut __write = __keep_prefix;
                        for __read in __keep_prefix..__old_all_len {
                            let __row = self.all[__read];
                            let (x0, x1, ts,) = __row;
                            #fd_all_check
                        }
                        self.all.truncate(__write);
                        self.new.sort_unstable_by_key(|&(x0, _)| x0);
                        self.new.dedup_by_key(|(x0, _)| *x0);
                        self.new.retain_mut(|(x0, x1)| { #fd_new_retain_check });
                        #sort_new_impl
                        self.all.extend(self.new.iter().copied().map(|(x0, x1)| (x0, x1, latest_timestamp,)));
                        let __new_all_len = self.all.len();
                        self.last_modified = self.all.last().map_or(TimeStamp(0), |&(_, _, ts,)| ts);
                        #(self.#secondary_apply_diff_fns(&__removed, &__readded, latest_timestamp, __old_all_len, __new_all_len);)*
                    } else {
                        #cp_mark_rebuilt
                        self.new.clear();
                        self.all.clear();
                        #rebuild_body
                        #sort_new_impl
                        runtime::sort_by_ts(&mut self.all);
                        self.last_modified = self.all.last().map_or(TimeStamp(0), |&(_, _, ts,)| ts);
                        #(self.#secondary_field_idents.invalidate();)*
                    }
                } else {
                    self.dirty_since_ts = TimeStamp(0);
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

            let cp_rec_sub_x0 = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_vec.record(x0.0, Some((*__sub_val, __old_ts, false,)));
                    }
                }
            } else {
                quote! {}
            };
            let cp_rec_sub_k = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_vec.record(k.0, Some((*__sub_val, __old_ts, false,)));
                    }
                }
            } else {
                quote! {}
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
                        pub(crate) fn apply_subsumes_raw(&mut self, subsumes: &mut Vec<(#k_ty,)>) {
                            for (x0,) in subsumes.drain(..) {
                                if let Some(Some((__sub_val, __old_ts, subsumed,))) =
                                    self.fd_vec.get_mut(x0.0 as usize)
                                {
                                    if !*subsumed {
                                        let __old_ts = *__old_ts;
                                        #cp_rec_sub_x0
                                        if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                            self.dirty_since_ts = __old_ts;
                                        }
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
                        pub(crate) fn apply_subsumes_deferred(&mut self, uf: &mut Unification) {
                            for (x0,) in self.deferred_subsumes.drain(..) {
                                let k = uf.#k_uf.find(x0);
                                if let Some(Some((__sub_val, __old_ts, subsumed,))) =
                                    self.fd_vec.get_mut(k.0 as usize)
                                {
                                    if !*subsumed {
                                        let __old_ts = *__old_ts;
                                        #cp_rec_sub_k
                                        if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                            self.dirty_since_ts = __old_ts;
                                        }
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

            let cp_rec_del = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_vec.record(k.0, Some(__old_entry));
                    }
                }
            } else {
                quote! {}
            };
            let (d_field, d_method) = if can_delete {
                (
                    quote! {},
                    quote! {
                        #[allow(unused_variables)]
                        #[inline(never)]
                        pub(crate) fn apply_deletes(
                            &mut self,
                            deletes: &mut Vec<(#k_ty,)>,
                            uf: &mut Unification,
                        ) -> bool {
                            let mut removed = false;
                            for (x0,) in deletes.drain(..) {
                                let k = uf.#k_uf.find(x0);
                                if let Some(slot) = self.fd_vec.get_mut(k.0 as usize) {
                                    if let Some(__old_entry) = slot.take() {
                                        let (__del_val, __old_ts, ..) = __old_entry;
                                        #cp_rec_del
                                        if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                            self.dirty_since_ts = __old_ts;
                                        }
                                        #push_best_dirty_del
                                        self.dirty = true;
                                        self.all_needs_rebuild = true;
                                        removed = true;
                                    }
                                }
                            }
                            if removed {
                                #cp_snapshot_live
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
                        #canon_key_binding
                        let k_idx = k.0 as usize;
                        if k_idx >= self.fd_vec.len() {
                            self.fd_vec.resize(k_idx + 1, None);
                        }
                        #cp_cap_old
                        if let Some(#occ_pat) = &mut self.fd_vec[k_idx] {
                            let changed = false;
                            #merge_stmt
                            if changed {
                                #cp_rec_old_k
                                #bump_y1
                                let __old_ts = *timestamp;
                                if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                    self.dirty_since_ts = __old_ts;
                                }
                                *timestamp = latest_timestamp;
                                self.dirty = true;
                                self.all_needs_rebuild = true;
                                self.new.push((k, *y1));
                                (true, true)
                            } else {
                                (false, false)
                            }
                        } else {
                            let v = #find_v;
                            #register_vacant_explain
                            #bump_k
                            #bump_v
                            #cp_rec_none_k
                            self.fd_vec[k_idx] = Some(#vac_val);
                            self.live_keys.push(k);
                            self.new.push((k, v));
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
                let live_pat = if can_subsume {
                    quote! { (value, _ts, false,) }
                } else {
                    quote! { (value, _ts,) }
                };
                let enode_of_root = quote! {
                    for (x0,) in self.child_parents.iter(root.0) {
                        if let Some(#live_pat) = self.fd_vec.get(x0.0 as usize).copied().flatten() {
                            if uf.#v_uf.find_imm(value) == root {
                                f(value, #sort_enode_ty::#rel_enode_ty(x0));
                            }
                        }
                    }
                };
                let parent_of_child = if same_sort {
                    quote! {
                        if let Some(#live_pat) = self.fd_vec.get(child_raw as usize).copied().flatten() {
                            f(uf.#v_uf.find_imm(value));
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
