use crate::{
    codegen::{
        ident,
        relation::{TableConfig, slotted_common::SlottedShared},
    },
    ids::{ColumnId, IndexId},
    lir::MergeTy,
};
use proc_macro2::TokenStream;
use quote::quote;
use std::collections::BTreeSet;

#[allow(unused_variables)]
pub(crate) fn codegen(
    cfg: &TableConfig<'_>,
    primary_index: IndexId,
    merge: &MergeTy,
    val_is_symbolic: bool,
) -> (TokenStream, TokenStream) {
    let TableConfig { rel, theory, index_to_info, can_subsume, can_delete, is_analysis_target, is_analysis_source, is_aggregate_target, rel_ty, cost, ctx_ty, col_ty, all_cols, .. } = cfg;
    let (can_subsume, can_delete, is_analysis_target, is_analysis_source, is_aggregate_target, cost) = (*can_subsume, *can_delete, *is_analysis_target, *is_analysis_source, *is_aggregate_target, *cost);
    let sh = SlottedShared::new(cfg);
    let SlottedShared { serde_attr, serde_skip, secondary_fields, secondary_field_idents, secondary_deferred_flags, secondary_deferred_fns, secondary_catchup_fns, secondary_apply_diff_fns, secondary_query_methods, secondary_deferred_methods, uf_num_uprooted_at_latest_retain, max_sym_fields, max_sym_u32, no_fresh_uprooted, update_num_uprooted, reset_num_uprooted, aux, agg_src_reset, agg_src_mark, .. } = &sh;
    let crate::codegen::relation::CommonAuxFields { analysis_target_field, clear_analysis_target, clone_analysis_target, analysis_source_field, clear_analysis_source, clone_analysis_source, aggregate_source_field, clear_aggregate_source, clone_aggregate_source, aggregate_source_method, set_agg_changed } = aux;
    let bump_sym = |c: ColumnId, expr: TokenStream| SlottedShared::bump_sym(cfg, c, expr);
    let bump_raw_sym = |c: ColumnId, expr: TokenStream| SlottedShared::bump_raw_sym(cfg, c, expr);            let k_type = &theory.types[rel.columns[ColumnId(0)]];
            let k_raw_ty = ident::type_raw_ty(k_type);
            let k_col_ty = ident::type_ty(k_type);
            let k_uf = ident::type_uf(k_type);
            let v_type = &theory.types[rel.columns[ColumnId(1)]];
            let v_ty = ident::type_ty(v_type);
            let fd_info = &index_to_info[primary_index];
            let iter_all_ident = ident::index(ident::Q::IterAll, fd_info);
            let iter_old_ident = ident::index(ident::Q::IterOld, fd_info);
            let check_ident = ident::index_check(&BTreeSet::from([ColumnId(0)]));
            let check_old_ident = ident::index_check_old(&BTreeSet::from([ColumnId(0)]));

            let find_v = if val_is_symbolic {
                let v_uf = ident::type_uf(v_type);
                quote! { uf.#v_uf.find(x1) }
            } else {
                quote! { x1 }
            };
            let merge_stmt = crate::codegen::relation::codegen_merge_stmt_inner(
                rel,
                theory,
                ColumnId(1),
                merge,
                None,
            );

            let push_tightened_on_merge = if is_analysis_target {
                quote! { self.tightened_keys.push(k); }
            } else {
                quote! {}
            };

            let fd_entry_ty = if can_subsume {
                quote! { (#v_ty, TimeStamp, bool,) }
            } else {
                quote! { (#v_ty, TimeStamp,) }
            };
            let subsume_extra_fields = can_subsume.then(|| {
                quote! {
                    #serde_skip
                    deferred_subsumes: Vec<(#k_col_ty,)>,
                    #serde_skip
                    uprooted_buf: Vec<(#k_raw_ty, #v_ty, bool,)>,
                }
            });
            let primary_fields = quote! {
                fd_vec: Vec<Option<#fd_entry_ty>>,
                live_keys: Vec<#k_raw_ty>,
                dead_keys: usize,
                #subsume_extra_fields
                #serde_skip
                cp_frames: Vec<(TimeStamp, usize, usize, usize, usize, TimeStamp, usize, usize, bool, (#(#max_sym_u32,)*))>,
                #serde_skip
                cp_undo_vec: runtime::VecUndoLog<Option<#fd_entry_ty>>,
                #serde_skip
                cp_undo_all: Vec<(#k_col_ty, #v_ty, TimeStamp,)>,
                #serde_skip
                cp_saved_live_keys: Option<Vec<#k_raw_ty>>,
                #serde_skip
                cp_all_rebuilt: bool,
            };
            let clear_subsume_only = can_subsume.then(|| {
                quote! {
                    self.deferred_subsumes.clear();
                    self.uprooted_buf.clear();
                }
            });
            let clear_subsume = quote! {
                #clear_subsume_only
                self.cp_frames.clear();
                self.cp_undo_vec.clear();
                self.cp_undo_all.clear();
                self.cp_saved_live_keys = None;
                self.cp_all_rebuilt = false;
            };
            let clone_subsume_only = can_subsume.then(|| {
                quote! {
                    deferred_subsumes: self.deferred_subsumes.clone(),
                    uprooted_buf: self.uprooted_buf.clone(),
                }
            });
            let clone_subsume = quote! {
                #clone_subsume_only
                cp_frames: Vec::new(),
                cp_undo_vec: runtime::VecUndoLog::default(),
                cp_undo_all: Vec::new(),
                cp_saved_live_keys: None,
                cp_all_rebuilt: false,
            };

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
            let v_is_root = if val_is_symbolic {
                let v_uf = ident::type_uf(v_type);
                quote! { uf.#v_uf.is_root_mut(&mut x1_cur) }
            } else {
                quote! { true }
            };

            let bump_k = bump_raw_sym(ColumnId(0), quote!(k));
            let bump_v = bump_sym(ColumnId(1), quote!(v));
            let bump_y1 = bump_sym(ColumnId(1), quote!((*y1)));

            let update_begin_impl = quote! {
                for &(x0, mut x1) in insertions {
                    let k = uf.#k_uf.find_root_imm(x0.id);
                    let k_idx = k.0 as usize;
                    if k_idx >= self.fd_vec.len() {
                        self.fd_vec.resize(k_idx + 1, None);
                    }
                    let __cp_old = self.fd_vec[k_idx];
                    if let Some(#occ_pat) = &mut self.fd_vec[k_idx] {
                        let changed = false;
                        #merge_stmt
                        if changed {
                            if !self.cp_frames.is_empty() {
                                self.cp_undo_vec.push((k.0, __cp_old));
                            }
                            #bump_y1
                            let __old_ts = *timestamp;
                            if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                self.dirty_since_ts = __old_ts;
                            }
                            *timestamp = latest_timestamp;
                            self.new.push((runtime::Applied::new(k, uf.#k_uf.live_slots(k)), *y1));
                            self.dirty = true;
                            self.all_needs_rebuild = true;
                            #push_tightened_on_merge
                        }
                    } else {
                        let v = #find_v;
                        if !self.cp_frames.is_empty() {
                            self.cp_undo_vec.push((k.0, None));
                        }
                        #bump_k
                        #bump_v
                        self.fd_vec[k_idx] = Some(#vac_val);
                        self.live_keys.push(k);
                        self.new.push((runtime::Applied::new(k, uf.#k_uf.live_slots(k)), v));
                        self.dirty = true;
                    }
                }
            };

            let update_impl = if can_subsume {
                quote! {
                    if #no_fresh_uprooted {
                        return false;
                    }
                    #(#update_num_uprooted)*
                    if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                        self.cp_saved_live_keys = Some(self.live_keys.clone());
                    }
                    self.live_keys.retain(|&x0| {
                        if uf.#k_uf.is_root(x0) {
                            true
                        } else {
                            let __old_slot = self.fd_vec[x0.0 as usize].take();
                            if !self.cp_frames.is_empty() {
                                self.cp_undo_vec.push((x0.0, __old_slot));
                            }
                            let (mut x1_cur, _ts, subsumed,) = __old_slot.unwrap();
                            let _ = #v_is_root;
                            let k_new = uf.#k_uf.find_root_imm(x0);
                            self.uprooted_buf.push((k_new, x1_cur, subsumed,));
                            false
                        }
                    });
                    if !self.uprooted_buf.is_empty() {
                        self.dirty = true;
                        self.all_needs_rebuild = true;
                        let mut __buf = std::mem::take(&mut self.uprooted_buf);
                        for (k, mut x1, was_subsumed,) in __buf.drain(..) {
                            let k = uf.#k_uf.find_root_imm(k);
                            let k_idx = k.0 as usize;
                            if k_idx >= self.fd_vec.len() {
                                self.fd_vec.resize(k_idx + 1, None);
                            }
                            let __cp_old = self.fd_vec[k_idx];
                            if let Some((y1, timestamp, subsumed,)) = &mut self.fd_vec[k_idx] {
                                let changed = false;
                                #merge_stmt
                                let __revived = *subsumed && !was_subsumed;
                                if __revived {
                                    *subsumed = false;
                                }
                                if changed || __revived {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_vec.push((k.0, __cp_old));
                                    }
                                    #bump_y1
                                    *timestamp = latest_timestamp;
                                    self.dirty = true;
                                    self.all_needs_rebuild = true;
                                    #push_tightened_on_merge
                                }
                            } else {
                                let v = #find_v;
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_vec.push((k.0, None));
                                }
                                #bump_k
                                #bump_v
                                self.fd_vec[k_idx] = Some((v, latest_timestamp, was_subsumed,));
                                self.live_keys.push(k);
                                self.dirty = true;
                            }
                        }
                        self.uprooted_buf = __buf;
                        true
                    } else {
                        false
                    }
                }
            } else {
                let record_uproot_new_root = if is_analysis_target {
                    quote! {
                        for &(k_uproot, _) in &insertions[offset..] {
                            let k_root = uf.#k_uf.find_root_imm(k_uproot.id);
                            if self.fd_vec.get(k_root.0 as usize).copied().flatten().is_none() {
                                self.tightened_keys.push(k_root);
                            }
                        }
                    }
                } else {
                    quote! {}
                };
                let fast_uproot_scan = if !val_is_symbolic {
                    quote! {
                        if uf.#k_uf.tick_uprooted().len().saturating_mul(8) < self.live_keys.len() {
                            for &raw_id in uf.#k_uf.tick_uprooted() {
                                let k = #k_raw_ty(raw_id);
                                if uf.#k_uf.is_root(k) {
                                    if let Some(&(x1_cur, __old_ts,)) = self.fd_vec.get(raw_id as usize).and_then(|s| s.as_ref()) {
                                        if !self.cp_frames.is_empty() {
                                            self.cp_undo_vec.push((raw_id, Some((x1_cur, __old_ts,))));
                                        }
                                        if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                            self.dirty_since_ts = __old_ts;
                                        }
                                        self.fd_vec[raw_id as usize] = Some((x1_cur, latest_timestamp,));
                                        self.new.push((runtime::Applied::new(k, uf.#k_uf.live_slots(k)), x1_cur));
                                        self.dirty = true;
                                        self.all_needs_rebuild = true;
                                    }
                                } else if let Some(slot) = self.fd_vec.get_mut(raw_id as usize)
                                    && let Some((x1_cur, __old_ts,)) = slot.take()
                                {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_vec.push((raw_id, Some((x1_cur, __old_ts,))));
                                    }
                                    if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                        self.dirty_since_ts = __old_ts;
                                    }
                                    self.dead_keys += 1;
                                    let k_new = uf.#k_uf.find_root_imm(k);
                                    insertions.push((runtime::Applied::new(k_new, uf.#k_uf.live_slots(k_new)), x1_cur));
                                }
                            }
                            if self.dead_keys.saturating_mul(4) >= self.live_keys.len() {
                                if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                                    self.cp_saved_live_keys = Some(self.live_keys.clone());
                                }
                                self.live_keys.retain(|&x0| self.fd_vec[x0.0 as usize].is_some());
                                self.dead_keys = 0;
                            }
                        } else {
                            let mut __min_dirty_ts = self.dirty_since_ts;
                            if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                                self.cp_saved_live_keys = Some(self.live_keys.clone());
                            }
                            self.live_keys.retain(|&x0| {
                                let Some((mut x1_cur, __old_ts,)) = self.fd_vec[x0.0 as usize] else {
                                    return false;
                                };
                                if uf.#k_uf.is_root(x0) & #v_is_root {
                                    true
                                } else {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_vec.push((x0.0, self.fd_vec[x0.0 as usize]));
                                    }
                                    if __min_dirty_ts.0 == 0 || __old_ts.0 < __min_dirty_ts.0 {
                                        __min_dirty_ts = __old_ts;
                                    }
                                    self.fd_vec[x0.0 as usize] = None;
                                    let k_new = uf.#k_uf.find_root_imm(x0);
                                    insertions.push((runtime::Applied::new(k_new, uf.#k_uf.live_slots(k_new)), x1_cur));
                                    false
                                }
                            });
                            self.dirty_since_ts = __min_dirty_ts;
                            self.dead_keys = 0;
                        }
                    }
                } else {
                    quote! {
                        let mut __min_dirty_ts = self.dirty_since_ts;
                        if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                            self.cp_saved_live_keys = Some(self.live_keys.clone());
                        }
                        self.live_keys.retain(|&x0| {
                            let Some((mut x1_cur, __old_ts,)) = self.fd_vec[x0.0 as usize] else {
                                return false;
                            };
                            if uf.#k_uf.is_root(x0) & #v_is_root {
                                true
                            } else {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_vec.push((x0.0, self.fd_vec[x0.0 as usize]));
                                }
                                if __min_dirty_ts.0 == 0 || __old_ts.0 < __min_dirty_ts.0 {
                                    __min_dirty_ts = __old_ts;
                                }
                                self.fd_vec[x0.0 as usize] = None;
                                let k_new = uf.#k_uf.find_root_imm(x0);
                                insertions.push((runtime::Applied::new(k_new, uf.#k_uf.live_slots(k_new)), x1_cur));
                                false
                            }
                        });
                        self.dirty_since_ts = __min_dirty_ts;
                        self.dead_keys = 0;
                    }
                };
                quote! {
                    if #no_fresh_uprooted {
                        return false;
                    }
                    let offset = insertions.len();
                    #(#update_num_uprooted)*
                    #fast_uproot_scan
                    if insertions.len() > offset {
                        self.dirty = true;
                        self.all_needs_rebuild = true;
                        #record_uproot_new_root
                        self.update_begin(&insertions[offset..], uf, ctx, latest_timestamp);
                        true
                    } else {
                        false
                    }
                }
            };

            let rebuild_body = if can_subsume {
                quote! {
                    if self.dead_keys > 0 {
                        self.live_keys.retain(|&x0| self.fd_vec[x0.0 as usize].is_some());
                        self.dead_keys = 0;
                    }
                    for &x0 in &self.live_keys {
                        if let Some((x1, timestamp, subsumed,)) = self.fd_vec[x0.0 as usize] {
                            if !subsumed {
                                let app_k = runtime::Applied::new(x0, uf.#k_uf.live_slots(x0));
                                if timestamp == latest_timestamp {
                                    self.new.push((app_k, x1));
                                }
                                self.all.push((app_k, x1, timestamp,));
                            }
                        }
                    }
                }
            } else {
                quote! {
                    if self.dead_keys > 0 {
                        self.live_keys.retain(|&x0| self.fd_vec[x0.0 as usize].is_some());
                        self.dead_keys = 0;
                    }
                    for &x0 in &self.live_keys {
                        if let Some((x1, timestamp,)) = self.fd_vec[x0.0 as usize] {
                            let app_k = runtime::Applied::new(x0, uf.#k_uf.live_slots(x0));
                            if timestamp == latest_timestamp {
                                self.new.push((app_k, x1));
                            }
                            self.all.push((app_k, x1, timestamp,));
                        }
                    }
                }
            };

            let subsume_methods = if can_subsume {
                quote! {
                    #[allow(unused_variables)]
                    #[inline(never)]
                    pub(crate) fn apply_subsumes_raw(&mut self, subsumes: &mut Vec<(#k_col_ty,)>) {
                        for (x0,) in subsumes.drain(..) {
                            if let Some(__slot) = self.fd_vec.get_mut(x0.id.0 as usize)
                                && let Some((_, _ts, subsumed,)) = __slot
                            {
                                if !*subsumed {
                                    if !self.cp_frames.is_empty() {
                                        let __old = *__slot;
                                        self.cp_undo_vec.push((x0.id.0, __old));
                                    }
                                    *subsumed = true;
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
                            let k = uf.#k_uf.find_root_imm(x0.id);
                            if let Some(__slot) = self.fd_vec.get_mut(k.0 as usize)
                                && let Some((_, _ts, subsumed,)) = __slot
                            {
                                if !*subsumed {
                                    if !self.cp_frames.is_empty() {
                                        let __old = *__slot;
                                        self.cp_undo_vec.push((k.0, __old));
                                    }
                                    *subsumed = true;
                                    self.dirty = true;
                                    self.all_needs_rebuild = true;
                                }
                            }
                        }
                    }
                }
            } else {
                quote! {}
            };

            let delete_method = if can_delete {
                quote! {
                    #[allow(unused_variables)]
                    #[inline(never)]
                    pub(crate) fn apply_deletes(&mut self, deletes: &mut Vec<(#k_col_ty,)>, uf: &mut Unification) -> bool {
                        let mut removed = false;
                        for (x0,) in deletes.drain(..) {
                            let k = uf.#k_uf.find_root_imm(x0.id);
                            if let Some(slot) = self.fd_vec.get_mut(k.0 as usize) {
                                if let Some(__old) = slot.take() {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_vec.push((k.0, Some(__old)));
                                    }
                                    let __old_ts = __old.1;
                                    if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                        self.dirty_since_ts = __old_ts;
                                    }
                                    self.dirty = true;
                                    self.all_needs_rebuild = true;
                                    removed = true;
                                }
                            }
                        }
                        if removed {
                            if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                                self.cp_saved_live_keys = Some(self.live_keys.clone());
                            }
                            self.live_keys.retain(|&k| self.fd_vec[k.0 as usize].is_some());
                        }
                        removed
                    }
                }
            } else {
                quote! {}
            };

            let analysis_extras = if is_analysis_target {
                quote! {
                    #[allow(dead_code)]
                    #[inline]
                    pub fn get_analysis(&self, k: #k_raw_ty) -> Option<#v_ty> {
                        self.fd_vec.get(k.0 as usize).copied().flatten().map(|(v, ..)| v)
                    }
                    #[allow(dead_code, unused_variables, clippy::panic, clippy::unwrap_used)]
                    #[inline(never)]
                    pub(crate) fn set_analysis(
                        &mut self,
                        k: #k_raw_ty,
                        mut x1: #v_ty,
                        uf: &mut Unification,
                        ctx: &mut #ctx_ty,
                        latest_timestamp: TimeStamp,
                    ) -> (bool, bool) {
                        let k_idx = k.0 as usize;
                        if k_idx >= self.fd_vec.len() {
                            self.fd_vec.resize(k_idx + 1, None);
                        }
                        let __cp_old = self.fd_vec[k_idx];
                        if let Some(#occ_pat) = &mut self.fd_vec[k_idx] {
                            let changed = false;
                            #merge_stmt
                            if changed {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_vec.push((k.0, __cp_old));
                                }
                                #bump_y1
                                let __old_ts = *timestamp;
                                if self.dirty_since_ts.0 == 0 || __old_ts.0 < self.dirty_since_ts.0 {
                                    self.dirty_since_ts = __old_ts;
                                }
                                *timestamp = latest_timestamp;
                                self.new.push((runtime::Applied::new(k, uf.#k_uf.live_slots(k)), *y1));
                                self.dirty = true;
                                self.all_needs_rebuild = true;
                                (true, true)
                            } else {
                                (false, false)
                            }
                        } else {
                            let v = #find_v;
                            if !self.cp_frames.is_empty() {
                                self.cp_undo_vec.push((k.0, None));
                            }
                            #bump_k
                            #bump_v
                            self.fd_vec[k_idx] = Some(#vac_val);
                            self.live_keys.push(k);
                            self.new.push((runtime::Applied::new(k, uf.#k_uf.live_slots(k)), v));
                            self.dirty = true;
                            (true, false)
                        }
                    }
                }
            } else {
                quote! {}
            };

            let raw_lookup = quote! { self.fd_vec.get(x0.id.0 as usize).copied().flatten() };
            let (iter_all_body, iter_old_body) = if can_subsume {
                (
                    quote! { #raw_lookup.into_iter().filter_map(|(x1, _ts, sub,)| (!sub).then_some((x1,))) },
                    quote! { #raw_lookup.into_iter().filter_map(move |(x1, ts, sub,)| (!sub && ts <= since).then_some((x1,))) },
                )
            } else {
                (
                    quote! { #raw_lookup.into_iter().map(|(x1, _ts,)| (x1,)) },
                    quote! { #raw_lookup.into_iter().filter_map(move |(x1, ts,)| (ts <= since).then_some((x1,))) },
                )
            };

            let agg_target_method = if is_aggregate_target {
                let read_old = if can_subsume {
                    quote! { self.fd_vec[k.0 as usize].take().map(|(v, ts, _)| (v, ts)) }
                } else {
                    quote! { self.fd_vec[k.0 as usize].take() }
                };
                let old_entry = if can_subsume {
                    quote! { Some((v, old_ts, false,)) }
                } else {
                    quote! { Some((v, old_ts,)) }
                };
                let new_entry = if can_subsume {
                    quote! { Some((v, latest_timestamp, false,)) }
                } else {
                    quote! { Some((v, latest_timestamp,)) }
                };
                quote! {
                    #[allow(dead_code, clippy::unwrap_used)]
                    #[inline(never)]
                    pub(crate) fn sync_aggregate_rows(
                        &mut self,
                        rows: Vec<(<Self as Relation>::Row)>,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        let old_live = std::mem::take(&mut self.live_keys);
                        if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                            self.cp_saved_live_keys = Some(old_live.clone());
                        }
                        let mut old_map: runtime::HashMap<#k_raw_ty, (#v_ty, TimeStamp)> =
                            runtime::HashMap::with_capacity_and_hasher(old_live.len(), Default::default());
                        for k in old_live {
                            let __raw_old = self.fd_vec[k.0 as usize];
                            if let Some((v, ts)) = #read_old {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_vec.push((k.0, __raw_old));
                                }
                                old_map.insert(k, (v, ts));
                            }
                        }
                        self.new.clear();
                        let mut __changed = false;
                        let mut __rebuilt: Vec<(#k_col_ty, #v_ty, TimeStamp)> = Vec::with_capacity(rows.len());
                        for (app_k, v) in rows {
                            let k = app_k.id;
                            #bump_k
                            #bump_v
                            let idx = k.0 as usize;
                            if idx >= self.fd_vec.len() {
                                self.fd_vec.resize(idx + 1, None);
                            }
                            let ts = if let Some((old_v, old_ts)) = old_map.remove(&k)
                                && old_v == v
                            {
                                self.fd_vec[idx] = #old_entry;
                                old_ts
                            } else {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_vec.push((k.0, None));
                                }
                                __changed = true;
                                self.fd_vec[idx] = #new_entry;
                                self.new.push((app_k, v));
                                latest_timestamp
                            };
                            self.live_keys.push(k);
                            __rebuilt.push((app_k, v, ts));
                        }
                        if !old_map.is_empty() {
                            __changed = true;
                        }
                        if __changed {
                            if !self.cp_frames.is_empty() {
                                self.cp_all_rebuilt = true;
                            }
                            self.all = __rebuilt;
                            self.new.sort_unstable();
                            runtime::sort_by_ts(&mut self.all);
                            self.last_modified = latest_timestamp;
                            #(self.#secondary_deferred_flags = usize::MAX;)*
                        }
                        #set_agg_changed
                        __changed
                    }
                }
            } else {
                quote! {}
            };

            let primary_def = quote! {
                #[allow(unreachable_pub, unnameable_types)]
                #[derive(Debug, Default)]
                #serde_attr
                pub struct #rel_ty {
                    new: Vec<<Self as Relation>::Row>,
                    all: Vec<(#(#col_ty,)* TimeStamp,)>,
                    last_modified: TimeStamp,
                    #primary_fields
                    #(#secondary_fields)*
                    #analysis_target_field
                    #analysis_source_field
                    #aggregate_source_field
                    #(#uf_num_uprooted_at_latest_retain: usize,)*
                    #(#max_sym_fields: u32,)*
                    dirty: bool,
                    all_needs_rebuild: bool,
                    #serde_skip
                    dirty_since_ts: TimeStamp,
                }
                #[allow(unreachable_pub)]
                impl #rel_ty {
                    #analysis_extras
                    #aggregate_source_method
                    #[allow(dead_code)]
                    #[inline]
                    pub fn get(&self, (x0,): (#k_col_ty,)) -> Option<#v_ty> {
                        self.#iter_all_ident((x0,)).next().map(|(v,)| v)
                    }
                    #[allow(dead_code)]
                    #[inline]
                    pub(crate) fn #iter_all_ident(&self, (x0,): (#k_col_ty,)) -> impl Iterator<Item = (#v_ty,)> + use<'_> {
                        #iter_all_body
                    }
                    #[allow(dead_code)]
                    #[inline]
                    pub(crate) fn #iter_old_ident(&self, (x0,): (#k_col_ty,), since: TimeStamp) -> impl Iterator<Item = (#v_ty,)> + use<'_> {
                        #iter_old_body
                    }
                    #[allow(dead_code)]
                    #[inline]
                    pub(crate) fn #check_ident(&self, key: (#k_col_ty,)) -> bool {
                        self.#iter_all_ident(key).next().is_some()
                    }
                    #[allow(dead_code)]
                    #[inline]
                    pub(crate) fn #check_old_ident(&self, key: (#k_col_ty,), since: TimeStamp) -> bool {
                        self.#iter_old_ident(key, since).next().is_some()
                    }
                    #(#secondary_query_methods)*
                }
            };
            let heavy_impls = quote! {
                #[allow(unreachable_pub)]
                impl #rel_ty {
                    #subsume_methods
                    #delete_method
                    #agg_target_method
                    #[allow(dead_code, unused_variables)]
                    #[inline(never)]
                    pub(crate) fn checkpoint(&mut self, cp_ts: TimeStamp) {
                        self.cp_frames.push((
                            cp_ts,
                            self.fd_vec.len(),
                            self.live_keys.len(),
                            self.dead_keys,
                            self.all.len(),
                            self.last_modified,
                            self.cp_undo_vec.len(),
                            self.cp_undo_all.len(),
                            self.cp_all_rebuilt,
                            (#(self.#max_sym_fields,)*),
                        ));
                    }
                    #[allow(dead_code)]
                    #[inline(never)]
                    pub(crate) fn commit_checkpoint(&mut self) {
                        self.cp_frames.pop();
                        if self.cp_frames.is_empty() {
                            self.cp_undo_vec.clear();
                            self.cp_undo_all.clear();
                            self.cp_saved_live_keys = None;
                            self.cp_all_rebuilt = false;
                        }
                    }
                    #[allow(dead_code, unused_variables)]
                    #[cold]
                    #[inline(never)]
                    pub(crate) fn rollback(&mut self, uf: &Unification) {
                        let Some((
                            cp_ts,
                            saved_fd_len,
                            saved_live_len,
                            saved_dead,
                            saved_all_len,
                            saved_last_mod,
                            undo_vec_pos,
                            undo_all_pos,
                            prev_all_rebuilt,
                            (#(#max_sym_fields,)*),
                        )) = self.cp_frames.pop()
                        else {
                            return;
                        };
                        let touched = self.cp_undo_vec.len() > undo_vec_pos
                            || self.cp_undo_all.len() > undo_all_pos
                            || self.all.len() != saved_all_len
                            || self.cp_all_rebuilt;
                        self.cp_undo_vec.rollback_into(&mut self.fd_vec, undo_vec_pos, saved_fd_len);
                        if self.cp_frames.is_empty() {
                            if let Some(saved_live) = self.cp_saved_live_keys.take() {
                                self.live_keys = saved_live;
                            } else if self.live_keys.len() > saved_live_len {
                                self.live_keys.truncate(saved_live_len);
                            }
                        } else if self.live_keys.len() > saved_live_len {
                            self.live_keys.truncate(saved_live_len);
                        }
                        self.dead_keys = saved_dead;
                        if self.cp_all_rebuilt {
                            self.all.clear();
                            if #can_subsume {
                                for &x0 in &self.live_keys {
                                    if let Some((x1, ts, ..)) = self.fd_vec[x0.0 as usize] {
                                        let __skip = {
                                            // keep non-subsumed only
                                            false
                                        };
                                        let _ = __skip;
                                        let app_k = runtime::Applied::new(x0, uf.#k_uf.live_slots(x0));
                                        self.all.push((app_k, x1, ts,));
                                    }
                                }
                            } else {
                                for &x0 in &self.live_keys {
                                    if let Some((x1, ts, ..)) = self.fd_vec[x0.0 as usize] {
                                        let app_k = runtime::Applied::new(x0, uf.#k_uf.live_slots(x0));
                                        self.all.push((app_k, x1, ts,));
                                    }
                                }
                            }
                            runtime::sort_by_ts(&mut self.all);
                            self.cp_undo_all.truncate(undo_all_pos);
                        } else {
                            runtime::rollback_all_log_ts(
                                &mut self.all,
                                &mut self.cp_undo_all,
                                undo_all_pos,
                                None,
                                cp_ts,
                                saved_all_len,
                            );
                        }
                        self.cp_all_rebuilt = prev_all_rebuilt;
                        self.last_modified = saved_last_mod;
                        runtime::restore_new_at_ts_row(
                            &self.all,
                            &mut self.new,
                            cp_ts,
                            saved_last_mod,
                        );
                        #(self.#max_sym_fields = #max_sym_fields;)*
                        #(#reset_num_uprooted)*
                        self.dirty = false;
                        self.all_needs_rebuild = false;
                        self.dirty_since_ts = TimeStamp(0);
                        #clear_analysis_target
                        #clear_analysis_source
                        if touched {
                            #(self.#secondary_deferred_flags = usize::MAX;)*
                        }
                    }
                    #(#secondary_deferred_methods)*
                }
                impl Clone for #rel_ty {
                    #[inline(never)]
                    fn clone(&self) -> Self {
                        Self {
                            new: self.new.clone(),
                            all: self.all.clone(),
                            last_modified: self.last_modified,
                            fd_vec: self.fd_vec.clone(),
                            live_keys: self.live_keys.clone(),
                            dead_keys: self.dead_keys,
                            #clone_subsume
                            #(#secondary_field_idents: self.#secondary_field_idents.clone(),)*
                            #(#secondary_deferred_flags: self.#secondary_deferred_flags,)*
                            #clone_analysis_target
                            #clone_analysis_source
                            #clone_aggregate_source
                            #(#uf_num_uprooted_at_latest_retain: self.#uf_num_uprooted_at_latest_retain,)*
                            #(#max_sym_fields: self.#max_sym_fields,)*
                            dirty: self.dirty,
                            all_needs_rebuild: self.all_needs_rebuild,
                            dirty_since_ts: self.dirty_since_ts,
                        }
                    }
                }
                impl Relation for #rel_ty {
                    type Row = (#(#col_ty,)*);
                    type Unification = Unification;
                    type Context = #ctx_ty;
                    type Enode = Enode;
                    type Eclass = Eclass;
                    const COST: u32 = #cost;
                    fn new() -> Self { Self::default() }
                    #[inline(never)]
                    fn clear(&mut self) {
                        self.new.clear();
                        self.all.clear();
                        self.last_modified = TimeStamp(0);
                        self.fd_vec.clear();
                        self.live_keys.clear();
                        self.dead_keys = 0;
                        #clear_subsume
                        #(self.#secondary_field_idents.clear();)*
                        #(self.#secondary_deferred_flags = 0;)*
                        #clear_analysis_target
                        #clear_analysis_source
                        #clear_aggregate_source
                        #(#reset_num_uprooted)*
                        #(self.#max_sym_fields = 0;)*
                        self.dirty = false;
                        self.all_needs_rebuild = false;
                        self.dirty_since_ts = TimeStamp(0);
                    }
                    #[inline(never)]
                    fn release(&mut self) { *self = Self::default(); }
                    #[inline]
                    fn has_new(&self) -> bool { !self.new.is_empty() }
                    #[inline]
                    fn last_modified(&self) -> TimeStamp { self.last_modified }
                    #[inline]
                    fn clear_new(&mut self) {
                        self.new.clear();
                        #clear_analysis_target
                        #clear_analysis_source
                        self.all_needs_rebuild = false;
                    }
                    #[inline]
                    fn iter_new(&self) -> impl '_ + Iterator<Item = Self::Row> { self.new.iter().copied() }
                    #[inline]
                    fn iter_all(&self) -> impl '_ + Iterator<Item = Self::Row> {
                        self.all.iter().copied().map(|(#(#all_cols,)* _ts,)| (#(#all_cols,)*))
                    }
                    #[inline]
                    fn iter_since(&self, since: TimeStamp, latest_timestamp: TimeStamp) -> impl '_ + Iterator<Item = Self::Row> {
                        runtime::iter_since_rows(
                        &self.new,
                        &self.all,
                        since,
                        latest_timestamp,
                        |(_, _, ts,)| ts,
                        |(x0, x1, _ts,)| (x0, x1),
                    )
                    }
                    #[inline]
                    fn len(&self) -> usize { self.all.len() }
                    #[allow(unreachable_code, unused_variables, clippy::panic, clippy::unwrap_used)]
                    #[inline(never)]
                    fn update_begin(&mut self, insertions: &[Self::Row], uf: &mut Unification, ctx: &mut #ctx_ty, latest_timestamp: TimeStamp) {
                        if #is_aggregate_target { return; }
                        #update_begin_impl
                    }
                    #[allow(unused_variables, clippy::unwrap_used)]
                    #[inline(never)]
                    fn update(&mut self, insertions: &mut Vec<Self::Row>, uf: &mut Unification, ctx: &mut #ctx_ty, latest_timestamp: TimeStamp) -> bool {
                        if #is_aggregate_target { return false; }
                        #update_impl
                    }
                    #[allow(unused_variables, clippy::unwrap_used)]
                    #[inline(never)]
                    fn update_finalize(&mut self, insertions: &mut Vec<Self::Row>, uf: &mut Unification, ctx: &mut #ctx_ty, latest_timestamp: TimeStamp) {
                        #agg_src_reset
                        if #is_aggregate_target {
                            insertions.clear();
                            #(#reset_num_uprooted)*
                            return;
                        }
                        if !self.dirty {
                            insertions.clear();
                            #(#reset_num_uprooted)*
                            return;
                        }
                        self.dirty = false;
                        if self.all_needs_rebuild {
                            self.all_needs_rebuild = false;
                            let __dirty_since = self.dirty_since_ts;
                            self.dirty_since_ts = TimeStamp(0);
                            if !#can_subsume && self.all.len() > 64 {
                                let __old_all_len = self.all.len();
                                let mut __any_live_sec = false;
                                #(__any_live_sec |= self.#secondary_catchup_fns(__old_all_len);)*
                                let __keep_prefix = if __dirty_since.0 == 0 {
                                    __old_all_len
                                } else {
                                    self.all.partition_point(|&(_, _, ts,)| ts < __dirty_since)
                                };
                                let mut __removed = Vec::new();
                                let mut __write = __keep_prefix;
                                for __read in __keep_prefix..__old_all_len {
                                    let __row = self.all[__read];
                                    let (x0, _, ts,) = __row;
                                    let __keep = self.fd_vec
                                        .get(x0.id.0 as usize)
                                        .copied()
                                        .flatten()
                                        .is_some_and(|(_, cur_ts, ..)| cur_ts == ts)
                                        && x0.map == uf.#k_uf.live_slots(x0.id);
                                    if __keep {
                                        self.all[__write] = __row;
                                        __write += 1;
                                    } else {
                                        if let Some(&(cp_ts, ..)) = self.cp_frames.last()
                                            && ts <= cp_ts
                                        {
                                            self.cp_undo_all.push(__row);
                                        }
                                        if __any_live_sec {
                                            __removed.push(__row);
                                        }
                                    }
                                }
                                self.all.truncate(__write);
                                self.new.sort_unstable_by_key(|&(x0, _)| x0.id);
                                self.new.dedup_by_key(|(x0, _)| x0.id);
                                self.new.retain_mut(|(x0, x1)| {
                                    if let Some((cur_v, cur_ts, ..)) =
                                        self.fd_vec.get(x0.id.0 as usize).copied().flatten()
                                        && cur_ts == latest_timestamp
                                    {
                                        *x0 = runtime::Applied::new(x0.id, uf.#k_uf.live_slots(x0.id));
                                        *x1 = cur_v;
                                        true
                                    } else {
                                        false
                                    }
                                });
                                self.new.sort_unstable();
                                self.all.extend(self.new.iter().copied().map(|(x0, x1)| (x0, x1, latest_timestamp,)));
                                let __new_all_len = self.all.len();
                                self.last_modified = self.all.last().map_or(TimeStamp(0), |&(_, _, ts,)| ts);
                                #(self.#secondary_apply_diff_fns(&__removed, &[], latest_timestamp, __old_all_len, __new_all_len);)*
                            } else {
                                if !self.cp_frames.is_empty() {
                                    self.cp_all_rebuilt = true;
                                }
                                self.new.clear();
                                self.all.clear();
                                #rebuild_body
                                self.new.sort_unstable();
                                runtime::sort_by_ts(&mut self.all);
                                self.last_modified = self.all.last().map_or(TimeStamp(0), |&(_, _, ts,)| ts);
                                #(self.#secondary_deferred_flags = usize::MAX;)*
                            }
                        } else {
                            self.dirty_since_ts = TimeStamp(0);
                            self.new.sort_unstable();
                            self.all.extend(self.new.iter().copied().map(|(x0, x1)| (x0, x1, latest_timestamp,)));
                            if !self.new.is_empty() {
                                self.last_modified = latest_timestamp;
                            }
                        }
                        insertions.clear();
                        #(#reset_num_uprooted)*
                        #agg_src_mark
                    }
                    #[inline(never)]
                    fn deferred_update(&mut self) {
                        #(self.#secondary_deferred_fns();)*
                    }
                }
            };
            (primary_def, heavy_impls)
        }
