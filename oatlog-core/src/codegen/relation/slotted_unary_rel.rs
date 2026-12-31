use crate::{
    codegen::{
        ident,
        relation::{TableConfig, slotted_common::SlottedShared},
    },
    ids::{ColumnId, IndexId},
};
use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use std::collections::BTreeSet;

#[allow(unused_variables)]
pub(crate) fn codegen(
    cfg: &TableConfig<'_>,
    primary_index: IndexId,
) -> TokenStream {
    let rel = cfg.rel;
    let theory = cfg.theory;
    let index_to_info = cfg.index_to_info;
    let can_subsume = cfg.can_subsume;
    let can_delete = cfg.can_delete;
    let extractable = cfg.extractable;
    let is_analysis_target = cfg.is_analysis_target;
    let is_analysis_source = cfg.is_analysis_source;
    let is_aggregate_target = cfg.is_aggregate_target;
    let is_aggregate_source = cfg.is_aggregate_source;
    let is_best_source = cfg.is_best_source;
    let commutative = cfg.commutative;
    let bound_slots = cfg.bound_slots;
    let rel_ty = &cfg.rel_ty;
    let cost = cfg.cost;
    let ctx_ty = &cfg.ctx_ty;
    let col_ty = &cfg.col_ty;
    let all_cols = &cfg.all_cols;
    let sh = SlottedShared::new(cfg);
    let serde_attr = &sh.serde_attr;
    let serde_skip = &sh.serde_skip;
    let secondary_fields = &sh.secondary_fields;
    let secondary_field_idents = &sh.secondary_field_idents;
    let secondary_deferred_flags = &sh.secondary_deferred_flags;
    let secondary_deferred_fns = &sh.secondary_deferred_fns;
    let secondary_catchup_fns = &sh.secondary_catchup_fns;
    let secondary_apply_diff_fns = &sh.secondary_apply_diff_fns;
    let bump_raw_sym = |c: ColumnId, expr: TokenStream| SlottedShared::bump_raw_sym(cfg, c, expr);
    let secondary_query_methods = &sh.secondary_query_methods;
    let secondary_deferred_methods = &sh.secondary_deferred_methods;
    let uf_num_uprooted_at_latest_retain = &sh.uf_num_uprooted_at_latest_retain;
    let max_sym_fields = &sh.max_sym_fields;
    let max_sym_u32 = &sh.max_sym_u32;
    let no_fresh_uprooted = &sh.no_fresh_uprooted;
    let update_num_uprooted = &sh.update_num_uprooted;
    let reset_num_uprooted = &sh.reset_num_uprooted;
    let analysis_target_field = &sh.aux.analysis_target_field;
    let clear_analysis_target = &sh.aux.clear_analysis_target;
    let clone_analysis_target = &sh.aux.clone_analysis_target;
    let analysis_source_field = &sh.aux.analysis_source_field;
    let clear_analysis_source = &sh.aux.clear_analysis_source;
    let clone_analysis_source = &sh.aux.clone_analysis_source;
    let aggregate_source_field = &sh.aux.aggregate_source_field;
    let clear_aggregate_source = &sh.aux.clear_aggregate_source;
    let clone_aggregate_source = &sh.aux.clone_aggregate_source;
    let aggregate_source_method = &sh.aux.aggregate_source_method;
    let set_agg_changed = &sh.aux.set_agg_changed;
    let agg_src_reset = &sh.agg_src_reset;
    let agg_src_mark = &sh.agg_src_mark;            let k_type = &theory.types[rel.columns[ColumnId(0)]];
            let k_raw_ty = ident::type_raw_ty(k_type);
            let k_col_ty = ident::type_ty(k_type);
            let k_uf = ident::type_uf(k_type);
            let all_col_set: BTreeSet<ColumnId> = BTreeSet::from([ColumnId(0)]);
            let p_info = &index_to_info[primary_index];
            let iter_all_ident = ident::index(ident::Q::IterAll, p_info);
            let iter_old_ident = ident::index(ident::Q::IterOld, p_info);
            let check_ident = ident::index_check(&all_col_set);
            let check_old_ident = ident::index_check_old(&all_col_set);
            let bump_k = bump_raw_sym(ColumnId(0), quote!(k));
            let k_max_sym = format_ident!("max_sym_{}_plus1", k_uf);

            let delete_field = if can_delete {
                quote! {
                    #serde_skip
                    pending_deletes: Vec<(#k_col_ty,)>,
                }
            } else {
                quote! {}
            };
            let clear_delete = if can_delete {
                quote! { self.pending_deletes.clear(); }
            } else {
                quote! {}
            };
            let clone_delete = if can_delete {
                quote! { pending_deletes: self.pending_deletes.clone(), }
            } else {
                quote! {}
            };
            let delete_method = if can_delete {
                quote! {
                    #[allow(unused_variables)]
                    #[inline(never)]
                    fn apply_deletes(&mut self, deletes: &mut Vec<(#k_col_ty,)>, _uf: &mut Unification) -> bool {
                        let mut any = false;
                        for row in deletes.drain(..) {
                            self.pending_deletes.push(row);
                            any = true;
                        }
                        any
                    }
                }
            } else {
                quote! {}
            };
            let apply_deletes_block = if can_delete {
                quote! {
                    let mut any_deleted = false;
                    if !self.pending_deletes.is_empty() {
                        for (x0,) in self.pending_deletes.drain(..) {
                            let k = uf.#k_uf.find_root_imm(x0.id);
                            if let Some(ts) = self.present.get_mut(k.0 as usize) {
                                if ts.0 != 0 {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_present.push((k.0, *ts));
                                    }
                                    *ts = TimeStamp(0);
                                    any_deleted = true;
                                }
                            }
                        }
                        if any_deleted {
                            if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                                self.cp_saved_live_keys = Some(self.live_keys.clone());
                            }
                            self.live_keys.retain(|&k| self.present[k.0 as usize].0 != 0);
                            self.new.retain(|&(x0,)| self.present.get(x0.id.0 as usize).is_some_and(|ts| ts.0 != 0));
                        }
                    }
                }
            } else {
                quote! { let any_deleted = false; }
            };
            let guard = if can_delete {
                quote! {
                    if insertions.is_empty() && !has_uproots && self.pending_deletes.is_empty() {
                        #(#reset_num_uprooted)*
                        return;
                    }
                }
            } else {
                quote! {
                    if insertions.is_empty() && !has_uproots {
                        #(#reset_num_uprooted)*
                        return;
                    }
                }
            };
            let agg_target_method = if is_aggregate_target {
                quote! {
                    #[allow(dead_code)]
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
                        let mut old_map: runtime::HashMap<#k_raw_ty, TimeStamp> =
                            runtime::HashMap::with_capacity_and_hasher(old_live.len(), Default::default());
                        for k in old_live {
                            let ts = self.present[k.0 as usize];
                            if !self.cp_frames.is_empty() && ts.0 != 0 {
                                self.cp_undo_present.push((k.0, ts));
                            }
                            self.present[k.0 as usize] = TimeStamp(0);
                            if ts.0 != 0 {
                                old_map.insert(k, ts);
                            }
                        }
                        self.new.clear();
                        let mut __changed = false;
                        let mut __rebuilt: Vec<(#k_col_ty, TimeStamp)> = Vec::with_capacity(rows.len());
                        for (app_k,) in rows {
                            let k = app_k.id;
                            #bump_k
                            let idx = k.0 as usize;
                            if idx >= self.present.len() {
                                self.present.resize(idx + 1, TimeStamp(0));
                            }
                            let ts = if let Some(old_ts) = old_map.remove(&k) {
                                self.present[idx] = old_ts;
                                old_ts
                            } else {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_present.push((k.0, TimeStamp(0)));
                                }
                                __changed = true;
                                self.present[idx] = latest_timestamp;
                                self.new.push((app_k,));
                                latest_timestamp
                            };
                            self.live_keys.push(k);
                            __rebuilt.push((app_k, ts));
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
                            self.all.sort_unstable_by_key(|&(_, ts,)| ts.0);
                            self.last_modified = latest_timestamp;
                            #(self.#secondary_deferred_flags = usize::MAX;)*
                        }
                        #set_agg_changed
                        __changed
                    }
                    #[allow(dead_code, unused_variables)]
                    #[inline(never)]
                    pub(crate) fn apply_best_diff(
                        &mut self,
                        removed: &[(#k_col_ty,)],
                        added: &[(#k_col_ty,)],
                        uf: &mut Unification,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        if removed.is_empty() && added.is_empty() {
                            return false;
                        }
                        self.new.clear();
                        let mut __min_dirty_ts = TimeStamp(0);
                        let mut __changed = false;
                        for &(app_k,) in removed {
                            let k = app_k.id;
                            let idx = k.0 as usize;
                            if idx < self.present.len() {
                                let old_ts = self.present[idx];
                                if old_ts.0 != 0 {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_present.push((k.0, old_ts));
                                    }
                                    self.present[idx] = TimeStamp(0);
                                    if __min_dirty_ts.0 == 0 || old_ts.0 < __min_dirty_ts.0 {
                                        __min_dirty_ts = old_ts;
                                    }
                                    __changed = true;
                                }
                            }
                        }
                        for &(app_k,) in added {
                            let k = uf.#k_uf.find_root_imm(app_k.id);
                            let app_k = runtime::Applied::new(k, uf.#k_uf.live_slots(k));
                            #bump_k
                            let idx = k.0 as usize;
                            if idx >= self.present.len() {
                                self.present.resize(idx + 1, TimeStamp(0));
                            }
                            if self.present[idx].0 == 0 {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_present.push((k.0, TimeStamp(0)));
                                }
                                self.present[idx] = latest_timestamp;
                                self.live_keys.push(k);
                                self.new.push((app_k,));
                                __changed = true;
                            }
                        }
                        if !__changed {
                            return false;
                        }
                        self.new.sort_unstable();
                        self.new.dedup();
                        if __min_dirty_ts.0 != 0 {
                            if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                                self.cp_saved_live_keys = Some(self.live_keys.clone());
                            }
                            self.live_keys.retain(|&k| self.present[k.0 as usize].0 != 0);
                            if self.all.len() > 64 {
                                let __old_all_len = self.all.len();
                                let mut __any_live_sec = false;
                                #(__any_live_sec |= self.#secondary_catchup_fns(__old_all_len);)*
                                let __keep_prefix =
                                    self.all.partition_point(|&(_, ts,)| ts < __min_dirty_ts);
                                let mut __rem = Vec::new();
                                let mut __write = __keep_prefix;
                                for __read in __keep_prefix..__old_all_len {
                                    let __row = self.all[__read];
                                    let (x0, ts,) = __row;
                                    if self.present.get(x0.id.0 as usize).copied() == Some(ts)
                                        && x0.map == uf.#k_uf.live_slots(x0.id)
                                    {
                                        self.all[__write] = __row;
                                        __write += 1;
                                    } else {
                                        if let Some(&(cp_ts, ..)) = self.cp_frames.last()
                                            && ts <= cp_ts
                                        {
                                            self.cp_undo_all.push(__row);
                                        }
                                        if __any_live_sec {
                                            __rem.push(__row);
                                        }
                                    }
                                }
                                self.all.truncate(__write);
                                self.all.extend(self.new.iter().copied().map(|(x0,)| (x0, latest_timestamp,)));
                                let __new_all_len = self.all.len();
                                self.last_modified = self.all.last().map_or(TimeStamp(0), |&(_, ts,)| ts);
                                #(self.#secondary_apply_diff_fns(&__rem, &[], latest_timestamp, __old_all_len, __new_all_len);)*
                            } else {
                                if !self.cp_frames.is_empty() {
                                    self.cp_all_rebuilt = true;
                                }
                                self.all.clear();
                                for &k in &self.live_keys {
                                    let ts = self.present[k.0 as usize];
                                    let app_k = runtime::Applied::new(k, uf.#k_uf.live_slots(k));
                                    self.all.push((app_k, ts,));
                                }
                                self.all.sort_unstable_by_key(|&(_, ts,)| ts.0);
                                self.last_modified = self.all.last().map_or(TimeStamp(0), |&(_, ts,)| ts);
                                #(self.#secondary_deferred_flags = usize::MAX;)*
                            }
                        } else {
                            self.all.extend(self.new.iter().copied().map(|(x0,)| (x0, latest_timestamp,)));
                            if !self.new.is_empty() {
                                self.last_modified = latest_timestamp;
                            }
                        }
                        #set_agg_changed
                        true
                    }
                }
            } else {
                quote! {}
            };

            quote! {
                #[allow(unreachable_pub, unnameable_types)]
                #[derive(Debug, Default)]
                #serde_attr
                pub struct #rel_ty {
                    new: Vec<<Self as Relation>::Row>,
                    all: Vec<(#k_col_ty, TimeStamp,)>,
                    last_modified: TimeStamp,
                    present: Vec<TimeStamp>,
                    live_keys: Vec<#k_raw_ty>,
                    #(#secondary_fields)*
                    #delete_field
                    #aggregate_source_field
                    #(#uf_num_uprooted_at_latest_retain: usize,)*
                    #(#max_sym_fields: u32,)*
                    dirty: bool,
                    all_needs_rebuild: bool,
                    #serde_skip
                    cp_frames: Vec<(TimeStamp, usize, usize, usize, TimeStamp, usize, usize, bool, (#(#max_sym_u32,)*))>,
                    #serde_skip
                    cp_undo_present: runtime::VecUndoLog<TimeStamp>,
                    #serde_skip
                    cp_undo_all: Vec<(#k_col_ty, TimeStamp,)>,
                    #serde_skip
                    cp_saved_live_keys: Option<Vec<#k_raw_ty>>,
                    #serde_skip
                    cp_all_rebuilt: bool,
                }
                #[allow(unreachable_pub)]
                impl #rel_ty {
                    #delete_method
                    #aggregate_source_method
                    #agg_target_method
                    #[allow(dead_code, unused_variables)]
                    #[inline]
                    pub(crate) fn checkpoint(&mut self, cp_ts: TimeStamp) {
                        self.cp_frames.push((
                            cp_ts,
                            self.present.len(),
                            self.live_keys.len(),
                            self.all.len(),
                            self.last_modified,
                            self.cp_undo_present.len(),
                            self.cp_undo_all.len(),
                            self.cp_all_rebuilt,
                            (#(self.#max_sym_fields,)*),
                        ));
                    }
                    #[allow(dead_code)]
                    #[inline]
                    pub(crate) fn commit_checkpoint(&mut self) {
                        self.cp_frames.pop();
                        if self.cp_frames.is_empty() {
                            self.cp_undo_present.clear();
                            self.cp_undo_all.clear();
                            self.cp_saved_live_keys = None;
                            self.cp_all_rebuilt = false;
                        }
                    }
                    #[allow(dead_code, unused_variables)]
                    #[inline(never)]
                    pub(crate) fn rollback(&mut self, uf: &Unification) {
                        let Some((
                            cp_ts,
                            saved_present_len,
                            saved_live_len,
                            saved_all_len,
                            saved_last_mod,
                            undo_p_pos,
                            undo_all_pos,
                            prev_all_rebuilt,
                            (#(#max_sym_fields,)*),
                        )) = self.cp_frames.pop()
                        else {
                            return;
                        };
                        let touched = self.cp_undo_present.len() > undo_p_pos
                            || self.cp_undo_all.len() > undo_all_pos
                            || self.all.len() != saved_all_len
                            || self.cp_all_rebuilt;
                        self.cp_undo_present.rollback_into(&mut self.present, undo_p_pos, saved_present_len);
                        if self.cp_frames.is_empty() {
                            if let Some(saved_live) = self.cp_saved_live_keys.take() {
                                self.live_keys = saved_live;
                            } else if self.live_keys.len() > saved_live_len {
                                self.live_keys.truncate(saved_live_len);
                            }
                        } else if self.live_keys.len() > saved_live_len {
                            self.live_keys.truncate(saved_live_len);
                        }
                        if self.cp_all_rebuilt {
                            self.all.clear();
                            for &k in &self.live_keys {
                                let ts = self.present[k.0 as usize];
                                if ts.0 != 0 {
                                    self.all.push((runtime::Applied::new(k, uf.#k_uf.live_slots(k)), ts,));
                                }
                            }
                            self.all.sort_unstable_by_key(|&(_, ts,)| ts.0);
                            self.cp_undo_all.truncate(undo_all_pos);
                        } else {
                            runtime::rollback_all_log(
                                &mut self.all,
                                &mut self.cp_undo_all,
                                undo_all_pos,
                                None,
                                cp_ts,
                                saved_all_len,
                                |(_, ts,)| ts,
                            );
                        }
                        self.cp_all_rebuilt = prev_all_rebuilt;
                        self.last_modified = saved_last_mod;
                        runtime::restore_new_at_ts(
                            &self.all,
                            &mut self.new,
                            cp_ts,
                            saved_last_mod,
                            |(_, ts,)| ts,
                            |(x0, _ts,)| (x0,),
                        );
                        #(self.#max_sym_fields = #max_sym_fields;)*
                        #(#reset_num_uprooted)*
                        self.dirty = false;
                        self.all_needs_rebuild = false;
                        #clear_delete
                        if touched {
                            #(self.#secondary_deferred_flags = usize::MAX;)*
                        }
                    }
                    #[allow(dead_code)]
                    #[inline(never)]
                    pub fn retain_rows(&mut self, mut keep: impl FnMut(<Self as Relation>::Row) -> bool) {
                        let mut any_removed = false;
                        for &k in &self.live_keys {
                            let row = (runtime::Applied::closed(k),);
                            if !keep(row) {
                                self.present[k.0 as usize] = TimeStamp(0);
                                any_removed = true;
                            }
                        }
                        if any_removed {
                            self.live_keys.retain(|&k| self.present[k.0 as usize].0 != 0);
                            self.new.retain(|&(x0,)| self.present.get(x0.id.0 as usize).is_some_and(|ts| ts.0 != 0));
                            self.all.retain(|&(x0, _ts,)| self.present.get(x0.id.0 as usize).is_some_and(|ts| ts.0 != 0));
                            #(self.#secondary_deferred_flags = usize::MAX;)*
                        }
                    }
                    #[allow(dead_code)]
                    #[inline]
                    pub fn contains(&self, (x0,): (#k_col_ty,)) -> bool {
                        self.present.get(x0.id.0 as usize).is_some_and(|ts| ts.0 != 0)
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #check_ident(&self, (x0,): (#k_col_ty,)) -> bool {
                        self.present.get(x0.id.0 as usize).is_some_and(|ts| ts.0 != 0)
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #check_old_ident(&self, (x0,): (#k_col_ty,), since: TimeStamp) -> bool {
                        self.present.get(x0.id.0 as usize).is_some_and(|&ts| ts.0 != 0 && ts <= since)
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #iter_all_ident(&self, key: (#k_col_ty,)) -> impl Iterator<Item = ()> + use<> {
                        self.#check_ident(key).then_some(()).into_iter()
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #iter_old_ident(&self, key: (#k_col_ty,), since: TimeStamp) -> impl Iterator<Item = ()> + use<> {
                        self.#check_old_ident(key, since).then_some(()).into_iter()
                    }
                    #(#secondary_query_methods)*
                    #(#secondary_deferred_methods)*
                }
                impl Clone for #rel_ty {
                    #[inline(never)]
                    fn clone(&self) -> Self {
                        Self {
                            new: self.new.clone(),
                            all: self.all.clone(),
                            last_modified: self.last_modified,
                            present: self.present.clone(),
                            live_keys: self.live_keys.clone(),
                            #(#secondary_field_idents: self.#secondary_field_idents.clone(),)*
                            #(#secondary_deferred_flags: self.#secondary_deferred_flags,)*
                            #clone_delete
                            #clone_aggregate_source
                            #(#uf_num_uprooted_at_latest_retain: self.#uf_num_uprooted_at_latest_retain,)*
                            #(#max_sym_fields: self.#max_sym_fields,)*
                            dirty: self.dirty,
                            all_needs_rebuild: self.all_needs_rebuild,
                            cp_frames: Vec::new(),
                            cp_undo_present: runtime::VecUndoLog::default(),
                            cp_undo_all: Vec::new(),
                            cp_saved_live_keys: None,
                            cp_all_rebuilt: false,
                        }
                    }
                }
                impl Relation for #rel_ty {
                    type Row = (#k_col_ty,);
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
                        self.present.clear();
                        self.live_keys.clear();
                        #(self.#secondary_field_idents.clear();)*
                        #(self.#secondary_deferred_flags = 0;)*
                        #clear_delete
                        #clear_aggregate_source
                        #(#reset_num_uprooted)*
                        #(self.#max_sym_fields = 0;)*
                        self.dirty = false;
                        self.all_needs_rebuild = false;
                        self.cp_frames.clear();
                        self.cp_undo_present.clear();
                        self.cp_undo_all.clear();
                        self.cp_saved_live_keys = None;
                        self.cp_all_rebuilt = false;
                    }
                    #[inline(never)]
                    fn release(&mut self) { *self = Self::default(); }
                    fn has_new(&self) -> bool { !self.new.is_empty() }
                    fn last_modified(&self) -> TimeStamp { self.last_modified }
                    fn clear_new(&mut self) {
                        self.new.clear();
                        self.all_needs_rebuild = false;
                    }
                    fn iter_new(&self) -> impl '_ + Iterator<Item = Self::Row> { self.new.iter().copied() }
                    fn iter_all(&self) -> impl '_ + Iterator<Item = Self::Row> {
                        self.all.iter().copied().map(|(x0, _ts,)| (x0,))
                    }
                    fn iter_since(&self, since: TimeStamp, latest_timestamp: TimeStamp) -> impl '_ + Iterator<Item = Self::Row> {
                        runtime::iter_since_rows(
                        &self.new,
                        &self.all,
                        since,
                        latest_timestamp,
                        |(_, ts,)| ts,
                        |(x0, _ts,)| (x0,),
                    )
                    }
                    fn len(&self) -> usize { self.all.len() }
                    #[allow(unused_variables)]
                    #[inline(never)]
                    fn update_begin(&mut self, _insertions: &[Self::Row], _uf: &mut Unification, _ctx: &mut #ctx_ty, _latest_timestamp: TimeStamp) {}
                    #[allow(unused_variables)]
                    #[inline(never)]
                    fn update(&mut self, _insertions: &mut Vec<Self::Row>, _uf: &mut Unification, _ctx: &mut #ctx_ty, _latest_timestamp: TimeStamp) -> bool { false }
                    #[allow(unused_variables)]
                    #[inline(never)]
                    fn update_finalize(&mut self, insertions: &mut Vec<Self::Row>, uf: &mut Unification, _ctx: &mut #ctx_ty, latest_timestamp: TimeStamp) {
                        #agg_src_reset
                        if #is_aggregate_target {
                            insertions.clear();
                            #(#reset_num_uprooted)*
                            return;
                        }
                        assert!(self.new.is_empty());
                        let has_uproots = uf.#k_uf.num_uprooted() > 0 && uf.#k_uf.min_uprooted() < self.#k_max_sym;
                        #guard
                        let mut any_uprooted = false;
                        if has_uproots {
                            if !self.cp_frames.is_empty() && self.cp_saved_live_keys.is_none() {
                                self.cp_saved_live_keys = Some(self.live_keys.clone());
                            }
                            self.live_keys.retain(|&k| {
                                if uf.#k_uf.is_root(k) {
                                    true
                                } else {
                                    let __old_ts = self.present[k.0 as usize];
                                    if !self.cp_frames.is_empty() && __old_ts.0 != 0 {
                                        self.cp_undo_present.push((k.0, __old_ts));
                                    }
                                    self.present[k.0 as usize] = TimeStamp(0);
                                    any_uprooted = true;
                                    insertions.push((runtime::Applied::closed(k),));
                                    false
                                }
                            });
                        }
                        for (x0,) in insertions.drain(..) {
                            let k = uf.#k_uf.find_root_imm(x0.id);
                            #bump_k
                            let idx = k.0 as usize;
                            if idx >= self.present.len() {
                                self.present.resize(idx + 1, TimeStamp(0));
                            }
                            if self.present[idx].0 == 0 {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_present.push((k.0, TimeStamp(0)));
                                }
                                self.present[idx] = latest_timestamp;
                                self.live_keys.push(k);
                                self.new.push((runtime::Applied::new(k, uf.#k_uf.live_slots(k)),));
                            }
                        }
                        #apply_deletes_block
                        if !any_uprooted && !any_deleted && self.new.is_empty() {
                            #(#reset_num_uprooted)*
                            return;
                        }
                        self.new.sort_unstable();
                        if any_uprooted || any_deleted {
                            if !self.cp_frames.is_empty() {
                                self.cp_all_rebuilt = true;
                            }
                            self.all.clear();
                            for &k in &self.live_keys {
                                let ts = self.present[k.0 as usize];
                                self.all.push((runtime::Applied::new(k, uf.#k_uf.live_slots(k)), ts,));
                            }
                            self.all.sort_unstable_by_key(|&(_, ts,)| ts.0);
                            self.last_modified = self.all.last().map_or(TimeStamp(0), |&(_, ts,)| ts);
                            #(self.#secondary_deferred_flags = usize::MAX;)*
                        } else {
                            self.all.extend(self.new.iter().copied().map(|(x0,)| (x0, latest_timestamp,)));
                            if !self.new.is_empty() {
                                self.last_modified = latest_timestamp;
                            }
                        }
                        #(#reset_num_uprooted)*
                        #agg_src_mark
                    }
                    #[inline(never)]
                    fn deferred_update(&mut self) {
                        #(self.#secondary_deferred_fns();)*
                    }
                }
            }
        }
