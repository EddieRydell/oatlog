use crate::{
    codegen::{
        ident,
        relation::{
            TableConfig,
            secondary::codegen_normalize_keys_fn,
            slotted_common::SlottedShared,
        },
    },
    ids::{ColumnId, IndexId},
    lir::TypeKind,
};
use itertools::Itertools as _;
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
    let serde_map = &sh.serde_map;
    let secondary_fields = &sh.secondary_fields;
    let secondary_field_idents = &sh.secondary_field_idents;
    let secondary_deferred_flags = &sh.secondary_deferred_flags;
    let secondary_deferred_fns = &sh.secondary_deferred_fns;
    let secondary_catchup_fns = &sh.secondary_catchup_fns;
    let secondary_apply_diff_fns = &sh.secondary_apply_diff_fns;
    let bump_sym = |c: ColumnId, expr: TokenStream| SlottedShared::bump_sym(cfg, c, expr);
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
    let agg_src_mark = &sh.agg_src_mark;            let all_col_set: BTreeSet<ColumnId> = rel.columns.enumerate().collect();
            let normalize_fn =
                codegen_normalize_keys_fn(rel, theory, &all_col_set, bound_slots, false);
            let p_info = &index_to_info[primary_index];
            let iter_all_ident = ident::index(ident::Q::IterAll, p_info);
            let iter_old_ident = ident::index(ident::Q::IterOld, p_info);
            let check_ident = ident::index_check(&all_col_set);
            let check_old_ident = ident::index_check_old(&all_col_set);

            let row_is_canon = rel
                .columns
                .iter_enumerate()
                .filter_map(|(c, ty)| {
                    let type_ = &theory.types[ty];
                    let id = ident::column(c);
                    match type_.kind {
                        TypeKind::Slotted => {
                            let uf = ident::type_uf(type_);
                            Some(quote! { uf.#uf.is_canonical_applied(&uf.slots, #id) })
                        }
                        TypeKind::Symbolic => {
                            let uf = ident::type_uf(type_);
                            Some(quote! { uf.#uf.is_root(#id) })
                        }
                        TypeKind::Primitive { .. } => None,
                    }
                })
                .reduce(|a, b| quote! { #a && #b })
                .unwrap_or(quote! { true });

            let delete_field = if can_delete {
                quote! {
                    #serde_skip
                    pending_deletes: Vec<(#(#col_ty,)*)>,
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
                    fn apply_deletes(&mut self, deletes: &mut Vec<(#(#col_ty,)*)>, uf: &mut Unification) -> bool {
                        let mut any = false;
                        for row in deletes.drain(..) {
                            let (_np, _sm, canon) = Self::normalize_keys(row, uf);
                            self.pending_deletes.push(canon);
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
                        for row in self.pending_deletes.drain(..) {
                            let (_np, _sm, canon) = Self::normalize_keys(row, uf);
                            if let Some(__old_ts) = self.primary_set.remove(&canon) {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_set.push((canon, Some(__old_ts)));
                                }
                                any_deleted = true;
                            }
                        }
                        if any_deleted {
                            self.new.retain(|row| self.primary_set.contains_key(row));
                        }
                    }
                }
            } else {
                quote! { let any_deleted = false; }
            };
            let bump_all: TokenStream = rel
                .columns
                .enumerate()
                .map(|c| {
                    let id = ident::column(c);
                    bump_sym(c, quote!(#id))
                })
                .collect();
            let has_uproots_expr = {
                let checks: Vec<_> = rel
                    .columns
                    .iter()
                    .unique()
                    .filter_map(|ty| {
                        let type_ = &theory.types[ty];
                        type_.is_eclass().then(|| {
                            let uf = ident::type_uf(type_);
                            let max_sym = format_ident!("max_sym_{}_plus1", uf);
                            quote! { (uf.#uf.num_uprooted() > 0 && uf.#uf.min_uprooted() < self.#max_sym) }
                        })
                    })
                    .collect();
                quote! { (false #(|| #checks)*) }
            };
            let has_other_sort_uproots_expr = {
                let out_ty = rel.columns.iter().last();
                let checks: Vec<_> = rel
                    .columns
                    .iter()
                    .unique()
                    .filter_map(|ty| {
                        if Some(ty) == out_ty {
                            return None;
                        }
                        let type_ = &theory.types[ty];
                        type_.is_eclass().then(|| {
                            let uf = ident::type_uf(type_);
                            let max_sym = format_ident!("max_sym_{}_plus1", uf);
                            quote! { (uf.#uf.num_uprooted() > 0 && uf.#uf.min_uprooted() < self.#max_sym) }
                        })
                    })
                    .collect();
                quote! { (false #(|| #checks)*) }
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
                        let mut old_set = std::mem::take(&mut self.primary_set);
                        if !self.cp_frames.is_empty() {
                            for (&k, &ts) in &old_set {
                                self.cp_undo_set.push((k, Some(ts)));
                            }
                        }
                        self.new.clear();
                        let mut __changed = false;
                        for row in rows {
                            let (#(#all_cols,)*) = row;
                            #bump_all
                            if let Some(old_ts) = old_set.remove(&row) {
                                self.primary_set.insert(row, old_ts);
                            } else {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_set.push((row, None));
                                }
                                __changed = true;
                                self.primary_set.insert(row, latest_timestamp);
                                self.new.push(row);
                            }
                        }
                        if !old_set.is_empty() {
                            __changed = true;
                        }
                        if __changed {
                            if !self.cp_frames.is_empty() {
                                self.cp_all_rebuilt = true;
                            }
                            self.all.clear();
                            for (&(#(#all_cols,)*), &ts) in self.primary_set.iter() {
                                self.all.push((#(#all_cols,)* ts,));
                            }
                            self.new.sort_unstable();
                            self.all.sort_unstable_by_key(|&(#(#all_cols,)* ts,)| ts.0);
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
                        removed: &[<Self as Relation>::Row],
                        added: &[<Self as Relation>::Row],
                        uf: &mut Unification,
                        latest_timestamp: TimeStamp,
                    ) -> bool {
                        let has_uproots = #has_other_sort_uproots_expr;
                        if removed.is_empty() && added.is_empty() && !has_uproots {
                            return false;
                        }
                        self.new.clear();
                        let mut __min_dirty_ts = TimeStamp(0);
                        let mut __changed = false;
                        for &row in removed {
                            if let Some(old_ts) = self.primary_set.remove(&row) {
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_set.push((row, Some(old_ts)));
                                }
                                if __min_dirty_ts.0 == 0 || old_ts.0 < __min_dirty_ts.0 {
                                    __min_dirty_ts = old_ts;
                                }
                                __changed = true;
                            } else {
                                let (_np, _sm, canon) = Self::normalize_keys(row, uf);
                                if let Some(old_ts) = self.primary_set.remove(&canon) {
                                    if !self.cp_frames.is_empty() {
                                        self.cp_undo_set.push((canon, Some(old_ts)));
                                    }
                                    if __min_dirty_ts.0 == 0 || old_ts.0 < __min_dirty_ts.0 {
                                        __min_dirty_ts = old_ts;
                                    }
                                    __changed = true;
                                }
                            }
                        }
                        let mut __uprooted_rows = Vec::new();
                        if has_uproots {
                            let __cp_active = !self.cp_frames.is_empty();
                            let __cp_undo_set = &mut self.cp_undo_set;
                            self.primary_set.retain(|&(#(#all_cols,)*), &mut old_ts| {
                                if #row_is_canon {
                                    true
                                } else {
                                    if __cp_active {
                                        __cp_undo_set.push(((#(#all_cols,)*), Some(old_ts)));
                                    }
                                    if __min_dirty_ts.0 == 0 || old_ts.0 < __min_dirty_ts.0 {
                                        __min_dirty_ts = old_ts;
                                    }
                                    __uprooted_rows.push((#(#all_cols,)*));
                                    __changed = true;
                                    false
                                }
                            });
                        }
                        for row in __uprooted_rows.into_iter().chain(added.iter().copied()) {
                            let (_np, _sm, canon) = Self::normalize_keys(row, uf);
                            let (#(#all_cols,)*) = canon;
                            #bump_all
                            if let runtime::HashMapEntry::Vacant(entry) = self.primary_set.entry(canon) {
                                entry.insert(latest_timestamp);
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_set.push((canon, None));
                                }
                                self.new.push(canon);
                                __changed = true;
                            }
                        }
                        if !__changed {
                            return false;
                        }
                        self.new.sort_unstable();
                        self.new.dedup();
                        if __min_dirty_ts.0 != 0 {
                            if self.all.len() > 64 {
                                let __old_all_len = self.all.len();
                                let mut __any_live_sec = false;
                                #(__any_live_sec |= self.#secondary_catchup_fns(__old_all_len);)*
                                let __keep_prefix = self
                                    .all
                                    .partition_point(|&(#(#all_cols,)* ts,)| ts < __min_dirty_ts);
                                let mut __rem = Vec::new();
                                let mut __write = __keep_prefix;
                                for __read in __keep_prefix..__old_all_len {
                                    let __row = self.all[__read];
                                    let (#(#all_cols,)* ts,) = __row;
                                    if self.primary_set.get(&(#(#all_cols,)*)).copied() == Some(ts) {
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
                                self.all.extend(self.new.iter().copied().map(|(#(#all_cols,)*)| (#(#all_cols,)* latest_timestamp,)));
                                let __new_all_len = self.all.len();
                                self.last_modified = self.all.last().map_or(TimeStamp(0), |&(#(#all_cols,)* ts,)| ts);
                                #(self.#secondary_apply_diff_fns(&__rem, &[], latest_timestamp, __old_all_len, __new_all_len);)*
                            } else {
                                if !self.cp_frames.is_empty() {
                                    self.cp_all_rebuilt = true;
                                }
                                self.all.clear();
                                for (&(#(#all_cols,)*), &ts) in self.primary_set.iter() {
                                    self.all.push((#(#all_cols,)* ts,));
                                }
                                self.all.sort_unstable_by_key(|&(#(#all_cols,)* ts,)| ts.0);
                                self.last_modified = self.all.last().map_or(TimeStamp(0), |&(#(#all_cols,)* ts,)| ts);
                                #(self.#secondary_deferred_flags = usize::MAX;)*
                            }
                        } else {
                            self.all.extend(self.new.iter().copied().map(|(#(#all_cols,)*)| (#(#all_cols,)* latest_timestamp,)));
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
                    all: Vec<(#(#col_ty,)* TimeStamp,)>,
                    last_modified: TimeStamp,
                    #serde_map
                    primary_set: runtime::HashMap<(#(#col_ty,)*), TimeStamp>,
                    #(#secondary_fields)*
                    #delete_field
                    #aggregate_source_field
                    #(#uf_num_uprooted_at_latest_retain: usize,)*
                    #(#max_sym_fields: u32,)*
                    dirty: bool,
                    all_needs_rebuild: bool,
                    #serde_skip
                    cp_frames: Vec<(TimeStamp, usize, TimeStamp, usize, usize, bool, (#(#max_sym_u32,)*))>,
                    #serde_skip
                    cp_undo_set: Vec<((#(#col_ty,)*), Option<TimeStamp>)>,
                    #serde_skip
                    cp_undo_all: Vec<(#(#col_ty,)* TimeStamp,)>,
                    #serde_skip
                    cp_all_rebuilt: bool,
                }
                #[allow(unreachable_pub)]
                impl #rel_ty {
                    #normalize_fn
                    #delete_method
                    #aggregate_source_method
                    #agg_target_method
                    #[allow(dead_code, unused_variables)]
                    #[inline]
                    pub(crate) fn checkpoint(&mut self, cp_ts: TimeStamp) {
                        self.cp_frames.push((
                            cp_ts,
                            self.all.len(),
                            self.last_modified,
                            self.cp_undo_set.len(),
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
                            self.cp_undo_set.clear();
                            self.cp_undo_all.clear();
                            self.cp_all_rebuilt = false;
                        }
                    }
                    #[allow(dead_code, unused_variables)]
                    #[inline(never)]
                    pub(crate) fn rollback(&mut self, _uf: &Unification) {
                        let Some((
                            cp_ts,
                            saved_all_len,
                            saved_last_mod,
                            undo_set_pos,
                            undo_all_pos,
                            prev_all_rebuilt,
                            (#(#max_sym_fields,)*),
                        )) = self.cp_frames.pop()
                        else {
                            return;
                        };
                        let touched = self.cp_undo_set.len() > undo_set_pos
                            || self.cp_undo_all.len() > undo_all_pos
                            || self.all.len() != saved_all_len
                            || self.cp_all_rebuilt;
                        for (row, old_ts) in self.cp_undo_set.drain(undo_set_pos..).rev() {
                            match old_ts {
                                Some(ts) => {
                                    self.primary_set.insert(row, ts);
                                }
                                None => {
                                    self.primary_set.remove(&row);
                                }
                            }
                        }
                        if self.cp_all_rebuilt {
                            self.all.clear();
                            for (&(#(#all_cols,)*), &ts) in self.primary_set.iter() {
                                self.all.push((#(#all_cols,)* ts,));
                            }
                            self.all.sort_unstable_by_key(|&(#(#all_cols,)* ts,)| ts.0);
                            self.cp_undo_all.truncate(undo_all_pos);
                        } else {
                            runtime::rollback_all_log(
                                &mut self.all,
                                &mut self.cp_undo_all,
                                undo_all_pos,
                                None,
                                cp_ts,
                                saved_all_len,
                                |(#(#all_cols,)* ts,)| { let _ = (#(#all_cols,)*); ts },
                            );
                        }
                        self.cp_all_rebuilt = prev_all_rebuilt;
                        self.last_modified = saved_last_mod;
                        runtime::restore_new_at_ts(
                            &self.all,
                            &mut self.new,
                            cp_ts,
                            saved_last_mod,
                            |(#(#all_cols,)* ts,)| { let _ = (#(#all_cols,)*); ts },
                            |(#(#all_cols,)* _ts,)| (#(#all_cols,)*),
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
                        let before = self.primary_set.len();
                        self.primary_set.retain(|&row, _| keep(row));
                        if self.primary_set.len() != before {
                            self.new.retain(|&row| self.primary_set.contains_key(&row));
                            self.all.retain(|&(#(#all_cols,)* _ts,)| self.primary_set.contains_key(&(#(#all_cols,)*)));
                            #(self.#secondary_deferred_flags = usize::MAX;)*
                        }
                    }
                    #[allow(dead_code)]
                    #[inline]
                    pub fn contains(&self, key: (#(#col_ty,)*), uf: &mut Unification) -> bool {
                        let (_np, _sm, canon) = Self::normalize_keys(key, uf);
                        self.primary_set.contains_key(&canon)
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #check_ident(&self, key: (#(#col_ty,)*), uf: &mut Unification) -> bool {
                        self.contains(key, uf)
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #check_old_ident(&self, key: (#(#col_ty,)*), since: TimeStamp, uf: &mut Unification) -> bool {
                        let (_np, _sm, canon) = Self::normalize_keys(key, uf);
                        self.primary_set.get(&canon).is_some_and(|&ts| ts <= since)
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #iter_all_ident(&self, key: (#(#col_ty,)*), uf: &mut Unification) -> impl Iterator<Item = ()> + use<> {
                        self.#check_ident(key, uf).then_some(()).into_iter()
                    }
                    #[allow(dead_code)]
                    #[inline]
                    fn #iter_old_ident(&self, key: (#(#col_ty,)*), since: TimeStamp, uf: &mut Unification) -> impl Iterator<Item = ()> + use<> {
                        self.#check_old_ident(key, since, uf).then_some(()).into_iter()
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
                            primary_set: self.primary_set.clone(),
                            #(#secondary_field_idents: self.#secondary_field_idents.clone(),)*
                            #(#secondary_deferred_flags: self.#secondary_deferred_flags,)*
                            #clone_delete
                            #clone_aggregate_source
                            #(#uf_num_uprooted_at_latest_retain: self.#uf_num_uprooted_at_latest_retain,)*
                            #(#max_sym_fields: self.#max_sym_fields,)*
                            dirty: self.dirty,
                            all_needs_rebuild: self.all_needs_rebuild,
                            cp_frames: Vec::new(),
                            cp_undo_set: Vec::new(),
                            cp_undo_all: Vec::new(),
                            cp_all_rebuilt: false,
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
                        self.primary_set.clear();
                        #(self.#secondary_field_idents.clear();)*
                        #(self.#secondary_deferred_flags = 0;)*
                        #clear_delete
                        #clear_aggregate_source
                        #(#reset_num_uprooted)*
                        #(self.#max_sym_fields = 0;)*
                        self.dirty = false;
                        self.all_needs_rebuild = false;
                        self.cp_frames.clear();
                        self.cp_undo_set.clear();
                        self.cp_undo_all.clear();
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
                        self.all.iter().copied().map(|(#(#all_cols,)* _ts,)| (#(#all_cols,)*))
                    }
                    fn iter_since(&self, since: TimeStamp, latest_timestamp: TimeStamp) -> impl '_ + Iterator<Item = Self::Row> {
                        runtime::iter_since_rows(
                        &self.new,
                        &self.all,
                        since,
                        latest_timestamp,
                        |(#(#all_cols,)* ts,)| { let _ = (#(#all_cols,)*); ts },
                        |(#(#all_cols,)* _ts,)| (#(#all_cols,)*),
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
                        let has_uproots = #has_uproots_expr;
                        #guard
                        let mut any_uprooted = false;
                        if has_uproots {
                            let __cp_active = !self.cp_frames.is_empty();
                            let __cp_undo_set = &mut self.cp_undo_set;
                            self.primary_set.retain(|&(#(#all_cols,)*), &mut __old_ts| {
                                if #row_is_canon {
                                    true
                                } else {
                                    if __cp_active {
                                        __cp_undo_set.push(((#(#all_cols,)*), Some(__old_ts)));
                                    }
                                    any_uprooted = true;
                                    insertions.push((#(#all_cols,)*));
                                    false
                                }
                            });
                        }
                        for row in insertions.drain(..) {
                            let (_np, _sm, canon) = Self::normalize_keys(row, uf);
                            let (#(#all_cols,)*) = canon;
                            #bump_all
                            if let runtime::HashMapEntry::Vacant(entry) = self.primary_set.entry(canon) {
                                entry.insert(latest_timestamp);
                                if !self.cp_frames.is_empty() {
                                    self.cp_undo_set.push((canon, None));
                                }
                                self.new.push(canon);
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
                            for (&(#(#all_cols,)*), &ts) in self.primary_set.iter() {
                                self.all.push((#(#all_cols,)* ts,));
                            }
                            self.all.sort_unstable_by_key(|&(#(#all_cols,)* ts,)| ts.0);
                            self.last_modified = self.all.last().map_or(TimeStamp(0), |&(#(#all_cols,)* ts,)| ts);
                            #(self.#secondary_deferred_flags = usize::MAX;)*
                        } else {
                            self.all.extend(self.new.iter().copied().map(|(#(#all_cols,)*)| (#(#all_cols,)* latest_timestamp,)));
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
