use crate::{
    codegen::{
        ident,
        relation::{TableConfig, std_table::{StdUpdateCtx, StdUpdateOut}},
    },
    ids::ColumnId,
    lir::TypeKind,
};
use itertools::Itertools as _;
use proc_macro2::TokenStream;
use quote::{format_ident, quote};

pub(crate) fn codegen_unary_rel_update(
    cfg: &TableConfig<'_>,
    uctx: &StdUpdateCtx<'_>,
) -> StdUpdateOut {
    let rel = cfg.rel;
    let theory = cfg.theory;
    let can_delete = cfg.can_delete;
    let reset_num_uprooted = &uctx.reset_num_uprooted;
    let sort_new_impl = &uctx.sort_new_impl;
    let debug_invariants = &uctx.debug_invariants;
    let secondary_field_idents = uctx.secondary_field_idents;
    let _ = &uctx.no_fresh_uprooted;
    let bump_sym = |c: ColumnId, expr: TokenStream| uctx.bump_sym(cfg, c, expr);
    let _ = &bump_sym;
            let emit_cp = theory.features.checkpoints;
            let k_ty = ident::type_ty(&theory.types[rel.columns[ColumnId(0)]]);
            let k_uf = ident::type_uf(&theory.types[rel.columns[ColumnId(0)]]);
            let k_max_sym = format_ident!("max_sym_{}_plus1", k_uf);
            let cp_snapshot_live = if emit_cp {
                quote! {
                    if let Some(__frame) = self.cp_frames.last_mut() {
                        __frame.snapshot_live_keys(&self.live_keys);
                    }
                }
            } else {
                quote! {}
            };
            let cp_rec_del = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_vec.record(k.0, *slot);
                    }
                }
            } else {
                quote! {}
            };
            let cp_rec_uproot = if emit_cp {
                quote! {
                    let __old_ts = self.present[x0.0 as usize];
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_vec.record(x0.0, __old_ts);
                    }
                }
            } else {
                quote! {}
            };
            let cp_rec_ins = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_vec.record(k.0, TimeStamp(0));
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
            let guard = if can_delete {
                quote! {
                    if insertions.is_empty() && !has_uproots && self.pending_deletes.is_empty() {
                        #reset_num_uprooted
                        return;
                    }
                }
            } else {
                quote! {
                    if insertions.is_empty() && !has_uproots {
                        #reset_num_uprooted
                        return;
                    }
                }
            };
            let apply_deletes_block = if can_delete {
                quote! {
                    let mut any_deleted = false;
                    if !self.pending_deletes.is_empty() {
                        for (x0,) in self.pending_deletes.drain(..) {
                            let k = uf.#k_uf.find(x0);
                            if let Some(slot) = self.present.get_mut(k.0 as usize) {
                                if slot.0 != 0 {
                                    #cp_rec_del
                                    *slot = TimeStamp(0);
                                    any_deleted = true;
                                }
                            }
                        }
                        if any_deleted {
                            #cp_snapshot_live
                            self.live_keys.retain(|&k| self.present[k.0 as usize].0 != 0);
                            self.new.retain(|&(k,)| self.present[k.0 as usize].0 != 0);
                        }
                    }
                }
            } else {
                quote! { let any_deleted = false; }
            };
            let update_finalize = quote! {
                assert!(self.new.is_empty());
                let has_uproots = uf.#k_uf.num_uprooted() > 0 && uf.#k_uf.min_uprooted() < self.#k_max_sym;
                #guard
                let mut any_uprooted = false;
                if has_uproots {
                    #cp_snapshot_live
                    self.live_keys.retain(|&x0| {
                        let mut x0_cur = x0;
                        if uf.#k_uf.is_root_mut(&mut x0_cur) {
                            true
                        } else {
                            #cp_rec_uproot
                            self.present[x0.0 as usize] = TimeStamp(0);
                            insertions.push((x0_cur,));
                            any_uprooted = true;
                            false
                        }
                    });
                }
                for (x0,) in insertions.drain(..) {
                    let k = uf.#k_uf.find(x0);
                    let k_idx = k.0 as usize;
                    if k_idx >= self.present.len() {
                        self.present.resize(k_idx + 1, TimeStamp(0));
                    }
                    if self.present[k_idx].0 == 0 {
                        #cp_rec_ins
                        self.present[k_idx] = latest_timestamp;
                        self.live_keys.push(k);
                        self.new.push((k,));
                        self.#k_max_sym = self.#k_max_sym.max(k.0 + 1);
                    }
                }
                #apply_deletes_block
                if !any_uprooted && !any_deleted && self.new.is_empty() {
                    #reset_num_uprooted
                    return;
                }
                #sort_new_impl
                if any_uprooted || any_deleted {
                    #cp_mark_rebuilt
                    self.last_modified = runtime::rebuild_unary_rel_all(&self.present, &self.live_keys, &mut self.all);
                    #(self.#secondary_field_idents.invalidate();)*
                } else {
                    self.all.extend(self.new.iter().copied().map(|(x0,)| (x0, latest_timestamp,)));
                    if !self.new.is_empty() {
                        self.last_modified = latest_timestamp;
                    }
                }
                #debug_invariants
                #reset_num_uprooted
            };
            let (d_field, d_method) = if can_delete {
                (
                    quote! { pending_deletes: Vec<(#k_ty,)>, },
                    quote! {
                        #[allow(unused_variables)]
                        #[inline(never)]
                        pub(crate) fn apply_deletes(
                            &mut self,
                            deletes: &mut Vec<(#k_ty,)>,
                            uf: &mut Unification,
                        ) -> bool {
                            let mut any = false;
                            for (x0,) in deletes.drain(..) {
                                self.pending_deletes.push((uf.#k_uf.find(x0),));
                                any = true;
                            }
                            any
                        }
                    },
                )
            } else {
                (quote!(), quote!())
            };
            let cp_clear_rows = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        if let Some(__frame) = self.cp_frames.last_mut() {
                            __frame.snapshot_live_keys(&self.live_keys);
                        }
                        for &x0 in &self.live_keys {
                            let ts = self.present[x0.0 as usize];
                            if ts.0 != 0 {
                                self.cp_undo_vec.record(x0.0, ts);
                            }
                        }
                        self.cp_all_rebuilt = true;
                    }
                }
            } else {
                quote! {}
            };
            let cp_retain_init = if emit_cp {
                quote! {
                    if let Some(__frame) = self.cp_frames.last_mut() {
                        __frame.snapshot_live_keys(&self.live_keys);
                        self.cp_all_rebuilt = true;
                    }
                }
            } else {
                quote! {}
            };
            let cp_retain_undo = if emit_cp {
                quote! { (!self.cp_frames.is_empty()).then_some(&mut self.cp_undo_vec) }
            } else {
                quote! { None }
            };
            let extras = quote! {
                #[allow(dead_code)]
                pub fn clear_rows(&mut self) {
                    #cp_clear_rows
                    self.present.clear();
                    self.live_keys.clear();
                    self.new.clear();
                    self.all.clear();
                    self.last_modified = TimeStamp(0);
                    self.#k_max_sym = 0;
                    #(self.#secondary_field_idents.invalidate();)*
                }
                #[allow(dead_code)]
                pub fn retain_rows(&mut self, keep: impl FnMut(<Self as Relation>::Row) -> bool) {
                    #cp_retain_init
                    runtime::retain_unary_rel_rows(
                        &mut self.present,
                        &mut self.live_keys,
                        &mut self.all,
                        &mut self.new,
                        &mut self.last_modified,
                        #cp_retain_undo,
                        keep,
                    );
                    #(self.#secondary_field_idents.invalidate();)*
                }
            };
    StdUpdateOut {
        update_begin: quote! {},
        update: quote! { false },
        update_finalize,
        subsume_field: quote!(),
        subsume_method: quote!(),
        delete_field: d_field,
        delete_method: d_method,
        relation_extras: extras,
    }
}

pub(crate) fn codegen_hashmap_rel_update(
    cfg: &TableConfig<'_>,
    uctx: &StdUpdateCtx<'_>,
    has_symbolic: bool,
) -> StdUpdateOut {
    let rel = cfg.rel;
    let theory = cfg.theory;
    let emit_cp = theory.features.checkpoints;
    let can_delete = cfg.can_delete;
    let columns = &uctx.columns;
    let cols_find = &uctx.cols_find;
    let reset_num_uprooted = &uctx.reset_num_uprooted;
    let sort_new_impl = &uctx.sort_new_impl;
    let debug_invariants = &uctx.debug_invariants;
    let secondary_field_idents = uctx.secondary_field_idents;
    let _ = &uctx.no_fresh_uprooted;
    let bump_sym = |c: ColumnId, expr: TokenStream| uctx.bump_sym(cfg, c, expr);
    let _ = &bump_sym;
            let (sym_ufs, sym_max_syms): (Vec<_>, Vec<_>) = rel
                .columns
                .iter()
                .unique()
                .filter_map(|ty| {
                    let type_ = &theory.types[ty];
                    (type_.kind == TypeKind::Symbolic).then(|| {
                        let uf = ident::type_uf(type_);
                        let max_sym = format_ident!("max_sym_{}_plus1", uf);
                        (uf, max_sym)
                    })
                })
                .unzip();

            let bump_canon_syms: TokenStream = rel
                .columns
                .enumerate()
                .map(|c| {
                    let id = ident::column(c);
                    bump_sym(c, quote!(#id))
                })
                .collect();

            let cp_init = if emit_cp {
                quote! { let __cp_active = !self.cp_frames.is_empty(); }
            } else {
                quote! {}
            };
            let cp_rec_uproot = if emit_cp {
                quote! {
                    if __cp_active {
                        self.cp_undo_map.record((#(#columns,)*), Some(__old_ts));
                    }
                }
            } else {
                quote! {}
            };
            let cp_rec_del = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_map.record(canon, Some(__old_ts));
                    }
                }
            } else {
                quote! {}
            };
            let cp_rec_ins = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        self.cp_undo_map.record(canon, None);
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

            let uproot_block = if has_symbolic {
                let guard = if can_delete {
                    quote! {
                        if insertions.is_empty() && !has_uproots && self.pending_deletes.is_empty() {
                            #reset_num_uprooted
                            return;
                        }
                    }
                } else {
                    quote! {
                        if insertions.is_empty() && !has_uproots {
                            #reset_num_uprooted
                            return;
                        }
                    }
                };
                quote! {
                    let has_uproots = false #(|| (uf.#sym_ufs.num_uprooted() > 0 && uf.#sym_ufs.min_uprooted() < self.#sym_max_syms))*;
                    #guard
                    let mut any_uprooted = false;
                    if has_uproots {
                        #cp_init
                        self.primary_set.retain(|&(#(#columns,)*), &mut __old_ts| {
                            let canon = (#(#cols_find,)*);
                            if canon == (#(#columns,)*) {
                                true
                            } else {
                                #cp_rec_uproot
                                any_uprooted = true;
                                insertions.push(canon);
                                false
                            }
                        });
                    }
                }
            } else if can_delete {
                quote! {
                    if insertions.is_empty() && self.pending_deletes.is_empty() {
                        return;
                    }
                    let any_uprooted = false;
                }
            } else {
                quote! {
                    if insertions.is_empty() {
                        return;
                    }
                    let any_uprooted = false;
                }
            };

            let apply_deletes_block = if can_delete {
                quote! {
                    let mut any_deleted = false;
                    if !self.pending_deletes.is_empty() {
                        for (#(#columns,)*) in self.pending_deletes.drain(..) {
                            let canon = (#(#cols_find,)*);
                            if let Some(__old_ts) = self.primary_set.remove(&canon) {
                                #cp_rec_del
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

            let update_finalize = quote! {
                assert!(self.new.is_empty());
                #uproot_block
                for (#(#columns,)*) in insertions.drain(..) {
                    let canon = (#(#cols_find,)*);
                    if let runtime::HashMapEntry::Vacant(entry) = self.primary_set.entry(canon) {
                        #cp_rec_ins
                        entry.insert(latest_timestamp);
                        self.new.push(canon);
                        let (#(#columns,)*) = canon;
                        #bump_canon_syms
                    }
                }
                #apply_deletes_block
                if !any_uprooted && !any_deleted && self.new.is_empty() {
                    #reset_num_uprooted
                    return;
                }
                #sort_new_impl
                if any_uprooted || any_deleted {
                    #cp_mark_rebuilt
                    self.last_modified = runtime::rebuild_hashmap_rel_all(
                        &self.primary_set,
                        &mut self.all,
                        |(#(#columns,)*), ts| (#(#columns,)* ts,),
                    );
                    #(self.#secondary_field_idents.invalidate();)*
                } else {
                    self.all.extend(self.new.iter().copied().map(|(#(#columns,)*)| (#(#columns,)* latest_timestamp,)));
                    if !self.new.is_empty() {
                        self.last_modified = latest_timestamp;
                    }
                }
                #debug_invariants
                #reset_num_uprooted
            };

            let (d_field, d_method) = if can_delete {
                let col_ty = rel
                    .columns
                    .iter()
                    .map(|ty| ident::type_ty(&theory.types[ty]))
                    .collect_vec();
                (
                    quote! { pending_deletes: Vec<(#(#col_ty,)*)>, },
                    quote! {
                        #[allow(unused_variables)]
                        #[inline(never)]
                        pub(crate) fn apply_deletes(
                            &mut self,
                            deletes: &mut Vec<(#(#col_ty,)*)>,
                            uf: &mut Unification,
                        ) -> bool {
                            let mut any = false;
                            for (#(#columns,)*) in deletes.drain(..) {
                                self.pending_deletes.push((#(#cols_find,)*));
                                any = true;
                            }
                            any
                        }
                    },
                )
            } else {
                (quote!(), quote!())
            };

            let cp_clear_rows = if emit_cp {
                quote! {
                    if !self.cp_frames.is_empty() {
                        for (&row, &ts) in self.primary_set.iter() {
                            self.cp_undo_map.record(row, Some(ts));
                        }
                        self.cp_all_rebuilt = true;
                    }
                }
            } else {
                quote! {}
            };
            let cp_retain_undo = if emit_cp {
                quote! { (!self.cp_frames.is_empty()).then_some(&mut self.cp_undo_map) }
            } else {
                quote! { None }
            };
            let extras = quote! {
                #[allow(dead_code)]
                pub fn clear_rows(&mut self) {
                    #cp_clear_rows
                    self.primary_set.clear();
                    self.new.clear();
                    self.all.clear();
                    self.last_modified = TimeStamp(0);
                    #(self.#sym_max_syms = 0;)*
                    #(self.#secondary_field_idents.invalidate();)*
                }
                #[allow(dead_code)]
                pub fn retain_rows(&mut self, keep: impl FnMut(<Self as Relation>::Row) -> bool) {
                    #cp_mark_rebuilt
                    runtime::retain_hashmap_rel_rows(
                        &mut self.primary_set,
                        &mut self.all,
                        &mut self.new,
                        &mut self.last_modified,
                        #cp_retain_undo,
                        keep,
                        |(#(#columns,)*), ts| (#(#columns,)* ts,),
                    );
                    #(self.#secondary_field_idents.invalidate();)*
                }
            };
    StdUpdateOut {
        update_begin: quote! {},
        update: quote! { false },
        update_finalize,
        subsume_field: quote!(),
        subsume_method: quote!(),
        delete_field: d_field,
        delete_method: d_method,
        relation_extras: extras,
    }
}
