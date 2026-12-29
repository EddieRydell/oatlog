//! Find required indexes given uses
//! In other words, logical indexes to physical indexes.

#![allow(dead_code, reason = "temporary noise")]

use crate::{
    hir,
    ids::{ColumnId, IndexId},
    lir,
    typed_vec::TVec,
};

use std::collections::{BTreeMap, BTreeSet};

// TODO: bloom filters

/// Pick a set of indexes that are compatible with the required uses.
/// In other words, turn a set of logical indexes into a smaller set of physical indexes.
pub(crate) fn index_selection(
    // The number of columns of the table.
    columns: usize,
    uses: BTreeSet<BTreeSet<ColumnId>>,
    // All implicit rules recieve corresponding physical indexes.
    implicit_rules: &[hir::ImplicitRule],
    col_is_eclass: &[bool],
    col_is_slot: &[bool],
) -> (
    BTreeMap<BTreeSet<ColumnId>, IndexId>,
    TVec<IndexId, lir::IndexInfo>,
) {
    implicit_rules
        .iter()
        .for_each(|ir| assert_eq!(ir.columns, columns));
    uses.iter()
        .flatten()
        .for_each(|&col| assert!(col < ColumnId(columns)));

    let mut indexes: TVec<IndexId, lir::IndexInfo> = implicit_rules
        .iter()
        .map(|ir| lir::IndexInfo::Fd {
            key_columns: ir.key_columns(),
            value_columns: ir.value_columns_with_merge_ty(),
            generate_check_value_subsets: BTreeSet::new(),
        })
        .collect();

    let mut assignment: BTreeMap<BTreeSet<ColumnId>, IndexId> = BTreeMap::new();

    // Process narrower column sets first so e.g. `{1}` is created before `{0, 1}`
    // and can subsume `{0, 1}` with inline primitive filtering.
    let mut ordered_uses: Vec<BTreeSet<ColumnId>> = uses.into_iter().collect();
    ordered_uses.sort_by_key(|s| (s.len(), s.clone()));

    'outer: for colset in ordered_uses {
        for (ir_index, index_info) in indexes.iter_enumerate_mut() {
            match index_info {
                lir::IndexInfo::Fd {
                    key_columns,
                    value_columns: _,
                    generate_check_value_subsets,
                } => {
                    if key_columns == &colset {
                        assignment.insert(colset, ir_index);
                        continue 'outer;
                    } else if key_columns.is_subset(&colset) {
                        generate_check_value_subsets
                            .insert(colset.difference(key_columns).copied().collect());
                        assignment.insert(colset, ir_index);
                        continue 'outer;
                    }
                }
                lir::IndexInfo::NonFd {
                    key_columns,
                    value_columns: _,
                } => {
                    if key_columns == &colset {
                        assignment.insert(colset, ir_index);
                        continue 'outer;
                    }
                }
            }
        }
        // Subsume secondary NonFd uses (strictly fewer than all columns) onto an
        // existing narrower e-class-keyed NonFd index when all extra bound columns
        // are primitive non-eclass non-Slot tags (e.g. `{op, a}` -> `{a}`).
        if colset.len() < columns {
            let best_subsuming = indexes
                .iter_enumerate()
                .filter_map(|(ir_index, index_info)| match index_info {
                    lir::IndexInfo::NonFd { key_columns, .. }
                        if !key_columns.is_empty()
                            && key_columns.len() < colset.len()
                            && key_columns.is_subset(&colset)
                            && key_columns.iter().any(|&c| col_is_eclass[c.0])
                            && colset
                                .difference(key_columns)
                                .all(|&c| !col_is_eclass[c.0] && !col_is_slot[c.0]) =>
                    {
                        Some((key_columns.len(), ir_index))
                    }
                    _ => None,
                })
                .max_by_key(|&(klen, _)| klen);
            if let Some((_, ir_index)) = best_subsuming {
                assignment.insert(colset, ir_index);
                continue 'outer;
            }
        }
        let index_id = indexes.push(lir::IndexInfo::NonFd {
            key_columns: colset.clone(),
            value_columns: (0..columns)
                .map(ColumnId)
                .filter(|c| !colset.contains(c))
                .collect(),
        });
        assignment.insert(colset, index_id);
    }
    (assignment, indexes)
}
