//! Generic runtime aggregation engines (`Count`, `Sum`, `Min`, `Max`, `TopK`, `BottomK`).
//!
//! Centralizing these grouping/sorting loops in `oatlog-runtime` avoids emitting per-aggregate
//! `BTreeMap` / sort / deduplication boilerplate in generated theories.

#![allow(clippy::module_name_repetitions)]

use crate::OrdF64;
use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};

/// Runtime control state for a `:top-k` / `:bottom-k` aggregate relation, allowing dynamic
/// `set_limit_*` and `set_min_score_*` overrides while tracking whether a forced resync is needed.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct TopKControl {
    #[cfg_attr(feature = "serde", serde(default))]
    pub limit: Option<usize>,
    #[cfg_attr(feature = "serde", serde(default))]
    pub min_score: Option<Option<i64>>,
    #[cfg_attr(feature = "serde", serde(skip))]
    pub force_sync: bool,
}

impl TopKControl {
    /// Override the per-group limit `k`, marking `force_sync` if the value changed.
    #[inline]
    pub fn set_limit(&mut self, k: usize) {
        if self.limit != Some(k) {
            self.limit = Some(k);
            self.force_sync = true;
        }
    }

    /// Override the `min_score` filter, marking `force_sync` if the value changed.
    #[inline]
    pub fn set_min_score(&mut self, min_score: Option<i64>) {
        if self.min_score != Some(min_score) {
            self.min_score = Some(min_score);
            self.force_sync = true;
        }
    }

    /// Consume and return the `force_sync` flag.
    #[inline]
    pub fn take_force_sync(&mut self) -> bool {
        std::mem::take(&mut self.force_sync)
    }

    /// Effective per-group limit, falling back to `default_k`.
    #[inline]
    #[must_use]
    pub fn effective_limit(&self, default_k: usize) -> usize {
        self.limit.unwrap_or(default_k)
    }

    /// Effective minimum score threshold, falling back to `default_min`.
    #[inline]
    #[must_use]
    pub fn effective_min_score(&self, default_min: Option<i64>) -> Option<i64> {
        self.min_score.unwrap_or(default_min)
    }

    /// Reset all overrides and `force_sync` back to defaults.
    #[inline]
    pub fn reset(&mut self) {
        self.limit = None;
        self.min_score = None;
        self.force_sync = false;
    }
}

/// Group `(group_key, value)` rows deterministically by `G` and fold each group using `init`
/// for the first value and `fold` for subsequent values.
///
/// Output rows are ordered by `G`.
pub fn aggregate_scalar<G, V, Out, I>(
    rows: I,
    init: impl Fn(V) -> Out,
    fold: impl Fn(&mut Out, V),
) -> Vec<(G, Out)>
where
    G: Ord,
    I: IntoIterator<Item = (G, V)>,
{
    let mut groups: BTreeMap<G, Out> = BTreeMap::new();
    for (g, v) in rows {
        match groups.entry(g) {
            Entry::Vacant(e) => {
                e.insert(init(v));
            }
            Entry::Occupied(mut e) => {
                fold(e.get_mut(), v);
            }
        }
    }
    groups.into_iter().collect()
}

/// Count rows per group key `G`.
#[inline(never)]
pub fn aggregate_count<G: Ord>(rows: impl IntoIterator<Item = G>) -> Vec<(G, i64)> {
    aggregate_scalar(
        rows.into_iter().map(|g| (g, ())),
        |()| 1_i64,
        |acc, ()| *acc += 1_i64,
    )
}

/// Sum `i64` values per group key `G`.
#[inline(never)]
pub fn aggregate_sum_i64<G: Ord>(rows: impl IntoIterator<Item = (G, i64)>) -> Vec<(G, i64)> {
    aggregate_scalar(rows, |v| v, |acc, v| *acc += v)
}

/// Sum [`OrdF64`] values per group key `G`.
#[inline(never)]
pub fn aggregate_sum_f64<G: Ord>(rows: impl IntoIterator<Item = (G, OrdF64)>) -> Vec<(G, OrdF64)> {
    aggregate_scalar(rows, |v| v, |acc, v| *acc = OrdF64(acc.0 + v.0))
}

/// Minimum value per group key `G`.
#[inline(never)]
pub fn aggregate_min<G: Ord, V: Ord>(rows: impl IntoIterator<Item = (G, V)>) -> Vec<(G, V)> {
    aggregate_scalar(
        rows,
        |v| v,
        |acc, v| {
            if v < *acc {
                *acc = v;
            }
        },
    )
}

/// Maximum value per group key `G`.
#[inline(never)]
pub fn aggregate_max<G: Ord, V: Ord>(rows: impl IntoIterator<Item = (G, V)>) -> Vec<(G, V)> {
    aggregate_scalar(
        rows,
        |v| v,
        |acc, v| {
            if v > *acc {
                *acc = v;
            }
        },
    )
}

/// Group `(group_key, score, item)` rows by `G`, filter out rows whose `score_i64(&score)` is
/// strictly below `min_score` (when `Some`), sort candidates per group by score (`ascending` for
/// `BottomK`, descending for `TopK`) with deterministic ascending tie-breaking on `Item`, and
/// keep up to `limit` distinct `Item`s per group.
#[inline(never)]
pub fn aggregate_topk<G, S, Item, I>(
    rows: I,
    limit: usize,
    min_score: Option<i64>,
    ascending: bool,
    score_i64: impl Fn(&S) -> i64,
) -> Vec<(G, Item)>
where
    G: Clone + Ord,
    S: Ord,
    Item: Clone + Ord,
    I: IntoIterator<Item = (G, S, Item)>,
{
    if limit == 0 {
        return Vec::new();
    }
    let mut groups: BTreeMap<G, Vec<(S, Item)>> = BTreeMap::new();
    for (g, s, item) in rows {
        if let Some(min_s) = min_score
            && score_i64(&s) < min_s
        {
            continue;
        }
        groups.entry(g).or_default().push((s, item));
    }

    let mut out = Vec::new();
    for (group, mut cands) in groups {
        if ascending {
            cands.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        } else {
            cands.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        }
        if limit <= 32 {
            let mut taken: Vec<Item> = Vec::with_capacity(limit.min(cands.len()));
            for (_, item) in cands {
                if taken.len() >= limit {
                    break;
                }
                if !taken.contains(&item) {
                    out.push((group.clone(), item.clone()));
                    taken.push(item);
                }
            }
        } else {
            let mut taken: BTreeSet<Item> = BTreeSet::new();
            for (_, item) in cands {
                if taken.len() >= limit {
                    break;
                }
                if taken.insert(item.clone()) {
                    out.push((group.clone(), item));
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_aggregates_count_sum_min_max() {
        assert_eq!(aggregate_count([2_u32, 1, 2, 1, 2]), vec![(1, 2), (2, 3)]);
        assert_eq!(
            aggregate_sum_i64([(1_u32, 10_i64), (2, -5), (1, 15)]),
            vec![(1, 25), (2, -5)]
        );
        assert_eq!(
            aggregate_sum_f64([(1_u32, OrdF64(1.5)), (1, OrdF64(2.25)), (2, OrdF64(-0.5)),]),
            vec![(1, OrdF64(3.75)), (2, OrdF64(-0.5))]
        );
        assert_eq!(
            aggregate_min([(1_u32, 10_i64), (1, 3), (1, 7), (2, 4)]),
            vec![(1, 3), (2, 4)]
        );
        assert_eq!(
            aggregate_max([(1_u32, 10_i64), (1, 3), (1, 7), (2, 4)]),
            vec![(1, 10), (2, 4)]
        );
    }

    #[test]
    fn topk_bottomk_min_score_dedup_and_tiebreak() {
        let rows = vec![
            // Group 1: item 20 appears with two scores (5 and 10); item 10 & 30 tie at 10
            (1_u32, (10_i64, 1_i64), 30_u32),
            (1, (10, 1), 10),
            (1, (10, 2), 20),
            (1, (5, 0), 20),
            (1, (1, 0), 40),
            // Group 2: filtered out by min_score = Some(5)
            (2, (4, 0), 99),
        ];

        // TopK (descending score, ascending item tie-break), limit 2, min_score 5
        let top2 = aggregate_topk(rows.clone(), 2, Some(5), false, |&(s0, _)| s0);
        // Descending score: (10, 2) -> 20, (10, 1) -> 10 (beats 30 by item tie-break)
        assert_eq!(top2, vec![(1, 20), (1, 10)]);

        // BottomK (ascending score, ascending item tie-break), limit 3, no min_score
        let bot3 = aggregate_topk(rows.clone(), 3, None, true, |&(s0, _)| s0);
        // Group 1 ascending: (1, 0) -> 40, (5, 0) -> 20, (10, 1) -> 10 (20 already taken!)
        // Group 2: (4, 0) -> 99
        assert_eq!(bot3, vec![(1, 40), (1, 20), (1, 10), (2, 99)]);

        // limit == 0 returns empty
        assert_eq!(
            aggregate_topk(rows, 0, None, false, |&(s0, _)| s0),
            Vec::new()
        );
    }

    #[test]
    fn topk_large_limit_uses_btreeset_path() {
        let mut rows = Vec::new();
        for i in 0_u32..60 {
            rows.push((0_u32, i64::from(i), i % 45));
        }
        let res = aggregate_topk(rows, 40, None, false, |&s| s);
        assert_eq!(res.len(), 40);
        // Highest scores are 59..=20 -> items 14..=0, 44..=20, all 40 distinct
        let unique: BTreeSet<u32> = res.iter().map(|&(_, item)| item).collect();
        assert_eq!(unique.len(), 40);
    }

    #[test]
    fn topk_control_state_transitions() {
        let mut ctrl = TopKControl::default();
        assert_eq!(ctrl.effective_limit(5), 5);
        assert_eq!(ctrl.effective_min_score(Some(10)), Some(10));
        assert!(!ctrl.take_force_sync());

        ctrl.set_limit(3);
        assert!(ctrl.take_force_sync());
        assert!(!ctrl.take_force_sync());
        // Setting same limit does not re-trigger force_sync
        ctrl.set_limit(3);
        assert!(!ctrl.take_force_sync());
        assert_eq!(ctrl.effective_limit(5), 3);

        ctrl.set_min_score(None);
        assert!(ctrl.take_force_sync());
        assert_eq!(ctrl.effective_min_score(Some(10)), None);

        ctrl.reset();
        assert_eq!(ctrl.effective_limit(5), 5);
        assert_eq!(ctrl.effective_min_score(Some(10)), Some(10));
    }
}
