//! Generic 2D Pareto-frontier cost propagation for multi-objective e-graph extraction.
//!
//! Tracks up to `K` non-dominated `(primary, secondary)` cost points per e-class
//! (for example, `(runtime_cost, bytecode_plus_workspace_bytes)`), kept strictly
//! sorted by ascending `primary` and strictly descending `secondary`.

/// A 2D non-negative cost vector `(primary, secondary)` minimized simultaneously.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ParetoCost2D {
    pub primary: u64,
    pub secondary: u64,
}

impl ParetoCost2D {
    pub const ZERO: Self = Self {
        primary: 0,
        secondary: 0,
    };
    pub const MAX: Self = Self {
        primary: u64::MAX,
        secondary: u64::MAX,
    };

    #[inline]
    #[must_use]
    pub const fn new(primary: u64, secondary: u64) -> Self {
        Self { primary, secondary }
    }

    #[inline]
    #[must_use]
    pub const fn saturating_add(self, rhs: Self) -> Self {
        Self {
            primary: self.primary.saturating_add(rhs.primary),
            secondary: self.secondary.saturating_add(rhs.secondary),
        }
    }

    /// True if `self` is at least as good as `other` in both dimensions.
    #[inline]
    #[must_use]
    pub const fn dominates(self, other: Self) -> bool {
        self.primary <= other.primary && self.secondary <= other.secondary
    }

    /// True if `self` dominates `other` and is strictly better in at least one dimension.
    #[inline]
    #[must_use]
    pub const fn strictly_dominates(self, other: Self) -> bool {
        self.dominates(other) && (self.primary < other.primary || self.secondary < other.secondary)
    }
}

/// Fixed-capacity `Copy` index vector recording which Pareto entry was picked
/// for each child of an e-node (up to 8 children).
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ParetoChoice {
    pub idxs: [u8; 8],
    pub len: u8,
}

impl ParetoChoice {
    pub const EMPTY: Self = Self {
        idxs: [0; 8],
        len: 0,
    };

    #[inline]
    #[must_use]
    pub const fn with_child(mut self, choice_idx: u8) -> Self {
        if (self.len as usize) < 8 {
            self.idxs[self.len as usize] = choice_idx;
            self.len += 1;
        }
        self
    }

    #[inline]
    #[must_use]
    pub fn as_slice(&self) -> &[u8] {
        &self.idxs[..self.len as usize]
    }
}

/// Bounded 2D non-dominated frontier storing at most `K` entries sorted by
/// strictly ascending `primary` and strictly descending `secondary`.
#[derive(Clone, Debug, Eq, PartialEq)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ParetoFrontier<T, const K: usize = 8> {
    entries: Vec<(ParetoCost2D, T)>,
}

impl<T, const K: usize> Default for ParetoFrontier<T, K> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T, const K: usize> ParetoFrontier<T, K> {
    #[inline]
    #[must_use]
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        self.entries.clear();
    }

    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    #[must_use]
    pub fn entries(&self) -> &[(ParetoCost2D, T)] {
        &self.entries
    }

    /// Entry with minimum `primary` cost (e.g. fastest runtime).
    #[inline]
    #[must_use]
    pub fn min_primary(&self) -> Option<&(ParetoCost2D, T)> {
        self.entries.first()
    }

    /// Entry with minimum `secondary` cost (e.g. smallest memory).
    #[inline]
    #[must_use]
    pub fn min_secondary(&self) -> Option<&(ParetoCost2D, T)> {
        self.entries.last()
    }

    /// Try to insert `(cost, payload)` into the frontier.
    ///
    /// Returns `true` iff the frontier changed (an entry was inserted and not
    /// immediately pruned back out). Existing entries with identical `(primary,
    /// secondary)` costs are preserved for deterministic convergence.
    pub fn insert(&mut self, cost: ParetoCost2D, payload: T) -> bool {
        if K == 0 {
            return false;
        }
        // Check if any existing point already dominates (or equals) `cost`.
        // Since entries are sorted by ascending `primary`, only points with
        // `e.primary <= cost.primary` can dominate `cost`.
        let mut insert_pos = self.entries.len();
        for (i, (e_cost, _)) in self.entries.iter().enumerate() {
            if e_cost.dominates(cost) {
                return false;
            }
            if e_cost.primary > cost.primary
                || (e_cost.primary == cost.primary && e_cost.secondary > cost.secondary)
            {
                insert_pos = i;
                break;
            }
        }

        // Remove any existing entries from `insert_pos` onward dominated by `cost`.
        let mut drop_end = insert_pos;
        while drop_end < self.entries.len() && cost.dominates(self.entries[drop_end].0) {
            drop_end += 1;
        }
        if drop_end > insert_pos {
            self.entries.drain(insert_pos..drop_end);
        }

        self.entries.insert(insert_pos, (cost, payload));

        if self.entries.len() > K {
            let drop_idx = self.crowding_drop_index();
            self.entries.remove(drop_idx);
            // If the newly inserted entry itself was dropped, the frontier did not change.
            return drop_idx != insert_pos;
        }
        true
    }

    /// Pick an interior entry (`1..len-1`) with minimal normalized crowding
    /// distance so both extreme endpoints (min-primary, min-secondary) always survive.
    fn crowding_drop_index(&self) -> usize {
        let n = self.entries.len();
        debug_assert!(n >= 3);
        let p_min = self.entries[0].0.primary;
        let p_max = self.entries[n - 1].0.primary;
        let s_max = self.entries[0].0.secondary;
        let s_min = self.entries[n - 1].0.secondary;
        let p_span = u128::from(p_max.saturating_sub(p_min)).max(1);
        let s_span = u128::from(s_max.saturating_sub(s_min)).max(1);

        let mut best_drop = 1usize;
        let mut best_score = u128::MAX;
        for i in 1..(n - 1) {
            let dp = u128::from(
                self.entries[i + 1]
                    .0
                    .primary
                    .saturating_sub(self.entries[i - 1].0.primary),
            );
            let ds = u128::from(
                self.entries[i - 1]
                    .0
                    .secondary
                    .saturating_sub(self.entries[i + 1].0.secondary),
            );
            // Cross-multiplied normalized crowding distance: dp/p_span + ds/s_span
            // scaled by (p_span * s_span) via saturating_mul.
            let score = dp
                .saturating_mul(s_span)
                .saturating_add(ds.saturating_mul(p_span));
            if score < best_score {
                best_score = score;
                best_drop = i;
            }
        }
        best_drop
    }
}

/// Progressively combine a base e-node cost with per-child 2D Pareto cost slices
/// using caller-owned scratch frontiers to avoid per-call heap allocations.
pub fn combine_pareto_children_with_scratch<const K: usize>(
    base: ParetoCost2D,
    child_costs: &[&[ParetoCost2D]],
    cur: &mut ParetoFrontier<ParetoChoice, K>,
    next: &mut ParetoFrontier<ParetoChoice, K>,
    out: &mut ParetoFrontier<ParetoChoice, K>,
) {
    out.clear();
    if child_costs.iter().any(|c| c.is_empty()) {
        return;
    }
    cur.clear();
    cur.insert(base, ParetoChoice::EMPTY);

    for &child in child_costs {
        next.clear();
        for &(acc_cost, acc_choice) in cur.entries() {
            for (ci, &c_cost) in child.iter().enumerate() {
                if ci > u8::MAX as usize {
                    break;
                }
                next.insert(
                    acc_cost.saturating_add(c_cost),
                    acc_choice.with_child(ci as u8),
                );
            }
        }
        std::mem::swap(cur, next);
        if cur.is_empty() {
            return;
        }
    }
    std::mem::swap(out, cur);
}

/// Progressively combine a base e-node cost with per-child 2D Pareto cost slices,
/// pruning dominated partial sums to at most `K` entries after every child so
/// multi-child e-nodes never suffer exponential `K^arity` blowup.
pub fn combine_pareto_children<const K: usize>(
    base: ParetoCost2D,
    child_costs: &[&[ParetoCost2D]],
    out: &mut ParetoFrontier<ParetoChoice, K>,
) {
    let mut cur: ParetoFrontier<ParetoChoice, K> = ParetoFrontier::new();
    let mut next: ParetoFrontier<ParetoChoice, K> = ParetoFrontier::new();
    combine_pareto_children_with_scratch(base, child_costs, &mut cur, &mut next, out);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frontier_prunes_dominated_and_preserves_endpoints() {
        let mut f: ParetoFrontier<&str, 3> = ParetoFrontier::new();
        assert!(f.insert(ParetoCost2D::new(10, 100), "fast"));
        assert!(f.insert(ParetoCost2D::new(50, 20), "small"));
        assert!(f.insert(ParetoCost2D::new(25, 50), "mid"));
        // Dominated by mid (25, 50)
        assert!(!f.insert(ParetoCost2D::new(30, 60), "worse"));
        // Identical cost does not mutate
        assert!(!f.insert(ParetoCost2D::new(25, 50), "dup"));
        assert_eq!(f.len(), 3);
        assert_eq!(f.min_primary().unwrap().1, "fast");
        assert_eq!(f.min_secondary().unwrap().1, "small");

        // Adding a 4th non-dominated point keeps both endpoints and drops most crowded interior.
        f.insert(ParetoCost2D::new(26, 48), "near_mid");
        assert_eq!(f.len(), 3);
        assert_eq!(f.min_primary().unwrap().1, "fast");
        assert_eq!(f.min_secondary().unwrap().1, "small");
    }

    #[test]
    fn combine_children_prunes_progressively() {
        let c0 = [ParetoCost2D::new(1, 10), ParetoCost2D::new(5, 2)];
        let c1 = [ParetoCost2D::new(2, 8), ParetoCost2D::new(6, 1)];
        let mut out: ParetoFrontier<ParetoChoice, 4> = ParetoFrontier::new();
        combine_pareto_children(ParetoCost2D::new(1, 1), &[&c0, &c1], &mut out);
        // Possible sums: (4, 19), (8, 12), (8, 11) [dominates (8,12)], (12, 4)
        let costs: Vec<_> = out
            .entries()
            .iter()
            .map(|&(c, _)| (c.primary, c.secondary))
            .collect();
        assert_eq!(costs, vec![(4, 19), (8, 11), (12, 4)]);
        assert_eq!(out.entries()[0].1.as_slice(), &[0, 0]);
        assert_eq!(out.entries()[1].1.as_slice(), &[1, 0]);
        assert_eq!(out.entries()[2].1.as_slice(), &[1, 1]);
    }
}
