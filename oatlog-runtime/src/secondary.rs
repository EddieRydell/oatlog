//! Deferred secondary index wrapping [`IndexedSortedList`] with lazy catchup and incremental
//! diff maintenance.
//!
//! Centralizing this logic in `oatlog-runtime` eliminates hundreds of lines of per-index
//! `quote!` boilerplate for `ensure_built`, `catchup`, and `apply_diff`.

use crate::IndexedSortedList;
use std::hash::Hash;

/// Lazy, incrementally maintained secondary index over a timestamp-sorted `all` row log.
///
/// Tracks `indexed_len`, the prefix of `all` currently reflected in `index`.
/// `indexed_len == usize::MAX` is a tombstone sentinel meaning the index has been invalidated
/// and must be cleared and rebuilt from scratch on the next [`Self::ensure_built`] call.
#[derive(Clone, Debug)]
pub struct DeferredSecondaryIndex<K, V> {
    pub index: IndexedSortedList<K, V>,
    pub indexed_len: usize,
}

impl<K, V> Default for DeferredSecondaryIndex<K, V> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(feature = "serde")]
mod serde_impl {
    use super::DeferredSecondaryIndex;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    impl<K, V> Serialize for DeferredSecondaryIndex<K, V> {
        #[inline]
        fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            serializer.serialize_unit()
        }
    }

    impl<'de, K, V> Deserialize<'de> for DeferredSecondaryIndex<K, V> {
        #[inline]
        fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            let () = Deserialize::deserialize(deserializer)?;
            Ok(Self::new())
        }
    }
}

impl<K, V> DeferredSecondaryIndex<K, V> {
    /// Construct an empty secondary index with `indexed_len == 0`.
    #[inline]
    #[must_use]
    pub fn new() -> Self {
        Self {
            index: IndexedSortedList::new(),
            indexed_len: 0,
        }
    }

    /// Mark the index invalidated so the next [`Self::ensure_built`] clears and rebuilds it.
    #[inline]
    pub fn invalidate(&mut self) {
        self.indexed_len = usize::MAX;
    }

    /// Returns `true` if this index is currently marked invalidated (`indexed_len == usize::MAX`).
    #[inline]
    #[must_use]
    pub fn is_invalidated(&self) -> bool {
        self.indexed_len == usize::MAX
    }
}

impl<K: Copy + Ord + Hash, V: Copy + Ord> DeferredSecondaryIndex<K, V> {
    /// Ensure the index reflects all rows in `all`, incrementally appending new tail rows or
    /// rebuilding from scratch if invalidated or shrunk.
    #[inline]
    pub fn ensure_built<R>(&mut self, all: &[R], extract: impl Fn(&R) -> (K, V)) {
        if self.indexed_len == all.len() {
            return;
        }
        self.ensure_built_slow(all, extract);
    }

    #[cold]
    #[inline(never)]
    fn ensure_built_slow<R>(&mut self, all: &[R], extract: impl Fn(&R) -> (K, V)) {
        let start = if self.indexed_len == usize::MAX || self.indexed_len > all.len() {
            self.index.clear();
            0
        } else {
            self.indexed_len
        };
        self.indexed_len = all.len();
        for row in &all[start..] {
            let (k, v) = extract(row);
            self.index.push(k, v);
        }
    }

    /// Variant of [`Self::ensure_built`] where each row may emit multiple `(K, V)` entries
    /// (for example, commutative 3-column relations).
    #[inline]
    pub fn ensure_built_with<R>(
        &mut self,
        all: &[R],
        push_row: impl FnMut(&mut IndexedSortedList<K, V>, &R),
    ) {
        if self.indexed_len == all.len() {
            return;
        }
        self.ensure_built_with_slow(all, push_row);
    }

    #[cold]
    #[inline(never)]
    fn ensure_built_with_slow<R>(
        &mut self,
        all: &[R],
        mut push_row: impl FnMut(&mut IndexedSortedList<K, V>, &R),
    ) {
        let start = if self.indexed_len == usize::MAX || self.indexed_len > all.len() {
            self.index.clear();
            0
        } else {
            self.indexed_len
        };
        self.indexed_len = all.len();
        for row in &all[start..] {
            push_row(&mut self.index, row);
        }
    }

    /// Catch a live (already-built) secondary index up to `old_all_len` before an in-place
    /// compaction of `all`.
    ///
    /// Returns `true` if the index is now synced to `old_all_len` and eligible for incremental
    /// [`Self::apply_diff`], or `false` if the index was never built, invalidated, or too far
    /// behind (in which case [`Self::apply_diff`] will invalidate it for lazy rebuild).
    #[inline(never)]
    pub fn catchup<R>(
        &mut self,
        all: &[R],
        old_all_len: usize,
        extract: impl Fn(&R) -> (K, V),
    ) -> bool {
        if self.indexed_len == old_all_len {
            return true;
        }
        if self.indexed_len != 0
            && self.indexed_len < old_all_len
            && (old_all_len - self.indexed_len).saturating_mul(16) < old_all_len
        {
            let start = self.indexed_len;
            self.indexed_len = old_all_len;
            for row in &all[start..old_all_len] {
                let (k, v) = extract(row);
                self.index.push(k, v);
            }
            return true;
        }
        false
    }

    /// Variant of [`Self::catchup`] where each row may emit multiple `(K, V)` entries.
    #[inline(never)]
    pub fn catchup_with<R>(
        &mut self,
        all: &[R],
        old_all_len: usize,
        mut push_row: impl FnMut(&mut IndexedSortedList<K, V>, &R),
    ) -> bool {
        if self.indexed_len == old_all_len {
            return true;
        }
        if self.indexed_len != 0
            && self.indexed_len < old_all_len
            && (old_all_len - self.indexed_len).saturating_mul(16) < old_all_len
        {
            let start = self.indexed_len;
            self.indexed_len = old_all_len;
            for row in &all[start..old_all_len] {
                push_row(&mut self.index, row);
            }
            return true;
        }
        false
    }

    /// Apply an incremental compaction diff to a caught-up secondary index.
    ///
    /// `removed` contains every row dropped or replaced during compaction of `all[..old_all_len]`,
    /// `readded` contains the replacement rows for in-place updates (so the kept prefix length
    /// before newly appended rows is `old_all_len + readded.len() - removed.len()`), and
    /// `new_all[..new_all_len]` is the post-compaction `all` slice including any newly appended
    /// rows at the tail.
    #[inline(never)]
    pub fn apply_diff<R>(
        &mut self,
        removed: &[R],
        readded: &[R],
        new_all: &[R],
        old_all_len: usize,
        new_all_len: usize,
        extract: impl Fn(&R) -> (K, V),
    ) {
        if self.indexed_len == old_all_len
            && (removed.len() + readded.len()).saturating_mul(16) < old_all_len
        {
            for row in removed {
                let (k, v) = extract(row);
                self.index.remove(k, v);
            }
            for row in readded {
                let (k, v) = extract(row);
                self.index.push(k, v);
            }
            let appended_start = old_all_len + readded.len() - removed.len();
            debug_assert!(appended_start <= new_all_len && new_all_len <= new_all.len());
            for row in &new_all[appended_start..new_all_len] {
                let (k, v) = extract(row);
                self.index.push(k, v);
            }
            self.indexed_len = if self.index.needs_compact() {
                usize::MAX
            } else {
                new_all_len
            };
        } else {
            self.indexed_len = usize::MAX;
        }
    }

    /// Variant of [`Self::apply_diff`] where each row may emit/remove multiple `(K, V)` entries.
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub fn apply_diff_with<R>(
        &mut self,
        removed: &[R],
        readded: &[R],
        new_all: &[R],
        old_all_len: usize,
        new_all_len: usize,
        mut remove_row: impl FnMut(&mut IndexedSortedList<K, V>, &R),
        mut push_row: impl FnMut(&mut IndexedSortedList<K, V>, &R),
    ) {
        if self.indexed_len == old_all_len
            && (removed.len() + readded.len()).saturating_mul(16) < old_all_len
        {
            for row in removed {
                remove_row(&mut self.index, row);
            }
            for row in readded {
                push_row(&mut self.index, row);
            }
            let appended_start = old_all_len + readded.len() - removed.len();
            debug_assert!(appended_start <= new_all_len && new_all_len <= new_all.len());
            for row in &new_all[appended_start..new_all_len] {
                push_row(&mut self.index, row);
            }
            self.indexed_len = if self.index.needs_compact() {
                usize::MAX
            } else {
                new_all_len
            };
        } else {
            self.indexed_len = usize::MAX;
        }
    }

    /// Iterate all values currently indexed under `key`.
    #[inline]
    pub fn iter(&self, key: K) -> impl Iterator<Item = V> + '_ {
        self.index.iter(key)
    }

    /// Returns `true` if `key` has at least one indexed value.
    #[inline]
    #[must_use]
    pub fn contains_key(&self, key: &K) -> bool {
        self.index.contains_key(key)
    }

    /// Number of live `(key, value)` entries in the underlying index.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.index.len()
    }

    /// Returns `true` if the underlying index has no live entries.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.index.is_empty()
    }

    /// Clear all entries and reset `indexed_len` to `0` while retaining heap capacity.
    #[inline]
    pub fn clear(&mut self) {
        self.index.clear();
        self.indexed_len = 0;
    }

    /// Clear all entries, release backing heap allocations, and reset `indexed_len` to `0`.
    #[inline]
    pub fn release(&mut self) {
        self.index.release();
        self.indexed_len = 0;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sorted_vals(idx: &DeferredSecondaryIndex<u32, u32>, key: u32) -> Vec<u32> {
        let mut v: Vec<u32> = idx.iter(key).collect();
        v.sort_unstable();
        v
    }

    #[test]
    fn ensure_built_incremental_and_invalidate() {
        let mut idx: DeferredSecondaryIndex<u32, u32> = DeferredSecondaryIndex::default();
        assert_eq!(idx.indexed_len, 0);

        let mut all = vec![(1_u32, 10_u32), (1, 20), (2, 30)];
        idx.ensure_built(&all, |&(k, v)| (k, v));
        assert_eq!(idx.indexed_len, 3);
        assert_eq!(sorted_vals(&idx, 1), vec![10, 20]);
        assert_eq!(sorted_vals(&idx, 2), vec![30]);

        // Append more rows -> incremental push
        all.push((1, 40));
        all.push((3, 50));
        idx.ensure_built(&all, |&(k, v)| (k, v));
        assert_eq!(idx.indexed_len, 5);
        assert_eq!(sorted_vals(&idx, 1), vec![10, 20, 40]);
        assert_eq!(sorted_vals(&idx, 3), vec![50]);

        // Shrink `all` without invalidating -> rebuilds cleanly
        all.truncate(2);
        idx.ensure_built(&all, |&(k, v)| (k, v));
        assert_eq!(idx.indexed_len, 2);
        assert_eq!(sorted_vals(&idx, 1), vec![10, 20]);
        assert_eq!(sorted_vals(&idx, 2), Vec::<u32>::new());

        // Invalidate -> rebuilds cleanly
        all.push((2, 99));
        idx.invalidate();
        assert!(idx.is_invalidated());
        idx.ensure_built(&all, |&(k, v)| (k, v));
        assert_eq!(idx.indexed_len, 3);
        assert_eq!(sorted_vals(&idx, 2), vec![99]);
    }

    #[test]
    fn catchup_and_apply_diff_with_drops_replacements_and_appends() {
        let mut idx: DeferredSecondaryIndex<u32, u32> = DeferredSecondaryIndex::new();
        // Need enough rows so (removed + readded) * 16 < old_all_len
        let mut all: Vec<(u32, u32)> = (0..100).map(|i| (i % 10, i)).collect();

        // Never built -> catchup returns false (doesn't eagerly build)
        assert!(!idx.catchup(&all, all.len(), |&(k, v)| (k, v)));
        assert_eq!(idx.indexed_len, 0);

        // Build up to 98 rows, then catch up to 100 (2 * 16 = 32 < 100)
        idx.ensure_built(&all[..98], |&(k, v)| (k, v));
        assert!(idx.catchup(&all, 100, |&(k, v)| (k, v)));
        assert_eq!(idx.indexed_len, 100);

        // Simulate compaction: drop row (0, 0), replace (1, 1) -> (1, 1001), append (2, 2002)
        let old_all_len = all.len();
        let removed = vec![(0, 0), (1, 1)];
        let readded = vec![(1, 1001)];
        all.retain(|&r| r != (0, 0));
        for r in &mut all {
            if *r == (1, 1) {
                *r = (1, 1001);
            }
        }
        all.push((2, 2002));
        let new_all_len = all.len();

        idx.apply_diff(
            &removed,
            &readded,
            &all,
            old_all_len,
            new_all_len,
            |&(k, v)| (k, v),
        );
        assert_eq!(idx.indexed_len, new_all_len);
        assert!(!sorted_vals(&idx, 0).contains(&0));
        assert!(!sorted_vals(&idx, 1).contains(&1));
        assert!(sorted_vals(&idx, 1).contains(&1001));
        assert!(sorted_vals(&idx, 2).contains(&2002));
        assert_eq!(idx.len(), new_all_len);

        // Large diff invalidates instead of applying incrementally
        let big_removed: Vec<(u32, u32)> = all[..10].to_vec();
        idx.apply_diff(
            &big_removed,
            &[],
            &all,
            new_all_len,
            new_all_len,
            |&(k, v)| (k, v),
        );
        assert!(idx.is_invalidated());

        // Clear and release reset indexed_len
        idx.ensure_built(&all, |&(k, v)| (k, v));
        idx.clear();
        assert_eq!(idx.indexed_len, 0);
        assert!(idx.is_empty());
        idx.ensure_built(&all, |&(k, v)| (k, v));
        idx.release();
        assert_eq!(idx.indexed_len, 0);
        assert!(idx.is_empty());
    }

    #[test]
    fn ensure_built_with_commutative_multi_entries() {
        let mut idx: DeferredSecondaryIndex<u32, (u32, u32)> = DeferredSecondaryIndex::new();
        let all = vec![(1_u32, 2_u32, 10_u32), (3, 3, 20)];
        idx.ensure_built_with(&all, |list, &(a, b, c)| {
            list.push(a, (b, c));
            if a != b {
                list.push(b, (a, c));
            }
        });
        assert_eq!(idx.iter(1).collect::<Vec<_>>(), vec![(2, 10)]);
        assert_eq!(idx.iter(2).collect::<Vec<_>>(), vec![(1, 10)]);
        assert_eq!(idx.iter(3).collect::<Vec<_>>(), vec![(3, 20)]);
    }
}
