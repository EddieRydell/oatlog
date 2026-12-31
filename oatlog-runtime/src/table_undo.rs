//! Reusable undo-log and checkpoint helpers for generated relation tables.
//!
//! Centralizing these data structures in `oatlog-runtime` avoids emitting hundreds of lines
//! of identical rollback / `iter_since` boilerplate per relation in generated code.

use crate::{HashMap, TimeStamp};
use std::hash::Hash;

/// Copy-on-write snapshot stack used by non-slotted relation tables.
#[derive(Debug)]
pub struct TableSnapshots<T>(Vec<Option<Box<T>>>);

impl<T> Default for TableSnapshots<T> {
    #[inline]
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<T> Clone for TableSnapshots<T> {
    /// Cloning a relation always starts with an empty checkpoint stack.
    #[inline]
    fn clone(&self) -> Self {
        Self(Vec::new())
    }
}

impl<T> TableSnapshots<T> {
    #[inline]
    pub fn clear(&mut self) {
        self.0.clear();
    }

    #[inline]
    pub fn checkpoint(&mut self) {
        self.0.push(None);
    }

    #[inline]
    pub fn commit(&mut self) {
        self.0.pop();
    }

    #[inline]
    pub fn needs_touch(&self) -> bool {
        matches!(self.0.last(), Some(None))
    }

    #[inline]
    pub fn store_snapshot(&mut self, snap: T) {
        if let Some(slot) = self.0.last_mut() {
            *slot = Some(Box::new(snap));
        }
    }

    #[inline]
    pub fn pop_snapshot(&mut self) -> Option<Box<T>> {
        self.0.pop().flatten()
    }
}

/// Undo log for flat `Vec<V>` primary storage (unary FD / unary Rel tables).
#[derive(Debug)]
pub struct VecUndoLog<V>(Vec<(u32, V)>);

impl<V> Default for VecUndoLog<V> {
    #[inline]
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<V> Clone for VecUndoLog<V> {
    #[inline]
    fn clone(&self) -> Self {
        Self(Vec::new())
    }
}

impl<V> VecUndoLog<V> {
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    #[inline]
    pub fn clear(&mut self) {
        self.0.clear();
    }

    #[inline]
    pub fn record(&mut self, idx: u32, old: V) {
        self.0.push((idx, old));
    }

    #[inline]
    pub fn push(&mut self, entry: (u32, V)) {
        self.0.push(entry);
    }

    /// Roll back all recorded overwrites after `undo_pos` and truncate `vec` to `saved_len`.
    #[inline]
    pub fn rollback_into(&mut self, vec: &mut Vec<V>, undo_pos: usize, saved_len: usize) {
        for (idx, old) in self.0.drain(undo_pos..).rev() {
            if (idx as usize) < saved_len {
                vec[idx as usize] = old;
            }
        }
        vec.truncate(saved_len);
    }
}

/// Undo log for `HashMap<K, V>` primary storage.
#[derive(Debug)]
pub struct MapUndoLog<K, V>(Vec<(K, Option<V>)>);

impl<K, V> Default for MapUndoLog<K, V> {
    #[inline]
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<K, V> Clone for MapUndoLog<K, V> {
    #[inline]
    fn clone(&self) -> Self {
        Self(Vec::new())
    }
}

impl<K, V> MapUndoLog<K, V> {
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    #[inline]
    pub fn clear(&mut self) {
        self.0.clear();
    }

    #[inline]
    pub fn record(&mut self, key: K, old: Option<V>) {
        self.0.push((key, old));
    }

    #[inline]
    pub fn push(&mut self, entry: (K, Option<V>)) {
        self.0.push(entry);
    }

    /// Roll back all map mutations recorded after `undo_pos`.
    #[inline]
    pub fn rollback_into(&mut self, map: &mut HashMap<K, V>, undo_pos: usize)
    where
        K: Eq + Hash,
    {
        for (k, old) in self.0.drain(undo_pos..).rev() {
            match old {
                Some(v) => {
                    map.insert(k, v);
                }
                None => {
                    map.remove(&k);
                }
            }
        }
    }
}

/// Roll back timestamp-sorted `all` log using recorded removals (`undo_all`) and optional
/// in-place replacements (`undo_replaced`), restoring sorted timestamp order.
#[inline]
pub fn rollback_all_log<RowTs: Copy + PartialEq>(
    all: &mut Vec<RowTs>,
    undo_all: &mut Vec<RowTs>,
    undo_all_pos: usize,
    undo_replaced: Option<(&mut Vec<(RowTs, RowTs)>, usize)>,
    cp_ts: TimeStamp,
    saved_all_len: usize,
    row_ts: impl Fn(RowTs) -> TimeStamp,
) {
    let had_removed = undo_all.len() > undo_all_pos;
    let had_replaced = undo_replaced
        .as_ref()
        .is_some_and(|(buf, pos)| buf.len() > *pos);

    if had_removed || had_replaced {
        let cut = all.partition_point(|&r| row_ts(r) <= cp_ts);
        all.truncate(cut);
        if let Some((rep_buf, rep_pos)) = undo_replaced {
            for (updated_row, orig_row) in rep_buf.drain(rep_pos..).rev() {
                let uts = row_ts(updated_row);
                if uts <= cp_ts {
                    let lo = all.partition_point(|&r| row_ts(r) < uts);
                    for slot in &mut all[lo..] {
                        if *slot == updated_row {
                            *slot = orig_row;
                            break;
                        }
                        if row_ts(*slot) > uts {
                            break;
                        }
                    }
                }
            }
        }
        let mut min_ts = TimeStamp(u32::MAX);
        for row in undo_all.drain(undo_all_pos..) {
            let ts = row_ts(row);
            if ts <= cp_ts {
                if ts.0 < min_ts.0 {
                    min_ts = ts;
                }
                all.push(row);
            }
        }
        if min_ts.0 != u32::MAX {
            let sort_start = all.partition_point(|&r| row_ts(r) < min_ts);
            all[sort_start..].sort_unstable_by_key(|&r| row_ts(r).0);
        }
    } else if all.len() > saved_all_len {
        all.truncate(saved_all_len);
    }
}

/// Restore `new` after a checkpoint rollback if `saved_last_mod == cp_ts > 0`.
#[inline]
pub fn restore_new_at_ts<Row: Copy, RowTs: Copy>(
    all: &[RowTs],
    new: &mut Vec<Row>,
    cp_ts: TimeStamp,
    saved_last_mod: TimeStamp,
    row_ts: impl Fn(RowTs) -> TimeStamp,
    strip_ts: impl Fn(RowTs) -> Row,
) {
    new.clear();
    if cp_ts.0 > 0 && saved_last_mod == cp_ts {
        let start = all.partition_point(|&r| row_ts(r) < cp_ts);
        new.extend(all[start..].iter().copied().map(strip_ts));
    }
}

/// Shared `Relation::iter_since` implementation for timestamp-sorted `(new, all)` tables.
#[inline]
pub fn iter_since_rows<'a, Row: Copy + 'a, RowTs: Copy + 'a>(
    new: &'a [Row],
    all: &'a [RowTs],
    since: TimeStamp,
    latest_timestamp: TimeStamp,
    row_ts: impl Fn(RowTs) -> TimeStamp,
    strip_ts: impl Fn(RowTs) -> Row + 'a,
) -> impl Iterator<Item = Row> + 'a {
    let empty = since >= latest_timestamp;
    let fast = !empty && since.0.checked_add(1) == Some(latest_timestamp.0);
    let fast_iter = fast.then(|| new.iter().copied()).into_iter().flatten();
    let slow_iter = (!empty && !fast)
        .then(|| {
            let start = all.partition_point(|&r| row_ts(r) <= since);
            all[start..].iter().copied().map(strip_ts)
        })
        .into_iter()
        .flatten();
    fast_iter.chain(slow_iter)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vec_undo_log_rolls_back_and_truncates() {
        let mut v = vec![10, 20, 30];
        let mut log = VecUndoLog::default();
        let saved_len = v.len();
        let pos = log.len();
        log.record(1, v[1]);
        v[1] = 99;
        v.push(40);
        log.rollback_into(&mut v, pos, saved_len);
        assert_eq!(v, vec![10, 20, 30]);
    }

    #[test]
    fn map_undo_log_rolls_back_insert_and_overwrite() {
        let mut m: HashMap<u32, u32> = HashMap::default();
        m.insert(1, 100);
        let mut log = MapUndoLog::default();
        let pos = log.len();
        let old = m.insert(1, 200);
        log.record(1, old);
        let old2 = m.insert(2, 300);
        log.record(2, old2);
        log.rollback_into(&mut m, pos);
        assert_eq!(m.len(), 1);
        assert_eq!(m.get(&1), Some(&100));
        assert_eq!(m.get(&2), None);
    }

    #[test]
    fn rollback_all_log_restores_removed_and_replaced_rows() {
        let mut all = vec![(1u32, TimeStamp(1)), (2, TimeStamp(2)), (3, TimeStamp(2))];
        let cp_ts = TimeStamp(2);
        let saved_len = all.len();
        let mut undo_all = vec![(2, TimeStamp(2))];
        let mut undo_rep = vec![((99, TimeStamp(1)), (1, TimeStamp(1)))];
        all[0] = (99, TimeStamp(1));
        all.remove(1);
        all.push((4, TimeStamp(3)));

        rollback_all_log(
            &mut all,
            &mut undo_all,
            0,
            Some((&mut undo_rep, 0)),
            cp_ts,
            saved_len,
            |(_, ts)| ts,
        );
        assert_eq!(
            all,
            vec![(1, TimeStamp(1)), (3, TimeStamp(2)), (2, TimeStamp(2))]
        );
    }
}
