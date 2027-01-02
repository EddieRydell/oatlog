//! Reusable undo-log and checkpoint helpers for generated relation tables.
//!
//! Centralizing these data structures in `oatlog-runtime` avoids emitting hundreds of lines
//! of identical rollback / `iter_since` boilerplate per relation in generated code.

use crate::{HashMap, TimeStamp};
use std::hash::Hash;

/// Checkpoint frame for flat `Vec`-backed unary FD tables.
#[derive(Clone, Debug)]
pub struct StdFdCheckpointFrame<K, S> {
    pub cp_ts: TimeStamp,
    pub saved_fd_len: usize,
    pub saved_live_len: usize,
    pub saved_dead: usize,
    pub saved_all_len: usize,
    pub saved_last_mod: TimeStamp,
    pub undo_vec_pos: usize,
    pub undo_all_pos: usize,
    pub undo_rep_pos: usize,
    pub prev_all_rebuilt: bool,
    pub max_sym: S,
    pub saved_live_keys: Option<Vec<K>>,
}

impl<K: Clone, S> StdFdCheckpointFrame<K, S> {
    /// Snapshot `live_keys` once on the first destructive mutation inside this checkpoint.
    #[inline]
    pub fn snapshot_live_keys(&mut self, live_keys: &[K]) {
        if self.saved_live_keys.is_none() {
            self.saved_live_keys = Some(live_keys.to_vec());
        }
    }
}

/// Checkpoint frame for flat `Vec`-backed unary relation tables.
#[derive(Clone, Debug)]
pub struct UnaryRelCheckpointFrame<K, S> {
    pub cp_ts: TimeStamp,
    pub saved_present_len: usize,
    pub saved_live_len: usize,
    pub saved_all_len: usize,
    pub saved_last_mod: TimeStamp,
    pub undo_vec_pos: usize,
    pub prev_all_rebuilt: bool,
    pub max_sym: S,
    pub saved_live_keys: Option<Vec<K>>,
}

impl<K: Clone, S> UnaryRelCheckpointFrame<K, S> {
    /// Snapshot `live_keys` once on the first destructive mutation inside this checkpoint.
    #[inline]
    pub fn snapshot_live_keys(&mut self, live_keys: &[K]) {
        if self.saved_live_keys.is_none() {
            self.saved_live_keys = Some(live_keys.to_vec());
        }
    }
}

/// Checkpoint frame for `HashMap`-backed FD tables.
#[derive(Clone, Debug)]
pub struct HashMapFdCheckpointFrame<S> {
    pub cp_ts: TimeStamp,
    pub saved_all_len: usize,
    pub saved_last_mod: TimeStamp,
    pub undo_map_pos: usize,
    pub undo_all_pos: usize,
    pub undo_rep_pos: usize,
    pub prev_all_rebuilt: bool,
    pub max_sym: S,
}

/// Checkpoint frame for `HashMap`-backed non-FD relation tables.
#[derive(Clone, Debug)]
pub struct HashMapRelCheckpointFrame<S> {
    pub cp_ts: TimeStamp,
    pub saved_all_len: usize,
    pub saved_last_mod: TimeStamp,
    pub undo_map_pos: usize,
    pub prev_all_rebuilt: bool,
    pub max_sym: S,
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
    #[cold]
    #[inline(never)]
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
    #[cold]
    #[inline(never)]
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

/// Trait for timestamp-suffixed relation rows `(C0, C1, ..., TimeStamp,)` so sorting,
/// rollback, and `new`-restoration monomorphize once per row tuple shape rather than
/// once per call-site closure.
pub trait TimestampedRow: Copy {
    type Row: Copy;
    fn timestamp(self) -> TimeStamp;
    fn strip_timestamp(self) -> Self::Row;
}

impl TimestampedRow for (TimeStamp,) {
    type Row = ();
    #[inline]
    fn timestamp(self) -> TimeStamp {
        self.0
    }
    #[inline]
    fn strip_timestamp(self) -> Self::Row {}
}

macro_rules! impl_timestamped_row {
    ($($idx:tt : $T:ident),+ ; $ts_idx:tt) => {
        impl<$($T: Copy),+> TimestampedRow for ($($T,)+ TimeStamp,) {
            type Row = ($($T,)+);
            #[inline]
            fn timestamp(self) -> TimeStamp {
                self.$ts_idx
            }
            #[inline]
            fn strip_timestamp(self) -> Self::Row {
                ($(self.$idx,)+)
            }
        }
    };
}

impl_timestamped_row!(0: T0; 1);
impl_timestamped_row!(0: T0, 1: T1; 2);
impl_timestamped_row!(0: T0, 1: T1, 2: T2; 3);
impl_timestamped_row!(0: T0, 1: T1, 2: T2, 3: T3; 4);
impl_timestamped_row!(0: T0, 1: T1, 2: T2, 3: T3, 4: T4; 5);
impl_timestamped_row!(0: T0, 1: T1, 2: T2, 3: T3, 4: T4, 5: T5; 6);
impl_timestamped_row!(0: T0, 1: T1, 2: T2, 3: T3, 4: T4, 5: T5, 6: T6; 7);
impl_timestamped_row!(0: T0, 1: T1, 2: T2, 3: T3, 4: T4, 5: T5, 6: T6, 7: T7; 8);
impl_timestamped_row!(0: T0, 1: T1, 2: T2, 3: T3, 4: T4, 5: T5, 6: T6, 7: T7, 8: T8; 9);
impl_timestamped_row!(0: T0, 1: T1, 2: T2, 3: T3, 4: T4, 5: T5, 6: T6, 7: T7, 8: T8, 9: T9; 10);
impl_timestamped_row!(0: T0, 1: T1, 2: T2, 3: T3, 4: T4, 5: T5, 6: T6, 7: T7, 8: T8, 9: T9, 10: T10; 11);
impl_timestamped_row!(0: T0, 1: T1, 2: T2, 3: T3, 4: T4, 5: T5, 6: T6, 7: T7, 8: T8, 9: T9, 10: T10, 11: T11; 12);
impl_timestamped_row!(0: T0, 1: T1, 2: T2, 3: T3, 4: T4, 5: T5, 6: T6, 7: T7, 8: T8, 9: T9, 10: T10, 11: T11, 12: T12; 13);
impl_timestamped_row!(0: T0, 1: T1, 2: T2, 3: T3, 4: T4, 5: T5, 6: T6, 7: T7, 8: T8, 9: T9, 10: T10, 11: T11, 12: T12, 13: T13; 14);
impl_timestamped_row!(0: T0, 1: T1, 2: T2, 3: T3, 4: T4, 5: T5, 6: T6, 7: T7, 8: T8, 9: T9, 10: T10, 11: T11, 12: T12, 13: T13, 14: T14; 15);
impl_timestamped_row!(0: T0, 1: T1, 2: T2, 3: T3, 4: T4, 5: T5, 6: T6, 7: T7, 8: T8, 9: T9, 10: T10, 11: T11, 12: T12, 13: T13, 14: T14, 15: T15; 16);

/// Outlined timestamp sort shared across all relations with the same timestamped row type.
#[inline(never)]
pub fn sort_by_ts<T: TimestampedRow>(slice: &mut [T]) {
    slice.sort_unstable_by_key(|&r| r.timestamp().0);
}

/// Outlined `rollback_all_log` specialization using [`TimestampedRow`] to avoid per-call-site
/// closure monomorphization.
#[cold]
#[inline(never)]
pub fn rollback_all_log_ts<T: TimestampedRow + PartialEq>(
    all: &mut Vec<T>,
    undo_all: &mut Vec<T>,
    undo_all_pos: usize,
    undo_replaced: Option<(&mut Vec<(T, T)>, usize)>,
    cp_ts: TimeStamp,
    saved_all_len: usize,
) {
    rollback_all_log(
        all,
        undo_all,
        undo_all_pos,
        undo_replaced,
        cp_ts,
        saved_all_len,
        T::timestamp,
    );
}

/// Outlined `restore_new_at_ts` specialization using [`TimestampedRow`].
#[cold]
#[inline(never)]
pub fn restore_new_at_ts_row<T: TimestampedRow>(
    all: &[T],
    new: &mut Vec<T::Row>,
    cp_ts: TimeStamp,
    saved_last_mod: TimeStamp,
) {
    restore_new_at_ts(
        all,
        new,
        cp_ts,
        saved_last_mod,
        T::timestamp,
        T::strip_timestamp,
    );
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
        let pre_push_len = all.len();
        let mut min_ts = TimeStamp(u32::MAX);
        let mut prev_ts = all.last().map_or(TimeStamp(0), |&r| row_ts(r));
        let mut already_sorted = true;
        for row in undo_all.drain(undo_all_pos..) {
            let ts = row_ts(row);
            if ts <= cp_ts {
                if ts.0 < min_ts.0 {
                    min_ts = ts;
                }
                if ts.0 < prev_ts.0 {
                    already_sorted = false;
                }
                prev_ts = ts;
                all.push(row);
            }
        }
        if min_ts.0 != u32::MAX && !already_sorted {
            let sort_start = all[..pre_push_len].partition_point(|&r| row_ts(r) < min_ts);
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
        let mut all = vec![(1_u32, TimeStamp(1)), (2, TimeStamp(2)), (3, TimeStamp(2))];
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

    mod prop_tests {
        use super::*;
        use proptest::prelude::*;

        #[derive(Clone, Debug)]
        enum VecOp {
            Write(usize, u32),
            Push(u32),
            Checkpoint,
            Commit,
            Rollback,
        }

        fn vec_op_strategy() -> impl Strategy<Value = VecOp> {
            prop_oneof![
                4 => (0_usize..16, 0_u32..1000).prop_map(|(i, v)| VecOp::Write(i, v)),
                3 => (0_u32..1000).prop_map(VecOp::Push),
                2 => Just(VecOp::Checkpoint),
                1 => Just(VecOp::Commit),
                2 => Just(VecOp::Rollback),
            ]
        }

        #[derive(Clone, Debug)]
        enum MapOp {
            Insert(u32, u32),
            Remove(u32),
            Checkpoint,
            Commit,
            Rollback,
        }

        fn map_op_strategy() -> impl Strategy<Value = MapOp> {
            prop_oneof![
                5 => (0_u32..16, 0_u32..1000).prop_map(|(k, v)| MapOp::Insert(k, v)),
                3 => (0_u32..16).prop_map(MapOp::Remove),
                2 => Just(MapOp::Checkpoint),
                1 => Just(MapOp::Commit),
                2 => Just(MapOp::Rollback),
            ]
        }

        proptest! {
            #![proptest_config(ProptestConfig::with_cases(128))]
            #[test]
            fn proptest_vec_undo_log_nested_checkpoints(ops in prop::collection::vec(vec_op_strategy(), 1..50)) {
                let mut vec: Vec<u32> = Vec::new();
                let mut log = VecUndoLog::default();
                let mut frames: Vec<(usize, usize, Vec<u32>)> = Vec::new();

                for op in ops {
                    match op {
                        VecOp::Write(idx, val) => {
                            if !vec.is_empty() {
                                let i = idx % vec.len();
                                if !frames.is_empty() {
                                    log.record(i as u32, vec[i]);
                                }
                                vec[i] = val;
                            }
                        }
                        VecOp::Push(val) => {
                            vec.push(val);
                        }
                        VecOp::Checkpoint => {
                            frames.push((log.len(), vec.len(), vec.clone()));
                        }
                        VecOp::Commit => {
                            frames.pop();
                            if frames.is_empty() {
                                log.clear();
                            }
                        }
                        VecOp::Rollback => {
                            if let Some((undo_pos, saved_len, expected)) = frames.pop() {
                                log.rollback_into(&mut vec, undo_pos, saved_len);
                                prop_assert_eq!(&vec, &expected);
                            }
                        }
                    }
                }
            }

            #[test]
            fn proptest_map_undo_log_nested_checkpoints(ops in prop::collection::vec(map_op_strategy(), 1..50)) {
                let mut map: HashMap<u32, u32> = HashMap::default();
                let mut log = MapUndoLog::default();
                let mut frames: Vec<(usize, HashMap<u32, u32>)> = Vec::new();

                for op in ops {
                    match op {
                        MapOp::Insert(k, v) => {
                            let old = map.insert(k, v);
                            if !frames.is_empty() {
                                log.record(k, old);
                            }
                        }
                        MapOp::Remove(k) => {
                            if let Some(old) = map.remove(&k) && !frames.is_empty() {
                                log.record(k, Some(old));
                            }
                        }
                        MapOp::Checkpoint => {
                            frames.push((log.len(), map.clone()));
                        }
                        MapOp::Commit => {
                            frames.pop();
                            if frames.is_empty() {
                                log.clear();
                            }
                        }
                        MapOp::Rollback => {
                            if let Some((undo_pos, expected)) = frames.pop() {
                                log.rollback_into(&mut map, undo_pos);
                                prop_assert_eq!(&map, &expected);
                            }
                        }
                    }
                }
            }
        }
    }
}
