//! Shared generic storage helpers for `UnaryRel` and `HashMapRel` relation tables.
//!
//! Extracts `sync_aggregate_rows`, `all` compaction/rebuild, and `retain_rows` logic out of
//! generated `std_rel`, `std_table`, `slotted_unary_rel`, and `slotted_hashmap_rel` codegen.

use crate::{
    FxBuildHasher, HashMap, MapUndoLog, ReprU32, TimeStamp, TimestampedRow, VecUndoLog, sort_by_ts,
};
use std::hash::Hash;

/// Synchronize a `HashMap<Row, TimeStamp>`-backed relation table (`HashMapRel` or slotted
/// `HashMapRel`) to match the exact set of rows in `rows`.
///
/// Unchanged rows preserve their original timestamps; newly inserted rows receive
/// `latest_timestamp` and are recorded in `new`; removed rows are dropped. When any row is
/// added or removed, `all` is rebuilt and sorted by timestamp, `new` is sorted, and
/// `*last_modified` is updated to `latest_timestamp`.
///
/// Returns `true` if the relation changed.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub fn sync_hashmap_rel_rows<Row, RowTs>(
    primary_set: &mut HashMap<Row, TimeStamp>,
    all: &mut Vec<RowTs>,
    new: &mut Vec<Row>,
    last_modified: &mut TimeStamp,
    rows: Vec<Row>,
    latest_timestamp: TimeStamp,
    mut undo: Option<&mut MapUndoLog<Row, TimeStamp>>,
    with_ts: impl Fn(Row, TimeStamp) -> RowTs,
) -> bool
where
    Row: Copy + Eq + Hash + Ord,
    RowTs: TimestampedRow,
{
    let mut old_set = std::mem::take(primary_set);
    new.clear();
    let mut changed = false;
    for row in rows {
        if let Some(old_ts) = old_set.remove(&row) {
            primary_set.insert(row, old_ts);
        } else if primary_set.insert(row, latest_timestamp).is_none() {
            changed = true;
            if let Some(u) = undo.as_deref_mut() {
                u.record(row, None);
            }
            new.push(row);
        }
    }
    if !old_set.is_empty() {
        changed = true;
        if let Some(u) = undo {
            for (row, old_ts) in old_set {
                u.record(row, Some(old_ts));
            }
        }
    }
    if changed {
        all.clear();
        all.reserve(primary_set.len());
        for (&row, &ts) in primary_set.iter() {
            all.push(with_ts(row, ts));
        }
        new.sort_unstable();
        sort_by_ts(all);
        *last_modified = latest_timestamp;
    }
    changed
}

/// Synchronize a flat `Vec<TimeStamp>`-backed unary relation table (`UnaryRel`) to match `rows`.
///
/// Unchanged keys preserve their original timestamps; newly inserted keys receive
/// `latest_timestamp` and are recorded in `new`. Returns `true` if the relation changed.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub fn sync_unary_rel_rows<K>(
    present: &mut Vec<TimeStamp>,
    live_keys: &mut Vec<K>,
    all: &mut Vec<(K, TimeStamp)>,
    new: &mut Vec<(K,)>,
    last_modified: &mut TimeStamp,
    rows: Vec<(K,)>,
    latest_timestamp: TimeStamp,
    mut undo: Option<&mut VecUndoLog<TimeStamp>>,
) -> bool
where
    K: ReprU32 + Copy + Eq + Hash + Ord,
{
    let old_live = std::mem::take(live_keys);
    let mut old_map: HashMap<K, TimeStamp> =
        HashMap::with_capacity_and_hasher(old_live.len(), FxBuildHasher);
    for k in old_live {
        let idx = k.into_u32() as usize;
        let ts = present[idx];
        present[idx] = TimeStamp(0);
        if ts.0 != 0 {
            if let Some(u) = undo.as_deref_mut() {
                u.record(k.into_u32(), ts);
            }
            old_map.insert(k, ts);
        }
    }
    new.clear();
    let mut changed = false;
    for (k,) in rows {
        let idx = k.into_u32() as usize;
        if idx >= present.len() {
            present.resize(idx + 1, TimeStamp(0));
        }
        if present[idx].0 != 0 {
            continue;
        }
        if let Some(old_ts) = old_map.remove(&k) {
            present[idx] = old_ts;
        } else {
            changed = true;
            if let Some(u) = undo.as_deref_mut() {
                u.record(k.into_u32(), TimeStamp(0));
            }
            present[idx] = latest_timestamp;
            new.push((k,));
        }
        live_keys.push(k);
    }
    if !old_map.is_empty() {
        changed = true;
    }
    if changed {
        all.clear();
        all.reserve(live_keys.len());
        for &k in live_keys.iter() {
            all.push((k, present[k.into_u32() as usize]));
        }
        new.sort_unstable();
        sort_by_ts(all);
        *last_modified = latest_timestamp;
    }
    changed
}

/// Variant of [`sync_unary_rel_rows`] for slotted unary relations whose `all`/`new` store
/// wrapper rows `R` (e.g. `Applied<K>`) while `present`/`live_keys` are indexed by raw `K`.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub fn sync_unary_rel_rows_mapped<K, R>(
    present: &mut Vec<TimeStamp>,
    live_keys: &mut Vec<K>,
    all: &mut Vec<(R, TimeStamp)>,
    new: &mut Vec<(R,)>,
    last_modified: &mut TimeStamp,
    rows: Vec<(R,)>,
    latest_timestamp: TimeStamp,
    mut undo: Option<&mut VecUndoLog<TimeStamp>>,
    key_of: impl Fn(R) -> K,
) -> bool
where
    K: ReprU32 + Copy + Eq + Hash,
    R: Copy + Ord,
{
    let old_live = std::mem::take(live_keys);
    let mut old_map: HashMap<K, TimeStamp> =
        HashMap::with_capacity_and_hasher(old_live.len(), FxBuildHasher);
    for k in old_live {
        let idx = k.into_u32() as usize;
        let ts = present[idx];
        if let Some(u) = undo.as_deref_mut()
            && ts.0 != 0
        {
            u.record(k.into_u32(), ts);
        }
        present[idx] = TimeStamp(0);
        if ts.0 != 0 {
            old_map.insert(k, ts);
        }
    }
    new.clear();
    let mut changed = false;
    let mut rebuilt: Vec<(R, TimeStamp)> = Vec::with_capacity(rows.len());
    for (row,) in rows {
        let k = key_of(row);
        let idx = k.into_u32() as usize;
        if idx >= present.len() {
            present.resize(idx + 1, TimeStamp(0));
        }
        if present[idx].0 != 0 {
            continue;
        }
        let ts = if let Some(old_ts) = old_map.remove(&k) {
            present[idx] = old_ts;
            old_ts
        } else {
            changed = true;
            if let Some(u) = undo.as_deref_mut() {
                u.record(k.into_u32(), TimeStamp(0));
            }
            present[idx] = latest_timestamp;
            new.push((row,));
            latest_timestamp
        };
        live_keys.push(k);
        rebuilt.push((row, ts));
    }
    if !old_map.is_empty() {
        changed = true;
    }
    if changed {
        *all = rebuilt;
        new.sort_unstable();
        sort_by_ts(all);
        *last_modified = latest_timestamp;
    }
    changed
}

/// Compact a timestamp-sorted `all` log in place starting from `min_dirty_ts`, keeping rows
/// for which `is_live(row)` returns `true`.
///
/// When `collect_removed` is `true`, returns all dropped rows so live secondary indices can
/// apply an incremental diff; otherwise returns an empty `Vec`.
#[inline(never)]
pub fn compact_rel_all<RowTs: TimestampedRow>(
    all: &mut Vec<RowTs>,
    min_dirty_ts: TimeStamp,
    collect_removed: bool,
    mut is_live: impl FnMut(RowTs) -> bool,
) -> Vec<RowTs> {
    let keep_prefix = all.partition_point(|&r| r.timestamp() < min_dirty_ts);
    let mut removed = Vec::new();
    let mut write = keep_prefix;
    for read in keep_prefix..all.len() {
        let row = all[read];
        if is_live(row) {
            all[write] = row;
            write += 1;
        } else if collect_removed {
            removed.push(row);
        }
    }
    all.truncate(write);
    removed
}

/// Rebuild a timestamp-sorted `all` log from a `HashMapRel` `primary_set`.
///
/// Returns the new `last_modified` timestamp (`TimeStamp(0)` if empty).
#[inline(never)]
pub fn rebuild_hashmap_rel_all<Row: Copy, RowTs: TimestampedRow>(
    primary_set: &HashMap<Row, TimeStamp>,
    all: &mut Vec<RowTs>,
    with_ts: impl Fn(Row, TimeStamp) -> RowTs,
) -> TimeStamp {
    all.clear();
    all.reserve(primary_set.len());
    for (&row, &ts) in primary_set {
        all.push(with_ts(row, ts));
    }
    sort_by_ts(all);
    all.last().map_or(TimeStamp(0), |&r| r.timestamp())
}

/// Rebuild a timestamp-sorted `all` log from a `UnaryRel`'s `(present, live_keys)`.
///
/// Returns the new `last_modified` timestamp (`TimeStamp(0)` if empty).
#[inline(never)]
pub fn rebuild_unary_rel_all<K: ReprU32 + Copy>(
    present: &[TimeStamp],
    live_keys: &[K],
    all: &mut Vec<(K, TimeStamp)>,
) -> TimeStamp {
    all.clear();
    all.reserve(live_keys.len());
    for &k in live_keys {
        all.push((k, present[k.into_u32() as usize]));
    }
    sort_by_ts(all);
    all.last().map_or(TimeStamp(0), |&(_, ts)| ts)
}

/// Retain rows in a `HashMapRel` matching `keep`, recording removals in `undo` (when `Some`),
/// clearing `new`, and rebuilding `all` and `last_modified`.
#[inline(never)]
pub fn retain_hashmap_rel_rows<Row, RowTs>(
    primary_set: &mut HashMap<Row, TimeStamp>,
    all: &mut Vec<RowTs>,
    new: &mut Vec<Row>,
    last_modified: &mut TimeStamp,
    mut undo: Option<&mut MapUndoLog<Row, TimeStamp>>,
    mut keep: impl FnMut(Row) -> bool,
    with_ts: impl Fn(Row, TimeStamp) -> RowTs,
) where
    Row: Copy + Eq + Hash,
    RowTs: TimestampedRow,
{
    primary_set.retain(|&row, &mut ts| {
        if keep(row) {
            true
        } else {
            if let Some(u) = undo.as_deref_mut() {
                u.record(row, Some(ts));
            }
            false
        }
    });
    new.clear();
    *last_modified = rebuild_hashmap_rel_all(primary_set, all, with_ts);
}

/// Retain rows in a `UnaryRel` matching `keep`, recording removals in `undo` (when `Some`),
/// clearing `new`, and rebuilding `all` and `last_modified`.
#[inline(never)]
pub fn retain_unary_rel_rows<K: ReprU32 + Copy>(
    present: &mut [TimeStamp],
    live_keys: &mut Vec<K>,
    all: &mut Vec<(K, TimeStamp)>,
    new: &mut Vec<(K,)>,
    last_modified: &mut TimeStamp,
    mut undo: Option<&mut VecUndoLog<TimeStamp>>,
    mut keep: impl FnMut((K,)) -> bool,
) {
    live_keys.retain(|&k| {
        if keep((k,)) {
            true
        } else {
            let idx = k.into_u32() as usize;
            if let Some(u) = undo.as_deref_mut() {
                u.record(k.into_u32(), present[idx]);
            }
            present[idx] = TimeStamp(0);
            false
        }
    });
    new.clear();
    *last_modified = rebuild_unary_rel_all(present, live_keys, all);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sync_hashmap_rel_rows_add_keep_remove_and_undo() {
        let mut set: HashMap<(u32, u32), TimeStamp> = HashMap::default();
        let mut all: Vec<(u32, u32, TimeStamp)> = Vec::new();
        let mut new: Vec<(u32, u32)> = Vec::new();
        let mut last_mod = TimeStamp(0);

        // Initial insert at ts=1
        let changed = sync_hashmap_rel_rows(
            &mut set,
            &mut all,
            &mut new,
            &mut last_mod,
            vec![(2, 20), (1, 10)],
            TimeStamp(1),
            None,
            |(a, b), ts| (a, b, ts),
        );
        assert!(changed);
        assert_eq!(new, vec![(1, 10), (2, 20)]);
        assert_eq!(last_mod, TimeStamp(1));
        assert_eq!(all.len(), 2);

        // No-op sync at ts=2 returns false and preserves ts=1
        let changed = sync_hashmap_rel_rows(
            &mut set,
            &mut all,
            &mut new,
            &mut last_mod,
            vec![(1, 10), (2, 20)],
            TimeStamp(2),
            None,
            |(a, b), ts| (a, b, ts),
        );
        assert!(!changed);
        assert_eq!(new, Vec::new());
        assert_eq!(last_mod, TimeStamp(1));

        // Update with undo log: keep (1, 10), remove (2, 20), add (3, 30) at ts=3
        let mut undo = MapUndoLog::default();
        let undo_pos = undo.len();
        let changed = sync_hashmap_rel_rows(
            &mut set,
            &mut all,
            &mut new,
            &mut last_mod,
            vec![(1, 10), (3, 30)],
            TimeStamp(3),
            Some(&mut undo),
            |(a, b), ts| (a, b, ts),
        );
        assert!(changed);
        assert_eq!(new, vec![(3, 30)]);
        assert_eq!(set.get(&(1, 10)), Some(&TimeStamp(1)));
        assert_eq!(set.get(&(3, 30)), Some(&TimeStamp(3)));
        assert_eq!(set.get(&(2, 20)), None);
        assert_eq!(all, vec![(1, 10, TimeStamp(1)), (3, 30, TimeStamp(3))]);

        // Rollback restores original set
        undo.rollback_into(&mut set, undo_pos);
        assert_eq!(set.len(), 2);
        assert_eq!(set.get(&(1, 10)), Some(&TimeStamp(1)));
        assert_eq!(set.get(&(2, 20)), Some(&TimeStamp(1)));
        assert_eq!(set.get(&(3, 30)), None);
    }

    #[test]
    fn sync_unary_rel_rows_and_retain() {
        let mut present: Vec<TimeStamp> = Vec::new();
        let mut live_keys: Vec<u32> = Vec::new();
        let mut all: Vec<(u32, TimeStamp)> = Vec::new();
        let mut new: Vec<(u32,)> = Vec::new();
        let mut last_mod = TimeStamp(0);

        assert!(sync_unary_rel_rows(
            &mut present,
            &mut live_keys,
            &mut all,
            &mut new,
            &mut last_mod,
            vec![(3,), (1,), (3,)], // duplicate key handled safely
            TimeStamp(1),
            None,
        ));
        assert_eq!(new, vec![(1,), (3,)]);
        assert_eq!(live_keys.len(), 2);
        assert_eq!(present[1], TimeStamp(1));
        assert_eq!(present[3], TimeStamp(1));

        // Sync at ts=2 keeping 1, removing 3, adding 5
        let mut undo = VecUndoLog::default();
        let saved_len = present.len();
        let pos = undo.len();
        assert!(sync_unary_rel_rows(
            &mut present,
            &mut live_keys,
            &mut all,
            &mut new,
            &mut last_mod,
            vec![(1,), (5,)],
            TimeStamp(2),
            Some(&mut undo),
        ));
        assert_eq!(new, vec![(5,)]);
        assert_eq!(all, vec![(1, TimeStamp(1)), (5, TimeStamp(2))]);

        // Retain only key 5
        retain_unary_rel_rows(
            &mut present,
            &mut live_keys,
            &mut all,
            &mut new,
            &mut last_mod,
            Some(&mut undo),
            |(k,)| k == 5,
        );
        assert_eq!(all, vec![(5, TimeStamp(2))]);
        assert_eq!(present[1], TimeStamp(0));

        // Rollback restores original present vector
        undo.rollback_into(&mut present, pos, saved_len);
        assert_eq!(present[1], TimeStamp(1));
        assert_eq!(present[3], TimeStamp(1));
    }

    #[test]
    fn compact_rel_all_preserves_prefix_and_collects_removed() {
        let mut all = vec![
            (1_u32, TimeStamp(1)),
            (2, TimeStamp(2)),
            (3, TimeStamp(2)),
            (4, TimeStamp(3)),
        ];
        let removed = compact_rel_all(&mut all, TimeStamp(2), true, |(k, _)| k % 2 == 1);
        assert_eq!(all, vec![(1, TimeStamp(1)), (3, TimeStamp(2))]);
        assert_eq!(removed, vec![(2, TimeStamp(2)), (4, TimeStamp(3))]);
    }
}
