//! Per-sort incremental best-enode tracking state and optional checkpoint undo log.
//!
//! Consolidates the ~15 per-sort fields previously stamped out directly on generated `Theory`
//! structs into [`BestEnodeState`] and (only when checkpoints are enabled) [`BestEnodeUndo`].

#![allow(clippy::module_name_repetitions)]

use crate::{HashMap, TimeStamp, VecUndoLog};
use std::collections::VecDeque;

/// Full per-e-class best-enode record: `(cost, last_changed_timestamp, eclass_val, enode)`.
pub type BestEntry<T, E> = (u64, TimeStamp, T, E);

/// Per-sort best-enode table and reusable propagation scratch buffers.
///
/// `T` is the sort's e-class value type (e.g., `Expr` or `Applied<ExprId>`), `E` is the sort's
/// e-node enum, and `Raw` is the raw `u32`-backed e-class ID type (defaulting to `T` for
/// non-slotted sorts).
#[derive(Clone, Debug)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(
    feature = "serde",
    serde(bound(
        serialize = "T: serde::Serialize, E: serde::Serialize",
        deserialize = "T: serde::Deserialize<'de>, E: serde::Deserialize<'de>"
    ))
)]
pub struct BestEnodeState<T, E, Raw = T> {
    pub best: Vec<Option<BestEntry<T, E>>>,
    pub track: bool,
    pub paused: bool,
    #[cfg_attr(feature = "serde", serde(skip))]
    pub needs_sync: bool,
    pub prev_ts: TimeStamp,
    pub uproot_cursor: usize,
    #[cfg_attr(feature = "serde", serde(skip))]
    pub analysis_dirty: Vec<Raw>,
    #[cfg_attr(feature = "serde", serde(skip))]
    pub dirty_roots: Vec<u32>,
    #[cfg_attr(feature = "serde", serde(skip))]
    pub touched_old: HashMap<u32, Option<(TimeStamp, T, E)>>,
    #[cfg_attr(feature = "serde", serde(skip))]
    pub invalidated: Vec<u32>,
    #[cfg_attr(feature = "serde", serde(skip))]
    pub child_buf: Vec<Raw>,
    #[cfg_attr(feature = "serde", serde(skip))]
    pub wl_gen: Vec<u32>,
    #[cfg_attr(feature = "serde", serde(skip))]
    pub gen_tag: u32,
    #[cfg_attr(feature = "serde", serde(skip))]
    pub worklist: VecDeque<u32>,
    #[cfg_attr(feature = "serde", serde(skip))]
    pub uproot_roots: Vec<u32>,
}

impl<T, E, Raw> Default for BestEnodeState<T, E, Raw> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<T, E, Raw> BestEnodeState<T, E, Raw> {
    /// Construct a fresh best-enode state with tracking enabled (`track = true`).
    #[inline]
    #[must_use]
    pub fn new() -> Self {
        Self {
            best: Vec::new(),
            track: true,
            paused: false,
            needs_sync: false,
            prev_ts: TimeStamp(0),
            uproot_cursor: 0,
            analysis_dirty: Vec::new(),
            dirty_roots: Vec::new(),
            touched_old: HashMap::default(),
            invalidated: Vec::new(),
            child_buf: Vec::new(),
            wl_gen: Vec::new(),
            gen_tag: 0,
            worklist: VecDeque::new(),
            uproot_roots: Vec::new(),
        }
    }

    /// Look up `(cost, val, enode)` for `root_idx`, stripping the internal change timestamp.
    #[inline]
    #[must_use]
    pub fn get(&self, root_idx: usize) -> Option<(u64, T, E)>
    where
        T: Copy,
        E: Copy,
    {
        self.best
            .get(root_idx)
            .copied()
            .flatten()
            .map(|(c, _, v, n)| (c, v, n))
    }

    /// Look up the full `(cost, timestamp, val, enode)` entry for `root_idx`.
    #[inline]
    #[must_use]
    pub fn get_full(&self, root_idx: usize) -> Option<BestEntry<T, E>>
    where
        T: Copy,
        E: Copy,
    {
        self.best.get(root_idx).copied().flatten()
    }

    /// Grow `best` to at least `uf_len` slots, filling new entries with `None`.
    #[inline]
    pub fn ensure_len(&mut self, uf_len: usize)
    where
        T: Clone,
        E: Clone,
    {
        if self.best.len() < uf_len {
            self.best.resize(uf_len, None);
        }
    }

    /// Record a root index as dirty for the next propagation pass.
    #[inline]
    pub fn mark_dirty(&mut self, root_idx: u32) {
        self.dirty_roots.push(root_idx);
    }

    /// Advance the worklist generation tag (handling `u32` wraparound) and ensure `wl_gen`
    /// covers `uf_len` slots. Returns the active generation tag.
    #[inline]
    pub fn begin_worklist(&mut self, uf_len: usize) -> u32 {
        self.gen_tag = self.gen_tag.wrapping_add(1);
        if self.gen_tag == 0 {
            self.wl_gen.fill(0);
            self.gen_tag = 1;
        }
        if self.wl_gen.len() < uf_len {
            self.wl_gen.resize(uf_len, 0);
        }
        self.worklist.clear();
        self.gen_tag
    }

    /// Push `root_idx` onto the BFS worklist if it is not already queued in the current generation.
    #[inline]
    pub fn enqueue(&mut self, root_idx: u32) {
        if self.gen_tag == 0 {
            self.gen_tag = 1;
        }
        let idx = root_idx as usize;
        if idx >= self.wl_gen.len() {
            self.wl_gen.resize(idx + 1, 0);
        }
        if self.wl_gen[idx] != self.gen_tag {
            self.wl_gen[idx] = self.gen_tag;
            self.worklist.push_back(root_idx);
        }
    }

    /// Pop the next root index from the BFS worklist and clear its in-queue marker.
    #[inline]
    pub fn pop_work(&mut self) -> Option<u32> {
        let r = self.worklist.pop_front()?;
        if let Some(slot) = self.wl_gen.get_mut(r as usize) {
            *slot = 0;
        }
        Some(r)
    }

    /// Enable or disable incremental best-enode tracking.
    ///
    /// Returns `true` if tracking transitioned from disabled to enabled (requiring a full resync
    /// and clearing of any companion direct-query logs).
    #[inline]
    pub fn set_track(&mut self, enabled: bool) -> bool {
        let reenabled = !self.track && enabled;
        if reenabled {
            self.prev_ts = TimeStamp(0);
            self.uproot_cursor = 0;
            self.best.clear();
            self.needs_sync = true;
        }
        self.track = enabled;
        reenabled
    }

    /// Temporarily pause best-enode propagation without discarding existing `best` entries.
    #[inline]
    pub fn pause(&mut self) {
        self.paused = true;
    }

    /// Resume best-enode propagation, scheduling a catch-up sync if currently paused.
    #[inline]
    pub fn resume(&mut self) {
        if self.paused {
            self.paused = false;
            self.needs_sync = true;
        }
    }

    /// Clear all cached best-enode entries and scratch buffers while preserving `self.track`
    /// and retaining heap capacities.
    pub fn clear(&mut self) {
        self.best.clear();
        self.paused = false;
        self.needs_sync = false;
        self.prev_ts = TimeStamp(0);
        self.uproot_cursor = 0;
        self.analysis_dirty.clear();
        self.dirty_roots.clear();
        self.touched_old.clear();
        self.invalidated.clear();
        self.child_buf.clear();
        self.wl_gen.clear();
        self.gen_tag = 0;
        self.worklist.clear();
        self.uproot_roots.clear();
    }

    /// Clear all cached state and release backing heap allocations while preserving `self.track`.
    pub fn release(&mut self) {
        self.best = Vec::new();
        self.paused = false;
        self.needs_sync = false;
        self.prev_ts = TimeStamp(0);
        self.uproot_cursor = 0;
        self.analysis_dirty = Vec::new();
        self.dirty_roots = Vec::new();
        self.touched_old = HashMap::default();
        self.invalidated = Vec::new();
        self.child_buf = Vec::new();
        self.wl_gen = Vec::new();
        self.gen_tag = 0;
        self.worklist = VecDeque::new();
        self.uproot_roots = Vec::new();
    }
}

/// Checkpoint frame captured by [`BestEnodeUndo::checkpoint`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct BestEnodeCheckpointFrame {
    pub best_len: usize,
    pub prev_ts: TimeStamp,
    pub uproot_cursor: usize,
    pub undo_pos: usize,
}

/// Separate checkpoint/rollback undo log for [`BestEnodeState`].
///
/// Kept out of [`BestEnodeState`] so theories with `checkpoints` disabled pay zero memory cost.
#[derive(Debug)]
pub struct BestEnodeUndo<T, E> {
    pub log: VecUndoLog<Option<BestEntry<T, E>>>,
    pub frames: Vec<BestEnodeCheckpointFrame>,
}

impl<T, E> Default for BestEnodeUndo<T, E> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<T, E> Clone for BestEnodeUndo<T, E> {
    #[inline]
    fn clone(&self) -> Self {
        Self::new()
    }
}

impl<T, E> BestEnodeUndo<T, E> {
    /// Construct an empty undo log with no active checkpoint frames.
    #[inline]
    #[must_use]
    pub fn new() -> Self {
        Self {
            log: VecUndoLog::default(),
            frames: Vec::new(),
        }
    }

    /// Returns `true` if at least one checkpoint frame is currently open.
    #[inline]
    #[must_use]
    pub fn is_active(&self) -> bool {
        !self.frames.is_empty()
    }

    /// Record the previous value of `state.best[idx]` when a checkpoint is active.
    #[inline]
    pub fn record(&mut self, idx: u32, old: Option<BestEntry<T, E>>) {
        if !self.frames.is_empty() {
            self.log.record(idx, old);
        }
    }

    /// Push a new checkpoint frame capturing `state`'s current length and cursors.
    #[inline]
    pub fn checkpoint<Raw>(&mut self, state: &BestEnodeState<T, E, Raw>) {
        self.frames.push(BestEnodeCheckpointFrame {
            best_len: state.best.len(),
            prev_ts: state.prev_ts,
            uproot_cursor: state.uproot_cursor,
            undo_pos: self.log.len(),
        });
    }

    /// Commit the most recent checkpoint frame, clearing the undo log if no frames remain.
    #[inline]
    pub fn commit_checkpoint(&mut self) {
        self.frames.pop();
        if self.frames.is_empty() {
            self.log.clear();
        }
    }

    /// Roll back `state` to the most recent checkpoint frame. Returns `false` if no frame exists.
    #[cold]
    #[inline(never)]
    pub fn rollback<Raw>(&mut self, state: &mut BestEnodeState<T, E, Raw>) -> bool {
        let Some(frame) = self.frames.pop() else {
            return false;
        };
        self.log
            .rollback_into(&mut state.best, frame.undo_pos, frame.best_len);
        state.prev_ts = frame.prev_ts;
        state.uproot_cursor = frame.uproot_cursor;
        state.analysis_dirty.clear();
        true
    }

    /// Clear all undo entries and checkpoint frames.
    #[inline]
    pub fn clear(&mut self) {
        self.log.clear();
        self.frames.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn worklist_dedup_and_generation_wrap() {
        let mut st: BestEnodeState<u32, u32> = BestEnodeState::new();
        assert!(st.track);
        assert!(!st.paused);

        let tag = st.begin_worklist(8);
        assert_eq!(tag, 1);
        st.enqueue(3);
        st.enqueue(3); // deduplicated
        st.enqueue(1);
        assert_eq!(st.pop_work(), Some(3));
        // Re-enqueue after pop is allowed
        st.enqueue(3);
        assert_eq!(st.pop_work(), Some(1));
        assert_eq!(st.pop_work(), Some(3));
        assert_eq!(st.pop_work(), None);

        // Generation wraparound resets wl_gen cleanly
        st.gen_tag = u32::MAX;
        let next_tag = st.begin_worklist(4);
        assert_eq!(next_tag, 1);
        assert!(st.wl_gen.iter().all(|&g| g == 0));
    }

    #[test]
    fn track_pause_resume_and_clear() {
        let mut st: BestEnodeState<u32, u32> = BestEnodeState::new();
        st.ensure_len(4);
        st.best[1] = Some((10, TimeStamp(2), 1, 99));
        assert_eq!(st.get(1), Some((10, 1, 99)));
        assert_eq!(st.get_full(1), Some((10, TimeStamp(2), 1, 99)));

        st.pause();
        assert!(st.paused);
        st.resume();
        assert!(!st.paused);
        assert!(st.needs_sync);

        // Disabling then re-enabling clears best and sets needs_sync
        assert!(!st.set_track(false));
        assert!(!st.track);
        st.needs_sync = false;
        assert!(st.set_track(true));
        assert!(st.track);
        assert_eq!(st.best.len(), 0);
        assert!(st.needs_sync);

        st.ensure_len(2);
        st.clear();
        assert_eq!(st.best.len(), 0);
        assert!(st.track); // clear preserves track
        st.release();
        assert_eq!(st.best.capacity(), 0);
    }

    #[test]
    fn undo_checkpoint_commit_and_rollback() {
        let mut st: BestEnodeState<u32, u32> = BestEnodeState::new();
        let mut undo: BestEnodeUndo<u32, u32> = BestEnodeUndo::new();

        st.ensure_len(2);
        st.best[0] = Some((5, TimeStamp(1), 0, 10));
        st.prev_ts = TimeStamp(1);
        st.uproot_cursor = 2;

        // Checkpoint 1
        undo.checkpoint(&st);
        assert!(undo.is_active());
        undo.record(0, st.best[0]);
        st.best[0] = Some((3, TimeStamp(2), 0, 20));
        st.ensure_len(4);
        st.best[3] = Some((7, TimeStamp(2), 3, 30));
        st.prev_ts = TimeStamp(2);
        st.uproot_cursor = 5;

        // Nested Checkpoint 2
        undo.checkpoint(&st);
        undo.record(0, st.best[0]);
        st.best[0] = None;
        st.prev_ts = TimeStamp(3);

        // Rollback Checkpoint 2
        assert!(undo.rollback(&mut st));
        assert_eq!(st.best.len(), 4);
        assert_eq!(st.get(0), Some((3, 0, 20)));
        assert_eq!(st.get(3), Some((7, 3, 30)));
        assert_eq!(st.prev_ts, TimeStamp(2));
        assert_eq!(st.uproot_cursor, 5);

        // Rollback Checkpoint 1
        assert!(undo.rollback(&mut st));
        assert_eq!(st.best.len(), 2);
        assert_eq!(st.get(0), Some((5, 0, 10)));
        assert_eq!(st.prev_ts, TimeStamp(1));
        assert_eq!(st.uproot_cursor, 2);
        assert!(!undo.rollback(&mut st));

        // Commit clears log when stack empties
        undo.checkpoint(&st);
        undo.record(0, st.best[0]);
        st.best[0] = Some((1, TimeStamp(4), 0, 40));
        undo.commit_checkpoint();
        assert!(!undo.is_active());
        assert!(undo.log.is_empty());
        assert_eq!(st.get(0), Some((1, 0, 40)));
    }
}
