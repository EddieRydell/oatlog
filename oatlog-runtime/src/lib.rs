//! Minimal, WASM-clean runtime library used by AOT-compiled `oatlog` theories.
#![allow(unsafe_code)]

pub mod containers;
pub mod explain;
mod generic;
mod global_vars;
mod index;
mod row;
pub mod slotted;
pub mod table_undo;
mod uf;

pub use crate::{
    containers::{MapArena, MapCanonOp, MapCanonOut, SetArena, VecArena},
    explain::{ExplainForest, Explanation, ProofStep, ProofStepReason, RawReason, TaggedId},
    generic::{EclassProvider, EclassRepr, RelationElement, ReprU32},
    global_vars::GlobalVars,
    index::dedup_suffix,
    row::{
        IndexRow, RadixRowKey, RadixSortable, SimdRow,
        mk_rowsort::{
            RowSort0001, RowSort001, RowSort01, RowSort1, RowSort0010, RowSort010, RowSort10,
            RowSort0011, RowSort011, RowSort11, RowSort0100, RowSort100, RowSort0101, RowSort101,
            RowSort0110, RowSort110, RowSort0111, RowSort111, RowSort1000, RowSort1001,
            RowSort1010, RowSort1011, RowSort1100, RowSort1101, RowSort1110, RowSort1111,
        },
        sort_rows,
    },
    slotted::{
        Applied, MatchedExtras, Slot, SlotExtras, SlotMapArena, SlotMapId, SlotNormalizer,
        SlottedUnionFind, TransportMaps, match_transport_slot, transport_applied, transport_slot,
    },
    table_undo::{
        MapUndoLog, TableSnapshots, TimestampedRow, VecUndoLog, iter_since_rows, restore_new_at_ts,
        restore_new_at_ts_row, rollback_all_log, rollback_all_log_ts, sort_by_ts,
    },
    uf::UnionFind,
};
pub use hashbrown::hash_map::Entry as HashMapEntry;
#[cfg(feature = "serde")]
pub use serde;
pub use std::{
    cmp::Ordering,
    convert::Infallible,
    hash::Hash,
    iter::once,
    mem::{swap, take},
};
pub use voracious_radix_sort::{RadixSort, Radixable};

use std::{
    fmt::Debug,
    hash::{BuildHasher, Hasher},
};

/// Whether expensive internal relation consistency assertions run during `update_finalize`.
pub const DEBUG_INVARIANTS: bool = cfg!(feature = "debug-invariants");

/// Whether generated theories record per-ruleset step/canonicalize counters.
pub const STATS_ENABLED: bool = cfg!(feature = "stats");

/// Fast, deterministic non-cryptographic hasher (FxHash) with zero `getrandom` dependency.
#[derive(Copy, Clone, Debug, Default)]
pub struct FxHasher {
    hash: u64,
}

const FX_K: u64 = 0x517cc1b727220a95;

impl FxHasher {
    #[inline(always)]
    fn add_to_hash(&mut self, i: u64) {
        self.hash = self.hash.rotate_left(5).bitxor(i).wrapping_mul(FX_K);
    }
}

trait BitXorExt {
    fn bitxor(self, rhs: Self) -> Self;
}
impl BitXorExt for u64 {
    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self {
        self ^ rhs
    }
}

impl Hasher for FxHasher {
    #[inline(always)]
    fn finish(&self) -> u64 {
        self.hash
    }
    #[inline]
    fn write(&mut self, mut bytes: &[u8]) {
        while bytes.len() >= 8 {
            let chunk = u64::from_ne_bytes([
                bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
            ]);
            self.add_to_hash(chunk);
            bytes = &bytes[8..];
        }
        if bytes.len() >= 4 {
            let chunk = u32::from_ne_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
            self.add_to_hash(u64::from(chunk));
            bytes = &bytes[4..];
        }
        if bytes.len() >= 2 {
            let chunk = u16::from_ne_bytes([bytes[0], bytes[1]]);
            self.add_to_hash(u64::from(chunk));
            bytes = &bytes[2..];
        }
        if let Some(&b) = bytes.first() {
            self.add_to_hash(u64::from(b));
        }
    }
    #[inline(always)]
    fn write_u8(&mut self, i: u8) {
        self.add_to_hash(u64::from(i));
    }
    #[inline(always)]
    fn write_u16(&mut self, i: u16) {
        self.add_to_hash(u64::from(i));
    }
    #[inline(always)]
    fn write_u32(&mut self, i: u32) {
        self.add_to_hash(u64::from(i));
    }
    #[inline(always)]
    fn write_u64(&mut self, i: u64) {
        self.add_to_hash(i);
    }
    #[inline(always)]
    fn write_usize(&mut self, i: usize) {
        self.add_to_hash(i as u64);
    }
}

/// Deterministic `BuildHasher` constructing [`FxHasher`].
#[derive(Copy, Clone, Debug, Default)]
pub struct FxBuildHasher;

impl BuildHasher for FxBuildHasher {
    type Hasher = FxHasher;
    #[inline(always)]
    fn build_hasher(&self) -> FxHasher {
        FxHasher { hash: 0 }
    }
}

pub type HashMap<K, V> = hashbrown::HashMap<K, V, FxBuildHasher>;
pub type HashSet<K> = hashbrown::HashSet<K, FxBuildHasher>;

/// Serialize/deserialize a [`HashMap<K, V>`] as a sequence of `(K, V)` pairs
/// so formats that restrict map keys (such as JSON) work with tuple keys.
#[cfg(feature = "serde")]
pub mod serde_map {
    use crate::HashMap;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use std::hash::Hash;

    pub fn serialize<S, K, V>(map: &HashMap<K, V>, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
        K: Serialize,
        V: Serialize,
    {
        let entries: Vec<(&K, &V)> = map.iter().collect();
        entries.serialize(serializer)
    }

    pub fn deserialize<'de, D, K, V>(deserializer: D) -> Result<HashMap<K, V>, D::Error>
    where
        D: Deserializer<'de>,
        K: Deserialize<'de> + Eq + Hash,
        V: Deserialize<'de>,
    {
        let entries = Vec::<(K, V)>::deserialize(deserializer)?;
        Ok(entries.into_iter().collect())
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct OrdF64(pub f64);
impl Eq for OrdF64 {}
impl PartialOrd for OrdF64 {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(std::cmp::Ord::cmp(self, other))
    }
}
impl Ord for OrdF64 {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.total_cmp(&other.0)
    }
}
impl Hash for OrdF64 {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.to_bits().hash(state);
    }
}
impl std::fmt::Display for OrdF64 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        <f64 as std::fmt::Display>::fmt(&self.0, f)
    }
}

impl RelationElement for OrdF64 {
    const MIN_ID: Self = OrdF64(f64::MIN);

    const MAX_ID: Self = OrdF64(f64::MAX);
}

#[inline]
pub fn retain_hashmap<Key: Hash + Copy, Val: Copy, Row: Copy>(
    map: &mut HashMap<Key, Val>,
    out: &mut Vec<Row>,
    pack_key_val: impl Fn(Key, Val) -> Row,
    mut row_is_root: impl FnMut(Row) -> bool,
) {
    map.retain(|&key, &mut val| {
        let row = pack_key_val(key, val);
        if row_is_root(row) {
            true
        } else {
            out.push(row);
            false
        }
    });
}

/// Append-only chained hash multi-map (`Key -> [Value]`), supporting `O(1)` incremental
/// appends (`push` / `extend_rows`) without cloning or sorting.
#[derive(Clone, Debug, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(
    feature = "serde",
    serde(bound(
        serialize = "Key: serde::Serialize, Value: serde::Serialize",
        deserialize = "Key: serde::Deserialize<'de> + Eq + Hash, Value: serde::Deserialize<'de>"
    ))
)]
pub struct IndexedSortedList<Key, Value> {
    #[cfg_attr(feature = "serde", serde(with = "serde_map"))]
    map: HashMap<Key, u32>,
    entries: Vec<(Value, u32)>,
    #[cfg_attr(feature = "serde", serde(default))]
    dead: usize,
    #[cfg_attr(feature = "serde", serde(skip))]
    checkpoints: Vec<(usize, usize)>,
    #[cfg_attr(feature = "serde", serde(skip))]
    undo_push: Vec<(Key, u32)>,
}
impl<Key: Copy + Ord + Hash, Value: Copy + Ord> IndexedSortedList<Key, Value> {
    #[inline]
    pub fn clear(&mut self) {
        self.map.clear();
        self.entries.clear();
        self.dead = 0;
        self.checkpoints.clear();
        self.undo_push.clear();
    }

    /// Clear all entries and release backing heap allocations.
    #[inline]
    pub fn release(&mut self) {
        self.map = HashMap::default();
        self.entries = Vec::new();
        self.dead = 0;
        self.checkpoints.clear();
        self.undo_push.clear();
    }

    /// Push a lightweight `O(1)` checkpoint (for append-only lists where `remove` is not called).
    #[inline]
    pub fn checkpoint(&mut self) {
        self.checkpoints
            .push((self.entries.len(), self.undo_push.len()));
    }

    /// Discard the most recent checkpoint, keeping all pushed entries.
    #[inline]
    pub fn commit_checkpoint(&mut self) {
        self.checkpoints.pop();
        if self.checkpoints.is_empty() {
            self.undo_push.clear();
        }
    }

    /// Roll back all `push`es performed since the most recent checkpoint in `O(Δ)` time.
    #[inline]
    pub fn rollback(&mut self) {
        let Some((saved_entries_len, saved_undo_pos)) = self.checkpoints.pop() else {
            return;
        };
        for (key, prev) in self.undo_push.drain(saved_undo_pos..).rev() {
            if prev == u32::MAX {
                self.map.remove(&key);
            } else {
                self.map.insert(key, prev);
            }
        }
        self.entries.truncate(saved_entries_len);
    }

    /// Append a single `(key, value)` entry in `O(1)` amortized time.
    #[inline]
    pub fn push(&mut self, key: Key, value: Value) {
        #[allow(
            clippy::cast_possible_truncation,
            reason = "we OOM before exhausting u32 ids"
        )]
        let idx = self.entries.len() as u32;
        let prev = match self.map.entry(key) {
            HashMapEntry::Occupied(mut e) => std::mem::replace(e.get_mut(), idx),
            HashMapEntry::Vacant(e) => {
                e.insert(idx);
                u32::MAX
            }
        };
        if !self.checkpoints.is_empty() {
            self.undo_push.push((key, prev));
        }
        self.entries.push((value, prev));
    }

    /// Unlink a single `(key, value)` entry from `key`'s chain. Returns `true` if found.
    #[inline]
    pub fn remove(&mut self, key: Key, value: Value) -> bool {
        let Some(&head) = self.map.get(&key) else {
            return false;
        };
        let mut prev = u32::MAX;
        let mut cur = head;
        while cur != u32::MAX {
            // SAFETY: every index in `map` and `entries` is `< entries.len()`.
            let (v, next) = unsafe { *self.entries.get_unchecked(cur as usize) };
            if v == value {
                if prev == u32::MAX {
                    if next == u32::MAX {
                        self.map.remove(&key);
                    } else {
                        self.map.insert(key, next);
                    }
                } else {
                    // SAFETY: `prev < entries.len()`.
                    unsafe {
                        self.entries.get_unchecked_mut(prev as usize).1 = next;
                    }
                }
                self.dead += 1;
                return true;
            }
            prev = cur;
            cur = next;
        }
        false
    }

    /// True if tombstoned slots dominate `entries` and a full rebuild is worthwhile.
    #[inline]
    #[must_use]
    pub fn needs_compact(&self) -> bool {
        self.dead > 64 && self.dead.saturating_mul(2) > self.entries.len()
    }

    /// Incrementally append all rows from `rows` without clearing existing entries.
    #[inline]
    pub fn extend_rows<Row: Copy>(
        &mut self,
        rows: &[Row],
        extract_key: impl Fn(Row) -> Key,
        extract_value: impl Fn(Row) -> Value,
    ) {
        if rows.is_empty() {
            return;
        }
        self.entries.reserve(rows.len());
        for &row in rows {
            self.push(extract_key(row), extract_value(row));
        }
    }

    /// Reconstruct from `all_rows` in a single `O(n)` pass (sorting is not required).
    pub fn reconstruct<Row: Copy>(
        &mut self,
        all_rows: &mut [Row],
        extract_key: impl Fn(Row) -> Key,
        extract_value: impl Fn(Row) -> Value,
    ) {
        self.clear();
        self.extend_rows(all_rows, extract_key, extract_value);
    }
    pub fn iter_key_value(&self) -> impl Iterator<Item = (Key, Value)> + '_ {
        self.map.iter().flat_map(move |(&key, &head)| {
            let mut cur = head;
            std::iter::from_fn(move || {
                if cur == u32::MAX {
                    return None;
                }
                // SAFETY: every index inserted into `map` and `entries` is `< entries.len()`.
                let (value, next) = unsafe { *self.entries.get_unchecked(cur as usize) };
                cur = next;
                Some((key, value))
            })
        })
    }
    #[inline]
    pub fn iter(&self, key: Key) -> impl Iterator<Item = Value> + '_ {
        let mut cur = self.map.get(&key).copied().unwrap_or(u32::MAX);
        std::iter::from_fn(move || {
            if cur == u32::MAX {
                return None;
            }
            // SAFETY: every index inserted into `map` and `entries` is `< entries.len()`.
            let (value, next) = unsafe { *self.entries.get_unchecked(cur as usize) };
            cur = next;
            Some(value)
        })
    }
    #[must_use]
    pub fn contains_key(&self, key: &Key) -> bool {
        self.map.contains_key(key)
    }
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len().saturating_sub(self.dead)
    }
    #[must_use]
    pub fn entries_len(&self) -> usize {
        self.entries.len()
    }
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }
}

pub trait Relation {
    type Row;
    type Unification;
    type Context;
    type Enode;
    type Eclass;

    const COST: u32;

    fn new() -> Self;
    fn clear(&mut self);
    /// Clear all rows and release backing heap allocations.
    fn release(&mut self) {
        self.clear();
    }
    fn has_new(&self) -> bool;
    fn last_modified(&self) -> TimeStamp;
    fn clear_new(&mut self);
    fn iter_new(&self) -> impl '_ + Iterator<Item = Self::Row>;
    fn iter_all(&self) -> impl '_ + Iterator<Item = Self::Row>;
    fn iter_since(
        &self,
        since: TimeStamp,
        latest_timestamp: TimeStamp,
    ) -> impl '_ + Iterator<Item = Self::Row>;
    fn len(&self) -> usize;
    fn update_begin(
        &mut self,
        insertions: &[Self::Row],
        uf: &mut Self::Unification,
        ctx: &mut Self::Context,
        latest_timestamp: TimeStamp,
    );
    fn update(
        &mut self,
        insertions: &mut Vec<Self::Row>,
        uf: &mut Self::Unification,
        ctx: &mut Self::Context,
        latest_timestamp: TimeStamp,
    ) -> bool;
    fn update_finalize(
        &mut self,
        insertions: &mut Vec<Self::Row>,
        uf: &mut Self::Unification,
        ctx: &mut Self::Context,
        latest_timestamp: TimeStamp,
    );

    fn is_empty(&self) -> bool {
        self.len() == 0
    }
    fn deferred_update(&mut self) {}

    fn serialize(&self, _out: &mut Vec<(Self::Enode, Self::Eclass)>) {}
}

relation_element_wrapper_ty!(
    #[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
    IString
);
relation_element_wrapper_ty!(
    #[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
    TimeStamp
);

/// String interner shared between compile-time literals and runtime string operations.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct StringIntern {
    to_id: std::collections::BTreeMap<String, IString>,
    to_string: Vec<String>,
}
impl StringIntern {
    #[inline]
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }
    #[inline]
    pub fn intern(&mut self, s: String) -> IString {
        if let Some(&id) = self.to_id.get(&s) {
            return id;
        }
        let next_id = IString(u32::try_from(self.to_string.len()).unwrap());
        self.to_string.push(s.clone());
        self.to_id.insert(s, next_id);
        next_id
    }
    #[inline]
    pub fn intern_str(&mut self, s: &str) -> IString {
        if let Some(&id) = self.to_id.get(s) {
            return id;
        }
        let next_id = IString(u32::try_from(self.to_string.len()).unwrap());
        let owned = s.to_owned();
        self.to_string.push(owned.clone());
        self.to_id.insert(owned, next_id);
        next_id
    }
    #[must_use]
    pub fn lookup(&self, i: IString) -> &str {
        &self.to_string[i.0 as usize]
    }
    #[must_use]
    pub fn try_lookup(&self, i: IString) -> Option<&str> {
        self.to_string.get(i.0 as usize).map(String::as_str)
    }
    pub fn iter_strings(&self) -> impl Iterator<Item = &str> {
        self.to_string.iter().map(String::as_str)
    }
    #[must_use]
    pub fn len(&self) -> usize {
        self.to_string.len()
    }
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.to_string.is_empty()
    }
    pub fn clear(&mut self) {
        self.to_id.clear();
        self.to_string.clear();
    }
    #[inline]
    #[must_use]
    pub fn checkpoint(&self) -> usize {
        self.to_string.len()
    }
    #[inline]
    pub fn rollback(&mut self, saved_len: usize) {
        while self.to_string.len() > saved_len {
            if let Some(s) = self.to_string.pop() {
                self.to_id.remove(&s);
            }
        }
    }
}

/// Fast flat `Vec`-indexed Bellman-Ford bottom-up extractor for any `EclassRepr` sort.
///
/// `enode_cost` receives `(eclass, enode, &current_best_costs)` and returns `Some(cost)` if all
/// required children already have a known cost in `current_best_costs` (or `None` otherwise).
/// Ties are broken by `(cost, enode)` using `Ord`.
pub fn extract_bellman_ford<E, N, C>(
    num_eclasses: usize,
    enodes: &[(N, E)],
    mut enode_cost: impl FnMut(E, N, &[Option<C>]) -> Option<C>,
) -> Vec<Option<(C, N)>>
where
    E: EclassRepr,
    N: Copy + Ord,
    C: Copy + Ord,
{
    let mut costs: Vec<Option<C>> = vec![None; num_eclasses];
    let mut best: Vec<Option<(C, N)>> = vec![None; num_eclasses];
    loop {
        let mut changed = false;
        for &(node, eclass) in enodes {
            let Some(cost) = enode_cost(eclass, node, &costs) else {
                continue;
            };
            let idx = eclass.inner() as usize;
            let better = match best[idx] {
                None => true,
                Some((cur_cost, cur_node)) => (cost, node) < (cur_cost, cur_node),
            };
            if better {
                costs[idx] = Some(cost);
                best[idx] = Some((cost, node));
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    best
}

pub trait EnodeInputs<Eclass> {
    fn inputs(self) -> Vec<Eclass>;
}

pub trait EnodeDefaultCost {
    fn default_cost(self) -> Option<u64>;
}

pub trait EclassMapExtract<Enode, ExtractExpr>: Sized {
    fn map_extract(self, extract: impl Fn(Self) -> Option<Enode> + Copy) -> Option<ExtractExpr>;
}

/// Pluggable cost function for bottom-up e-graph extraction.
pub trait CostFunction<Enode, Eclass> {
    type Cost: Ord + Clone;

    /// Compute the cost of `enode` given the already-computed costs of its child e-classes.
    /// Returning `None` marks `enode` as unextractable under this cost model.
    fn cost(
        &mut self,
        enode: Enode,
        child_cost: impl Fn(Eclass) -> Self::Cost,
    ) -> Option<Self::Cost>;
}

/// Default cost model honoring `:cost` and `:unextractable` constructor annotations.
#[derive(Copy, Clone, Debug, Default)]
pub struct DefaultCost;

impl<Enode: EnodeInputs<Eclass> + EnodeDefaultCost + Copy, Eclass: Copy> CostFunction<Enode, Eclass>
    for DefaultCost
{
    type Cost = u64;

    fn cost(
        &mut self,
        enode: Enode,
        child_cost: impl Fn(Eclass) -> Self::Cost,
    ) -> Option<Self::Cost> {
        let mut total = enode.default_cost()?;
        for child in enode.inputs() {
            total = total.saturating_add(child_cost(child));
        }
        Some(total)
    }
}

/// A single node in an [`ExtractedDag`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct DagNode<Enode> {
    pub enode: Enode,
    /// Indices into [`ExtractedDag::nodes`] for each symbolic child e-class of `enode` (in order).
    pub children: Vec<usize>,
}

/// Deduplicated DAG representation of one or more extracted e-classes.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct ExtractedDag<Enode> {
    pub nodes: Vec<DagNode<Enode>>,
    pub roots: Vec<usize>,
}

impl<Enode> ExtractedDag<Enode> {
    #[must_use]
    pub fn root(&self) -> usize {
        self.roots[0]
    }
    #[must_use]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }
}

/// Compute optimal bottom-up costs and chosen e-node for every reachable e-class using a
/// priority-queue (Dijkstra-style) pass in `O((E + N) log V)` time.
pub fn extract_costs_with<
    Enode: EnodeInputs<Eclass> + Copy + Clone + Hash + Eq + Debug + Ord,
    Eclass: Copy + Clone + Hash + Eq + Debug + Ord,
    C: CostFunction<Enode, Eclass>,
>(
    enode_to_eclass: impl Iterator<Item = (Enode, Eclass)>,
    cost_fn: &mut C,
) -> std::collections::BTreeMap<Eclass, (C::Cost, Enode)> {
    use std::cmp::Reverse;
    use std::collections::{BTreeMap, BinaryHeap};

    let mut eclass_to_id: BTreeMap<Eclass, usize> = BTreeMap::new();
    let mut id_to_eclass: Vec<Eclass> = Vec::new();
    let mut get_ec_id = |ec: Eclass| -> usize {
        *eclass_to_id.entry(ec).or_insert_with(|| {
            let id = id_to_eclass.len();
            id_to_eclass.push(ec);
            id
        })
    };

    let mut enodes: Vec<(Enode, usize, Vec<usize>)> = Vec::new();
    for (enode, ec) in enode_to_eclass {
        let ec_id = get_ec_id(ec);
        let inputs: Vec<usize> = enode.inputs().into_iter().map(&mut get_ec_id).collect();
        enodes.push((enode, ec_id, inputs));
    }
    // Sort enodes deterministically so tie-breaking is reproducible.
    enodes.sort_by_key(|&(enode, ec_id, _)| (ec_id, enode));
    enodes.dedup_by_key(|(enode, ec_id, _)| (*ec_id, *enode));

    let num_eclasses = id_to_eclass.len();
    let num_enodes = enodes.len();
    let mut eclass_readers: Vec<Vec<usize>> = vec![Vec::new(); num_eclasses];
    let mut enode_unready: Vec<usize> = vec![0; num_enodes];

    for (en_idx, (_, _, inputs)) in enodes.iter().enumerate() {
        let mut uniq_inputs = inputs.clone();
        uniq_inputs.sort_unstable();
        uniq_inputs.dedup();
        enode_unready[en_idx] = uniq_inputs.len();
        for dep_ec in uniq_inputs {
            eclass_readers[dep_ec].push(en_idx);
        }
    }

    let mut best: Vec<Option<(C::Cost, usize)>> = vec![None; num_eclasses];
    let mut resolved: Vec<bool> = vec![false; num_eclasses];

    #[derive(Eq, PartialEq)]
    struct HeapItem<Cost>(Cost, usize);
    impl<Cost: Ord> Ord for HeapItem<Cost> {
        fn cmp(&self, other: &Self) -> Ordering {
            self.0.cmp(&other.0).then_with(|| self.1.cmp(&other.1))
        }
    }
    impl<Cost: Ord> PartialOrd for HeapItem<Cost> {
        fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
            Some(self.cmp(other))
        }
    }

    let mut heap: BinaryHeap<Reverse<HeapItem<C::Cost>>> = BinaryHeap::new();

    // Seed with leaf e-nodes (0 symbolic child inputs).
    for (en_idx, &(enode, ec_id, _)) in enodes.iter().enumerate() {
        if enode_unready[en_idx] == 0 {
            let cost_opt = cost_fn.cost(enode, |_| unreachable!("leaf has no inputs"));
            if let Some(cost) = cost_opt {
                let is_better = match &best[ec_id] {
                    None => true,
                    Some((prev_cost, prev_en)) => {
                        cost < *prev_cost || (cost == *prev_cost && enode < enodes[*prev_en].0)
                    }
                };
                if is_better {
                    best[ec_id] = Some((cost.clone(), en_idx));
                    heap.push(Reverse(HeapItem(cost, ec_id)));
                }
            }
        }
    }

    while let Some(Reverse(HeapItem(popped_cost, ec_id))) = heap.pop() {
        let Some((cur_cost, _)) = &best[ec_id] else {
            continue;
        };
        if popped_cost > *cur_cost {
            continue;
        }
        let newly_resolved = !resolved[ec_id];
        if newly_resolved {
            resolved[ec_id] = true;
            for &reader_idx in &eclass_readers[ec_id] {
                if enode_unready[reader_idx] > 0 {
                    enode_unready[reader_idx] -= 1;
                }
            }
        }
        for &reader_idx in &eclass_readers[ec_id] {
            if enode_unready[reader_idx] != 0 {
                continue;
            }
            let (reader_enode, parent_ec, _) = &enodes[reader_idx];
            let reader_enode = *reader_enode;
            let parent_ec = *parent_ec;
            let cost_opt = cost_fn.cost(reader_enode, |child_ec| {
                let cid = eclass_to_id[&child_ec];
                best[cid].as_ref().unwrap().0.clone()
            });
            if let Some(new_cost) = cost_opt {
                let is_better = match &best[parent_ec] {
                    None => true,
                    Some((prev_cost, prev_en)) => {
                        new_cost < *prev_cost
                            || (new_cost == *prev_cost && reader_enode < enodes[*prev_en].0)
                    }
                };
                if is_better {
                    best[parent_ec] = Some((new_cost.clone(), reader_idx));
                    heap.push(Reverse(HeapItem(new_cost, parent_ec)));
                }
            }
        }
    }

    id_to_eclass
        .into_iter()
        .enumerate()
        .filter_map(|(ec_id, ec)| {
            best[ec_id]
                .as_ref()
                .map(|(cost, en_idx)| (ec, (cost.clone(), enodes[*en_idx].0)))
        })
        .collect()
}

/// Extract a tree expression using a custom [`CostFunction`].
pub fn extract_with_cost<
    Enode: EnodeInputs<Eclass> + Copy + Clone + Hash + Eq + Debug + Ord,
    Eclass: EclassMapExtract<Enode, ExtractExpr> + Copy + Clone + Hash + Eq + Debug + Ord,
    ExtractExpr,
    C: CostFunction<Enode, Eclass>,
>(
    enode_to_eclass: impl Iterator<Item = (Enode, Eclass)>,
    root: Eclass,
    cost_fn: &mut C,
) -> Option<ExtractExpr> {
    let best = extract_costs_with(enode_to_eclass, cost_fn);
    root.map_extract(|eclass| best.get(&eclass).map(|(_, enode)| *enode))
}

/// Extract a deduplicated DAG for one or more root e-classes using a custom [`CostFunction`].
pub fn extract_many_dag_with_cost<
    Enode: EnodeInputs<Eclass> + Copy + Clone + Hash + Eq + Debug + Ord,
    Eclass: Copy + Clone + Hash + Eq + Debug + Ord,
    C: CostFunction<Enode, Eclass>,
>(
    enode_to_eclass: impl Iterator<Item = (Enode, Eclass)>,
    roots: impl IntoIterator<Item = Eclass>,
    cost_fn: &mut C,
) -> Option<ExtractedDag<Enode>> {
    use std::collections::{BTreeMap, BTreeSet};

    let best = extract_costs_with(enode_to_eclass, cost_fn);
    let mut visited: BTreeMap<Eclass, usize> = BTreeMap::new();
    let mut visiting: BTreeSet<Eclass> = BTreeSet::new();
    let mut nodes: Vec<DagNode<Enode>> = Vec::new();

    fn build<Enode: EnodeInputs<Eclass> + Copy, Eclass: Copy + Ord, Cost>(
        ec: Eclass,
        best: &BTreeMap<Eclass, (Cost, Enode)>,
        visited: &mut BTreeMap<Eclass, usize>,
        visiting: &mut BTreeSet<Eclass>,
        nodes: &mut Vec<DagNode<Enode>>,
    ) -> Option<usize> {
        if let Some(&id) = visited.get(&ec) {
            return Some(id);
        }
        if !visiting.insert(ec) {
            return None;
        }
        let enode = best.get(&ec)?.1;
        let mut children = Vec::new();
        for child_ec in enode.inputs() {
            children.push(build(child_ec, best, visited, visiting, nodes)?);
        }
        visiting.remove(&ec);
        let id = nodes.len();
        nodes.push(DagNode { enode, children });
        visited.insert(ec, id);
        Some(id)
    }

    let mut root_ids = Vec::new();
    for root in roots {
        root_ids.push(build(root, &best, &mut visited, &mut visiting, &mut nodes)?);
    }
    Some(ExtractedDag {
        nodes,
        roots: root_ids,
    })
}

/// Extract a deduplicated DAG for a single root e-class using a custom [`CostFunction`].
pub fn extract_dag_with_cost<
    Enode: EnodeInputs<Eclass> + Copy + Clone + Hash + Eq + Debug + Ord,
    Eclass: Copy + Clone + Hash + Eq + Debug + Ord,
    C: CostFunction<Enode, Eclass>,
>(
    enode_to_eclass: impl Iterator<Item = (Enode, Eclass)>,
    root: Eclass,
    cost_fn: &mut C,
) -> Option<ExtractedDag<Enode>> {
    extract_many_dag_with_cost(enode_to_eclass, std::iter::once(root), cost_fn)
}

/// Perform bottom-up extraction using [`DefaultCost`] (honoring `:cost` and `:unextractable`).
pub fn extract<
    Enode: EnodeInputs<Eclass> + EnodeDefaultCost + Copy + Clone + Hash + Eq + Debug + Ord,
    Eclass: EclassMapExtract<Enode, ExtractExpr> + Copy + Clone + Hash + Eq + Debug + Ord,
    ExtractExpr,
>(
    enode_to_eclass: impl Iterator<Item = (Enode, Eclass)>,
    root: Eclass,
) -> Option<ExtractExpr> {
    extract_with_cost(enode_to_eclass, root, &mut DefaultCost)
}

/// emit graphviz using same serialization as for extraction.
pub fn emit_graphviz<
    Enode: EnodeInputs<Eclass> + Copy + Clone + Hash + Eq + Debug + Ord,
    Eclass: EclassMapExtract<Enode, ExtractExpr> + Copy + Clone + Hash + Eq + Debug,
    ExtractExpr,
>(
    enode_to_eclass: impl Iterator<Item = (Enode, Eclass)>,
) -> String {
    use std::fmt::Write as _;

    let mut out = String::new();

    out.push_str("digraph g{\n");
    for (enode, eclass) in enode_to_eclass {
        let this = format!("\"{enode:?}\"");
        let output = format!("\"{eclass:?}\"");

        writeln!(&mut out, "{this} -> {output};").unwrap();
        writeln!(&mut out, "{this} [shape = box];").unwrap();
        for input in enode.inputs() {
            let input = format!("\"{input:?}\"");
            writeln!(&mut out, "{input} -> {this};").unwrap();
        }
    }

    out.push_str("}\n");
    out
}

/// Reason a budgeted e-graph run terminated.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub enum StopReason {
    Saturated,
    StepLimit,
    NodeLimit,
    MatchLimit,
    Timeout,
}

/// Resource limits for bounded saturation via `Theory::run_with_budget`.
#[derive(Clone, Debug, Default)]
pub struct RunBudget {
    pub max_steps: Option<usize>,
    pub max_nodes: Option<usize>,
    pub max_matches: Option<usize>,
    pub timeout: Option<std::time::Duration>,
}

impl RunBudget {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }
    #[must_use]
    pub fn with_max_steps(mut self, max_steps: usize) -> Self {
        self.max_steps = Some(max_steps);
        self
    }
    #[must_use]
    pub fn with_max_nodes(mut self, max_nodes: usize) -> Self {
        self.max_nodes = Some(max_nodes);
        self
    }
    #[must_use]
    pub fn with_max_matches(mut self, max_matches: usize) -> Self {
        self.max_matches = Some(max_matches);
        self
    }
    #[must_use]
    pub fn with_timeout(mut self, timeout: std::time::Duration) -> Self {
        self.timeout = Some(timeout);
        self
    }
}

/// Internal per-run match & deadline tracker passed into budgeted rule application.
#[derive(Clone, Debug)]
pub struct MatchBudget {
    pub matches: usize,
    pub max_matches: Option<usize>,
    pub deadline: Option<std::time::Instant>,
    pub stopped: Option<StopReason>,
}

impl MatchBudget {
    #[must_use]
    pub fn from_budget(budget: &RunBudget, start: std::time::Instant) -> Self {
        Self {
            matches: 0,
            max_matches: budget.max_matches,
            deadline: budget.timeout.map(|d| start + d),
            stopped: None,
        }
    }
    #[must_use]
    pub fn unlimited() -> Self {
        Self {
            matches: 0,
            max_matches: None,
            deadline: None,
            stopped: None,
        }
    }
    #[inline]
    pub fn consume_match(&mut self) -> bool {
        if let Some(max) = self.max_matches {
            if self.matches >= max {
                self.stopped = Some(StopReason::MatchLimit);
                return false;
            }
        }
        self.matches += 1;
        if self.matches & 1023 == 0 {
            if let Some(deadline) = self.deadline {
                if std::time::Instant::now() >= deadline {
                    self.stopped = Some(StopReason::Timeout);
                    return false;
                }
            }
        }
        true
    }
}

/// Execution telemetry collected during `step_with_stats` / `run_with_budget` / `stats` feature.
#[derive(Clone, Debug, Default)]
pub struct TheoryStats {
    pub steps: usize,
    pub matches: usize,
    pub apply_time: std::time::Duration,
    pub canonicalize_time: std::time::Duration,
    pub settle_time: std::time::Duration,
    pub finalize_time: std::time::Duration,
    pub best_sync_time: std::time::Duration,
    pub aggregate_time: std::time::Duration,
    pub confluent_time: std::time::Duration,
    pub rule_matches: std::collections::BTreeMap<&'static str, usize>,
    pub canonicalize_calls: usize,
    pub canonicalize_changed: usize,
    pub ruleset_steps: std::collections::BTreeMap<&'static str, usize>,
    pub ruleset_apply_time: std::collections::BTreeMap<&'static str, std::time::Duration>,
}

impl TheoryStats {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }
    #[inline]
    pub fn record_match(&mut self, rule_label: &'static str) {
        self.matches += 1;
        *self.rule_matches.entry(rule_label).or_default() += 1;
    }
    pub fn reset(&mut self) {
        self.steps = 0;
        self.matches = 0;
        self.apply_time = std::time::Duration::ZERO;
        self.canonicalize_time = std::time::Duration::ZERO;
        self.settle_time = std::time::Duration::ZERO;
        self.finalize_time = std::time::Duration::ZERO;
        self.best_sync_time = std::time::Duration::ZERO;
        self.aggregate_time = std::time::Duration::ZERO;
        self.confluent_time = std::time::Duration::ZERO;
        self.rule_matches.clear();
        self.canonicalize_calls = 0;
        self.canonicalize_changed = 0;
        self.ruleset_steps.clear();
        self.ruleset_apply_time.clear();
    }
    pub fn clear(&mut self) {
        self.reset();
    }
}

/// Result returned by `Theory::run_with_budget` and per-ruleset `run_<ruleset>_with_budget`.
#[derive(Clone, Debug)]
pub struct RunReport {
    pub stop_reason: StopReason,
    pub stats: TheoryStats,
}

/// Ruleset-level exponential backoff scheduler (mirrors `egg::BackoffScheduler`).
#[derive(Clone, Debug)]
pub struct BackoffScheduler {
    default_match_limit: usize,
    default_ban_length: usize,
    iteration: usize,
    rulesets: std::collections::BTreeMap<&'static str, BackoffEntry>,
}

#[derive(Clone, Debug)]
struct BackoffEntry {
    match_limit: usize,
    ban_length: usize,
    banned_until: usize,
    times_banned: usize,
}

impl Default for BackoffScheduler {
    fn default() -> Self {
        Self::new(1_000, 5)
    }
}

impl BackoffScheduler {
    #[must_use]
    pub fn new(default_match_limit: usize, default_ban_length: usize) -> Self {
        Self {
            default_match_limit,
            default_ban_length,
            iteration: 0,
            rulesets: std::collections::BTreeMap::new(),
        }
    }
    /// Check whether `ruleset` is allowed to run on the current iteration.
    pub fn should_run(&mut self, ruleset: &'static str) -> bool {
        let entry = self
            .rulesets
            .entry(ruleset)
            .or_insert_with(|| BackoffEntry {
                match_limit: self.default_match_limit,
                ban_length: self.default_ban_length,
                banned_until: 0,
                times_banned: 0,
            });
        self.iteration >= entry.banned_until
    }
    /// Record how many matches `ruleset` produced on the current iteration and apply exponential backoff if it exceeded its limit.
    pub fn record_matches(&mut self, ruleset: &'static str, matches: usize) {
        let entry = self
            .rulesets
            .entry(ruleset)
            .or_insert_with(|| BackoffEntry {
                match_limit: self.default_match_limit,
                ban_length: self.default_ban_length,
                banned_until: 0,
                times_banned: 0,
            });
        let shift = u32::try_from(entry.times_banned.min(30)).unwrap();
        let factor = 1usize << shift;
        let threshold = entry.match_limit.saturating_mul(factor);
        if matches > threshold {
            let ban = entry.ban_length.saturating_mul(factor);
            entry.banned_until = self.iteration.saturating_add(ban).saturating_add(1);
            entry.times_banned += 1;
        }
    }
    /// Advance to the next scheduler iteration. If all tracked rulesets are banned, fast-forward to the earliest unban iteration.
    pub fn next_iteration(&mut self) {
        self.iteration += 1;
        if !self.rulesets.is_empty()
            && self
                .rulesets
                .values()
                .all(|e| self.iteration < e.banned_until)
        {
            if let Some(earliest) = self.rulesets.values().map(|e| e.banned_until).min() {
                self.iteration = earliest;
            }
        }
    }
    #[must_use]
    pub fn iteration(&self) -> usize {
        self.iteration
    }
}
