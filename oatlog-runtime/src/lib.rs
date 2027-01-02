//! Minimal, WASM-clean runtime library used by AOT-compiled `oatlog` theories.

pub mod aggregate;
pub mod best_enode;
pub mod containers;
pub mod explain;
mod generic;
mod global_vars;
mod index;
mod row;
pub mod secondary;
pub mod slotted;
pub mod table_storage;
pub mod table_undo;
mod uf;

pub use crate::{
    aggregate::{
        TopKControl, aggregate_count, aggregate_max, aggregate_min, aggregate_scalar,
        aggregate_sum_f64, aggregate_sum_i64, aggregate_topk,
    },
    best_enode::{BestEnodeCheckpointFrame, BestEnodeState, BestEnodeUndo, BestEntry},
    containers::{
        MapArena, MapCanonOp, MapCanonOut, SetArena, VecArena, map_contains, map_get, map_insert,
        map_remove, set_contains, set_diff, set_insert, set_intersect, set_remove, set_union,
    },
    explain::{ExplainForest, Explanation, ProofStep, ProofStepReason, RawReason, TaggedId},
    generic::{EclassProvider, EclassRepr, RelationElement, ReprU32},
    global_vars::GlobalVars,
    index::dedup_suffix,
    row::{RadixRowKey, sort_by_radix_key, sort_rows},
    secondary::DeferredSecondaryIndex,
    slotted::{
        Applied, MatchedExtras, Slot, SlotArenaMark, SlotExtras, SlotMapArena, SlotMapId,
        SlotNormalizer, SlottedUnionFind, SymmetryGroup, TransportMaps, match_transport_slot,
        transport_applied, transport_slot,
    },
    table_storage::{
        compact_rel_all, rebuild_hashmap_rel_all, rebuild_unary_rel_all, retain_hashmap_rel_rows,
        retain_unary_rel_rows, sync_hashmap_rel_rows, sync_unary_rel_rows,
        sync_unary_rel_rows_mapped,
    },
    table_undo::{
        HashMapFdCheckpointFrame, HashMapRelCheckpointFrame, MapUndoLog, StdFdCheckpointFrame,
        TimestampedRow, UnaryRelCheckpointFrame, VecUndoLog, iter_since_rows, restore_new_at_ts,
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

/// Fast, deterministic non-cryptographic hasher (`FxHash`) with zero `getrandom` dependency.
#[derive(Copy, Clone, Debug, Default)]
pub struct FxHasher {
    hash: u64,
}

const FX_K: u64 = 0x517c_c1b7_2722_0a95;

impl FxHasher {
    #[inline]
    fn add_to_hash(&mut self, i: u64) {
        self.hash = self.hash.rotate_left(5).bitxor(i).wrapping_mul(FX_K);
    }
}

trait BitXorExt {
    fn bitxor(self, rhs: Self) -> Self;
}
impl BitXorExt for u64 {
    #[inline]
    fn bitxor(self, rhs: Self) -> Self {
        self ^ rhs
    }
}

impl Hasher for FxHasher {
    #[inline]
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
    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.add_to_hash(u64::from(i));
    }
    #[inline]
    fn write_u16(&mut self, i: u16) {
        self.add_to_hash(u64::from(i));
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.add_to_hash(u64::from(i));
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.add_to_hash(i);
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.add_to_hash(i as u64);
    }
}

/// Deterministic `BuildHasher` constructing [`FxHasher`].
#[derive(Copy, Clone, Debug, Default)]
pub struct FxBuildHasher;

impl BuildHasher for FxBuildHasher {
    type Hasher = FxHasher;
    #[inline]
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

    /// Serialize `map` as a sequence of `(K, V)` pairs.
    ///
    /// # Errors
    /// Returns any error produced by `serializer`.
    pub fn serialize<S, K, V>(map: &HashMap<K, V>, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
        K: Serialize,
        V: Serialize,
    {
        let entries: Vec<(&K, &V)> = map.iter().collect();
        entries.serialize(serializer)
    }

    /// Deserialize a [`HashMap<K, V>`] from a sequence of `(K, V)` pairs.
    ///
    /// # Errors
    /// Returns any error produced by `deserializer`.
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

#[derive(Copy, Clone, Debug, Default)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct OrdF64(pub f64);
impl PartialEq for OrdF64 {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.0.to_bits() == other.0.to_bits()
    }
}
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
impl<Key, Value> IndexedSortedList<Key, Value> {
    /// Construct an empty [`IndexedSortedList`] without requiring `Default` on `Key` or `Value`.
    #[inline]
    #[must_use]
    pub fn new() -> Self {
        Self {
            map: HashMap::default(),
            entries: Vec::new(),
            dead: 0,
            checkpoints: Vec::new(),
            undo_push: Vec::new(),
        }
    }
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
        let idx = u32::try_from(self.entries.len()).expect("IndexedSortedList overflow");
        assert!(
            idx != u32::MAX,
            "IndexedSortedList overflow: u32::MAX sentinel collision"
        );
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
            let (v, next) = self.entries[cur as usize];
            if v == value {
                if prev == u32::MAX {
                    if next == u32::MAX {
                        self.map.remove(&key);
                    } else {
                        self.map.insert(key, next);
                    }
                } else {
                    self.entries[prev as usize].1 = next;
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
                let (value, next) = self.entries[cur as usize];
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
            let (value, next) = self.entries[cur as usize];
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

#[inline]
fn hash_str(s: &str) -> u64 {
    let mut h = FxHasher::default();
    s.hash(&mut h);
    h.finish()
}

/// String interner shared between compile-time literals and runtime string operations.
///
/// Stores a single heap copy of each interned string in `to_string`, indexed by a
/// `hashbrown::HashTable<IString>` using [`FxHasher`] for `O(1)` lookup.
#[derive(Clone, Debug, Default)]
pub struct StringIntern {
    to_string: Vec<String>,
    to_id: hashbrown::HashTable<IString>,
}

impl PartialEq for StringIntern {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.to_string == other.to_string
    }
}
impl Eq for StringIntern {}
impl PartialOrd for StringIntern {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StringIntern {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.to_string.cmp(&other.to_string)
    }
}
impl Hash for StringIntern {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.to_string.hash(state);
    }
}

#[cfg(feature = "serde")]
mod serde_string_intern {
    use super::{IString, StringIntern, hash_str};
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    impl Serialize for StringIntern {
        fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            self.to_string.serialize(serializer)
        }
    }

    impl<'de> Deserialize<'de> for StringIntern {
        fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            let to_string = Vec::<String>::deserialize(deserializer)?;
            let mut to_id: hashbrown::HashTable<IString> =
                hashbrown::HashTable::with_capacity(to_string.len());
            for (idx, s) in to_string.iter().enumerate() {
                let h = hash_str(s);
                let id = IString(u32::try_from(idx).map_err(serde::de::Error::custom)?);
                if to_id
                    .find(h, |&existing| to_string[existing.0 as usize] == *s)
                    .is_none()
                {
                    to_id.insert_unique(h, id, |&existing| {
                        hash_str(&to_string[existing.0 as usize])
                    });
                }
            }
            Ok(Self { to_string, to_id })
        }
    }
}

impl StringIntern {
    #[inline]
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }
    #[inline]
    pub fn intern(&mut self, s: String) -> IString {
        let h = hash_str(&s);
        let to_string = &self.to_string;
        if let Some(&id) = self.to_id.find(h, |&id| to_string[id.0 as usize] == s) {
            return id;
        }
        let next_id = IString(u32::try_from(self.to_string.len()).expect("StringIntern overflow"));
        self.to_string.push(s);
        let to_string = &self.to_string;
        self.to_id.insert_unique(h, next_id, |&existing| {
            hash_str(&to_string[existing.0 as usize])
        });
        next_id
    }
    #[inline]
    pub fn intern_str(&mut self, s: &str) -> IString {
        let h = hash_str(s);
        let to_string = &self.to_string;
        if let Some(&id) = self.to_id.find(h, |&id| to_string[id.0 as usize] == s) {
            return id;
        }
        let next_id = IString(u32::try_from(self.to_string.len()).expect("StringIntern overflow"));
        self.to_string.push(s.to_owned());
        let to_string = &self.to_string;
        self.to_id.insert_unique(h, next_id, |&existing| {
            hash_str(&to_string[existing.0 as usize])
        });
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
            let idx = self.to_string.len() - 1;
            let target = IString(idx as u32);
            let h = hash_str(&self.to_string[idx]);
            if let Ok(entry) = self.to_id.find_entry(h, |&id| id == target) {
                entry.remove();
            }
            self.to_string.pop();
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
    use std::collections::BinaryHeap;

    let mut eclass_to_id: HashMap<Eclass, usize> = HashMap::default();
    let mut id_to_eclass: Vec<Eclass> = Vec::new();
    let mut get_ec_id = |ec: Eclass| -> usize {
        *eclass_to_id.entry(ec).or_insert_with(|| {
            let id = id_to_eclass.len();
            id_to_eclass.push(ec);
            id
        })
    };

    let mut enodes: Vec<(Enode, usize, Vec<(Eclass, usize)>)> = Vec::new();
    for (enode, ec) in enode_to_eclass {
        let ec_id = get_ec_id(ec);
        let inputs: Vec<(Eclass, usize)> = enode
            .inputs()
            .into_iter()
            .map(|c| (c, get_ec_id(c)))
            .collect();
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
        let mut uniq_inputs: Vec<usize> = inputs.iter().map(|&(_, id)| id).collect();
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
            let (reader_enode, parent_ec, reader_inputs) = &enodes[reader_idx];
            let reader_enode = *reader_enode;
            let parent_ec = *parent_ec;
            let cost_opt = cost_fn.cost(reader_enode, |child_ec| {
                let cid = if reader_inputs.len() <= 8 {
                    reader_inputs
                        .iter()
                        .find_map(|&(ec, id)| (ec == child_ec).then_some(id))
                        .unwrap_or_else(|| eclass_to_id[&child_ec])
                } else {
                    eclass_to_id[&child_ec]
                };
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

/// WASM-safe monotonic timer wrapper.
///
/// Wraps [`std::time::Instant`] on native targets and becomes a zero-cost no-op on `wasm32`
/// so `oatlog-runtime` never panics at runtime in WebAssembly.
#[derive(Copy, Clone, Debug)]
pub struct MonotonicTimer {
    #[cfg(not(target_arch = "wasm32"))]
    start: std::time::Instant,
}

impl MonotonicTimer {
    #[inline]
    #[must_use]
    pub fn now() -> Self {
        Self {
            #[cfg(not(target_arch = "wasm32"))]
            start: std::time::Instant::now(),
        }
    }

    #[inline]
    #[must_use]
    pub fn elapsed(self) -> std::time::Duration {
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.start.elapsed()
        }
        #[cfg(target_arch = "wasm32")]
        {
            std::time::Duration::ZERO
        }
    }
}

/// Internal per-run match & deadline tracker passed into budgeted rule application.
#[derive(Clone, Debug)]
pub struct MatchBudget {
    pub matches: usize,
    pub max_matches: Option<usize>,
    #[cfg(not(target_arch = "wasm32"))]
    pub deadline: Option<std::time::Instant>,
    pub stopped: Option<StopReason>,
}

impl MatchBudget {
    /// Construct a match budget from `budget` starting now (WASM-safe).
    #[must_use]
    pub fn from_run_budget(budget: &RunBudget) -> Self {
        Self {
            matches: 0,
            max_matches: budget.max_matches,
            #[cfg(not(target_arch = "wasm32"))]
            deadline: budget
                .timeout
                .and_then(|d| std::time::Instant::now().checked_add(d)),
            stopped: None,
        }
    }

    /// Construct a match budget from `budget` and a [`MonotonicTimer`] (WASM-safe).
    #[must_use]
    #[cfg_attr(target_arch = "wasm32", allow(unused_variables))]
    pub fn from_timer(budget: &RunBudget, start: MonotonicTimer) -> Self {
        Self {
            matches: 0,
            max_matches: budget.max_matches,
            #[cfg(not(target_arch = "wasm32"))]
            deadline: budget.timeout.and_then(|d| start.start.checked_add(d)),
            stopped: None,
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[must_use]
    pub fn from_budget(budget: &RunBudget, start: std::time::Instant) -> Self {
        Self {
            matches: 0,
            max_matches: budget.max_matches,
            deadline: budget.timeout.and_then(|d| start.checked_add(d)),
            stopped: None,
        }
    }

    #[cfg(target_arch = "wasm32")]
    #[must_use]
    pub fn from_budget(budget: &RunBudget, _start: std::time::Instant) -> Self {
        Self {
            matches: 0,
            max_matches: budget.max_matches,
            stopped: None,
        }
    }

    #[must_use]
    pub fn unlimited() -> Self {
        Self {
            matches: 0,
            max_matches: None,
            #[cfg(not(target_arch = "wasm32"))]
            deadline: None,
            stopped: None,
        }
    }

    #[inline]
    pub fn consume_match(&mut self) -> bool {
        if let Some(max) = self.max_matches
            && self.matches >= max
        {
            self.stopped = Some(StopReason::MatchLimit);
            return false;
        }
        self.matches += 1;
        #[cfg(not(target_arch = "wasm32"))]
        if self.matches.trailing_zeros() >= 10
            && let Some(deadline) = self.deadline
            && std::time::Instant::now() >= deadline
        {
            self.stopped = Some(StopReason::Timeout);
            return false;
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
        let factor = 1_usize << shift;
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
            && let Some(earliest) = self.rulesets.values().map(|e| e.banned_until).min()
        {
            self.iteration = earliest;
        }
    }
    #[must_use]
    pub fn iteration(&self) -> usize {
        self.iteration
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ord_f64_eq_ord_hash_laws_for_special_values() {
        let neg_zero = OrdF64(-0.0);
        let pos_zero = OrdF64(0.0);
        let nan1 = OrdF64(f64::NAN);
        let nan2 = OrdF64(f64::from_bits(f64::NAN.to_bits() | 1));
        let neg_nan = OrdF64(-f64::NAN);

        let samples = [
            neg_nan,
            OrdF64(f64::NEG_INFINITY),
            OrdF64(-1.5),
            neg_zero,
            pos_zero,
            OrdF64(1.5),
            OrdF64(f64::INFINITY),
            nan1,
            nan2,
        ];

        let hash_of = |x: OrdF64| {
            let mut h = FxHasher::default();
            x.hash(&mut h);
            h.finish()
        };

        // -0.0 != +0.0, matching total_cmp and to_bits Hash
        assert_ne!(neg_zero, pos_zero);
        assert_eq!(neg_zero.cmp(&pos_zero), Ordering::Less);
        // NaN is reflexive under Eq!
        assert_eq!(nan1, nan1);
        assert_eq!(nan1.cmp(&nan1), Ordering::Equal);
        assert_ne!(nan1, nan2);

        for &a in &samples {
            assert_eq!(a, a);
            assert_eq!(a.cmp(&a), Ordering::Equal);
            for &b in &samples {
                let eq = a == b;
                let ord_eq = a.cmp(&b) == Ordering::Equal;
                assert_eq!(eq, ord_eq, "Eq/Ord mismatch for {a:?} vs {b:?}");
                assert_eq!(a == b, b == a);
                if eq {
                    assert_eq!(hash_of(a), hash_of(b));
                }
            }
        }

        // Works cleanly as a HashMap/BTreeMap key even for NaN and +/-0.0.
        let mut hm: HashMap<OrdF64, usize> = HashMap::default();
        for (i, &v) in samples.iter().enumerate() {
            hm.insert(v, i);
        }
        for (i, &v) in samples.iter().enumerate() {
            assert_eq!(hm.get(&v), Some(&i));
        }
    }

    #[test]
    fn indexed_sorted_list_push_remove_compact_and_rollback() {
        let mut list: IndexedSortedList<u32, u32> = IndexedSortedList::default();
        assert!(list.is_empty());

        list.push(1, 10);
        list.push(1, 20);
        list.push(2, 30);
        assert_eq!(list.len(), 3);
        let mut v1: Vec<u32> = list.iter(1).collect();
        v1.sort_unstable();
        assert_eq!(v1, vec![10, 20]);

        // Checkpoint + push + rollback
        list.checkpoint();
        list.push(1, 99);
        list.push(3, 40);
        assert_eq!(list.len(), 5);
        assert!(list.contains_key(&3));
        list.rollback();
        assert_eq!(list.len(), 3);
        assert!(!list.contains_key(&3));
        let mut v1_after: Vec<u32> = list.iter(1).collect();
        v1_after.sort_unstable();
        assert_eq!(v1_after, vec![10, 20]);

        // Remove and needs_compact
        assert!(list.remove(1, 10));
        assert!(!list.remove(1, 10));
        assert_eq!(list.iter(1).collect::<Vec<_>>(), vec![20]);
        assert!(list.remove(1, 20));
        assert!(!list.contains_key(&1));

        for i in 0_u32..100 {
            list.push(10, i);
        }
        assert!(!list.needs_compact());
        for i in 0_u32..70 {
            assert!(list.remove(10, i));
        }
        assert!(list.needs_compact());
        assert_eq!(list.len(), 31);
    }

    #[test]
    fn string_intern_basic_and_rollback() {
        let mut intern = StringIntern::new();
        let a = intern.intern("alpha".to_owned());
        let b = intern.intern_str("beta");
        assert_eq!(intern.intern_str("alpha"), a);
        assert_eq!(intern.intern("beta".to_owned()), b);
        assert_eq!(intern.lookup(a), "alpha");
        assert_eq!(intern.try_lookup(b), Some("beta"));
        assert_eq!(intern.try_lookup(IString(99)), None);

        let cp = intern.checkpoint();
        let c = intern.intern_str("gamma");
        let d = intern.intern("delta".to_owned());
        assert_eq!(intern.len(), 4);
        assert_eq!(intern.lookup(c), "gamma");
        assert_eq!(intern.lookup(d), "delta");

        intern.rollback(cp);
        assert_eq!(intern.len(), 2);
        assert_eq!(intern.try_lookup(c), None);
        // Re-interning "gamma" allocates cleanly after rollback
        let c2 = intern.intern_str("gamma");
        assert_eq!(c2, c);
        assert_eq!(intern.lookup(c2), "gamma");
    }

    #[test]
    fn match_budget_and_monotonic_timer() {
        let timer = MonotonicTimer::now();
        let _elapsed = timer.elapsed();

        let rb = RunBudget::new().with_max_matches(3);
        let mut mb = MatchBudget::from_timer(&rb, timer);
        assert!(mb.consume_match());
        assert!(mb.consume_match());
        assert!(mb.consume_match());
        assert!(!mb.consume_match());
        assert_eq!(mb.stopped, Some(StopReason::MatchLimit));

        let mut mb2 = MatchBudget::from_run_budget(&RunBudget::new().with_max_matches(1));
        assert!(mb2.consume_match());
        assert!(!mb2.consume_match());
    }

    #[test]
    fn extract_costs_with_prefers_cheaper_and_handles_shared_inputs() {
        #[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
        enum Node {
            Leaf(u32),
            Add(u32, u32),
        }
        impl EnodeInputs<u32> for Node {
            fn inputs(self) -> Vec<u32> {
                match self {
                    Self::Leaf(_) => Vec::new(),
                    Self::Add(a, b) => vec![a, b],
                }
            }
        }
        impl EnodeDefaultCost for Node {
            fn default_cost(self) -> Option<u64> {
                match self {
                    Self::Leaf(c) => Some(u64::from(c)),
                    Self::Add(_, _) => Some(1),
                }
            }
        }

        let enodes = vec![
            (Node::Leaf(10), 0_u32),
            (Node::Leaf(2), 0_u32),
            (Node::Leaf(5), 1_u32),
            (Node::Add(0, 0), 2_u32),
            (Node::Add(0, 1), 2_u32),
            (Node::Add(2, 2), 3_u32),
        ];
        let best = extract_costs_with(enodes.into_iter(), &mut DefaultCost);
        assert_eq!(best[&0], (2, Node::Leaf(2)));
        assert_eq!(best[&1], (5, Node::Leaf(5)));
        assert_eq!(best[&2], (5, Node::Add(0, 0)));
        assert_eq!(best[&3], (11, Node::Add(2, 2)));
    }

    #[cfg(feature = "serde")]
    mod serde_tests {
        use super::*;
        use crate::containers::{MapArena, SetArena, VecArena};
        use crate::slotted::{Applied, Slot, SlotMapArena, SlottedUnionFind};
        use serde::de::{self, DeserializeSeed, MapAccess, SeqAccess, Visitor};
        use serde::ser::{
            self, SerializeMap, SerializeSeq, SerializeStruct, SerializeStructVariant,
            SerializeTuple, SerializeTupleStruct, SerializeTupleVariant,
        };
        use serde::{Deserialize, Serialize};
        use std::fmt;

        /// Minimal in-memory serde value tree for roundtrip and malformed-input testing
        /// without adding any external dev-dependency.
        #[derive(Clone, Debug, PartialEq)]
        enum Val {
            Bool(bool),
            I64(i64),
            U64(u64),
            F64(f64),
            Str(String),
            None,
            Some(Box<Val>),
            Seq(Vec<Val>),
            Map(Vec<(Val, Val)>),
        }

        #[derive(Debug)]
        struct ErrMsg(String);
        impl fmt::Display for ErrMsg {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str(&self.0)
            }
        }
        impl std::error::Error for ErrMsg {}
        impl ser::Error for ErrMsg {
            fn custom<T: fmt::Display>(msg: T) -> Self {
                Self(msg.to_string())
            }
        }
        impl de::Error for ErrMsg {
            fn custom<T: fmt::Display>(msg: T) -> Self {
                Self(msg.to_string())
            }
        }

        struct ValSer;
        struct SeqSer(Vec<Val>);
        struct MapSer(Vec<(Val, Val)>, Option<Val>);
        struct StructSer(Vec<(Val, Val)>);

        impl SerializeSeq for SeqSer {
            type Ok = Val;
            type Error = ErrMsg;
            fn serialize_element<T: ?Sized + Serialize>(&mut self, v: &T) -> Result<(), ErrMsg> {
                self.0.push(v.serialize(ValSer)?);
                Ok(())
            }
            fn end(self) -> Result<Val, ErrMsg> {
                Ok(Val::Seq(self.0))
            }
        }
        impl SerializeTuple for SeqSer {
            type Ok = Val;
            type Error = ErrMsg;
            fn serialize_element<T: ?Sized + Serialize>(&mut self, v: &T) -> Result<(), ErrMsg> {
                SerializeSeq::serialize_element(self, v)
            }
            fn end(self) -> Result<Val, ErrMsg> {
                SerializeSeq::end(self)
            }
        }
        impl SerializeTupleStruct for SeqSer {
            type Ok = Val;
            type Error = ErrMsg;
            fn serialize_field<T: ?Sized + Serialize>(&mut self, v: &T) -> Result<(), ErrMsg> {
                SerializeSeq::serialize_element(self, v)
            }
            fn end(self) -> Result<Val, ErrMsg> {
                SerializeSeq::end(self)
            }
        }
        impl SerializeTupleVariant for SeqSer {
            type Ok = Val;
            type Error = ErrMsg;
            fn serialize_field<T: ?Sized + Serialize>(&mut self, v: &T) -> Result<(), ErrMsg> {
                SerializeSeq::serialize_element(self, v)
            }
            fn end(self) -> Result<Val, ErrMsg> {
                SerializeSeq::end(self)
            }
        }
        impl SerializeMap for MapSer {
            type Ok = Val;
            type Error = ErrMsg;
            fn serialize_key<T: ?Sized + Serialize>(&mut self, k: &T) -> Result<(), ErrMsg> {
                self.1 = Some(k.serialize(ValSer)?);
                Ok(())
            }
            fn serialize_value<T: ?Sized + Serialize>(&mut self, v: &T) -> Result<(), ErrMsg> {
                let k = self.1.take().unwrap();
                self.0.push((k, v.serialize(ValSer)?));
                Ok(())
            }
            fn end(self) -> Result<Val, ErrMsg> {
                Ok(Val::Map(self.0))
            }
        }
        impl SerializeStruct for StructSer {
            type Ok = Val;
            type Error = ErrMsg;
            fn serialize_field<T: ?Sized + Serialize>(
                &mut self,
                key: &'static str,
                v: &T,
            ) -> Result<(), ErrMsg> {
                self.0
                    .push((Val::Str(key.to_owned()), v.serialize(ValSer)?));
                Ok(())
            }
            fn end(self) -> Result<Val, ErrMsg> {
                Ok(Val::Map(self.0))
            }
        }
        impl SerializeStructVariant for StructSer {
            type Ok = Val;
            type Error = ErrMsg;
            fn serialize_field<T: ?Sized + Serialize>(
                &mut self,
                key: &'static str,
                v: &T,
            ) -> Result<(), ErrMsg> {
                SerializeStruct::serialize_field(self, key, v)
            }
            fn end(self) -> Result<Val, ErrMsg> {
                SerializeStruct::end(self)
            }
        }

        impl ser::Serializer for ValSer {
            type Ok = Val;
            type Error = ErrMsg;
            type SerializeSeq = SeqSer;
            type SerializeTuple = SeqSer;
            type SerializeTupleStruct = SeqSer;
            type SerializeTupleVariant = SeqSer;
            type SerializeMap = MapSer;
            type SerializeStruct = StructSer;
            type SerializeStructVariant = StructSer;

            fn serialize_bool(self, v: bool) -> Result<Val, ErrMsg> {
                Ok(Val::Bool(v))
            }
            fn serialize_i8(self, v: i8) -> Result<Val, ErrMsg> {
                Ok(Val::I64(i64::from(v)))
            }
            fn serialize_i16(self, v: i16) -> Result<Val, ErrMsg> {
                Ok(Val::I64(i64::from(v)))
            }
            fn serialize_i32(self, v: i32) -> Result<Val, ErrMsg> {
                Ok(Val::I64(i64::from(v)))
            }
            fn serialize_i64(self, v: i64) -> Result<Val, ErrMsg> {
                Ok(Val::I64(v))
            }
            fn serialize_u8(self, v: u8) -> Result<Val, ErrMsg> {
                Ok(Val::U64(u64::from(v)))
            }
            fn serialize_u16(self, v: u16) -> Result<Val, ErrMsg> {
                Ok(Val::U64(u64::from(v)))
            }
            fn serialize_u32(self, v: u32) -> Result<Val, ErrMsg> {
                Ok(Val::U64(u64::from(v)))
            }
            fn serialize_u64(self, v: u64) -> Result<Val, ErrMsg> {
                Ok(Val::U64(v))
            }
            fn serialize_f32(self, v: f32) -> Result<Val, ErrMsg> {
                Ok(Val::F64(f64::from(v)))
            }
            fn serialize_f64(self, v: f64) -> Result<Val, ErrMsg> {
                Ok(Val::F64(v))
            }
            fn serialize_char(self, v: char) -> Result<Val, ErrMsg> {
                Ok(Val::Str(v.to_string()))
            }
            fn serialize_str(self, v: &str) -> Result<Val, ErrMsg> {
                Ok(Val::Str(v.to_owned()))
            }
            fn serialize_bytes(self, v: &[u8]) -> Result<Val, ErrMsg> {
                Ok(Val::Seq(
                    v.iter().map(|&b| Val::U64(u64::from(b))).collect(),
                ))
            }
            fn serialize_none(self) -> Result<Val, ErrMsg> {
                Ok(Val::None)
            }
            fn serialize_some<T: ?Sized + Serialize>(self, v: &T) -> Result<Val, ErrMsg> {
                Ok(Val::Some(Box::new(v.serialize(Self)?)))
            }
            fn serialize_unit(self) -> Result<Val, ErrMsg> {
                Ok(Val::None)
            }
            fn serialize_unit_struct(self, _: &'static str) -> Result<Val, ErrMsg> {
                Ok(Val::None)
            }
            fn serialize_unit_variant(
                self,
                _: &'static str,
                _: u32,
                v: &'static str,
            ) -> Result<Val, ErrMsg> {
                Ok(Val::Str(v.to_owned()))
            }
            fn serialize_newtype_struct<T: ?Sized + Serialize>(
                self,
                _: &'static str,
                v: &T,
            ) -> Result<Val, ErrMsg> {
                v.serialize(Self)
            }
            fn serialize_newtype_variant<T: ?Sized + Serialize>(
                self,
                _: &'static str,
                _: u32,
                _: &'static str,
                v: &T,
            ) -> Result<Val, ErrMsg> {
                v.serialize(Self)
            }
            fn serialize_seq(self, len: Option<usize>) -> Result<SeqSer, ErrMsg> {
                Ok(SeqSer(Vec::with_capacity(len.unwrap_or(0))))
            }
            fn serialize_tuple(self, len: usize) -> Result<SeqSer, ErrMsg> {
                Ok(SeqSer(Vec::with_capacity(len)))
            }
            fn serialize_tuple_struct(self, _: &'static str, len: usize) -> Result<SeqSer, ErrMsg> {
                Ok(SeqSer(Vec::with_capacity(len)))
            }
            fn serialize_tuple_variant(
                self,
                _: &'static str,
                _: u32,
                _: &'static str,
                len: usize,
            ) -> Result<SeqSer, ErrMsg> {
                Ok(SeqSer(Vec::with_capacity(len)))
            }
            fn serialize_map(self, len: Option<usize>) -> Result<MapSer, ErrMsg> {
                Ok(MapSer(Vec::with_capacity(len.unwrap_or(0)), None))
            }
            fn serialize_struct(self, _: &'static str, len: usize) -> Result<StructSer, ErrMsg> {
                Ok(StructSer(Vec::with_capacity(len)))
            }
            fn serialize_struct_variant(
                self,
                _: &'static str,
                _: u32,
                _: &'static str,
                len: usize,
            ) -> Result<StructSer, ErrMsg> {
                Ok(StructSer(Vec::with_capacity(len)))
            }
        }

        struct SeqDe(std::vec::IntoIter<Val>);
        impl<'de> SeqAccess<'de> for SeqDe {
            type Error = ErrMsg;
            fn next_element_seed<T: DeserializeSeed<'de>>(
                &mut self,
                seed: T,
            ) -> Result<Option<T::Value>, ErrMsg> {
                match self.0.next() {
                    Some(v) => seed.deserialize(v).map(Some),
                    None => Ok(None),
                }
            }
        }
        struct MapDe(std::vec::IntoIter<(Val, Val)>, Option<Val>);
        impl<'de> MapAccess<'de> for MapDe {
            type Error = ErrMsg;
            fn next_key_seed<K: DeserializeSeed<'de>>(
                &mut self,
                seed: K,
            ) -> Result<Option<K::Value>, ErrMsg> {
                match self.0.next() {
                    Some((k, v)) => {
                        self.1 = Some(v);
                        seed.deserialize(k).map(Some)
                    }
                    None => Ok(None),
                }
            }
            fn next_value_seed<V: DeserializeSeed<'de>>(
                &mut self,
                seed: V,
            ) -> Result<V::Value, ErrMsg> {
                seed.deserialize(self.1.take().unwrap())
            }
        }

        impl<'de> de::Deserializer<'de> for Val {
            type Error = ErrMsg;
            fn deserialize_any<V: Visitor<'de>>(self, v: V) -> Result<V::Value, ErrMsg> {
                match self {
                    Self::Bool(b) => v.visit_bool(b),
                    Self::I64(i) => v.visit_i64(i),
                    Self::U64(u) => v.visit_u64(u),
                    Self::F64(f) => v.visit_f64(f),
                    Self::Str(s) => v.visit_string(s),
                    Self::None => v.visit_none(),
                    Self::Some(inner) => v.visit_some(*inner),
                    Self::Seq(s) => v.visit_seq(SeqDe(s.into_iter())),
                    Self::Map(m) => v.visit_map(MapDe(m.into_iter(), None)),
                }
            }
            fn deserialize_option<V: Visitor<'de>>(self, v: V) -> Result<V::Value, ErrMsg> {
                match self {
                    Self::None => v.visit_none(),
                    Self::Some(inner) => v.visit_some(*inner),
                    other => v.visit_some(other),
                }
            }
            fn deserialize_newtype_struct<V: Visitor<'de>>(
                self,
                _: &'static str,
                v: V,
            ) -> Result<V::Value, ErrMsg> {
                v.visit_newtype_struct(self)
            }
            serde::forward_to_deserialize_any! {
                bool i8 i16 i32 i64 u8 u16 u32 u64 f32 f64 char str string bytes byte_buf
                unit unit_struct seq tuple tuple_struct map struct enum identifier ignored_any
            }
        }

        fn roundtrip<T: Serialize + for<'de> Deserialize<'de>>(val: &T) -> T {
            let encoded = val.serialize(ValSer).expect("serialize");
            T::deserialize(encoded).expect("deserialize")
        }

        #[test]
        fn serde_roundtrip_string_intern_containers_and_slotted() {
            // StringIntern roundtrip
            let mut si = StringIntern::new();
            let a = si.intern_str("hello");
            let b = si.intern_str("world");
            let mut si2 = roundtrip(&si);
            assert_eq!(si, si2);
            assert_eq!(si2.intern_str("hello"), a);
            assert_eq!(si2.intern_str("world"), b);
            let c = si2.intern_str("new");
            assert_eq!(si2.lookup(c), "new");

            // Container arenas roundtrip (including empty + uprooted None slot!)
            #[derive(
                Copy,
                Clone,
                Debug,
                Default,
                Eq,
                PartialEq,
                Ord,
                PartialOrd,
                Hash,
                Serialize,
                Deserialize,
            )]
            struct Cid(u32);
            impl RelationElement for Cid {
                const MIN_ID: Self = Self(0);
                const MAX_ID: Self = Self(u32::MAX);
            }
            impl EclassRepr for Cid {
                fn new(x: u32) -> Self {
                    Self(x)
                }
                fn inner(self) -> u32 {
                    self.0
                }
            }

            let mut elem_uf = UnionFind::<Cid>::new();
            let e0 = elem_uf.add_eclass();
            let e1 = elem_uf.add_eclass();
            let mut c_uf = UnionFind::<Cid>::new();
            let mut va = VecArena::<Cid, Cid>::default();
            let v_empty = va.intern_sym(&mut c_uf, vec![]);
            let v0 = va.intern_sym(&mut c_uf, vec![e0]);
            let v1 = va.intern_sym(&mut c_uf, vec![e1]);
            elem_uf.union(e0, e1);
            va.canonicalize_sym(&mut c_uf, elem_uf.num_uprooted(), |x| elem_uf.find(x));
            let mut va2 = roundtrip(&va);
            assert_eq!(va2.get(v_empty), &[]);
            assert_eq!(va2.intern_sym(&mut c_uf, vec![]), v_empty);
            assert!(c_uf.are_equal(v0, v1));
            assert_eq!(va2.intern_sym(&mut c_uf, vec![e0]), c_uf.find(v0));

            let mut sa = SetArena::<Cid, i64>::default();
            let s0 = sa.intern_prim(vec![3, 1, 2, 1]);
            let mut sa2 = roundtrip(&sa);
            assert_eq!(sa2.get(s0), &[1, 2, 3]);
            assert_eq!(sa2.intern_prim(vec![2, 3, 1]), s0);

            let mut ma = MapArena::<Cid, i64, i64>::default();
            let m0 = ma.intern_prim(vec![(2, 20), (1, 10), (2, 25)]);
            let mut ma2 = roundtrip(&ma);
            assert_eq!(ma2.get(m0), &[(1, 10), (2, 25)]);
            assert_eq!(ma2.intern_prim(vec![(1, 10), (2, 25)]), m0);

            // SlottedUnionFind + SlotMapArena with S_3 symmetry roundtrip
            let mut arena = SlotMapArena::new();
            let mut suf = SlottedUnionFind::<Cid>::new();
            let c = suf.add_eclass(&mut arena, 3);
            let m_id = arena.intern_sorted(&[
                (Slot(0), Slot(10)),
                (Slot(1), Slot(20)),
                (Slot(2), Slot(30)),
            ]);
            let m_sw = arena.intern_sorted(&[
                (Slot(0), Slot(20)),
                (Slot(1), Slot(10)),
                (Slot(2), Slot(30)),
            ]);
            let m_cy = arena.intern_sorted(&[
                (Slot(0), Slot(20)),
                (Slot(1), Slot(30)),
                (Slot(2), Slot(10)),
            ]);
            suf.union_applied(&mut arena, Applied::new(c, m_id), Applied::new(c, m_sw));
            suf.union_applied(&mut arena, Applied::new(c, m_id), Applied::new(c, m_cy));

            let mut arena2 = roundtrip(&arena);
            let suf2 = roundtrip(&suf);
            assert_eq!(suf2.symmetry_order(c), 6);
            assert!(suf2.are_equal_applied(
                &mut arena2,
                Applied::new(c, m_id),
                Applied::new(c, m_cy)
            ));
        }

        #[test]
        fn indexed_sorted_list_malformed_serde_panics_safely_without_ub() {
            // Craft a corrupt IndexedSortedList whose map points to out-of-bounds index 999.
            let corrupt = Val::Map(vec![
                (
                    Val::Str("map".to_owned()),
                    Val::Seq(vec![Val::Seq(vec![Val::U64(1), Val::U64(999)])]),
                ),
                (Val::Str("entries".to_owned()), Val::Seq(vec![])),
                (Val::Str("dead".to_owned()), Val::U64(0)),
            ]);
            let list: IndexedSortedList<u32, u32> =
                IndexedSortedList::deserialize(corrupt).expect("deserialize corrupt");
            let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _: Vec<u32> = list.iter(1).collect();
            }));
            assert!(
                res.is_err(),
                "corrupt OOB index must panic cleanly, never UB"
            );
        }
    }

    mod prop_tests {
        use super::*;
        use proptest::prelude::*;

        proptest! {
            #![proptest_config(ProptestConfig::with_cases(256))]
            #[test]
            fn proptest_ord_f64_laws(a_bits in any::<u64>(), b_bits in any::<u64>(), c_bits in any::<u64>()) {
                let a = OrdF64(f64::from_bits(a_bits));
                let b = OrdF64(f64::from_bits(b_bits));
                let c = OrdF64(f64::from_bits(c_bits));
                prop_assert_eq!(a, a);
                prop_assert_eq!(a == b, a.cmp(&b) == Ordering::Equal);
                prop_assert_eq!(a.partial_cmp(&b), Some(a.cmp(&b)));
                if a == b {
                    let mut ha = FxHasher::default();
                    let mut hb = FxHasher::default();
                    a.hash(&mut ha);
                    b.hash(&mut hb);
                    prop_assert_eq!(ha.finish(), hb.finish());
                }
                if a <= b && b <= c {
                    prop_assert!(a <= c);
                }
            }
        }
    }
}
