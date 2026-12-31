//! Runtime support for opt-in `:slotted` e-graphs (alpha-equivalence, bound slots,
//! redundant slot elimination, and slot-permutation symmetry groups).
//!
//! Every reference to a slotted e-class is an 8-byte `Copy` [`Applied<T>`] pairing
//! an e-class identifier `T` with a hash-consed [`SlotMapId`] in [`SlotMapArena`].
//! This lets slotted sorts reuse `oatlog`'s flat `Copy`-row tables and secondary
//! `IndexedSortedList` indexes without per-row heap allocations.

use crate::{EclassRepr, HashMap, RelationElement, ReprU32};

/// A globally unique slot (variable/binder name) in a slotted e-graph.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct Slot(pub u32);

impl Slot {
    #[inline]
    #[must_use]
    pub const fn new(id: u32) -> Self {
        Self(id)
    }

    #[inline]
    #[must_use]
    pub const fn inner(self) -> u32 {
        self.0
    }
}

impl RelationElement for Slot {
    const MIN_ID: Self = Self(0);
    const MAX_ID: Self = Self(u32::MAX);
}

impl ReprU32 for Slot {
    #[inline(always)]
    fn into_u32(self) -> u32 {
        self.0
    }
}

/// Handle to an interned bijective slot mapping `[(Slot, Slot)]` in [`SlotMapArena`].
///
/// Entries are strictly sorted by key `Slot`, and all value `Slot`s are distinct.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct SlotMapId(pub u32);

impl SlotMapId {
    /// The empty slot mapping `{}` (always at index `0`).
    pub const EMPTY: Self = Self(0);

    #[inline]
    #[must_use]
    pub const fn inner(self) -> u32 {
        self.0
    }
}

impl RelationElement for SlotMapId {
    const MIN_ID: Self = Self(0);
    const MAX_ID: Self = Self(u32::MAX);
}

impl ReprU32 for SlotMapId {
    #[inline(always)]
    fn into_u32(self) -> u32 {
        self.0
    }
}

/// An 8-byte `Copy` slotted e-class reference pairing e-class `id` with a bijective
/// slot mapping `map` from `id`'s public slots into an outer slot namespace.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct Applied<T> {
    pub id: T,
    pub map: SlotMapId,
}

impl<T> Applied<T> {
    #[inline]
    #[must_use]
    pub const fn new(id: T, map: SlotMapId) -> Self {
        Self { id, map }
    }

    #[inline]
    #[must_use]
    pub const fn closed(id: T) -> Self {
        Self {
            id,
            map: SlotMapId::EMPTY,
        }
    }
}

impl<T: RelationElement> RelationElement for Applied<T> {
    const MIN_ID: Self = Self {
        id: T::MIN_ID,
        map: SlotMapId::MIN_ID,
    };
    const MAX_ID: Self = Self {
        id: T::MAX_ID,
        map: SlotMapId::MAX_ID,
    };
}

const PREBUILT_IDENTITIES: usize = 16;

#[inline]
fn hash_pairs(pairs: &[(Slot, Slot)]) -> u64 {
    use std::hash::{Hash as _, Hasher as _};
    let mut h = crate::FxHasher::default();
    pairs.len().hash(&mut h);
    for &(k, v) in pairs {
        let packed = (u64::from(k.0) << 32) | u64::from(v.0);
        h.write_u64(packed);
    }
    h.finish()
}

/// Hash-consed arena storing bijective sorted slot mappings `[(Slot, Slot)]`
/// in a single flat contiguous buffer with zero per-entry heap allocations.
#[derive(Clone, Debug)]
pub struct SlotMapArena {
    data: Vec<(Slot, Slot)>,
    ranges: Vec<(u32, u32)>,
    intern: hashbrown::HashTable<SlotMapId>,
    /// Pre-interned identity maps `{0->0, ..., k-1->k-1}` for `0 <= k < PREBUILT_IDENTITIES`.
    identities: [SlotMapId; PREBUILT_IDENTITIES],
    /// Monotonic fresh slot allocator for rule matching and user APIs.
    next_slot: u32,
}

#[cfg(feature = "serde")]
mod serde_slot_map_arena {
    use super::{PREBUILT_IDENTITIES, Slot, SlotMapArena, SlotMapId, hash_pairs};
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    #[derive(Serialize, Deserialize)]
    struct RawArena {
        data: Vec<(Slot, Slot)>,
        ranges: Vec<(u32, u32)>,
        identities: [SlotMapId; PREBUILT_IDENTITIES],
        next_slot: u32,
    }

    impl Serialize for SlotMapArena {
        fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            RawArena {
                data: self.data.clone(),
                ranges: self.ranges.clone(),
                identities: self.identities,
                next_slot: self.next_slot,
            }
            .serialize(serializer)
        }
    }

    impl<'de> Deserialize<'de> for SlotMapArena {
        fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            let raw = RawArena::deserialize(deserializer)?;
            let mut intern = hashbrown::HashTable::with_capacity(raw.ranges.len());
            for (idx, &(off, len)) in raw.ranges.iter().enumerate() {
                let off = off as usize;
                let h = hash_pairs(&raw.data[off..off + len as usize]);
                let id = SlotMapId(idx as u32);
                let data = &raw.data;
                let ranges = &raw.ranges;
                intern.insert_unique(h, id, |&existing| {
                    let (o, l) = ranges[existing.0 as usize];
                    let o = o as usize;
                    hash_pairs(&data[o..o + l as usize])
                });
            }
            Ok(Self {
                data: raw.data,
                ranges: raw.ranges,
                intern,
                identities: raw.identities,
                next_slot: raw.next_slot,
            })
        }
    }
}

impl Default for SlotMapArena {
    fn default() -> Self {
        Self::new()
    }
}

impl SlotMapArena {
    #[must_use]
    pub fn new() -> Self {
        let mut arena = Self {
            data: Vec::with_capacity(256),
            ranges: Vec::with_capacity(64),
            intern: hashbrown::HashTable::with_capacity(64),
            identities: [SlotMapId::EMPTY; PREBUILT_IDENTITIES],
            next_slot: 0,
        };
        arena.seed_identities();
        arena
    }

    fn seed_identities(&mut self) {
        self.data.clear();
        self.ranges.clear();
        self.intern.clear();
        let mut buf = [(Slot(0), Slot(0)); PREBUILT_IDENTITIES];
        for (i, slot) in buf.iter_mut().enumerate() {
            *slot = (Slot(i as u32), Slot(i as u32));
        }
        for k in 0..PREBUILT_IDENTITIES {
            let id = self.intern_sorted(&buf[..k]);
            self.identities[k] = id;
        }
        debug_assert_eq!(self.identities[0], SlotMapId::EMPTY);
    }

    pub fn clear(&mut self) {
        self.seed_identities();
        self.next_slot = 0;
    }

    /// Snapshot the append-only arena position `(entries_len, next_slot)`.
    #[inline]
    #[must_use]
    pub fn checkpoint(&self) -> (usize, u32) {
        (self.ranges.len(), self.next_slot)
    }

    /// Roll back all slot-map entries and fresh slots allocated after `cp`.
    #[inline]
    pub fn rollback(&mut self, (saved_entries_len, saved_next_slot): (usize, u32)) {
        if self.ranges.len() > saved_entries_len {
            let saved_data_len = self.ranges[saved_entries_len].0 as usize;
            for idx in saved_entries_len..self.ranges.len() {
                let (off, len) = self.ranges[idx];
                let off = off as usize;
                let h = hash_pairs(&self.data[off..off + len as usize]);
                let target = SlotMapId(idx as u32);
                if let Ok(entry) = self.intern.find_entry(h, |&id| id == target) {
                    entry.remove();
                }
            }
            self.ranges.truncate(saved_entries_len);
            self.data.truncate(saved_data_len);
        }
        self.next_slot = saved_next_slot;
    }

    /// Allocate a fresh slot ID guaranteed distinct from all previously allocated
    /// and reserved slots.
    #[inline]
    pub fn fresh_slot(&mut self) -> Slot {
        let s = Slot(self.next_slot);
        self.next_slot = self.next_slot.checked_add(1).expect("Slot overflow");
        s
    }

    /// Ensure future `fresh_slot()` calls return values strictly greater than `s`.
    #[inline]
    pub fn observe_slot(&mut self, s: Slot) {
        if s.0 >= self.next_slot {
            self.next_slot = s.0.checked_add(1).expect("Slot overflow");
        }
    }

    /// Return the identity mapping `{Slot(0)->Slot(0), ..., Slot(k-1)->Slot(k-1)}`.
    #[inline]
    pub fn identity(&mut self, k: u32) -> SlotMapId {
        if (k as usize) < PREBUILT_IDENTITIES {
            return self.identities[k as usize];
        }
        let pairs: Vec<(Slot, Slot)> = (0..k).map(|i| (Slot(i), Slot(i))).collect();
        self.intern_sorted(&pairs)
    }

    /// Return the identity mapping over an arbitrary sorted slice of slots.
    pub fn identity_on(&mut self, slots: &[Slot]) -> SlotMapId {
        if slots.is_empty() {
            return SlotMapId::EMPTY;
        }
        if slots.len() < PREBUILT_IDENTITIES
            && slots.iter().enumerate().all(|(i, &s)| s.0 == i as u32)
        {
            return self.identities[slots.len()];
        }
        if slots.len() <= 16 {
            let mut buf = [(Slot(0), Slot(0)); 16];
            for (i, &s) in slots.iter().enumerate() {
                buf[i] = (s, s);
            }
            return self.intern_sorted(&buf[..slots.len()]);
        }
        let pairs: Vec<(Slot, Slot)> = slots.iter().map(|&s| (s, s)).collect();
        self.intern_sorted(&pairs)
    }

    /// Intern a slice of `(key, val)` pairs already strictly sorted by `key`.
    pub fn intern_sorted(&mut self, pairs: &[(Slot, Slot)]) -> SlotMapId {
        if pairs.is_empty() && !self.ranges.is_empty() {
            return SlotMapId::EMPTY;
        }
        let h = hash_pairs(pairs);
        let data = &self.data;
        let ranges = &self.ranges;
        if let Some(&id) = self.intern.find(h, |&id| {
            let (off, len) = ranges[id.0 as usize];
            let off = off as usize;
            &data[off..off + len as usize] == pairs
        }) {
            return id;
        }
        let id = SlotMapId(u32::try_from(self.ranges.len()).expect("SlotMapArena overflow"));
        let off = u32::try_from(self.data.len()).expect("SlotMapArena data overflow");
        let len = u32::try_from(pairs.len()).expect("SlotMapArena slice overflow");
        self.data.extend_from_slice(pairs);
        self.ranges.push((off, len));
        let data = &self.data;
        let ranges = &self.ranges;
        self.intern.insert_unique(h, id, |&existing| {
            let (o, l) = ranges[existing.0 as usize];
            let o = o as usize;
            hash_pairs(&data[o..o + l as usize])
        });
        id
    }

    /// Intern an unsorted slice of `(key, val)` pairs (sorts by `key`).
    pub fn intern_unsorted(&mut self, pairs: &mut [(Slot, Slot)]) -> SlotMapId {
        pairs.sort_unstable_by_key(|&(k, _)| k);
        self.intern_sorted(pairs)
    }

    #[inline]
    #[must_use]
    pub fn get(&self, id: SlotMapId) -> &[(Slot, Slot)] {
        let (off, len) = self.ranges[id.0 as usize];
        let off = off as usize;
        &self.data[off..off + len as usize]
    }

    #[inline]
    #[must_use]
    pub fn len_of(&self, id: SlotMapId) -> usize {
        self.ranges[id.0 as usize].1 as usize
    }

    /// Look up `slot` in `map`.
    #[inline]
    #[must_use]
    pub fn apply(&self, map: SlotMapId, slot: Slot) -> Option<Slot> {
        let entries = self.get(map);
        lookup_sorted(entries, slot)
    }

    /// True if `map` is the identity mapping on its domain (`k == v` for all pairs).
    #[inline]
    #[must_use]
    pub fn is_identity(&self, map: SlotMapId) -> bool {
        if (map.0 as usize) < PREBUILT_IDENTITIES {
            return true;
        }
        self.get(map).iter().all(|&(k, v)| k == v)
    }

    /// True if `a` and `b` have the exact same sorted domain of keys.
    #[inline]
    #[must_use]
    pub fn same_domain(&self, a: SlotMapId, b: SlotMapId) -> bool {
        if a == b {
            return true;
        }
        let ea = self.get(a);
        let eb = self.get(b);
        ea.len() == eb.len()
            && ea
                .iter()
                .zip(eb.iter())
                .all(|(&(ka, _), &(kb, _))| ka == kb)
    }

    /// True if `map` contains `slot` as a value (in its image/range).
    #[inline]
    #[must_use]
    pub fn contains_value(&self, map: SlotMapId, slot: Slot) -> bool {
        self.get(map).iter().any(|&(_, v)| v == slot)
    }

    /// Left-to-right composition `first ; second`: maps `k -> second[first[k]]`
    /// for every `(k, v)` in `first` whose `v` is present in `second`.
    pub fn compose(&mut self, first: SlotMapId, second: SlotMapId) -> SlotMapId {
        if first == SlotMapId::EMPTY || second == SlotMapId::EMPTY {
            return SlotMapId::EMPTY;
        }
        if self.is_identity(first) && self.same_domain(first, second) {
            return second;
        }
        if self.is_identity(second)
            && self
                .get(first)
                .iter()
                .all(|&(_, v)| self.apply(second, v).is_some())
        {
            return first;
        }
        let f = self.get(first);
        let g = self.get(second);
        let cap = f.len().min(g.len());
        if cap <= 16 {
            let mut buf = [(Slot(0), Slot(0)); 16];
            let mut len = 0usize;
            for &(k, mid) in f.iter() {
                if let Some(v) = lookup_sorted(g, mid) {
                    buf[len] = (k, v);
                    len += 1;
                }
            }
            return self.intern_sorted(&buf[..len]);
        }
        let mut out = Vec::with_capacity(cap);
        for &(k, mid) in f.iter() {
            if let Some(v) = lookup_sorted(g, mid) {
                out.push((k, v));
            }
        }
        self.intern_sorted(&out)
    }

    /// Left-to-right composition `first ; second_slice` where `second_slice` is sorted by key.
    pub fn compose_with_slice(&mut self, first: SlotMapId, second: &[(Slot, Slot)]) -> SlotMapId {
        if first == SlotMapId::EMPTY || second.is_empty() {
            return SlotMapId::EMPTY;
        }
        let f = self.get(first);
        if f.len() <= 16 {
            let mut buf = [(Slot(0), Slot(0)); 16];
            let mut len = 0usize;
            for &(k, mid) in f.iter() {
                if let Some(v) = lookup_sorted(second, mid) {
                    buf[len] = (k, v);
                    len += 1;
                }
            }
            return self.intern_sorted(&buf[..len]);
        }
        let mut out = Vec::with_capacity(f.len());
        for &(k, mid) in f.iter() {
            if let Some(v) = lookup_sorted(second, mid) {
                out.push((k, v));
            }
        }
        self.intern_sorted(&out)
    }

    /// Restrict `map` to only keys present in `domain_map` (whose keys are sorted).
    pub fn restrict_domain(&mut self, map: SlotMapId, domain_map: SlotMapId) -> SlotMapId {
        if self.same_domain(map, domain_map) {
            return map;
        }
        if map == SlotMapId::EMPTY || domain_map == SlotMapId::EMPTY {
            return SlotMapId::EMPTY;
        }
        let m = self.get(map);
        let dom = self.get(domain_map);
        let cap = m.len().min(dom.len());
        if cap <= 16 {
            let mut buf = [(Slot(0), Slot(0)); 16];
            let mut len = 0usize;
            for &(k, v) in m.iter() {
                if lookup_sorted(dom, k).is_some() {
                    buf[len] = (k, v);
                    len += 1;
                }
            }
            return self.intern_sorted(&buf[..len]);
        }
        let mut out = Vec::with_capacity(cap);
        for &(k, v) in m.iter() {
            if lookup_sorted(dom, k).is_some() {
                out.push((k, v));
            }
        }
        self.intern_sorted(&out)
    }

    /// Invert a bijective `SlotMapId`: `(k, v) -> (v, k)` sorted by new key.
    pub fn invert(&mut self, map: SlotMapId) -> SlotMapId {
        if map == SlotMapId::EMPTY || self.is_identity(map) {
            return map;
        }
        let entries = self.get(map);
        if entries.len() <= 16 {
            let mut buf = [(Slot(0), Slot(0)); 16];
            let len = entries.len();
            for (i, &(k, v)) in entries.iter().enumerate() {
                buf[i] = (v, k);
            }
            buf[..len].sort_unstable_by_key(|&(k, _)| k);
            return self.intern_sorted(&buf[..len]);
        }
        let mut inv: Vec<(Slot, Slot)> = entries.iter().map(|&(k, v)| (v, k)).collect();
        inv.sort_unstable_by_key(|&(k, _)| k);
        self.intern_sorted(&inv)
    }

    /// True if `a` and `b` have the exact same set of image/value slots (zero allocations).
    #[inline]
    #[must_use]
    pub fn same_value_set(&self, a: SlotMapId, b: SlotMapId) -> bool {
        if a == b {
            return true;
        }
        let ea = self.get(a);
        let eb = self.get(b);
        if ea.len() != eb.len() {
            return false;
        }
        ea.iter().all(|&(_, va)| eb.iter().any(|&(_, vb)| vb == va))
    }

    /// Compute the bijection `k1 -> k2` such that `m1[k1] == m2[k2]` on their shared codomain.
    pub fn match_by_value(&mut self, m1: SlotMapId, m2: SlotMapId) -> SlotMapId {
        if m1 == SlotMapId::EMPTY || m2 == SlotMapId::EMPTY {
            return SlotMapId::EMPTY;
        }
        let e1 = self.get(m1);
        let e2 = self.get(m2);
        let cap = e1.len().min(e2.len());
        if cap <= 16 {
            let mut buf = [(Slot(0), Slot(0)); 16];
            let mut len = 0usize;
            for &(k1, v1) in e1.iter() {
                if let Some(&(k2, _)) = e2.iter().find(|&&(_, v2)| v2 == v1) {
                    buf[len] = (k1, k2);
                    len += 1;
                }
            }
            return self.intern_sorted(&buf[..len]);
        }
        let mut out = Vec::with_capacity(cap);
        for &(k1, v1) in e1.iter() {
            if let Some(&(k2, _)) = e2.iter().find(|&&(_, v2)| v2 == v1) {
                out.push((k1, k2));
            }
        }
        self.intern_sorted(&out)
    }

    /// Lexicographic comparison of two slot maps by their `(key, value)` slices.
    #[inline]
    #[must_use]
    pub fn cmp_maps(&self, a: SlotMapId, b: SlotMapId) -> std::cmp::Ordering {
        self.get(a).cmp(self.get(b))
    }
}

#[inline]
fn lookup_sorted(entries: &[(Slot, Slot)], key: Slot) -> Option<Slot> {
    if entries.len() <= 8 {
        for &(k, v) in entries {
            if k == key {
                return Some(v);
            }
            if k > key {
                return None;
            }
        }
        None
    } else {
        entries
            .binary_search_by_key(&key, |&(k, _)| k)
            .ok()
            .map(|i| entries[i].1)
    }
}

/// Zero-allocation small slot map for transport extras.
/// Uses a 16-byte enum (`Empty` / `One`) with zero stack memset in the common case,
/// spilling to a boxed `Vec` only when a single row has `>= 2` fresh/private slots.
#[derive(Clone, Debug, Default)]
pub enum SlotExtras {
    #[default]
    Empty,
    One((Slot, Slot)),
    Many(Box<Vec<(Slot, Slot)>>),
}

impl SlotExtras {
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self::Empty
    }

    #[inline]
    #[must_use]
    pub fn as_slice(&self) -> &[(Slot, Slot)] {
        match self {
            Self::Empty => &[],
            Self::One(pair) => std::slice::from_ref(pair),
            Self::Many(v) => v.as_slice(),
        }
    }

    #[inline]
    pub fn push(&mut self, pair: (Slot, Slot)) {
        match self {
            Self::Empty => *self = Self::One(pair),
            Self::One(first) => {
                let first = *first;
                *self = Self::Many(Box::new(vec![first, pair]));
            }
            Self::Many(v) => v.push(pair),
        }
    }
}

/// Compact 16-byte transport map iterator for the common symmetry-free case (`Single`),
/// falling back to a boxed `Vec` iterator only when an e-class has symmetries.
#[derive(Clone, Debug)]
pub enum TransportMaps {
    Single(Option<SlotMapId>),
    Many(Box<std::vec::IntoIter<SlotMapId>>),
}

impl Iterator for TransportMaps {
    type Item = SlotMapId;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Single(slot) => slot.take(),
            Self::Many(it) => it.next(),
        }
    }
}

/// Compact iterator over matched `SlotExtras` extensions for multi-key slotted joins.
#[derive(Clone, Debug)]
pub enum MatchedExtras {
    None,
    Single(Option<SlotExtras>),
    Many(Box<std::vec::IntoIter<SlotExtras>>),
}

impl Iterator for MatchedExtras {
    type Item = SlotExtras;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::None => None,
            Self::Single(slot) => slot.take(),
            Self::Many(it) => it.next(),
        }
    }
}

/// Helper for normalizing an e-node's slots into canonical `0..k` public slots
/// and `k..k+r` private (`BindSlot`) slots with zero heap allocations for `<= 8` slots.
#[derive(Clone, Debug)]
pub struct SlotNormalizer {
    outer_len: usize,
    outer_inline: [(Slot, Slot); 8],
    outer_spill: Vec<(Slot, Slot)>,
    pub_len: usize,
    pub_inline: [Slot; 8],
    pub_spill: Vec<Slot>,
    bound_len: usize,
    bound_inline: [Slot; 4],
    bound_spill: Vec<Slot>,
}

impl Default for SlotNormalizer {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl SlotNormalizer {
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            outer_len: 0,
            outer_inline: [(Slot(0), Slot(0)); 8],
            outer_spill: Vec::new(),
            pub_len: 0,
            pub_inline: [Slot(0); 8],
            pub_spill: Vec::new(),
            bound_len: 0,
            bound_inline: [Slot(0); 4],
            bound_spill: Vec::new(),
        }
    }

    pub fn reset(&mut self) {
        self.outer_len = 0;
        self.outer_spill.clear();
        self.pub_len = 0;
        self.pub_spill.clear();
        self.bound_len = 0;
        self.bound_spill.clear();
    }

    #[inline]
    fn bound_slice(&self) -> &[Slot] {
        if self.bound_spill.is_empty() {
            &self.bound_inline[..self.bound_len]
        } else {
            &self.bound_spill
        }
    }

    #[inline]
    fn pub_slice(&self) -> &[Slot] {
        if self.pub_spill.is_empty() {
            &self.pub_inline[..self.pub_len]
        } else {
            &self.pub_spill
        }
    }

    #[inline]
    fn outer_slice(&self) -> &[(Slot, Slot)] {
        if self.outer_spill.is_empty() {
            &self.outer_inline[..self.outer_len]
        } else {
            &self.outer_spill
        }
    }

    /// Register a `BindSlot` argument of this e-node (private, not exposed in parent's slots).
    #[inline]
    pub fn mark_bound(&mut self, s: Slot) {
        if self.bound_slice().contains(&s) {
            return;
        }
        if self.bound_spill.is_empty() {
            if self.bound_len < 4 {
                self.bound_inline[self.bound_len] = s;
                self.bound_len += 1;
                return;
            }
            self.bound_spill.extend_from_slice(&self.bound_inline);
        }
        self.bound_spill.push(s);
    }

    /// Record a free `Slot` argument of this e-node (public unless bound by this e-node).
    #[inline]
    pub fn visit_slot(&mut self, s: Slot) {
        if self.bound_slice().contains(&s) || self.pub_slice().contains(&s) {
            return;
        }
        if self.pub_spill.is_empty() {
            if self.pub_len < 8 {
                self.pub_inline[self.pub_len] = s;
                self.pub_len += 1;
                return;
            }
            self.pub_spill.extend_from_slice(&self.pub_inline);
        }
        self.pub_spill.push(s);
    }

    /// Record all outer slots in a child `Applied<T>`'s slot map.
    #[inline]
    pub fn visit_applied<T>(&mut self, arena: &SlotMapArena, child: Applied<T>) {
        if child.map == SlotMapId::EMPTY {
            return;
        }
        for &(_, outer) in arena.get(child.map) {
            self.visit_slot(outer);
        }
    }

    /// Finalize the canonical renaming and return `(num_public_slots, shape_map)` where
    /// `shape_map` maps `Slot(0..k) -> outer public slots`.
    #[inline]
    pub fn finish(&mut self, arena: &mut SlotMapArena) -> (u32, SlotMapId) {
        let pub_n = self.pub_slice().len();
        let bound_n = self.bound_slice().len();
        let total = pub_n + bound_n;
        if total == 0 {
            return (0, SlotMapId::EMPTY);
        }
        let num_public = u32::try_from(pub_n).expect("too many slots");
        let total_canon = u32::try_from(total).expect("too many slots");
        arena.observe_slot(Slot(total_canon - 1));

        if total <= 8 {
            let mut shape_buf = [(Slot(0), Slot(0)); 8];
            for i in 0..pub_n {
                let outer = self.pub_inline[i];
                let canon = Slot(i as u32);
                arena.observe_slot(outer);
                shape_buf[i] = (canon, outer);
                self.outer_inline[i] = (outer, canon);
            }
            for j in 0..bound_n {
                let bound = self.bound_inline[j];
                let canon = Slot(num_public + j as u32);
                arena.observe_slot(bound);
                self.outer_inline[pub_n + j] = (bound, canon);
            }
            self.outer_len = total;
            self.outer_inline[..total].sort_unstable_by_key(|&(k, _)| k);
            let shape_map = arena.intern_sorted(&shape_buf[..pub_n]);
            return (num_public, shape_map);
        }

        self.outer_spill.clear();
        self.outer_spill.reserve(total);
        let mut shape_pairs = Vec::with_capacity(pub_n);
        let pub_s: &[Slot] = if self.pub_spill.is_empty() {
            &self.pub_inline[..self.pub_len]
        } else {
            &self.pub_spill
        };
        let bound_s: &[Slot] = if self.bound_spill.is_empty() {
            &self.bound_inline[..self.bound_len]
        } else {
            &self.bound_spill
        };
        for (i, &outer) in pub_s.iter().enumerate() {
            let canon = Slot(i as u32);
            arena.observe_slot(outer);
            shape_pairs.push((canon, outer));
            self.outer_spill.push((outer, canon));
        }
        for (j, &bound) in bound_s.iter().enumerate() {
            let canon = Slot(num_public + j as u32);
            arena.observe_slot(bound);
            self.outer_spill.push((bound, canon));
        }
        self.outer_spill.sort_unstable_by_key(|&(k, _)| k);
        let shape_map = arena.intern_sorted(&shape_pairs);
        (num_public, shape_map)
    }

    /// Rename a `Slot` (free or bound) into the canonical shape namespace.
    #[inline]
    #[must_use]
    pub fn map_slot(&self, s: Slot) -> Slot {
        lookup_sorted(self.outer_slice(), s).expect("slot must have been visited or marked bound")
    }

    /// Rename a child `Applied<T>` into the canonical shape namespace.
    #[inline]
    pub fn map_applied<T>(&self, arena: &mut SlotMapArena, child: Applied<T>) -> Applied<T> {
        if child.map == SlotMapId::EMPTY {
            return child;
        }
        let map = arena.compose_with_slice(child.map, self.outer_slice());
        Applied::new(child.id, map)
    }
}

/// Cap on the size of a single e-class's symmetry group to guard against factorial blowup
/// on high-arity symmetric expressions.
const MAX_SYMMETRY_GROUP: usize = 64;

#[derive(Copy, Clone, Debug)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
struct SlottedNode {
    /// Parent e-class ID (`== self_idx` for roots).
    parent: u32,
    /// Bijection `live_slots(parent) -> live_slots(self)` (identity on `live_slots` for roots).
    from_parent: SlotMapId,
    /// Identity `SlotMapId` over this root e-class's current live public slots.
    live_slots: SlotMapId,
}

#[derive(Clone, Debug)]
struct SlottedCheckpoint<T> {
    nodes_len: usize,
    new_saved: Vec<T>,
    uprooted_len: usize,
    uprooted_tick_start: usize,
    min_uprooted: u32,
    num_roots: usize,
    undo_nodes_pos: usize,
    undo_syms_pos: usize,
}

/// Per-sort union-find for `:slotted` e-classes, tracking slot permutations,
/// redundant slot elimination, and slot-permutation symmetry groups.
#[derive(Clone, Debug)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct SlottedUnionFind<T> {
    nodes: Vec<SlottedNode>,
    /// Side-table of non-identity slot permutations leaving a root e-class invariant.
    /// Kept out-of-line so `SlottedNode` stays a 12-byte `Copy` struct and symmetry-free
    /// theories pay a single `is_empty()` branch.
    #[cfg_attr(feature = "serde", serde(with = "crate::serde_map"))]
    symmetries: HashMap<u32, Vec<SlotMapId>>,
    new: Vec<T>,
    uprooted_log: Vec<u32>,
    uprooted_tick_start: usize,
    min_uprooted: u32,
    num_roots: usize,
    #[cfg_attr(feature = "serde", serde(skip))]
    checkpoints: Vec<SlottedCheckpoint<T>>,
    #[cfg_attr(feature = "serde", serde(skip))]
    undo_nodes: Vec<(u32, SlottedNode)>,
    #[cfg_attr(feature = "serde", serde(skip))]
    undo_syms: Vec<(u32, Option<Vec<SlotMapId>>)>,
}

impl<T> Default for SlottedUnionFind<T> {
    fn default() -> Self {
        Self {
            nodes: Vec::new(),
            symmetries: HashMap::default(),
            new: Vec::new(),
            uprooted_log: Vec::new(),
            uprooted_tick_start: 0,
            min_uprooted: u32::MAX,
            num_roots: 0,
            checkpoints: Vec::new(),
            undo_nodes: Vec::new(),
            undo_syms: Vec::new(),
        }
    }
}

impl<T: EclassRepr> SlottedUnionFind<T> {
    #[inline]
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    #[inline]
    #[must_use]
    pub fn num_roots(&self) -> usize {
        self.num_roots
    }

    #[inline]
    #[must_use]
    pub fn num_uprooted(&self) -> usize {
        self.uprooted_log.len() - self.uprooted_tick_start
    }

    #[inline]
    #[must_use]
    pub fn tick_uprooted(&self) -> &[u32] {
        &self.uprooted_log[self.uprooted_tick_start..]
    }

    #[inline]
    #[must_use]
    pub fn total_uprooted(&self) -> usize {
        self.uprooted_log.len()
    }

    #[inline]
    #[must_use]
    pub fn uprooted_since(&self, cursor: usize) -> &[u32] {
        &self.uprooted_log[cursor..]
    }

    #[inline]
    #[must_use]
    pub fn min_uprooted(&self) -> u32 {
        self.min_uprooted
    }

    #[inline]
    pub fn reset_num_uprooted(&mut self) {
        self.uprooted_tick_start = self.uprooted_log.len();
        self.min_uprooted = u32::MAX;
    }

    #[inline]
    pub fn clear(&mut self) {
        self.nodes.clear();
        self.symmetries.clear();
        self.new.clear();
        self.uprooted_log.clear();
        self.uprooted_tick_start = 0;
        self.min_uprooted = u32::MAX;
        self.num_roots = 0;
        self.checkpoints.clear();
        self.undo_nodes.clear();
        self.undo_syms.clear();
    }

    /// Push a lightweight `O(1)` checkpoint for undo-log rollback.
    #[inline]
    pub fn checkpoint(&mut self) {
        self.checkpoints.push(SlottedCheckpoint {
            nodes_len: self.nodes.len(),
            new_saved: self.new.clone(),
            uprooted_len: self.uprooted_log.len(),
            uprooted_tick_start: self.uprooted_tick_start,
            min_uprooted: self.min_uprooted,
            num_roots: self.num_roots,
            undo_nodes_pos: self.undo_nodes.len(),
            undo_syms_pos: self.undo_syms.len(),
        });
    }

    /// Discard the most recent checkpoint, keeping all changes made since it.
    #[inline]
    pub fn commit_checkpoint(&mut self) {
        self.checkpoints.pop();
        if self.checkpoints.is_empty() {
            self.undo_nodes.clear();
            self.undo_syms.clear();
        }
    }

    /// Roll back to the most recent checkpoint in `O(Δ)` time.
    #[inline]
    pub fn rollback(&mut self) {
        let Some(cp) = self.checkpoints.pop() else {
            return;
        };
        for (id, old_node) in self.undo_nodes.drain(cp.undo_nodes_pos..).rev() {
            if (id as usize) < cp.nodes_len {
                self.nodes[id as usize] = old_node;
            }
        }
        self.nodes.truncate(cp.nodes_len);
        if !self.symmetries.is_empty() {
            let max_id = cp.nodes_len as u32;
            self.symmetries.retain(|&k, _| k < max_id);
        }
        for (k, old_syms) in self.undo_syms.drain(cp.undo_syms_pos..).rev() {
            if (k as usize) < cp.nodes_len {
                match old_syms {
                    Some(v) => {
                        self.symmetries.insert(k, v);
                    }
                    None => {
                        self.symmetries.remove(&k);
                    }
                }
            }
        }
        self.new = cp.new_saved;
        self.uprooted_log.truncate(cp.uprooted_len);
        self.uprooted_tick_start = cp.uprooted_tick_start;
        self.min_uprooted = cp.min_uprooted;
        self.num_roots = cp.num_roots;
    }

    #[inline]
    fn record_node_undo(&mut self, id: u32) {
        if !self.checkpoints.is_empty() {
            let old = self.nodes[id as usize];
            self.undo_nodes.push((id, old));
        }
    }

    #[inline]
    fn record_sym_undo(&mut self, id: u32) {
        if !self.checkpoints.is_empty() {
            let old = self.symmetries.get(&id).cloned();
            self.undo_syms.push((id, old));
        }
    }

    /// Allocate a new slotted e-class with canonical public slots `Slot(0)..Slot(num_slots - 1)`.
    #[inline]
    pub fn add_eclass(&mut self, arena: &mut SlotMapArena, num_slots: u32) -> T {
        let id = u32::try_from(self.nodes.len()).expect("out of u32 slotted eclass ids");
        let live = arena.identity(num_slots);
        self.nodes.push(SlottedNode {
            parent: id,
            from_parent: live,
            live_slots: live,
        });
        let e = T::new(id);
        self.new.push(e);
        self.num_roots += 1;
        e
    }

    /// Allocate a new closed (0-slot) e-class.
    #[inline]
    pub fn add_closed(&mut self) -> T {
        let id = u32::try_from(self.nodes.len()).expect("out of u32 slotted eclass ids");
        self.nodes.push(SlottedNode {
            parent: id,
            from_parent: SlotMapId::EMPTY,
            live_slots: SlotMapId::EMPTY,
        });
        let e = T::new(id);
        self.new.push(e);
        self.num_roots += 1;
        e
    }

    #[inline]
    #[must_use]
    pub fn has_new(&self) -> bool {
        !self.new.is_empty()
    }

    #[inline]
    pub fn take_new(&mut self) -> impl Iterator<Item = T> + use<T> {
        let ret = self.new.clone().into_iter();
        self.new.clear();
        ret
    }

    /// Return the identity `SlotMapId` of live public slots for root e-class `id`.
    #[inline]
    #[must_use]
    pub fn live_slots(&self, id: T) -> SlotMapId {
        self.nodes[id.inner() as usize].live_slots
    }

    /// Return the non-identity symmetry permutations for root e-class `id`.
    #[inline]
    #[must_use]
    pub fn symmetries(&self, id: T) -> &[SlotMapId] {
        if self.symmetries.is_empty() {
            return &[];
        }
        self.symmetries.get(&id.inner()).map_or(&[], Vec::as_slice)
    }

    /// True if `id` is currently a root in the union-find.
    #[inline]
    #[must_use]
    pub fn is_root(&self, id: T) -> bool {
        let idx = id.inner();
        self.nodes[idx as usize].parent == idx
    }

    /// Find root e-class ID (without slot map composition).
    #[inline]
    #[must_use]
    pub fn find_root_imm(&self, id: T) -> T {
        let mut cur = id.inner();
        loop {
            let p = self.nodes[cur as usize].parent;
            if p == cur {
                return T::new(cur);
            }
            cur = p;
        }
    }

    /// Follow parent links from `id` to its root, returning `(root, from_root_to_id)`
    /// restricted to `root`'s current live public slots.
    #[inline]
    pub fn find_id(&self, arena: &mut SlotMapArena, id: T) -> (T, SlotMapId) {
        let idx = id.inner();
        let node = &self.nodes[idx as usize];
        if node.parent == idx {
            return (id, node.live_slots);
        }
        // Fast stack-backed chain for depth <= 8 (zero heap allocations).
        let mut stack = [SlotMapId::EMPTY; 8];
        let mut depth = 0usize;
        let mut cur = idx;
        loop {
            let n = &self.nodes[cur as usize];
            if n.parent == cur {
                let mut acc = n.live_slots;
                for i in (0..depth).rev() {
                    acc = arena.compose(acc, stack[i]);
                }
                return (T::new(cur), acc);
            }
            if depth < 8 {
                stack[depth] = n.from_parent;
                depth += 1;
                cur = n.parent;
            } else {
                let mut spill = Vec::with_capacity(16);
                spill.extend_from_slice(&stack);
                spill.push(n.from_parent);
                cur = n.parent;
                loop {
                    let m = &self.nodes[cur as usize];
                    if m.parent == cur {
                        let mut acc = m.live_slots;
                        for &from_p in spill.iter().rev() {
                            acc = arena.compose(acc, from_p);
                        }
                        return (T::new(cur), acc);
                    }
                    spill.push(m.from_parent);
                    cur = m.parent;
                }
            }
        }
    }

    /// Canonicalize an [`Applied<T>`]: follow union-find to root, drop any redundant slots,
    /// and pick the lexicographically smallest representative under `root`'s symmetry group.
    #[inline]
    pub fn find_applied(&self, arena: &mut SlotMapArena, a: Applied<T>) -> Applied<T> {
        let idx = a.id.inner();
        let node = &self.nodes[idx as usize];
        if a.map == SlotMapId::EMPTY {
            if node.parent == idx {
                return a;
            }
            return Applied::closed(self.find_root_imm(a.id));
        }
        if node.parent == idx && node.live_slots == a.map && self.symmetries(a.id).is_empty() {
            return a;
        }
        let (root, from_root) = self.find_id(arena, a.id);
        let base_map = arena.compose(from_root, a.map);
        let best_map = self.canonicalize_under_symmetries(arena, root, base_map);
        Applied::new(root, best_map)
    }

    /// Check if an [`Applied<T>`] is already completely canonical (root, exact live domain,
    /// and minimal under `root`'s symmetry group).
    #[inline]
    #[must_use]
    pub fn is_canonical_applied(&self, arena: &SlotMapArena, a: Applied<T>) -> bool {
        let idx = a.id.inner();
        let node = &self.nodes[idx as usize];
        if node.parent != idx {
            return false;
        }
        if !arena.same_domain(a.map, node.live_slots) {
            return false;
        }
        let syms = self.symmetries(a.id);
        if syms.is_empty() {
            return true;
        }
        let base = arena.get(a.map);
        for &g in syms {
            let g_entries = arena.get(g);
            // Compare `g ; a.map` against `base` without allocating.
            if cmp_composed_lt(g_entries, base, base) {
                return false;
            }
        }
        true
    }

    /// Check semantic equality of two [`Applied<T>`] references in the same outer slot namespace.
    #[inline]
    pub fn are_equal_applied(
        &self,
        arena: &mut SlotMapArena,
        a: Applied<T>,
        b: Applied<T>,
    ) -> bool {
        if a == b {
            return true;
        }
        if a.map == SlotMapId::EMPTY && b.map == SlotMapId::EMPTY {
            return self.find_root_imm(a.id) == self.find_root_imm(b.id);
        }
        self.find_applied(arena, a) == self.find_applied(arena, b)
    }

    #[inline]
    fn canonicalize_under_symmetries(
        &self,
        arena: &mut SlotMapArena,
        root: T,
        map: SlotMapId,
    ) -> SlotMapId {
        if self.symmetries.is_empty() {
            return map;
        }
        let Some(syms) = self.symmetries.get(&root.inner()) else {
            return map;
        };
        let mut best = map;
        for &g in syms {
            let cand = arena.compose(g, map);
            if arena.cmp_maps(cand, best).is_lt() {
                best = cand;
            }
        }
        best
    }

    /// Shrink root e-class `r`'s `live_slots` to the largest symmetry-closed subset
    /// whose images under `r_map` are in `allowed_values`. Returns the updated `r_map`.
    fn shrink_to_values(
        &mut self,
        arena: &mut SlotMapArena,
        r: T,
        r_map: SlotMapId,
        allowed_values: &[Slot],
    ) -> SlotMapId {
        let mut keep: Vec<Slot> = arena
            .get(r_map)
            .iter()
            .filter_map(|&(k, v)| allowed_values.contains(&v).then_some(k))
            .collect();
        let node = &self.nodes[r.inner() as usize];
        let orig_len = arena.len_of(node.live_slots);
        if keep.len() == orig_len {
            return r_map;
        }
        // Close `keep` under existing symmetries: any slot in the orbit of a dropped slot is also redundant.
        if let Some(syms) = self.symmetries.get(&r.inner()) {
            loop {
                let mut changed = false;
                for &g in syms {
                    for &(k, v) in arena.get(g) {
                        if keep.contains(&k) && !keep.contains(&v) {
                            keep.retain(|&x| x != k);
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
        }
        let new_live = arena.identity_on(&keep);
        if self.symmetries.contains_key(&r.inner()) {
            self.record_sym_undo(r.inner());
        }
        if let Some(old_syms) = self.symmetries.remove(&r.inner()) {
            let mut new_syms = Vec::new();
            for g in old_syms {
                let restricted = arena.restrict_domain(g, new_live);
                if !arena.is_identity(restricted) && !new_syms.contains(&restricted) {
                    new_syms.push(restricted);
                }
            }
            if !new_syms.is_empty() {
                self.symmetries.insert(r.inner(), new_syms);
            }
        }
        self.record_node_undo(r.inner());
        let node = &mut self.nodes[r.inner() as usize];
        node.live_slots = new_live;
        node.from_parent = new_live;
        self.mark_modified(r);
        arena.restrict_domain(r_map, new_live)
    }

    fn add_symmetry(&mut self, arena: &mut SlotMapArena, r: T, perm: SlotMapId) {
        if arena.is_identity(perm) {
            return;
        }
        if let Some(existing) = self.symmetries.get(&r.inner())
            && (existing.contains(&perm) || existing.len() >= MAX_SYMMETRY_GROUP)
        {
            return;
        }
        self.record_sym_undo(r.inner());
        let syms = self.symmetries.entry(r.inner()).or_default();
        if syms.contains(&perm) || syms.len() >= MAX_SYMMETRY_GROUP {
            return;
        }
        syms.push(perm);
        // Close finite permutation subgroup under composition.
        let mut i = 0;
        while i < syms.len() && syms.len() < MAX_SYMMETRY_GROUP {
            let a = syms[i];
            let cur_len = syms.len();
            for j in 0..cur_len {
                let b = syms[j];
                for &(x, y) in &[(a, b), (b, a)] {
                    let prod = arena.compose(x, y);
                    if !arena.is_identity(prod)
                        && !syms.contains(&prod)
                        && syms.len() < MAX_SYMMETRY_GROUP
                    {
                        syms.push(prod);
                    }
                }
            }
            i += 1;
        }
        self.mark_modified(r);
    }

    #[inline]
    fn mark_modified(&mut self, r: T) {
        let id = r.inner();
        self.uprooted_log.push(id);
        self.min_uprooted = self.min_uprooted.min(id);
    }

    /// Union two [`Applied<T>`] references in the same outer slot namespace.
    ///
    /// Handles:
    /// - Redundant slot elimination (when `range(a.map) != range(b.map)`).
    /// - Cross-class merge with exact slot bijection + symmetry conjugation.
    /// - Self-union symmetry discovery (when `a.id == b.id` with a non-trivial slot permutation).
    pub fn union_applied(
        &mut self,
        arena: &mut SlotMapArena,
        a: Applied<T>,
        b: Applied<T>,
    ) -> Applied<T> {
        let mut ra = self.find_applied(arena, a);
        let mut rb = self.find_applied(arena, b);
        if ra == rb {
            return ra;
        }

        // Zero-alloc fast path for closed terms (~90% of all unions).
        if ra.map == SlotMapId::EMPTY && rb.map == SlotMapId::EMPTY {
            let (root_id, child_id) = if ra.id.inner() < rb.id.inner() {
                (ra.id, rb.id)
            } else {
                (rb.id, ra.id)
            };
            self.record_node_undo(child_id.inner());
            let child_node = &mut self.nodes[child_id.inner() as usize];
            child_node.parent = root_id.inner();
            child_node.from_parent = SlotMapId::EMPTY;
            if !self.symmetries.is_empty() {
                if self.symmetries.contains_key(&child_id.inner()) {
                    self.record_sym_undo(child_id.inner());
                }
                self.symmetries.remove(&child_id.inner());
            }
            self.uprooted_log.push(child_id.inner());
            self.min_uprooted = self.min_uprooted.min(child_id.inner());
            self.num_roots -= 1;
            return Applied::closed(root_id);
        }

        // Iteratively shrink both sides only when their outer slot value sets differ.
        while !arena.same_value_set(ra.map, rb.map) {
            let vals_a: Vec<Slot> = arena.get(ra.map).iter().map(|&(_, v)| v).collect();
            let vals_b: Vec<Slot> = arena.get(rb.map).iter().map(|&(_, v)| v).collect();
            let common: Vec<Slot> = vals_a
                .iter()
                .copied()
                .filter(|v| vals_b.contains(v))
                .collect();
            ra.map = self.shrink_to_values(arena, ra.id, ra.map, &common);
            rb.map = self.shrink_to_values(arena, rb.id, rb.map, &common);
            if ra.id == rb.id {
                let live = self.nodes[ra.id.inner() as usize].live_slots;
                ra.map = arena.restrict_domain(ra.map, live);
                rb.map = arena.restrict_domain(rb.map, live);
            }
        }

        if ra.id == rb.id {
            if ra.map == rb.map {
                return ra;
            }
            let perm = arena.match_by_value(ra.map, rb.map);
            self.add_symmetry(arena, ra.id, perm);
            let best = self.canonicalize_under_symmetries(arena, ra.id, ra.map);
            return Applied::new(ra.id, best);
        }

        let (root_app, child_app) = if ra.id.inner() < rb.id.inner() {
            (ra, rb)
        } else {
            (rb, ra)
        };
        let root_id = root_app.id;
        let child_id = child_app.id;

        // Bijection `live_slots(root) -> live_slots(child)` matching equal outer values.
        let from_root_to_child = if root_app.map == child_app.map {
            self.nodes[root_id.inner() as usize].live_slots
        } else {
            arena.match_by_value(root_app.map, child_app.map)
        };

        let child_syms = if self.symmetries.is_empty() {
            None
        } else {
            if self.symmetries.contains_key(&child_id.inner()) {
                self.record_sym_undo(child_id.inner());
            }
            self.symmetries.remove(&child_id.inner())
        };
        self.record_node_undo(child_id.inner());
        let child_node = &mut self.nodes[child_id.inner() as usize];
        child_node.parent = root_id.inner();
        child_node.from_parent = from_root_to_child;

        self.uprooted_log.push(child_id.inner());
        self.min_uprooted = self.min_uprooted.min(child_id.inner());
        self.num_roots -= 1;

        if let Some(child_syms) = child_syms {
            let from_child_to_root = arena.invert(from_root_to_child);
            for g_child in child_syms {
                let step1 = arena.compose(from_root_to_child, g_child);
                let g_root = arena.compose(step1, from_child_to_root);
                self.add_symmetry(arena, root_id, g_root);
            }
        }

        let best = self.canonicalize_under_symmetries(arena, root_id, root_app.map);
        Applied::new(root_id, best)
    }

    /// Shrink `a`'s e-class (if needed) so all its outer slots are present in `range(target_map)`,
    /// then project `a` into `target_map`'s domain (`compose(a.map, invert(target_map))`).
    #[inline]
    pub fn project_into_shape(
        &mut self,
        arena: &mut SlotMapArena,
        a: Applied<T>,
        target_map: SlotMapId,
    ) -> Applied<T> {
        if a.map == SlotMapId::EMPTY {
            return Applied::closed(self.find_root_imm(a.id));
        }
        let mut ra = self.find_applied(arena, a);
        if ra.map == SlotMapId::EMPTY {
            return ra;
        }
        if ra.map == target_map {
            let live = self.nodes[ra.id.inner() as usize].live_slots;
            let best = self.canonicalize_under_symmetries(arena, ra.id, live);
            return Applied::new(ra.id, best);
        }
        let need_shrink = arena
            .get(ra.map)
            .iter()
            .any(|&(_, v)| !arena.contains_value(target_map, v));
        if need_shrink {
            let allowed: Vec<Slot> = arena.get(target_map).iter().map(|&(_, v)| v).collect();
            ra.map = self.shrink_to_values(arena, ra.id, ra.map, &allowed);
        }
        let inv = arena.invert(target_map);
        let projected = arena.compose(ra.map, inv);
        let best = self.canonicalize_under_symmetries(arena, ra.id, projected);
        Applied::new(ra.id, best)
    }

    /// Build the transport slot map from a matched row's shape namespace (whose output
    /// applied ID is `row_out = Applied(root, out_map)`) into a caller's outer namespace
    /// (where the bound variable is `bound = Applied(root, caller_map)`), for each symmetry
    /// permutation `g ∈ {id} ∪ symmetries(root)`.
    ///
    /// Any shape slot not in `range(out_map)` (i.e. a `BindSlot` or redundant slot) is
    /// mapped to a freshly allocated `Slot` on demand when calling [`transport_slot`] or
    /// [`transport_applied`].
    #[inline]
    pub fn iter_transport_maps(
        &self,
        arena: &mut SlotMapArena,
        row_out_map: SlotMapId,
        bound: Applied<T>,
    ) -> TransportMaps {
        if row_out_map == SlotMapId::EMPTY && bound.map == SlotMapId::EMPTY {
            return TransportMaps::Single(Some(SlotMapId::EMPTY));
        }
        let syms = self.symmetries(bound.id);
        if syms.is_empty()
            && arena.is_identity(row_out_map)
            && arena.same_domain(row_out_map, bound.map)
        {
            return TransportMaps::Single(Some(bound.map));
        }
        let out_inv = arena.invert(row_out_map);
        let base = arena.compose(out_inv, bound.map);
        if syms.is_empty() {
            return TransportMaps::Single(Some(base));
        }
        let mut maps = Vec::with_capacity(1 + syms.len());
        maps.push(base);
        for &g in syms {
            let g_bound = arena.compose(g, bound.map);
            maps.push(arena.compose(out_inv, g_bound));
        }
        TransportMaps::Many(Box::new(maps.into_iter()))
    }

    /// Match an additional bound slotted key `bound` against a stored row's `row_map`
    /// under `(transport, extras)`, trying every symmetry of `bound.id`.
    /// Returns all consistent extended `SlotExtras` maps (injective extensions of `transport ∪ extras`).
    #[inline]
    pub fn match_transport_applied(
        &self,
        arena: &mut SlotMapArena,
        transport: SlotMapId,
        extras: &SlotExtras,
        row_map: SlotMapId,
        bound: Applied<T>,
    ) -> MatchedExtras {
        if row_map == SlotMapId::EMPTY && bound.map == SlotMapId::EMPTY {
            return MatchedExtras::Single(Some(extras.clone()));
        }
        let syms = self.symmetries(bound.id);
        if syms.is_empty() {
            let row_entries = arena.get(row_map);
            let target_entries = arena.get(bound.map);
            if row_entries.len() != target_entries.len() {
                return MatchedExtras::None;
            }
            let mut cur_extras = extras.clone();
            for (&(rk, shape_s), &(tk, outer_s)) in row_entries.iter().zip(target_entries.iter()) {
                if rk != tk
                    || !match_transport_slot(arena, transport, &mut cur_extras, shape_s, outer_s)
                {
                    return MatchedExtras::None;
                }
            }
            return MatchedExtras::Single(Some(cur_extras));
        }
        let mut results = Vec::with_capacity(1);
        for sym_idx in 0..=syms.len() {
            let target_map = if sym_idx == 0 {
                bound.map
            } else {
                arena.compose(syms[sym_idx - 1], bound.map)
            };
            let row_entries = arena.get(row_map);
            let target_entries = arena.get(target_map);
            if row_entries.len() != target_entries.len() {
                continue;
            }
            let mut cur_extras = extras.clone();
            let mut ok = true;
            for (&(rk, shape_s), &(tk, outer_s)) in row_entries.iter().zip(target_entries.iter()) {
                if rk != tk
                    || !match_transport_slot(arena, transport, &mut cur_extras, shape_s, outer_s)
                {
                    ok = false;
                    break;
                }
            }
            if ok {
                results.push(cur_extras);
            }
        }
        MatchedExtras::Many(Box::new(results.into_iter()))
    }
}

/// Constrain shape slot `shape_s` to map to `expected_outer` under `(transport, extras)`.
/// Returns `true` if consistent (extending `extras` if `shape_s` was unmapped and
/// `expected_outer` is unused in `range(transport) ∪ range(extras)`), or `false` on conflict.
#[inline]
#[must_use]
pub fn match_transport_slot(
    arena: &SlotMapArena,
    transport: SlotMapId,
    extras: &mut SlotExtras,
    shape_s: Slot,
    expected_outer: Slot,
) -> bool {
    if let Some(mapped) = arena.apply(transport, shape_s) {
        return mapped == expected_outer;
    }
    if let Some(&(_, mapped)) = extras.as_slice().iter().find(|&&(k, _)| k == shape_s) {
        return mapped == expected_outer;
    }
    if arena.contains_value(transport, expected_outer)
        || extras.as_slice().iter().any(|&(_, v)| v == expected_outer)
    {
        return false;
    }
    extras.push((shape_s, expected_outer));
    true
}

/// Transport a single `Slot` (free or bound) from a matched row's shape namespace into
/// the rule match's outer namespace, allocating a fresh slot if `s` is private/redundant
/// and caching the mapping in `extras`.
#[inline]
pub fn transport_slot(
    arena: &mut SlotMapArena,
    transport: SlotMapId,
    extras: &mut SlotExtras,
    s: Slot,
) -> Slot {
    if let Some(mapped) = arena.apply(transport, s) {
        return mapped;
    }
    if let Some(&(_, mapped)) = extras.as_slice().iter().find(|&&(k, _)| k == s) {
        return mapped;
    }
    let fresh = arena.fresh_slot();
    extras.push((s, fresh));
    fresh
}

/// Transport a child `Applied<T>` from a matched row's shape namespace into the rule
/// match's outer namespace, allocating fresh slots for any private/redundant slots.
#[inline]
pub fn transport_applied<T>(
    arena: &mut SlotMapArena,
    transport: SlotMapId,
    extras: &mut SlotExtras,
    child: Applied<T>,
) -> Applied<T> {
    if child.map == SlotMapId::EMPTY {
        return child;
    }
    if transport != SlotMapId::EMPTY
        && arena.is_identity(child.map)
        && arena.same_domain(child.map, transport)
    {
        return Applied::new(child.id, transport);
    }
    let entries = arena.get(child.map);
    if entries.len() <= 16 {
        let len = entries.len();
        let mut src = [(Slot(0), Slot(0)); 16];
        src[..len].copy_from_slice(entries);
        let mut out = [(Slot(0), Slot(0)); 16];
        for i in 0..len {
            let (k, shape_s) = src[i];
            let outer_s = transport_slot(arena, transport, extras, shape_s);
            out[i] = (k, outer_s);
        }
        let map = arena.intern_sorted(&out[..len]);
        return Applied::new(child.id, map);
    }
    let child_pairs: Vec<(Slot, Slot)> = entries.to_vec();
    let mut out = Vec::with_capacity(child_pairs.len());
    for (k, shape_s) in child_pairs {
        let outer_s = transport_slot(arena, transport, extras, shape_s);
        out.push((k, outer_s));
    }
    let map = arena.intern_sorted(&out);
    Applied::new(child.id, map)
}

/// Allocation-free check whether `(g ; m)` is lexicographically strictly less than `base`.
fn cmp_composed_lt(g: &[(Slot, Slot)], m: &[(Slot, Slot)], base: &[(Slot, Slot)]) -> bool {
    // Both `g` and `base` have the exact same sorted domain of keys.
    for (&(gk, gv), &(bk, bv)) in g.iter().zip(base.iter()) {
        debug_assert_eq!(gk, bk);
        let Some(mv) = lookup_sorted(m, gv) else {
            return false;
        };
        match mv.cmp(&bv) {
            std::cmp::Ordering::Less => return true,
            std::cmp::Ordering::Greater => return false,
            std::cmp::Ordering::Equal => {}
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
    struct Expr(u32);
    impl RelationElement for Expr {
        const MIN_ID: Self = Self(0);
        const MAX_ID: Self = Self(u32::MAX);
    }
    impl EclassRepr for Expr {
        fn new(x: u32) -> Self {
            Self(x)
        }
        fn inner(self) -> u32 {
            self.0
        }
    }

    #[test]
    fn alpha_equiv_and_transitive_permutations() {
        let mut arena = SlotMapArena::new();
        let mut uf = SlottedUnionFind::<Expr>::new();
        let s0 = Slot(0);
        let s1 = Slot(1);
        let sx = arena.fresh_slot();
        let sy = arena.fresh_slot();
        let sz = arena.fresh_slot();

        let c1 = uf.add_eclass(&mut arena, 2);
        let c2 = uf.add_eclass(&mut arena, 2);
        let c3 = uf.add_eclass(&mut arena, 2);

        // c1(0->x, 1->y) == c2(0->y, 1->x)
        let m1 = arena.intern_sorted(&[(s0, sx), (s1, sy)]);
        let m2 = arena.intern_sorted(&[(s0, sy), (s1, sx)]);
        uf.union_applied(&mut arena, Applied::new(c1, m1), Applied::new(c2, m2));

        // c2(0->z, 1->x) == c3(0->x, 1->z)
        let m2b = arena.intern_sorted(&[(s0, sz), (s1, sx)]);
        let m3 = arena.intern_sorted(&[(s0, sx), (s1, sz)]);
        uf.union_applied(&mut arena, Applied::new(c2, m2b), Applied::new(c3, m3));

        // Transitivity: c1(0->x, 1->z) == c3(0->x, 1->z)
        let q1 = arena.intern_sorted(&[(s0, sx), (s1, sz)]);
        assert!(uf.are_equal_applied(&mut arena, Applied::new(c1, q1), Applied::new(c3, m3)));
        // Swapped slots must NOT be equal (no symmetry added)
        let q_swap = arena.intern_sorted(&[(s0, sz), (s1, sx)]);
        assert!(!uf.are_equal_applied(&mut arena, Applied::new(c1, q_swap), Applied::new(c3, m3)));
    }

    #[test]
    fn redundancy_drops_unused_slots_through_children() {
        let mut arena = SlotMapArena::new();
        let mut uf = SlottedUnionFind::<Expr>::new();
        let s0 = Slot(0);
        let s1 = Slot(1);
        let sx = Slot(10);
        let sy = Slot(20);

        let c_mul = uf.add_eclass(&mut arena, 2);
        let c_alias = uf.add_eclass(&mut arena, 2);
        let c_zero = uf.add_closed();

        // c_alias(0->y, 1->x) == c_mul(0->x, 1->y)
        let ma = arena.intern_sorted(&[(s0, sy), (s1, sx)]);
        let mm = arena.intern_sorted(&[(s0, sx), (s1, sy)]);
        uf.union_applied(
            &mut arena,
            Applied::new(c_alias, ma),
            Applied::new(c_mul, mm),
        );

        // Now c_mul(0->x, 1->y) == c_zero() -> both slots become redundant!
        uf.union_applied(&mut arena, Applied::new(c_mul, mm), Applied::closed(c_zero));

        let found = uf.find_applied(&mut arena, Applied::new(c_alias, ma));
        assert_eq!(found.map, SlotMapId::EMPTY);
        assert_eq!(found.id, uf.find_root_imm(c_zero));
    }

    #[test]
    fn symmetry_group_and_orbit_redundancy() {
        let mut arena = SlotMapArena::new();
        let mut uf = SlottedUnionFind::<Expr>::new();
        let s0 = Slot(0);
        let s1 = Slot(1);
        let sx = Slot(10);
        let sy = Slot(20);

        let c = uf.add_eclass(&mut arena, 2);
        let m_xy = arena.intern_sorted(&[(s0, sx), (s1, sy)]);
        let m_yx = arena.intern_sorted(&[(s0, sy), (s1, sx)]);

        // Self-union swaps s0 <-> s1 (commutativity!)
        uf.union_applied(&mut arena, Applied::new(c, m_xy), Applied::new(c, m_yx));
        assert!(uf.are_equal_applied(&mut arena, Applied::new(c, m_xy), Applied::new(c, m_yx)));
        assert!(uf.is_canonical_applied(&arena, Applied::new(c, m_xy)));
        assert!(!uf.is_canonical_applied(&arena, Applied::new(c, m_yx)));

        // Now union c(x, y) with g(x) (drops y). Because x <-> y are in the same symmetry orbit,
        // x MUST ALSO become redundant!
        let g = uf.add_eclass(&mut arena, 1);
        let m_x = arena.intern_sorted(&[(s0, sx)]);
        uf.union_applied(&mut arena, Applied::new(c, m_xy), Applied::new(g, m_x));

        let fc = uf.find_applied(&mut arena, Applied::new(c, m_xy));
        let fg = uf.find_applied(&mut arena, Applied::new(g, m_x));
        assert_eq!(fc, fg);
        assert_eq!(fc.map, SlotMapId::EMPTY);
    }

    #[test]
    fn normalizer_handles_bound_slots() {
        let mut arena = SlotMapArena::new();
        let mut uf = SlottedUnionFind::<Expr>::new();
        let var_c = uf.add_eclass(&mut arena, 1);

        // Two alpha-equivalent lambdas: (Lam s10 (Var s10)) vs (Lam s99 (Var s99))
        let mut norm = SlotNormalizer::new();

        let body1 = Applied::new(var_c, arena.intern_sorted(&[(Slot(0), Slot(10))]));
        norm.reset();
        norm.mark_bound(Slot(10));
        norm.visit_applied(&arena, body1);
        let (k1, sm1) = norm.finish(&mut arena);
        let shape1 = (norm.map_slot(Slot(10)), norm.map_applied(&mut arena, body1));

        let body2 = Applied::new(var_c, arena.intern_sorted(&[(Slot(0), Slot(99))]));
        norm.reset();
        norm.mark_bound(Slot(99));
        norm.visit_applied(&arena, body2);
        let (k2, sm2) = norm.finish(&mut arena);
        let shape2 = (norm.map_slot(Slot(99)), norm.map_applied(&mut arena, body2));

        assert_eq!(k1, 0);
        assert_eq!(k2, 0);
        assert_eq!(sm1, SlotMapId::EMPTY);
        assert_eq!(sm2, SlotMapId::EMPTY);
        assert_eq!(shape1, shape2);
    }

    mod prop_tests {
        use super::*;
        use proptest::prelude::*;

        #[derive(Clone, Debug)]
        enum Op {
            Add(u32),
            Union {
                a: usize,
                b: usize,
                perm_a: u8,
                perm_b: u8,
                drop_b: bool,
            },
            Checkpoint,
            Commit,
            Rollback,
        }

        fn op_strategy() -> impl Strategy<Value = Op> {
            prop_oneof![
                3 => (0u32..=3).prop_map(Op::Add),
                5 => (0usize..12, 0usize..12, 0u8..6, 0u8..6, any::<bool>()).prop_map(
                    |(a, b, perm_a, perm_b, drop_b)| Op::Union { a, b, perm_a, perm_b, drop_b }
                ),
                2 => Just(Op::Checkpoint),
                1 => Just(Op::Commit),
                2 => Just(Op::Rollback),
            ]
        }

        fn make_applied(
            arena: &mut SlotMapArena,
            uf: &SlottedUnionFind<Expr>,
            id: Expr,
            perm: u8,
            pool: &[Slot],
        ) -> Applied<Expr> {
            let live = uf.live_slots(id);
            let k = arena.len_of(live);
            if k == 0 {
                return Applied::closed(id);
            }
            let keys: Vec<Slot> = arena.get(live).iter().map(|&(s, _)| s).collect();
            let mut vals: Vec<Slot> = pool[..k].to_vec();
            // Deterministic permutation of `vals` using `perm`
            if k == 2 && perm % 2 == 1 {
                vals.swap(0, 1);
            } else if k == 3 {
                match perm % 6 {
                    1 => vals.swap(0, 1),
                    2 => vals.swap(1, 2),
                    3 => {
                        vals.swap(0, 1);
                        vals.swap(1, 2);
                    }
                    4 => {
                        vals.swap(1, 2);
                        vals.swap(0, 1);
                    }
                    5 => vals.swap(0, 2),
                    _ => {}
                }
            }
            let pairs: Vec<(Slot, Slot)> = keys.into_iter().zip(vals).collect();
            Applied::new(id, arena.intern_sorted(&pairs))
        }

        proptest! {
            #![proptest_config(ProptestConfig::with_cases(128))]
            #[test]
            fn proptest_slotted_uf_axioms_and_rollback(ops in prop::collection::vec(op_strategy(), 1..40)) {
                let mut arena = SlotMapArena::new();
                let mut uf = SlottedUnionFind::<Expr>::new();
                let pool: Vec<Slot> = (0..4).map(|_| arena.fresh_slot()).collect();
                let mut handles: Vec<Applied<Expr>> = Vec::new();
                let mut oracle: Vec<(
                    usize,
                    usize,
                    (usize, u32),
                    Vec<Applied<Expr>>,
                    Vec<Applied<Expr>>,
                )> = Vec::new();

                for op in ops {
                    match op {
                        Op::Add(k) => {
                            let id = uf.add_eclass(&mut arena, k);
                            let app = make_applied(&mut arena, &uf, id, 0, &pool);
                            handles.push(app);
                        }
                        Op::Union { a, b, perm_a, perm_b, drop_b } => {
                            if handles.is_empty() {
                                continue;
                            }
                            let ha = handles[a % handles.len()];
                            let hb = handles[b % handles.len()];
                            let fa = uf.find_applied(&mut arena, ha);
                            let fb = uf.find_applied(&mut arena, hb);
                            let app_a = make_applied(&mut arena, &uf, fa.id, perm_a, &pool);
                            let app_b = if drop_b {
                                let closed = uf.add_closed();
                                Applied::closed(closed)
                            } else {
                                make_applied(&mut arena, &uf, fb.id, perm_b, &pool)
                            };
                            uf.union_applied(&mut arena, app_a, app_b);
                            prop_assert!(uf.are_equal_applied(&mut arena, app_a, app_b));
                            prop_assert!(uf.are_equal_applied(&mut arena, app_b, app_a));
                        }
                        Op::Checkpoint => {
                            let snap_canon: Vec<_> = handles
                                .iter()
                                .map(|&h| uf.find_applied(&mut arena, h))
                                .collect();
                            let arena_cp = arena.checkpoint();
                            oracle.push((uf.len(), uf.num_roots(), arena_cp, handles.clone(), snap_canon));
                            uf.checkpoint();
                        }
                        Op::Commit => {
                            if oracle.pop().is_some() {
                                uf.commit_checkpoint();
                            }
                        }
                        Op::Rollback => {
                            if let Some((saved_len, saved_roots, arena_cp, saved_handles, saved_canon)) = oracle.pop() {
                                uf.rollback();
                                arena.rollback(arena_cp);
                                handles = saved_handles;
                                prop_assert_eq!(uf.len(), saved_len);
                                prop_assert_eq!(uf.num_roots(), saved_roots);
                                for (&h, &expected) in handles.iter().zip(&saved_canon) {
                                    let got = uf.find_applied(&mut arena, h);
                                    prop_assert_eq!(got, expected);
                                }
                            }
                        }
                    }

                    // Equivalence-relation invariants on all live handles:
                    for &h in &handles {
                        let f1 = uf.find_applied(&mut arena, h);
                        let f2 = uf.find_applied(&mut arena, f1);
                        prop_assert_eq!(f1, f2);
                        prop_assert!(uf.are_equal_applied(&mut arena, h, f1));
                    }
                }
            }
        }
    }
}
