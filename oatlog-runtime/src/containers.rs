//! Hash-consed, canonicalizable arenas for `Vec`, `Set`, and `Map` container sorts.
//!
//! Each arena stores a single copy of every live container in a flat `Vec<Option<Vec<_>>>`
//! indexed by container ID (using `Vec`'s non-null niche for zero size overhead) paired with
//! a `hashbrown::HashTable<Id>` index using [`crate::FxHasher`]. Uprooted container slots are
//! freed (`None`) during canonicalization.

use crate::{EclassRepr, FxHasher, UnionFind};
use hashbrown::HashTable;
use std::hash::{Hash, Hasher as _};

#[inline]
fn hash_slice<T: Hash>(slice: &[T]) -> u64 {
    let mut h = FxHasher::default();
    slice.len().hash(&mut h);
    for item in slice {
        item.hash(&mut h);
    }
    h.finish()
}

#[inline]
fn normalize_set_vec<T: Ord>(val: &mut Vec<T>) {
    if val.windows(2).all(|w| w[0] < w[1]) {
        return;
    }
    val.sort_unstable();
    val.dedup();
}

#[inline]
fn normalize_map_vec<K: Copy + Ord, V: Copy>(val: &mut Vec<(K, V)>) {
    if val.windows(2).all(|w| w[0].0 < w[1].0) {
        return;
    }
    val.sort_by_key(|&(k, _)| k);
    let len = val.len();
    let mut write = 0;
    for read in 0..len {
        if read + 1 < len && val[read].0 == val[read + 1].0 {
            continue;
        }
        val[write] = val[read];
        write += 1;
    }
    val.truncate(write);
}

#[cfg(feature = "serde")]
fn rebuild_intern_table<Id: EclassRepr, E: Eq + Hash>(entries: &[Option<Vec<E>>]) -> HashTable<Id> {
    let mut intern: HashTable<Id> = HashTable::with_capacity(entries.len());
    for (idx, slot) in entries.iter().enumerate() {
        let Some(val) = slot else {
            continue;
        };
        let h = hash_slice(val);
        let id = Id::new(u32::try_from(idx).expect("container arena overflow"));
        if intern
            .find(h, |&existing| {
                entries[existing.inner() as usize].as_deref() == Some(val.as_slice())
            })
            .is_none()
        {
            intern.insert_unique(h, id, |&existing| {
                hash_slice(entries[existing.inner() as usize].as_deref().unwrap_or(&[]))
            });
        }
    }
    intern
}

/// Interned arena for `(Vec T)` sorts.
#[derive(Clone, Debug)]
pub struct VecArena<Id, T> {
    entries: Vec<Option<Vec<T>>>,
    intern: HashTable<Id>,
    last_uprooted: usize,
}

impl<Id, T> Default for VecArena<Id, T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            intern: HashTable::new(),
            last_uprooted: 0,
        }
    }
}

#[cfg(feature = "serde")]
mod serde_vec_arena {
    use super::{VecArena, rebuild_intern_table};
    use crate::EclassRepr;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use std::hash::Hash;

    #[derive(Serialize, Deserialize)]
    struct RawVecArena<T> {
        entries: Vec<Option<Vec<T>>>,
        last_uprooted: usize,
    }

    impl<Id, T: Serialize> Serialize for VecArena<Id, T> {
        fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            #[derive(Serialize)]
            struct RawRef<'a, T> {
                entries: &'a [Option<Vec<T>>],
                last_uprooted: usize,
            }
            RawRef {
                entries: &self.entries,
                last_uprooted: self.last_uprooted,
            }
            .serialize(serializer)
        }
    }

    impl<'de, Id: EclassRepr, T: Deserialize<'de> + Eq + Hash> Deserialize<'de> for VecArena<Id, T> {
        fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            let raw = RawVecArena::<T>::deserialize(deserializer)?;
            let intern = rebuild_intern_table(&raw.entries);
            Ok(Self {
                entries: raw.entries,
                intern,
                last_uprooted: raw.last_uprooted,
            })
        }
    }
}

impl<Id: EclassRepr, T: Copy + Eq + Hash> VecArena<Id, T> {
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    #[must_use]
    pub fn get(&self, id: Id) -> &[T] {
        self.entries[id.inner() as usize].as_deref().unwrap_or(&[])
    }

    #[inline]
    fn find_interned(&self, h: u64, val: &[T]) -> Option<Id> {
        let entries = &self.entries;
        self.intern
            .find(h, |&id| {
                entries[id.inner() as usize].as_deref() == Some(val)
            })
            .copied()
    }

    #[inline]
    fn insert_intern(&mut self, h: u64, id: Id) {
        let entries = &self.entries;
        self.intern.insert_unique(h, id, |&existing| {
            hash_slice(entries[existing.inner() as usize].as_deref().unwrap_or(&[]))
        });
    }

    #[inline]
    fn remove_from_intern(&mut self, id: Id) {
        if let Some(val) = &self.entries[id.inner() as usize] {
            let h = hash_slice(val);
            if let Ok(entry) = self.intern.find_entry(h, |&existing| existing == id) {
                entry.remove();
            }
        }
    }

    /// Intern a primitive-element vector (no union-find).
    pub fn intern_prim(&mut self, val: Vec<T>) -> Id {
        let h = hash_slice(&val);
        if let Some(id) = self.find_interned(h, &val) {
            return id;
        }
        let id = Id::new(u32::try_from(self.entries.len()).expect("VecArena overflow"));
        self.entries.push(Some(val));
        self.insert_intern(h, id);
        id
    }

    /// Intern a symbolic-element vector (allocating a matching e-class in `uf`).
    pub fn intern_sym(&mut self, uf: &mut UnionFind<Id>, val: Vec<T>) -> Id {
        let h = hash_slice(&val);
        if let Some(existing) = self.find_interned(h, &val) {
            return uf.find(existing);
        }
        let id = uf.add_eclass();
        debug_assert_eq!(self.entries.len(), id.inner() as usize);
        self.entries.push(Some(val));
        self.insert_intern(h, id);
        id
    }

    /// Re-canonicalize all root vectors when the element union-find has uprooted entries.
    /// Returns `true` if any vector e-classes were unified.
    pub fn canonicalize_sym(
        &mut self,
        uf: &mut UnionFind<Id>,
        elem_uprooted: usize,
        mut canon_elem: impl FnMut(T) -> T,
    ) -> bool {
        if elem_uprooted == self.last_uprooted {
            return false;
        }
        self.last_uprooted = elem_uprooted;

        let mut progress = false;
        let len = self.entries.len();
        for idx in 0..len {
            let id = Id::new(u32::try_from(idx).expect("VecArena index overflow"));
            if uf.find(id) != id {
                continue;
            }
            let Some(old_val) = self.entries[idx].as_deref() else {
                continue;
            };
            let new_val: Vec<T> = old_val.iter().map(|&x| canon_elem(x)).collect();
            if new_val.as_slice() == old_val {
                continue;
            }
            self.remove_from_intern(id);
            let new_h = hash_slice(&new_val);
            if let Some(other) = self.find_interned(new_h, &new_val) {
                let other_root = uf.find(other);
                self.remove_from_intern(other);
                if other_root == id {
                    self.entries[idx] = Some(new_val);
                    self.insert_intern(new_h, id);
                } else {
                    self.remove_from_intern(other_root);
                    let new_root = uf.union(id, other_root);
                    let uprooted = if new_root == id { other_root } else { id };
                    self.entries[uprooted.inner() as usize] = None;
                    self.entries[new_root.inner() as usize] = Some(new_val);
                    self.insert_intern(new_h, new_root);
                    progress = true;
                }
            } else {
                self.entries[idx] = Some(new_val);
                self.insert_intern(new_h, id);
            }
        }
        progress
    }

    /// Reset tracked uprooted count after `Unification::reset_num_uprooted`.
    pub fn reset_uprooted(&mut self) {
        self.last_uprooted = 0;
    }

    /// Clear all interned entries while preserving heap allocations.
    pub fn clear(&mut self) {
        self.entries.clear();
        self.intern.clear();
        self.last_uprooted = 0;
    }
}

/// Interned arena for `(Set T)` sorts, stored as sorted deduplicated `Vec<T>` slices.
#[derive(Clone, Debug)]
pub struct SetArena<Id, T> {
    entries: Vec<Option<Vec<T>>>,
    intern: HashTable<Id>,
    last_uprooted: usize,
}

impl<Id, T> Default for SetArena<Id, T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            intern: HashTable::new(),
            last_uprooted: 0,
        }
    }
}

#[cfg(feature = "serde")]
mod serde_set_arena {
    use super::{SetArena, normalize_set_vec, rebuild_intern_table};
    use crate::EclassRepr;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use std::hash::Hash;

    #[derive(Serialize, Deserialize)]
    struct RawSetArena<T> {
        entries: Vec<Option<Vec<T>>>,
        last_uprooted: usize,
    }

    impl<Id, T: Serialize> Serialize for SetArena<Id, T> {
        fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            #[derive(Serialize)]
            struct RawRef<'a, T> {
                entries: &'a [Option<Vec<T>>],
                last_uprooted: usize,
            }
            RawRef {
                entries: &self.entries,
                last_uprooted: self.last_uprooted,
            }
            .serialize(serializer)
        }
    }

    impl<'de, Id: EclassRepr, T: Deserialize<'de> + Ord + Hash> Deserialize<'de> for SetArena<Id, T> {
        fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            let mut raw = RawSetArena::<T>::deserialize(deserializer)?;
            for v in raw.entries.iter_mut().flatten() {
                normalize_set_vec(v);
            }
            let intern = rebuild_intern_table(&raw.entries);
            Ok(Self {
                entries: raw.entries,
                intern,
                last_uprooted: raw.last_uprooted,
            })
        }
    }
}

impl<Id: EclassRepr, T: Copy + Eq + Ord + Hash> SetArena<Id, T> {
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    #[must_use]
    pub fn get(&self, id: Id) -> &[T] {
        self.entries[id.inner() as usize].as_deref().unwrap_or(&[])
    }

    #[inline]
    fn find_interned(&self, h: u64, val: &[T]) -> Option<Id> {
        let entries = &self.entries;
        self.intern
            .find(h, |&id| {
                entries[id.inner() as usize].as_deref() == Some(val)
            })
            .copied()
    }

    #[inline]
    fn insert_intern(&mut self, h: u64, id: Id) {
        let entries = &self.entries;
        self.intern.insert_unique(h, id, |&existing| {
            hash_slice(entries[existing.inner() as usize].as_deref().unwrap_or(&[]))
        });
    }

    #[inline]
    fn remove_from_intern(&mut self, id: Id) {
        if let Some(val) = &self.entries[id.inner() as usize] {
            let h = hash_slice(val);
            if let Ok(entry) = self.intern.find_entry(h, |&existing| existing == id) {
                entry.remove();
            }
        }
    }

    /// Intern a primitive-element set (sorts and deduplicates `val`).
    pub fn intern_prim(&mut self, mut val: Vec<T>) -> Id {
        normalize_set_vec(&mut val);
        let h = hash_slice(&val);
        if let Some(id) = self.find_interned(h, &val) {
            return id;
        }
        let id = Id::new(u32::try_from(self.entries.len()).expect("SetArena overflow"));
        self.entries.push(Some(val));
        self.insert_intern(h, id);
        id
    }

    /// Intern a symbolic-element set (sorts and deduplicates `val`, allocating an e-class in `uf`).
    pub fn intern_sym(&mut self, uf: &mut UnionFind<Id>, mut val: Vec<T>) -> Id {
        normalize_set_vec(&mut val);
        let h = hash_slice(&val);
        if let Some(existing) = self.find_interned(h, &val) {
            return uf.find(existing);
        }
        let id = uf.add_eclass();
        debug_assert_eq!(self.entries.len(), id.inner() as usize);
        self.entries.push(Some(val));
        self.insert_intern(h, id);
        id
    }

    /// Re-canonicalize all root sets when the element union-find has uprooted entries.
    /// Returns `true` if any set e-classes were unified.
    pub fn canonicalize_sym(
        &mut self,
        uf: &mut UnionFind<Id>,
        elem_uprooted: usize,
        mut canon_elem: impl FnMut(T) -> T,
    ) -> bool {
        if elem_uprooted == self.last_uprooted {
            return false;
        }
        self.last_uprooted = elem_uprooted;

        let mut progress = false;
        let len = self.entries.len();
        for idx in 0..len {
            let id = Id::new(u32::try_from(idx).expect("SetArena index overflow"));
            if uf.find(id) != id {
                continue;
            }
            let Some(old_val) = self.entries[idx].as_deref() else {
                continue;
            };
            let mut new_val: Vec<T> = old_val.iter().map(|&x| canon_elem(x)).collect();
            normalize_set_vec(&mut new_val);
            if new_val.as_slice() == old_val {
                continue;
            }
            self.remove_from_intern(id);
            let new_h = hash_slice(&new_val);
            if let Some(other) = self.find_interned(new_h, &new_val) {
                let other_root = uf.find(other);
                self.remove_from_intern(other);
                if other_root == id {
                    self.entries[idx] = Some(new_val);
                    self.insert_intern(new_h, id);
                } else {
                    self.remove_from_intern(other_root);
                    let new_root = uf.union(id, other_root);
                    let uprooted = if new_root == id { other_root } else { id };
                    self.entries[uprooted.inner() as usize] = None;
                    self.entries[new_root.inner() as usize] = Some(new_val);
                    self.insert_intern(new_h, new_root);
                    progress = true;
                }
            } else {
                self.entries[idx] = Some(new_val);
                self.insert_intern(new_h, id);
            }
        }
        progress
    }

    /// Reset tracked uprooted count after `Unification::reset_num_uprooted`.
    pub fn reset_uprooted(&mut self) {
        self.last_uprooted = 0;
    }

    /// Clear all interned entries while preserving heap allocations.
    pub fn clear(&mut self) {
        self.entries.clear();
        self.intern.clear();
        self.last_uprooted = 0;
    }
}

/// Interned arena for `(Map K V)` sorts, stored as key-sorted unique-key `Vec<(K, V)>` slices.
#[derive(Clone, Debug)]
pub struct MapArena<Id, K, V> {
    entries: Vec<Option<Vec<(K, V)>>>,
    intern: HashTable<Id>,
    last_uprooted: usize,
}

impl<Id, K, V> Default for MapArena<Id, K, V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            intern: HashTable::new(),
            last_uprooted: 0,
        }
    }
}

#[cfg(feature = "serde")]
mod serde_map_arena {
    use super::{MapArena, normalize_map_vec, rebuild_intern_table};
    use crate::EclassRepr;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use std::hash::Hash;

    #[derive(Serialize, Deserialize)]
    struct RawMapArena<K, V> {
        entries: Vec<Option<Vec<(K, V)>>>,
        last_uprooted: usize,
    }

    impl<Id, K: Serialize, V: Serialize> Serialize for MapArena<Id, K, V> {
        fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            #[derive(Serialize)]
            struct RawRef<'a, K, V> {
                entries: &'a [Option<Vec<(K, V)>>],
                last_uprooted: usize,
            }
            RawRef {
                entries: &self.entries,
                last_uprooted: self.last_uprooted,
            }
            .serialize(serializer)
        }
    }

    impl<
        'de,
        Id: EclassRepr,
        K: Deserialize<'de> + Copy + Ord + Hash,
        V: Deserialize<'de> + Copy + Eq + Hash,
    > Deserialize<'de> for MapArena<Id, K, V>
    {
        fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            let mut raw = RawMapArena::<K, V>::deserialize(deserializer)?;
            for v in raw.entries.iter_mut().flatten() {
                normalize_map_vec(v);
            }
            let intern = rebuild_intern_table(&raw.entries);
            Ok(Self {
                entries: raw.entries,
                intern,
                last_uprooted: raw.last_uprooted,
            })
        }
    }
}

impl<Id: EclassRepr, K: Copy + Eq + Ord + Hash, V: Copy + Eq + Hash> MapArena<Id, K, V> {
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    #[must_use]
    pub fn get(&self, id: Id) -> &[(K, V)] {
        self.entries[id.inner() as usize].as_deref().unwrap_or(&[])
    }

    #[inline]
    fn find_interned(&self, h: u64, val: &[(K, V)]) -> Option<Id> {
        let entries = &self.entries;
        self.intern
            .find(h, |&id| {
                entries[id.inner() as usize].as_deref() == Some(val)
            })
            .copied()
    }

    #[inline]
    fn insert_intern(&mut self, h: u64, id: Id) {
        let entries = &self.entries;
        self.intern.insert_unique(h, id, |&existing| {
            hash_slice(entries[existing.inner() as usize].as_deref().unwrap_or(&[]))
        });
    }

    #[inline]
    fn remove_from_intern(&mut self, id: Id) {
        if let Some(val) = &self.entries[id.inner() as usize] {
            let h = hash_slice(val);
            if let Ok(entry) = self.intern.find_entry(h, |&existing| existing == id) {
                entry.remove();
            }
        }
    }

    /// Intern a primitive-element map (sorts by key and deduplicates keeping last value).
    pub fn intern_prim(&mut self, mut val: Vec<(K, V)>) -> Id {
        normalize_map_vec(&mut val);
        let h = hash_slice(&val);
        if let Some(id) = self.find_interned(h, &val) {
            return id;
        }
        let id = Id::new(u32::try_from(self.entries.len()).expect("MapArena overflow"));
        self.entries.push(Some(val));
        self.insert_intern(h, id);
        id
    }

    /// Intern a symbolic-element map (sorts by key keeping last value, allocating an e-class in `uf`).
    pub fn intern_sym(&mut self, uf: &mut UnionFind<Id>, mut val: Vec<(K, V)>) -> Id {
        normalize_map_vec(&mut val);
        let h = hash_slice(&val);
        if let Some(existing) = self.find_interned(h, &val) {
            return uf.find(existing);
        }
        let id = uf.add_eclass();
        debug_assert_eq!(self.entries.len(), id.inner() as usize);
        self.entries.push(Some(val));
        self.insert_intern(h, id);
        id
    }

    /// Re-canonicalize all root maps when the key or value union-finds have uprooted entries.
    /// Uses a single callback [`MapCanonOp`] -> [`MapCanonOut`] so key and value union-finds
    /// may alias the same sort without borrow-checker conflicts.
    pub fn canonicalize_sym(
        &mut self,
        uf: &mut UnionFind<Id>,
        dep_uprooted: usize,
        mut step: impl FnMut(MapCanonOp<K, V>) -> MapCanonOut<K, V>,
    ) -> bool {
        if dep_uprooted == self.last_uprooted {
            return false;
        }
        self.last_uprooted = dep_uprooted;

        let mut progress = false;
        let len = self.entries.len();
        for idx in 0..len {
            let id = Id::new(u32::try_from(idx).expect("MapArena index overflow"));
            if uf.find(id) != id {
                continue;
            }
            let Some(old_val) = self.entries[idx].as_deref() else {
                continue;
            };
            let mut raw: Vec<(K, V)> = Vec::with_capacity(old_val.len());
            for &(k, v) in old_val {
                let MapCanonOut::Key(ck) = step(MapCanonOp::CanonKey(k)) else {
                    unreachable!();
                };
                let MapCanonOut::Val(cv) = step(MapCanonOp::CanonVal(v)) else {
                    unreachable!();
                };
                raw.push((ck, cv));
            }
            raw.sort_by_key(|&(k, _)| k);
            let mut new_val: Vec<(K, V)> = Vec::with_capacity(raw.len());
            for (ck, cv) in raw {
                if let Some(last) = new_val.last_mut()
                    && last.0 == ck
                {
                    let MapCanonOut::Merged(merged, did_union) =
                        step(MapCanonOp::MergeVal(last.1, cv))
                    else {
                        unreachable!();
                    };
                    progress |= did_union;
                    last.1 = merged;
                } else {
                    new_val.push((ck, cv));
                }
            }
            if new_val.as_slice() == old_val {
                continue;
            }
            self.remove_from_intern(id);
            let new_h = hash_slice(&new_val);
            if let Some(other) = self.find_interned(new_h, &new_val) {
                let other_root = uf.find(other);
                self.remove_from_intern(other);
                if other_root == id {
                    self.entries[idx] = Some(new_val);
                    self.insert_intern(new_h, id);
                } else {
                    self.remove_from_intern(other_root);
                    let new_root = uf.union(id, other_root);
                    let uprooted = if new_root == id { other_root } else { id };
                    self.entries[uprooted.inner() as usize] = None;
                    self.entries[new_root.inner() as usize] = Some(new_val);
                    self.insert_intern(new_h, new_root);
                    progress = true;
                }
            } else {
                self.entries[idx] = Some(new_val);
                self.insert_intern(new_h, id);
            }
        }
        progress
    }

    /// Reset tracked uprooted count after `Unification::reset_num_uprooted`.
    pub fn reset_uprooted(&mut self) {
        self.last_uprooted = 0;
    }

    /// Clear all interned entries while preserving heap allocations.
    pub fn clear(&mut self) {
        self.entries.clear();
        self.intern.clear();
        self.last_uprooted = 0;
    }
}

/// Callback input for [`MapArena::canonicalize_sym`].
#[derive(Copy, Clone, Debug)]
pub enum MapCanonOp<K, V> {
    CanonKey(K),
    CanonVal(V),
    MergeVal(V, V),
}

/// Callback output for [`MapArena::canonicalize_sym`].
#[derive(Copy, Clone, Debug)]
pub enum MapCanonOut<K, V> {
    Key(K),
    Val(V),
    Merged(V, bool),
}

// ---------------------------------------------------------------------------
// Sorted-slice helpers for Set and Map container operations
// ---------------------------------------------------------------------------

/// Binary-search membership test on a sorted unique set slice.
#[inline]
#[must_use]
pub fn set_contains<T: Ord>(set: &[T], item: &T) -> bool {
    set.binary_search(item).is_ok()
}

/// Return a new sorted unique set with `item` inserted.
#[inline]
#[must_use]
pub fn set_insert<T: Copy + Ord>(set: &[T], item: T) -> Vec<T> {
    match set.binary_search(&item) {
        Ok(_) => set.to_vec(),
        Err(pos) => {
            let mut out = Vec::with_capacity(set.len() + 1);
            out.extend_from_slice(&set[..pos]);
            out.push(item);
            out.extend_from_slice(&set[pos..]);
            out
        }
    }
}

/// Return a new sorted unique set with `item` removed.
#[inline]
#[must_use]
pub fn set_remove<T: Copy + Ord>(set: &[T], item: &T) -> Vec<T> {
    match set.binary_search(item) {
        Ok(pos) => {
            let mut out = Vec::with_capacity(set.len() - 1);
            out.extend_from_slice(&set[..pos]);
            out.extend_from_slice(&set[pos + 1..]);
            out
        }
        Err(_) => set.to_vec(),
    }
}

/// Two-pointer sorted union `a ∪ b`.
#[must_use]
pub fn set_union<T: Copy + Ord>(a: &[T], b: &[T]) -> Vec<T> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => {
                out.push(a[i]);
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                out.push(b[j]);
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                out.push(a[i]);
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}

/// Two-pointer sorted intersection `a ∩ b`.
#[must_use]
pub fn set_intersect<T: Copy + Ord>(a: &[T], b: &[T]) -> Vec<T> {
    let mut out = Vec::with_capacity(a.len().min(b.len()));
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => i += 1,
            std::cmp::Ordering::Greater => j += 1,
            std::cmp::Ordering::Equal => {
                out.push(a[i]);
                i += 1;
                j += 1;
            }
        }
    }
    out
}

/// Two-pointer sorted difference `a \ b`.
#[must_use]
pub fn set_diff<T: Copy + Ord>(a: &[T], b: &[T]) -> Vec<T> {
    let mut out = Vec::with_capacity(a.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => {
                out.push(a[i]);
                i += 1;
            }
            std::cmp::Ordering::Greater => j += 1,
            std::cmp::Ordering::Equal => {
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&a[i..]);
    out
}

/// Binary-search lookup on a key-sorted unique-key map slice.
#[inline]
#[must_use]
pub fn map_get<K: Ord, V: Copy>(map: &[(K, V)], key: &K) -> Option<V> {
    map.binary_search_by_key(&key, |(k, _)| k)
        .ok()
        .map(|pos| map[pos].1)
}

/// Binary-search key membership test on a key-sorted unique-key map slice.
#[inline]
#[must_use]
pub fn map_contains<K: Ord, V>(map: &[(K, V)], key: &K) -> bool {
    map.binary_search_by_key(&key, |(k, _)| k).is_ok()
}

/// Return a new key-sorted unique-key map with `(key, val)` inserted or updated.
#[inline]
#[must_use]
pub fn map_insert<K: Copy + Ord, V: Copy>(map: &[(K, V)], key: K, val: V) -> Vec<(K, V)> {
    match map.binary_search_by_key(&key, |&(k, _)| k) {
        Ok(pos) => {
            let mut out = map.to_vec();
            out[pos].1 = val;
            out
        }
        Err(pos) => {
            let mut out = Vec::with_capacity(map.len() + 1);
            out.extend_from_slice(&map[..pos]);
            out.push((key, val));
            out.extend_from_slice(&map[pos..]);
            out
        }
    }
}

/// Return a new key-sorted unique-key map with `key` removed.
#[inline]
#[must_use]
pub fn map_remove<K: Copy + Ord, V: Copy>(map: &[(K, V)], key: &K) -> Vec<(K, V)> {
    match map.binary_search_by_key(&key, |(k, _)| k) {
        Ok(pos) => {
            let mut out = Vec::with_capacity(map.len() - 1);
            out.extend_from_slice(&map[..pos]);
            out.extend_from_slice(&map[pos + 1..]);
            out
        }
        Err(_) => map.to_vec(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::RelationElement;

    #[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
    #[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
    struct Elem(u32);
    impl RelationElement for Elem {
        const MIN_ID: Self = Self(0);
        const MAX_ID: Self = Self(u32::MAX);
    }
    impl EclassRepr for Elem {
        fn new(x: u32) -> Self {
            Self(x)
        }
        fn inner(self) -> u32 {
            self.0
        }
    }

    #[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
    #[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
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

    #[test]
    fn vec_arena_canon_frees_uprooted_and_dedups() {
        let mut elem_uf = UnionFind::<Elem>::new();
        let e0 = elem_uf.add_eclass();
        let e1 = elem_uf.add_eclass();
        let mut c_uf = UnionFind::<Cid>::new();
        let mut arena = VecArena::<Cid, Elem>::default();

        let empty = arena.intern_sym(&mut c_uf, vec![]);
        let v0 = arena.intern_sym(&mut c_uf, vec![e0, e1]);
        let v1 = arena.intern_sym(&mut c_uf, vec![e1, e0]);
        assert_ne!(v0, v1);

        elem_uf.union(e0, e1);
        let changed =
            arena.canonicalize_sym(&mut c_uf, elem_uf.num_uprooted(), |x| elem_uf.find(x));
        assert!(changed);
        assert!(c_uf.are_equal(v0, v1));
        let root = c_uf.find(v0);
        let uprooted = if root == v0 { v1 } else { v0 };
        assert_eq!(arena.get(root), &[e0, e0]);
        // Uprooted entry is freed (None).
        assert!(arena.entries[uprooted.inner() as usize].is_none());
        // Legitimate empty container is still live and distinct.
        assert!(arena.entries[empty.inner() as usize].is_some());
        assert_eq!(arena.intern_sym(&mut c_uf, vec![]), empty);
        assert_eq!(arena.intern_sym(&mut c_uf, vec![e0, e0]), root);
    }

    #[test]
    fn set_arena_sorts_dedups_and_canonicalizes() {
        let mut elem_uf = UnionFind::<Elem>::new();
        let e0 = elem_uf.add_eclass();
        let e1 = elem_uf.add_eclass();
        let e2 = elem_uf.add_eclass();
        let mut c_uf = UnionFind::<Cid>::new();
        let mut arena = SetArena::<Cid, Elem>::default();

        let s0 = arena.intern_sym(&mut c_uf, vec![e2, e0, e2]);
        let s1 = arena.intern_sym(&mut c_uf, vec![e1, e2]);
        assert_eq!(arena.get(s0), &[e0, e2]);
        assert_eq!(arena.intern_sym(&mut c_uf, vec![e0, e2]), s0);

        elem_uf.union(e0, e1);
        let changed =
            arena.canonicalize_sym(&mut c_uf, elem_uf.num_uprooted(), |x| elem_uf.find(x));
        assert!(changed);
        assert!(c_uf.are_equal(s0, s1));
        let root = c_uf.find(s0);
        let uprooted = if root == s0 { s1 } else { s0 };
        assert_eq!(arena.get(root), &[e0, e2]);
        assert!(arena.entries[uprooted.inner() as usize].is_none());
    }

    #[test]
    fn map_arena_last_value_wins_and_merges_on_canon() {
        let mut elem_uf = UnionFind::<Elem>::new();
        let k0 = elem_uf.add_eclass();
        let k1 = elem_uf.add_eclass();
        let v0 = elem_uf.add_eclass();
        let v1 = elem_uf.add_eclass();
        let mut c_uf = UnionFind::<Cid>::new();
        let mut arena = MapArena::<Cid, Elem, Elem>::default();

        // Duplicate key keeps last value.
        let m_dup = arena.intern_prim(vec![(k1, v0), (k0, v0), (k1, v1)]);
        assert_eq!(arena.get(m_dup), &[(k0, v0), (k1, v1)]);

        // Symbolic canonicalization merges colliding keys' values.
        arena.clear();
        let m0 = arena.intern_sym(&mut c_uf, vec![(k0, v0), (k1, v1)]);
        let m1 = arena.intern_sym(&mut c_uf, vec![(k0, v0)]);
        elem_uf.union(k0, k1);
        let changed = arena.canonicalize_sym(&mut c_uf, elem_uf.num_uprooted(), |op| match op {
            MapCanonOp::CanonKey(k) => MapCanonOut::Key(elem_uf.find(k)),
            MapCanonOp::CanonVal(v) => MapCanonOut::Val(elem_uf.find(v)),
            MapCanonOp::MergeVal(a, b) => {
                let ra = elem_uf.find(a);
                let rb = elem_uf.find(b);
                if ra == rb {
                    MapCanonOut::Merged(ra, false)
                } else {
                    MapCanonOut::Merged(elem_uf.union(ra, rb), true)
                }
            }
        });
        assert!(changed);
        assert!(elem_uf.are_equal(v0, v1));
        assert!(c_uf.are_equal(m0, m1));
        let root = c_uf.find(m0);
        let uprooted = if root == m0 { m1 } else { m0 };
        assert_eq!(arena.get(root), &[(k0, elem_uf.find(v0))]);
        assert!(arena.entries[uprooted.inner() as usize].is_none());
    }

    #[test]
    fn set_and_map_slice_helpers() {
        let a = [1_i64, 3, 5, 7];
        let b = [2_i64, 3, 6, 7, 9];
        assert!(set_contains(&a, &3));
        assert!(!set_contains(&a, &4));
        assert_eq!(set_insert(&a, 4), vec![1, 3, 4, 5, 7]);
        assert_eq!(set_insert(&a, 3), vec![1, 3, 5, 7]);
        assert_eq!(set_remove(&a, &5), vec![1, 3, 7]);
        assert_eq!(set_remove(&a, &4), vec![1, 3, 5, 7]);
        assert_eq!(set_union(&a, &b), vec![1, 2, 3, 5, 6, 7, 9]);
        assert_eq!(set_intersect(&a, &b), vec![3, 7]);
        assert_eq!(set_diff(&a, &b), vec![1, 5]);

        let m = [(1_i64, 10_i64), (3, 30), (5, 50)];
        assert_eq!(map_get(&m, &3), Some(30));
        assert_eq!(map_get(&m, &2), None);
        assert!(map_contains(&m, &5));
        assert!(!map_contains(&m, &4));
        assert_eq!(
            map_insert(&m, 2, 20),
            vec![(1, 10), (2, 20), (3, 30), (5, 50)]
        );
        assert_eq!(map_insert(&m, 3, 300), vec![(1, 10), (3, 300), (5, 50)]);
        assert_eq!(map_remove(&m, &3), vec![(1, 10), (5, 50)]);
        assert_eq!(map_remove(&m, &4), vec![(1, 10), (3, 30), (5, 50)]);
    }

    #[cfg(feature = "serde")]
    #[test]
    fn container_arenas_serde_roundtrip() {
        let mut elem_uf = UnionFind::<Elem>::new();
        let e0 = elem_uf.add_eclass();
        let e1 = elem_uf.add_eclass();
        let mut c_uf = UnionFind::<Cid>::new();

        // VecArena with empty + uprooted slot
        let mut va = VecArena::<Cid, Elem>::default();
        let ve = va.intern_sym(&mut c_uf, vec![]);
        let v0 = va.intern_sym(&mut c_uf, vec![e0]);
        let v1 = va.intern_sym(&mut c_uf, vec![e1]);
        elem_uf.union(e0, e1);
        va.canonicalize_sym(&mut c_uf, elem_uf.num_uprooted(), |x| elem_uf.find(x));

        let mut sa = SetArena::<Cid, i64>::default();
        let s0 = sa.intern_prim(vec![3, 1, 2, 1]);
        let mut ma = MapArena::<Cid, i64, i64>::default();
        let m0 = ma.intern_prim(vec![(2, 20), (1, 10), (2, 25)]);

        fn assert_serde<T: serde::Serialize + for<'de> serde::Deserialize<'de>>() {}
        assert_serde::<VecArena<Cid, Elem>>();
        assert_serde::<SetArena<Cid, i64>>();
        assert_serde::<MapArena<Cid, i64, i64>>();

        assert_eq!(va.get(ve), &[]);
        assert_eq!(va.get(c_uf.find(v0)), &[e0]);
        assert_eq!(c_uf.find(v0), c_uf.find(v1));
        assert_eq!(sa.get(s0), &[1, 2, 3]);
        assert_eq!(ma.get(m0), &[(1, 10), (2, 25)]);
    }

    mod prop_tests {
        use super::*;
        use proptest::prelude::*;
        use std::collections::{BTreeMap, BTreeSet};

        proptest! {
            #![proptest_config(ProptestConfig::with_cases(128))]
            #[test]
            fn proptest_set_ops_match_btreeset(
                a_raw in prop::collection::vec(0_i64..20, 0..16),
                b_raw in prop::collection::vec(0_i64..20, 0..16),
                x in 0_i64..20,
            ) {
                let mut a_set: BTreeSet<i64> = a_raw.iter().copied().collect();
                let b_set: BTreeSet<i64> = b_raw.iter().copied().collect();
                let a: Vec<i64> = a_set.iter().copied().collect();
                let b: Vec<i64> = b_set.iter().copied().collect();

                prop_assert_eq!(set_contains(&a, &x), a_set.contains(&x));
                let mut ins = a_set.clone();
                ins.insert(x);
                prop_assert_eq!(set_insert(&a, x), ins.into_iter().collect::<Vec<_>>());
                a_set.remove(&x);
                prop_assert_eq!(set_remove(&a, &x), a_set.into_iter().collect::<Vec<_>>());

                let a_set: BTreeSet<i64> = a.iter().copied().collect();
                prop_assert_eq!(set_union(&a, &b), a_set.union(&b_set).copied().collect::<Vec<_>>());
                prop_assert_eq!(set_intersect(&a, &b), a_set.intersection(&b_set).copied().collect::<Vec<_>>());
                prop_assert_eq!(set_diff(&a, &b), a_set.difference(&b_set).copied().collect::<Vec<_>>());
            }

            #[test]
            fn proptest_map_ops_match_btreemap(
                raw in prop::collection::vec((0_i64..15, 0_i64..100), 0..20),
                k in 0_i64..15,
                v in 0_i64..100,
            ) {
                let mut arena = MapArena::<Cid, i64, i64>::default();
                let id = arena.intern_prim(raw.clone());
                let mut expected: BTreeMap<i64, i64> = BTreeMap::new();
                for (rk, rv) in raw {
                    expected.insert(rk, rv);
                }
                let expected_vec: Vec<(i64, i64)> = expected.iter().map(|(&a, &b)| (a, b)).collect();
                prop_assert_eq!(arena.get(id), expected_vec.as_slice());

                prop_assert_eq!(map_get(arena.get(id), &k), expected.get(&k).copied());
                prop_assert_eq!(map_contains(arena.get(id), &k), expected.contains_key(&k));

                let mut ins = expected.clone();
                ins.insert(k, v);
                prop_assert_eq!(
                    map_insert(arena.get(id), k, v),
                    ins.into_iter().collect::<Vec<_>>()
                );
                let mut rem = expected;
                rem.remove(&k);
                prop_assert_eq!(
                    map_remove(arena.get(id), &k),
                    rem.into_iter().collect::<Vec<_>>()
                );
            }
        }
    }
}
