//! Hash-consed, canonicalizable arenas for `Vec`, `Set`, and `Map` container sorts.

use crate::{EclassRepr, HashMap, UnionFind};
use std::{
    collections::{BTreeMap, BTreeSet},
    hash::Hash,
};

#[cfg(feature = "serde")]
mod serde_btreemap_vec {
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use std::collections::BTreeMap;

    pub fn serialize<S, K, V>(entries: &[BTreeMap<K, V>], serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
        K: Serialize,
        V: Serialize,
    {
        let seq: Vec<Vec<(&K, &V)>> = entries.iter().map(|m| m.iter().collect()).collect();
        seq.serialize(serializer)
    }

    pub fn deserialize<'de, D, K, V>(deserializer: D) -> Result<Vec<BTreeMap<K, V>>, D::Error>
    where
        D: Deserializer<'de>,
        K: Deserialize<'de> + Ord,
        V: Deserialize<'de>,
    {
        let seq = Vec::<Vec<(K, V)>>::deserialize(deserializer)?;
        Ok(seq.into_iter().map(|m| m.into_iter().collect()).collect())
    }
}

#[cfg(feature = "serde")]
mod serde_btreemap_hash {
    use crate::HashMap;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use std::{collections::BTreeMap, hash::Hash};

    pub fn serialize<S, K, V, Id>(
        map: &HashMap<BTreeMap<K, V>, Id>,
        serializer: S,
    ) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
        K: Serialize,
        V: Serialize,
        Id: Serialize,
    {
        let entries: Vec<(Vec<(&K, &V)>, &Id)> =
            map.iter().map(|(k, id)| (k.iter().collect(), id)).collect();
        entries.serialize(serializer)
    }

    pub fn deserialize<'de, D, K, V, Id>(
        deserializer: D,
    ) -> Result<HashMap<BTreeMap<K, V>, Id>, D::Error>
    where
        D: Deserializer<'de>,
        K: Deserialize<'de> + Ord + Hash,
        V: Deserialize<'de> + Hash + Eq,
        Id: Deserialize<'de>,
    {
        let entries = Vec::<(Vec<(K, V)>, Id)>::deserialize(deserializer)?;
        Ok(entries
            .into_iter()
            .map(|(k, id)| (k.into_iter().collect(), id))
            .collect())
    }
}

/// Interned arena for `(Vec T)` sorts.
#[derive(Clone, Debug)]
#[cfg_attr(
    feature = "serde",
    derive(serde::Serialize, serde::Deserialize),
    serde(bound(
        serialize = "Id: serde::Serialize, T: serde::Serialize + Eq + Hash",
        deserialize = "Id: serde::Deserialize<'de>, T: serde::Deserialize<'de> + Eq + Hash"
    ))
)]
pub struct VecArena<Id, T> {
    entries: Vec<Vec<T>>,
    #[cfg_attr(feature = "serde", serde(with = "crate::serde_map"))]
    intern: HashMap<Vec<T>, Id>,
    last_uprooted: usize,
}

impl<Id, T> Default for VecArena<Id, T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            intern: HashMap::default(),
            last_uprooted: 0,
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
        &self.entries[id.inner() as usize]
    }

    /// Intern a primitive-element vector (no union-find).
    pub fn intern_prim(&mut self, val: Vec<T>) -> Id {
        if let Some(&id) = self.intern.get(&val) {
            return id;
        }
        let id = Id::new(u32::try_from(self.entries.len()).expect("VecArena overflow"));
        self.entries.push(val.clone());
        self.intern.insert(val, id);
        id
    }

    /// Intern a symbolic-element vector (allocating a matching e-class in `uf`).
    pub fn intern_sym(&mut self, uf: &mut UnionFind<Id>, val: Vec<T>) -> Id {
        if let Some(&existing) = self.intern.get(&val) {
            return uf.find(existing);
        }
        let id = uf.add_eclass();
        debug_assert_eq!(self.entries.len(), id.inner() as usize);
        self.entries.push(val.clone());
        self.intern.insert(val, id);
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
            let new_val: Vec<T> = self.entries[idx].iter().map(|&x| canon_elem(x)).collect();
            if new_val == self.entries[idx] {
                continue;
            }
            if self.intern.get(&self.entries[idx]).copied() == Some(id) {
                self.intern.remove(&self.entries[idx]);
            }
            if let Some(&other) = self.intern.get(&new_val) {
                let other_root = uf.find(other);
                if other_root == id {
                    self.entries[idx].clone_from(&new_val);
                    self.intern.insert(new_val, id);
                } else {
                    let new_root = uf.union(id, other_root);
                    self.entries[new_root.inner() as usize].clone_from(&new_val);
                    self.intern.insert(new_val, new_root);
                    progress = true;
                }
            } else {
                self.entries[idx].clone_from(&new_val);
                self.intern.insert(new_val, id);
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

/// Interned arena for `(Set T)` sorts.
#[derive(Clone, Debug)]
#[cfg_attr(
    feature = "serde",
    derive(serde::Serialize, serde::Deserialize),
    serde(bound(
        serialize = "Id: serde::Serialize, T: serde::Serialize + Ord + Hash",
        deserialize = "Id: serde::Deserialize<'de>, T: serde::Deserialize<'de> + Ord + Hash"
    ))
)]
pub struct SetArena<Id, T> {
    entries: Vec<BTreeSet<T>>,
    #[cfg_attr(feature = "serde", serde(with = "crate::serde_map"))]
    intern: HashMap<BTreeSet<T>, Id>,
    last_uprooted: usize,
}

impl<Id, T> Default for SetArena<Id, T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            intern: HashMap::default(),
            last_uprooted: 0,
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
    pub fn get(&self, id: Id) -> &BTreeSet<T> {
        &self.entries[id.inner() as usize]
    }

    /// Intern a primitive-element set (no union-find).
    pub fn intern_prim(&mut self, val: BTreeSet<T>) -> Id {
        if let Some(&id) = self.intern.get(&val) {
            return id;
        }
        let id = Id::new(u32::try_from(self.entries.len()).expect("SetArena overflow"));
        self.entries.push(val.clone());
        self.intern.insert(val, id);
        id
    }

    /// Intern a symbolic-element set (allocating a matching e-class in `uf`).
    pub fn intern_sym(&mut self, uf: &mut UnionFind<Id>, val: BTreeSet<T>) -> Id {
        if let Some(&existing) = self.intern.get(&val) {
            return uf.find(existing);
        }
        let id = uf.add_eclass();
        debug_assert_eq!(self.entries.len(), id.inner() as usize);
        self.entries.push(val.clone());
        self.intern.insert(val, id);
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
            let new_val: BTreeSet<T> = self.entries[idx].iter().map(|&x| canon_elem(x)).collect();
            if new_val == self.entries[idx] {
                continue;
            }
            if self.intern.get(&self.entries[idx]).copied() == Some(id) {
                self.intern.remove(&self.entries[idx]);
            }
            if let Some(&other) = self.intern.get(&new_val) {
                let other_root = uf.find(other);
                if other_root == id {
                    self.entries[idx].clone_from(&new_val);
                    self.intern.insert(new_val, id);
                } else {
                    let new_root = uf.union(id, other_root);
                    self.entries[new_root.inner() as usize].clone_from(&new_val);
                    self.intern.insert(new_val, new_root);
                    progress = true;
                }
            } else {
                self.entries[idx].clone_from(&new_val);
                self.intern.insert(new_val, id);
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

/// Interned arena for `(Map K V)` sorts.
#[derive(Clone, Debug)]
#[cfg_attr(
    feature = "serde",
    derive(serde::Serialize, serde::Deserialize),
    serde(bound(
        serialize = "Id: serde::Serialize, K: serde::Serialize + Ord + Hash, V: serde::Serialize + Eq + Hash",
        deserialize = "Id: serde::Deserialize<'de>, K: serde::Deserialize<'de> + Ord + Hash, V: serde::Deserialize<'de> + Eq + Hash"
    ))
)]
pub struct MapArena<Id, K, V> {
    #[cfg_attr(feature = "serde", serde(with = "serde_btreemap_vec"))]
    entries: Vec<BTreeMap<K, V>>,
    #[cfg_attr(feature = "serde", serde(with = "serde_btreemap_hash"))]
    intern: HashMap<BTreeMap<K, V>, Id>,
    last_uprooted: usize,
}

impl<Id, K, V> Default for MapArena<Id, K, V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            intern: HashMap::default(),
            last_uprooted: 0,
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
    pub fn get(&self, id: Id) -> &BTreeMap<K, V> {
        &self.entries[id.inner() as usize]
    }

    /// Intern a primitive-element map (no union-find).
    pub fn intern_prim(&mut self, val: BTreeMap<K, V>) -> Id {
        if let Some(&id) = self.intern.get(&val) {
            return id;
        }
        let id = Id::new(u32::try_from(self.entries.len()).expect("MapArena overflow"));
        self.entries.push(val.clone());
        self.intern.insert(val, id);
        id
    }

    /// Intern a symbolic-element map (allocating a matching e-class in `uf`).
    pub fn intern_sym(&mut self, uf: &mut UnionFind<Id>, val: BTreeMap<K, V>) -> Id {
        if let Some(&existing) = self.intern.get(&val) {
            return uf.find(existing);
        }
        let id = uf.add_eclass();
        debug_assert_eq!(self.entries.len(), id.inner() as usize);
        self.entries.push(val.clone());
        self.intern.insert(val, id);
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
            let mut new_val = BTreeMap::new();
            for (&k, &v) in &self.entries[idx] {
                let MapCanonOut::Key(ck) = step(MapCanonOp::CanonKey(k)) else {
                    unreachable!();
                };
                let MapCanonOut::Val(cv) = step(MapCanonOp::CanonVal(v)) else {
                    unreachable!();
                };
                if let Some(&prev) = new_val.get(&ck) {
                    let MapCanonOut::Merged(merged, did_union) =
                        step(MapCanonOp::MergeVal(prev, cv))
                    else {
                        unreachable!();
                    };
                    progress |= did_union;
                    new_val.insert(ck, merged);
                } else {
                    new_val.insert(ck, cv);
                }
            }
            if new_val == self.entries[idx] {
                continue;
            }
            if self.intern.get(&self.entries[idx]).copied() == Some(id) {
                self.intern.remove(&self.entries[idx]);
            }
            if let Some(&other) = self.intern.get(&new_val) {
                let other_root = uf.find(other);
                if other_root == id {
                    self.entries[idx].clone_from(&new_val);
                    self.intern.insert(new_val, id);
                } else {
                    let new_root = uf.union(id, other_root);
                    self.entries[new_root.inner() as usize].clone_from(&new_val);
                    self.intern.insert(new_val, new_root);
                    progress = true;
                }
            } else {
                self.entries[idx].clone_from(&new_val);
                self.intern.insert(new_val, id);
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
