use crate::EclassRepr;

// TODO: consider multi-subscriber queue
// - for `new` when adding rule scheduling
// - for `uprooted` maybe already

#[derive(Clone, Debug)]
struct UfCheckpoint<T> {
    repr_len: usize,
    new_saved: Vec<T>,
    uprooted_len: usize,
    uprooted_tick_start: usize,
    min_uprooted: u32,
    num_roots: usize,
    undo_pos: usize,
}

/// The main union-find.
/// Per eclass state.
#[derive(Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct UnionFind<T> {
    /// `repr[i] == i` for roots.
    repr: Vec<u32>,
    /// Newly created eclasses since last `take_new`
    new: Vec<T>,
    uprooted_log: Vec<u32>,
    uprooted_tick_start: usize,
    min_uprooted: u32,
    num_roots: usize,
    #[cfg_attr(feature = "serde", serde(skip))]
    checkpoints: Vec<UfCheckpoint<T>>,
    #[cfg_attr(feature = "serde", serde(skip))]
    undo_repr: Vec<(u32, u32)>,
}
impl<T> Default for UnionFind<T> {
    fn default() -> Self {
        Self {
            repr: Vec::new(),
            new: Vec::new(),
            uprooted_log: Vec::new(),
            uprooted_tick_start: 0,
            min_uprooted: u32::MAX,
            num_roots: 0,
            checkpoints: Vec::new(),
            undo_repr: Vec::new(),
        }
    }
}
impl<T> std::fmt::Debug for UnionFind<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        writeln!(f)?;
        for (i, &repr) in self.repr.iter().enumerate() {
            if repr == u32::try_from(i).unwrap() {
                writeln!(f, "{i}")?;
            } else {
                writeln!(f, "{i}: {repr}")?;
            }
        }
        Ok(())
    }
}

impl<T: EclassRepr> UnionFind<T> {
    #[inline]
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.repr.len()
    }
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    #[inline]
    #[must_use]
    pub fn num_roots(&self) -> usize {
        self.num_roots
    }
    /// Sugar
    #[inline]
    pub fn are_equal(&mut self, a: T, b: T) -> bool {
        self.find(a) == self.find(b)
    }
    /// Sugar
    #[inline]
    pub fn union_mut(&mut self, a: &mut T, b: &mut T) -> T {
        let ret = self.union(*a, *b);
        *a = ret;
        *b = ret;
        ret
    }
    /// Sugar
    #[inline]
    pub fn find(&mut self, t: T) -> T {
        T::new(self.find_inner(t.inner()))
    }
    /// Non-mutating find for read-only `&self` lookups.
    #[inline]
    #[must_use]
    pub fn find_imm(&self, t: T) -> T {
        let mut i = t.inner();
        assert!((i as usize) < self.repr.len(), "out of bounds uf access");
        loop {
            let parent = self.repr[i as usize];
            if parent == i {
                return T::new(i);
            }
            i = parent;
        }
    }
    /// Alias for [`UnionFind::find_imm`].
    #[inline]
    #[must_use]
    pub fn find_const(&self, t: T) -> T {
        self.find_imm(t)
    }
    /// Returns `true` if `t` is a valid root in this union-find.
    #[inline]
    #[must_use]
    pub fn is_root(&mut self, t: T) -> bool {
        // NOTE: Using a bitset is not beneficial
        self.repr
            .get(t.inner() as usize)
            .is_some_and(|&r| r == t.inner())
    }
    /// Perform exactly 1 find step "for free", after already loading the memory location for
    /// `is_root`. Returns `false` if `t` is out of bounds or not a root.
    #[inline]
    pub fn is_root_mut(&mut self, t: &mut T) -> bool {
        let current_value = t.inner();
        let Some(&expected_value) = self.repr.get(current_value as usize) else {
            return false;
        };
        *t = T::new(expected_value);
        current_value == expected_value
    }
    #[inline]
    fn find_inner(&mut self, mut i: u32) -> u32 {
        // Curiously, it is not beneficial to
        // 1. Unroll this loop
        // 2. Unroll this loop with path compression
        // 3. Perform recursive path compression (well how could it given (2))

        assert!((i as usize) < self.repr.len(), "out of bounds uf access");
        loop {
            let parent = self.repr[i as usize];
            if parent == i {
                return i;
            }
            i = parent;
        }
    }
    #[inline]
    pub fn union(&mut self, a: T, b: T) -> T {
        let a = self.find_inner(a.inner());
        let b = self.find_inner(b.inner());
        if a == b {
            return T::new(a);
        }
        let (root, uprooted) = (u32::min(a, b), u32::max(a, b));
        if !self.checkpoints.is_empty() {
            let old = self.repr[uprooted as usize];
            self.undo_repr.push((uprooted, old));
        }
        self.repr[uprooted as usize] = root;
        self.uprooted_log.push(uprooted);
        self.min_uprooted = self.min_uprooted.min(uprooted);
        self.num_roots -= 1;
        T::new(root)
    }
    #[inline]
    pub fn add_eclass(&mut self) -> T {
        let id = u32::try_from(self.repr.len()).expect("out of u32 ids");
        self.repr.push(id);
        self.new.push(T::new(id));
        self.num_roots += 1;
        T::new(id)
    }
    /// Returns true if any new e-classes have been added since the last `take_new`.
    #[inline]
    #[must_use]
    pub fn has_new(&self) -> bool {
        !self.new.is_empty()
    }
    /// Called within rule matching. Since query planning constructs at most one `forall x` of a
    /// given type, clearing `new` here is correct.
    #[inline]
    pub fn take_new(&mut self) -> impl Iterator<Item = T> {
        debug_assert!(self.new.is_sorted());
        let ret = Vec::clone(&self.new).into_iter();
        self.new.clear();
        ret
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
        self.repr.clear();
        self.new.clear();
        self.uprooted_log.clear();
        self.uprooted_tick_start = 0;
        self.min_uprooted = u32::MAX;
        self.num_roots = 0;
        self.checkpoints.clear();
        self.undo_repr.clear();
    }
    /// Push a lightweight `O(1)` checkpoint for undo-log rollback.
    #[inline]
    pub fn checkpoint(&mut self) {
        self.checkpoints.push(UfCheckpoint {
            repr_len: self.repr.len(),
            new_saved: self.new.clone(),
            uprooted_len: self.uprooted_log.len(),
            uprooted_tick_start: self.uprooted_tick_start,
            min_uprooted: self.min_uprooted,
            num_roots: self.num_roots,
            undo_pos: self.undo_repr.len(),
        });
    }
    /// Discard the most recent checkpoint, keeping all changes made since it.
    #[inline]
    pub fn commit_checkpoint(&mut self) {
        self.checkpoints.pop();
        if self.checkpoints.is_empty() {
            self.undo_repr.clear();
        }
    }
    /// Roll back to the most recent checkpoint in `O(Δ)` time.
    #[inline]
    pub fn rollback(&mut self) {
        let Some(cp) = self.checkpoints.pop() else {
            return;
        };
        for (id, old_parent) in self.undo_repr.drain(cp.undo_pos..).rev() {
            if (id as usize) < cp.repr_len {
                self.repr[id as usize] = old_parent;
            }
        }
        self.repr.truncate(cp.repr_len);
        self.new = cp.new_saved;
        self.uprooted_log.truncate(cp.uprooted_len);
        self.uprooted_tick_start = cp.uprooted_tick_start;
        self.min_uprooted = cp.min_uprooted;
        self.num_roots = cp.num_roots;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::RelationElement;

    #[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
    struct Id(u32);
    impl RelationElement for Id {
        const MIN_ID: Self = Self(0);
        const MAX_ID: Self = Self(u32::MAX);
    }
    impl EclassRepr for Id {
        fn new(x: u32) -> Self {
            Self(x)
        }
        fn inner(self) -> u32 {
            self.0
        }
    }

    #[test]
    fn oob_is_root_and_is_root_mut_are_safe() {
        let mut uf = UnionFind::<Id>::new();
        assert!(!uf.is_root(Id(0)));
        assert!(!uf.is_root(Id(u32::MAX)));
        let mut oob = Id(42);
        assert!(!uf.is_root_mut(&mut oob));
        assert_eq!(oob, Id(42));

        let a = uf.add_eclass();
        let b = uf.add_eclass();
        assert!(uf.is_root(a));
        assert!(uf.is_root(b));
        assert!(!uf.is_root(Id(2)));

        let r = uf.union(a, b);
        assert_eq!(r, a);
        assert!(uf.is_root(a));
        assert!(!uf.is_root(b));
        let mut b_mut = b;
        assert!(!uf.is_root_mut(&mut b_mut));
        assert_eq!(b_mut, a);
    }

    #[test]
    fn clear_and_nested_rollback() {
        let mut uf = UnionFind::<Id>::new();
        let a = uf.add_eclass();
        let b = uf.add_eclass();
        let c = uf.add_eclass();
        assert_eq!(uf.num_roots(), 3);

        uf.checkpoint();
        uf.union(a, b);
        assert_eq!(uf.num_roots(), 2);
        assert!(uf.are_equal(a, b));

        uf.checkpoint();
        let d = uf.add_eclass();
        uf.union(b, c);
        uf.union(c, d);
        assert_eq!(uf.num_roots(), 1);
        assert_eq!(uf.len(), 4);

        uf.rollback();
        assert_eq!(uf.len(), 3);
        assert_eq!(uf.num_roots(), 2);
        assert!(uf.are_equal(a, b));
        assert!(!uf.are_equal(a, c));
        assert!(!uf.is_root(d));

        uf.rollback();
        assert_eq!(uf.len(), 3);
        assert_eq!(uf.num_roots(), 3);
        assert!(!uf.are_equal(a, b));
        assert_eq!(uf.find_imm(a), a);
        assert_eq!(uf.find_const(b), b);

        uf.clear();
        assert!(uf.is_empty());
        assert_eq!(uf.num_roots(), 0);
        assert_eq!(uf.total_uprooted(), 0);
        assert!(!uf.has_new());
    }

    mod prop_tests {
        use super::*;
        use proptest::prelude::*;

        #[derive(Clone, Debug)]
        enum Op {
            Add,
            Union(usize, usize),
            TakeNew,
            ResetUprooted,
            Checkpoint,
            Commit,
            Rollback,
        }

        fn op_strategy() -> impl Strategy<Value = Op> {
            prop_oneof![
                3 => Just(Op::Add),
                5 => (0_usize..16, 0_usize..16).prop_map(|(a, b)| Op::Union(a, b)),
                1 => Just(Op::TakeNew),
                1 => Just(Op::ResetUprooted),
                2 => Just(Op::Checkpoint),
                1 => Just(Op::Commit),
                2 => Just(Op::Rollback),
            ]
        }

        proptest! {
            #![proptest_config(ProptestConfig::with_cases(128))]
            #[test]
            fn proptest_uf_nested_rollback(ops in prop::collection::vec(op_strategy(), 1..60)) {
                let mut uf = UnionFind::<Id>::new();
                let mut snapshots: Vec<(usize, usize, Vec<Id>, usize, u32)> = Vec::new();

                for op in ops {
                    match op {
                        Op::Add => {
                            let id = uf.add_eclass();
                            prop_assert!(uf.is_root(id));
                        }
                        Op::Union(a, b) => {
                            if !uf.is_empty() {
                                let ia = Id((a % uf.len()) as u32);
                                let ib = Id((b % uf.len()) as u32);
                                let r = uf.union(ia, ib);
                                prop_assert_eq!(uf.find(ia), r);
                                prop_assert_eq!(uf.find_imm(ib), r);
                                prop_assert!(uf.are_equal(ia, ib));
                            }
                        }
                        Op::TakeNew => {
                            let _: Vec<_> = uf.take_new().collect();
                        }
                        Op::ResetUprooted => {
                            uf.reset_num_uprooted();
                        }
                        Op::Checkpoint => {
                            let roots: Vec<Id> = (0..uf.len())
                                .map(|i| uf.find_imm(Id(i as u32)))
                                .collect();
                            snapshots.push((
                                uf.len(),
                                uf.num_roots(),
                                roots,
                                uf.total_uprooted(),
                                uf.min_uprooted(),
                            ));
                            uf.checkpoint();
                        }
                        Op::Commit => {
                            if snapshots.pop().is_some() {
                                uf.commit_checkpoint();
                            }
                        }
                        Op::Rollback => {
                            if let Some((len, num_roots, roots, total_up, min_up)) = snapshots.pop() {
                                uf.rollback();
                                prop_assert_eq!(uf.len(), len);
                                prop_assert_eq!(uf.num_roots(), num_roots);
                                prop_assert_eq!(uf.total_uprooted(), total_up);
                                prop_assert_eq!(uf.min_uprooted(), min_up);
                                for (i, expected_root) in roots.into_iter().enumerate() {
                                    prop_assert_eq!(uf.find_imm(Id(i as u32)), expected_root);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}
