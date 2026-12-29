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
        for i in 0..self.repr.len() {
            let repr = self.repr[i];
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
    pub fn find_const(&self, t: T) -> T {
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
    /// Alias for [`UnionFind::find_const`].
    #[inline]
    #[must_use]
    pub fn find_imm(&self, t: T) -> T {
        self.find_const(t)
    }
    /// Sugar
    #[inline]
    #[allow(unsafe_code)]
    pub fn is_root(&mut self, t: T) -> bool {
        // NOTE: Using a bitset is not beneficial

        // SAFETY: The only way to construct `T` is using `add_eclass` below, which also push to `repr`.
        unsafe {
            debug_assert!((t.inner() as usize) < self.repr.len());
            *self.repr.get_unchecked(t.inner() as usize) == t.inner()
        }
    }
    /// Perform exactly 1 find step "for free", after already loading the memory location for
    /// `is_root`
    #[inline]
    pub fn is_root_mut(&mut self, t: &mut T) -> bool {
        // SAFETY: The only way to construct `T` is using `add_eclass` below, which also push to `repr`.
        let expected_value = unsafe {
            debug_assert!((t.inner() as usize) < self.repr.len());
            *self.repr.get_unchecked(t.inner() as usize)
        };
        let current_value = t.inner();
        *t = T::new(expected_value);
        current_value == expected_value
    }
    #[inline]
    #[allow(unsafe_code)]
    fn find_inner(&mut self, mut i: u32) -> u32 {
        // Curiously, it is not beneficial to
        // 1. Unroll this loop
        // 2. Unroll this loop with path compression
        // 3. Perform recursive path compression (well how could it given (2))

        assert!((i as usize) < self.repr.len(), "out of bounds uf access");
        loop {
            let i_old = i;
            // SAFETY: `i` being in bounds initially is checked above, and UF parents will always
            // be in bounds.
            unsafe {
                debug_assert!((i as usize) < self.repr.len());
                i = *self.repr.get_unchecked(i as usize);
            }
            if i == i_old {
                break i;
            }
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
