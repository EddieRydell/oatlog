use crate::EclassRepr;

// TODO: consider multi-subscriber queue
// - for `new` when adding rule scheduling
// - for `uprooted` maybe already

/// The main union-find.
/// Per eclass state.
#[derive(Clone)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct UnionFind<T> {
    /// `repr[i] == 0` for roots.
    /// Parent of `i` is `i-repr[i]` otherwise.
    repr: Vec<u32>,
    /// Newly created eclasses since last `take_new`
    new: Vec<T>,
    num_uprooted: usize,
    min_uprooted: u32,
    num_roots: usize,
}
impl<T> Default for UnionFind<T> {
    fn default() -> Self {
        Self {
            repr: Vec::new(),
            new: Vec::new(),
            num_uprooted: 0,
            min_uprooted: u32::MAX,
            num_roots: 0,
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
        self.repr[uprooted as usize] = root;
        self.num_uprooted += 1;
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
        self.num_uprooted
    }
    #[inline]
    #[must_use]
    pub fn min_uprooted(&self) -> u32 {
        self.min_uprooted
    }
    #[inline]
    pub fn reset_num_uprooted(&mut self) {
        self.num_uprooted = 0;
        self.min_uprooted = u32::MAX;
    }
    #[inline]
    pub fn clear(&mut self) {
        self.repr.clear();
        self.new.clear();
        self.num_uprooted = 0;
        self.min_uprooted = u32::MAX;
        self.num_roots = 0;
    }
}
