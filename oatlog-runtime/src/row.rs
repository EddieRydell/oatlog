use crate::ReprU32;

const RADIX_SORT_THRESHOLD: usize = 512;

#[derive(Copy, Clone)]
pub struct KeyIdx<K> {
    key: K,
    idx: u32,
}

macro_rules! impl_key_idx {
    ($k:ty, $sort_fn:ident) => {
        impl PartialEq for KeyIdx<$k> {
            #[inline(always)]
            fn eq(&self, other: &Self) -> bool {
                self.key == other.key
            }
        }
        impl PartialOrd for KeyIdx<$k> {
            #[inline(always)]
            fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
                self.key.partial_cmp(&other.key)
            }
        }
        impl crate::Radixable<$k> for KeyIdx<$k> {
            type Key = $k;
            #[inline(always)]
            fn key(&self) -> $k {
                self.key
            }
        }
        #[inline(never)]
        fn $sort_fn(pairs: &mut [KeyIdx<$k>]) {
            use voracious_radix_sort::RadixSort as _;
            pairs.voracious_sort();
        }
        impl RadixSortKey for $k {
            #[inline]
            fn sort_key_indices(pairs: &mut [KeyIdx<Self>]) {
                $sort_fn(pairs);
            }
        }
    };
}

pub trait RadixSortKey: Copy + Ord {
    fn sort_key_indices(pairs: &mut [KeyIdx<Self>]);
}

impl_key_idx!(u32, radix_sort_pairs_u32);
impl_key_idx!(u64, radix_sort_pairs_u64);
impl_key_idx!(u128, radix_sort_pairs_u128);

/// Sort `slice` by an unsigned radix key without monomorphizing `voracious_radix_sort`
/// per row type in downstream crates.
#[inline]
pub fn sort_by_radix_key<T: Copy, K: RadixSortKey>(slice: &mut [T], key: impl Fn(T) -> K) {
    if slice.len() < RADIX_SORT_THRESHOLD {
        slice.sort_unstable_by_key(|&x| key(x));
        return;
    }
    let mut pairs: Vec<KeyIdx<K>> = slice
        .iter()
        .enumerate()
        .map(|(i, &x)| KeyIdx {
            key: key(x),
            idx: u32::try_from(i).expect("sort_by_radix_key slice exceeds u32::MAX"),
        })
        .collect();
    K::sort_key_indices(&mut pairs);
    let copy = slice.to_vec();
    for (dst, pair) in slice.iter_mut().zip(&pairs) {
        *dst = copy[pair.idx as usize];
    }
}

pub trait RadixRowKey: Copy {
    type Key: RadixSortKey;
    fn radix_key(self) -> Self::Key;
}

/// Sort a slice of `ReprU32` row tuples using the pre-compiled radix sort helpers.
#[inline]
pub fn sort_rows<T: RadixRowKey>(slice: &mut [T]) {
    sort_by_radix_key(slice, T::radix_key);
}

macro_rules! impl_radix_row_key {
    ($($ty_var:ident),*: $radix_key:ident; $inner:ident => $radix_impl:expr) => {
        impl<$($ty_var : ReprU32),*> RadixRowKey for ($($ty_var,)*) {
            type Key = $radix_key;
            #[inline(always)]
            fn radix_key(self) -> Self::Key {
                let $inner = self;
                $radix_impl
            }
        }
    }
}

impl_radix_row_key!(T1: u32; s => s.0.into_u32());
impl_radix_row_key!(T1, T2: u64; s => (u64::from(s.0.into_u32()) << 32) | u64::from(s.1.into_u32()));
impl_radix_row_key!(T1, T2, T3: u128; s => (u128::from(s.0.into_u32()) << 64) | (u128::from(s.1.into_u32()) << 32) | u128::from(s.2.into_u32()));
impl_radix_row_key!(T1, T2, T3, T4: u128; s => (u128::from(s.0.into_u32()) << 96) | (u128::from(s.1.into_u32()) << 64) | (u128::from(s.2.into_u32()) << 32) | u128::from(s.3.into_u32()));
