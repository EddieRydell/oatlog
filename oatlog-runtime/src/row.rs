use crate::{RelationElement, ReprU32};

/// Requirements to be used as an element in an index.
/// Either a tuple or an element in a tuple.
pub trait PreReqs: Copy + Eq + Ord + Default + std::fmt::Debug {}
impl<T: Copy + Eq + Ord + Default + std::fmt::Debug> PreReqs for T {}

/// Implemented lazily, otherwise `O^*(n!)` implementations would be needed.
/// # Safety
/// * `Self` is `repr(transparent)` around `Self::Repr`.
#[allow(unsafe_code)]
pub unsafe trait IndexRow: PreReqs {
    type Repr: PreReqs;
    type Key: PreReqs;
    type Value: PreReqs;
    type ValueMut<'a>: Eq + Ord
    where
        Self: 'a;
    type FirstColumn: PreReqs + RelationElement;

    const MAX: Self;

    fn inner_slice<'a>(slice: &'a [Self]) -> &'a [Self::Repr] {
        use std::alloc::Layout;
        assert_eq!(Layout::new::<Self>(), Layout::new::<Self::Repr>());

        // SAFETY: `Self` is `repr(transparent)` around `Self::Repr`.
        unsafe {
            let ptr: *const Self = slice.as_ptr();
            let len = slice.len();
            let ptr: *const Self::Repr = ptr.cast();
            std::slice::from_raw_parts(ptr, len)
        }
    }
    fn from_inner_slice<'a>(slice: &'a [Self::Repr]) -> &'a [Self] {
        use std::alloc::Layout;
        assert_eq!(Layout::new::<Self>(), Layout::new::<Self::Repr>());

        // SAFETY: `Self` is `repr(transparent)` around `Self::Repr`.
        unsafe {
            let ptr: *const Self::Repr = slice.as_ptr();
            let len = slice.len();
            let ptr: *const Self = ptr.cast();
            std::slice::from_raw_parts(ptr, len)
        }
    }
    fn from_inner_slice_mut<'a>(slice: &'a mut [Self::Repr]) -> &'a mut [Self] {
        use std::alloc::Layout;
        assert_eq!(Layout::new::<Self>(), Layout::new::<Self::Repr>());

        // SAFETY: `Self` is `repr(transparent)` around `Self::Repr`.
        unsafe {
            let ptr: *mut Self::Repr = slice.as_mut_ptr();
            let len = slice.len();
            let ptr: *mut Self = ptr.cast();
            std::slice::from_raw_parts_mut(ptr, len)
        }
    }
    fn from_inner_vec(vec: &mut Vec<Self::Repr>) -> &mut Vec<Self> {
        use std::alloc::Layout;
        assert_eq!(Layout::new::<Self>(), Layout::new::<Self::Repr>());

        // SAFETY: `Self` is `repr(transparent)` around `Self::Repr`.
        unsafe { std::mem::transmute(vec) }
    }

    fn new(inner: Self::Repr) -> Self;
    fn inner(self) -> Self::Repr;
    fn inner_mut(&mut self) -> &mut Self::Repr;
    fn key(self) -> Self::Key;
    fn value(self) -> Self::Value;
    fn value_mut(&mut self) -> Self::ValueMut<'_>;

    fn col_val_range(fc: Self::FirstColumn) -> std::ops::RangeInclusive<Self>;
    fn first_col(self) -> Self::FirstColumn;
}

pub trait SimdRow: IndexRow {
    type RowBlock: Clone + std::fmt::Debug;
    const INFINITY: Self::RowBlock;
    fn new_block(rows: [Self; 4]) -> Self::RowBlock;
    fn count_less_than(block: &Self::RowBlock, key: Self) -> usize;
}

#[derive(Clone, Copy, PartialOrd, Ord, PartialEq, Eq)]
#[repr(transparent)]
pub struct RadixSortable<T>(T);
#[allow(unsafe_code)]
impl<T> RadixSortable<T> {
    pub fn wrap<'a>(slice: &'a mut [T]) -> &'a mut [Self] {
        // SAFETY: `Self` is `repr(transparent)` around `T`.
        unsafe {
            let ptr: *mut T = slice.as_mut_ptr();
            let len = slice.len();
            let ptr: *mut Self = ptr.cast();
            std::slice::from_raw_parts_mut(ptr, len)
        }
    }
}

macro_rules! mk_rowsort {
    (($($tyvar:ident),*), $rowty:ident, $key:ident, |$arg_radix_key:ident| $expr_radix_key:expr, |$arg_eq_key:ident| $expr_eq_key:expr) => {
        #[derive(Copy, Clone)]
        #[repr(transparent)]
        pub struct $rowty<T> {
            inner: T,
        }
        impl<$($tyvar: ReprU32),*> crate::Radixable<$key> for $rowty<($($tyvar,)*)> {
            type Key = $key;

            #[inline(always)]
            fn key(&self) -> Self::Key {
                let $arg_radix_key = self.inner;
                $expr_radix_key
            }
        }
        impl<$($tyvar: ReprU32),*> PartialOrd for $rowty<($($tyvar,)*)> {
            fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
                {
                    let $arg_eq_key = self.inner;
                    $expr_eq_key
                }
                .partial_cmp(&{
                    let $arg_eq_key = other.inner;
                    $expr_eq_key
                })
            }
        }
        impl<$($tyvar: ReprU32),*> PartialEq for $rowty<($($tyvar,)*)> {
            fn eq(&self, other: &Self) -> bool {
                (({
                    let $arg_eq_key = self.inner;
                    $expr_eq_key
                }) == ({
                    let $arg_eq_key = other.inner;
                    $expr_eq_key
                }))
            }
        }
        impl $rowty<()> {
            #[allow(unused, unsafe_code)]
            pub fn sort<'a, $( $tyvar, )*>(slice: &'a mut [($( $tyvar, )*)])
            where
                $( $tyvar: ReprU32 + RelationElement, )*
            {
                // SAFETY: `$rowty<T>` is `#[repr(transparent)]` around `T`.
                let slice = unsafe {
                    let ptr: *mut ($( $tyvar, )*) = slice.as_mut_ptr();
                    let len = slice.len();
                    let ptr: *mut $rowty<($( $tyvar, )*)> = ptr.cast();
                    std::slice::from_raw_parts_mut(ptr, len)
                };
                use voracious_radix_sort::RadixSort as _;

                slice.voracious_sort();
            }
        }
    };
}

/// Case bashing all patterns we care about.
/// Assumes last column is timestamp.
#[rustfmt::skip]
pub mod mk_rowsort {
    use super::{RelationElement, ReprU32};
    mk_rowsort!((A, B), RowSort1, u32, |s| s.0.into_u32(), |s| s.0);

    mk_rowsort!((A, B, C), RowSort10, u32, |s| s.0.into_u32(), |s| s.0);
    mk_rowsort!((A, B, C), RowSort01, u32, |s| s.1.into_u32(), |s| s.1);
    mk_rowsort!((A, B, C), RowSort11, u64, |s| u64::from(s.1.into_u32()) | (u64::from(s.0.into_u32()) << 32), |s| (s.0, s.1));

    mk_rowsort!((A, B, C, D), RowSort100, u32, |s| s.0.into_u32(), |s| s.0);
    mk_rowsort!((A, B, C, D), RowSort010, u32, |s| s.1.into_u32(), |s| s.1);
    mk_rowsort!((A, B, C, D), RowSort001, u32, |s| s.2.into_u32(), |s| s.2);
    mk_rowsort!((A, B, C, D), RowSort110, u64, |s| u64::from(s.1.into_u32()) | (u64::from(s.0.into_u32()) << 32), |s| (s.0, s.1));
    mk_rowsort!((A, B, C, D), RowSort101, u64, |s| u64::from(s.2.into_u32()) | (u64::from(s.0.into_u32()) << 32), |s| (s.0, s.2));
    mk_rowsort!((A, B, C, D), RowSort011, u64, |s| u64::from(s.2.into_u32()) | (u64::from(s.1.into_u32()) << 32), |s| (s.1, s.2));
    mk_rowsort!((A, B, C, D), RowSort111, u128, |s| u128::from(s.2.into_u32()) | (u128::from(s.1.into_u32()) << 32) | (u128::from(s.0.into_u32()) << 64), |s| (s.0, s.1, s.2));

    mk_rowsort!((A, B, C, D, E), RowSort1000, u32, |s| s.0.into_u32(), |s| s.0);
    mk_rowsort!((A, B, C, D, E), RowSort0100, u32, |s| s.1.into_u32(), |s| s.1);
    mk_rowsort!((A, B, C, D, E), RowSort0010, u32, |s| s.2.into_u32(), |s| s.2);
    mk_rowsort!((A, B, C, D, E), RowSort0001, u32, |s| s.3.into_u32(), |s| s.3);
    mk_rowsort!((A, B, C, D, E), RowSort1100, u64, |s| u64::from(s.1.into_u32()) | (u64::from(s.0.into_u32()) << 32), |s| (s.0, s.1));
    mk_rowsort!((A, B, C, D, E), RowSort1010, u64, |s| u64::from(s.2.into_u32()) | (u64::from(s.0.into_u32()) << 32), |s| (s.0, s.2));
    mk_rowsort!((A, B, C, D, E), RowSort1001, u64, |s| u64::from(s.3.into_u32()) | (u64::from(s.0.into_u32()) << 32), |s| (s.0, s.3));
    mk_rowsort!((A, B, C, D, E), RowSort0110, u64, |s| u64::from(s.2.into_u32()) | (u64::from(s.1.into_u32()) << 32), |s| (s.1, s.2));
    mk_rowsort!((A, B, C, D, E), RowSort0101, u64, |s| u64::from(s.3.into_u32()) | (u64::from(s.1.into_u32()) << 32), |s| (s.1, s.3));
    mk_rowsort!((A, B, C, D, E), RowSort0011, u64, |s| u64::from(s.3.into_u32()) | (u64::from(s.2.into_u32()) << 32), |s| (s.2, s.3));
    mk_rowsort!((A, B, C, D, E), RowSort1110, u128, |s| u128::from(s.2.into_u32()) | (u128::from(s.1.into_u32()) << 32) | (u128::from(s.0.into_u32()) << 64), |s| (s.0, s.1, s.2));
    mk_rowsort!((A, B, C, D, E), RowSort1101, u128, |s| u128::from(s.3.into_u32()) | (u128::from(s.1.into_u32()) << 32) | (u128::from(s.0.into_u32()) << 64), |s| (s.0, s.1, s.3));
    mk_rowsort!((A, B, C, D, E), RowSort1011, u128, |s| u128::from(s.3.into_u32()) | (u128::from(s.2.into_u32()) << 32) | (u128::from(s.0.into_u32()) << 64), |s| (s.0, s.2, s.3));
    mk_rowsort!((A, B, C, D, E), RowSort0111, u128, |s| u128::from(s.3.into_u32()) | (u128::from(s.2.into_u32()) << 32) | (u128::from(s.1.into_u32()) << 64), |s| (s.1, s.2, s.3));
    mk_rowsort!((A, B, C, D, E), RowSort1111, u128, |s| u128::from(s.3.into_u32()) | (u128::from(s.2.into_u32()) << 32) | (u128::from(s.1.into_u32()) << 64) | (u128::from(s.0.into_u32()) << 96), |s| (s.0, s.1, s.2, s.3));
}

macro_rules! radix_sortable_raw_row {
    ($($ty_var:ident),*: $radix_key:ident; $inner:ident => $radix_impl:expr) => {
        impl<$($ty_var : ReprU32),*> $crate::Radixable<$radix_key> for RadixSortable<($($ty_var,)*)> {
            type Key = $radix_key;
            #[inline(always)]
            fn key(&self) -> Self::Key {
                let $inner = self.0;
                $radix_impl
            }
        }
    }
}
radix_sortable_raw_row!(T1: u32; s => s.0.into_u32());
radix_sortable_raw_row!(T1, T2: u64; s => (u64::from(s.0.into_u32()) << 32) | u64::from(s.1.into_u32()));
radix_sortable_raw_row!(T1, T2, T3: u128; s => (u128::from(s.0.into_u32()) << 64) | (u128::from(s.1.into_u32()) << 32) | u128::from(s.2.into_u32()));
radix_sortable_raw_row!(T1, T2, T3, T4: u128; s => (u128::from(s.0.into_u32()) << 96) | (u128::from(s.1.into_u32()) << 64) | (u128::from(s.2.into_u32()) << 32) | u128::from(s.3.into_u32()));
