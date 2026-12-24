// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use alloc::boxed::Box;
use core::mem::{ManuallyDrop, MaybeUninit, size_of, size_of_val};

use crate::low::zero_bytes;

/// Writes zeroes over the whole of the `v` slice.
pub(crate) fn zeroise<T: Zeroable>(v: &mut [T]) {
    // SAFETY: `v` is `size_of_val(v)` writable bytes, and `T: Zeroable`
    // makes all-zero bytes a valid `T`.
    unsafe { zero_bytes(v.as_mut_ptr().cast(), size_of_val(v)) };
}

/// Writes zeroes over the whole of the `v` value.
pub(crate) fn zeroise_value<T: Zeroable>(v: &mut T) {
    // Checks `T`'s `Zeroable` claim against its layout: the compiler refuses
    // a constant that is not a valid value of its type.
    const {
        // SAFETY: `T: Zeroable` makes all-zero bytes a valid `T`.
        ManuallyDrop::new(unsafe { MaybeUninit::<T>::zeroed().assume_init() })
    };
    // SAFETY: as above, for the `size_of::<T>()` bytes of `v`.
    unsafe { zero_bytes((v as *mut T).cast(), size_of::<T>()) };
}

/// Marker trait for types whose all-bits-zero value is valid, which a wipe
/// leaves behind for the type's drop glue.
///
/// # Safety
///
/// All-zero bytes must be a valid value of the type: no field, such as a
/// reference, a `Box`, or a `NonZero`, forbids zero, and an enum's variant at
/// tag zero is itself valid at zero.
pub(crate) unsafe trait Zeroable {}

/// `unsafe impl Zeroable` for the layers that deny `unsafe_code`: the `unsafe`
/// in its arguments, under a `SAFETY` comment, is the caller's claim that the
/// type meets [`Zeroable`]'s contract.
macro_rules! zeroable {
    (unsafe impl $(<$($param:ident: $bound:path),+>)? Zeroable for $t:ty) => {
        #[allow(unsafe_code, reason = "the caller's `unsafe` claims `Zeroable`'s contract")]
        // SAFETY: the caller claims it.
        unsafe impl $(<$($param: $bound),+>)? $crate::low::Zeroable for $t {}
    };
    (unsafe impl<const $n:ident: usize> Zeroable for $t:ty) => {
        #[allow(unsafe_code, reason = "the caller's `unsafe` claims `Zeroable`'s contract")]
        // SAFETY: the caller claims it.
        unsafe impl<const $n: usize> $crate::low::Zeroable for $t {}
    };
}
pub(crate) use zeroable;

/// A `&'static T` that a wiped value may hold: all-bits-zero is `None`.
///
/// It is `Some` from construction until the drop that wipes it.
pub(crate) struct ZeroableRef<T: 'static>(Option<&'static T>);

impl<T> ZeroableRef<T> {
    pub(crate) const fn new(value: &'static T) -> Self {
        Self(Some(value))
    }

    pub(crate) fn get(&self) -> &'static T {
        self.0.expect("wiped only on drop")
    }
}

impl<T> Clone for ZeroableRef<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for ZeroableRef<T> {}

// SAFETY: `Option<&T>` is `None` at all-bits-zero, as the null pointer optimization
// guarantees.
unsafe impl<T> Zeroable for ZeroableRef<T> {}

/// A `&'a T` that a wiped value may hold, as [`ZeroableRef`] for a borrow:
/// all-bits-zero is `None`.
///
/// It is `Some` from construction until the drop that wipes it.
pub(crate) struct ZeroableBorrow<'a, T>(Option<&'a T>);

impl<'a, T> ZeroableBorrow<'a, T> {
    pub(crate) fn new(value: &'a T) -> Self {
        Self(Some(value))
    }

    pub(crate) fn get(&self) -> &'a T {
        self.0.expect("wiped only on drop")
    }
}

// SAFETY: `Option<&T>` is `None` at all-bits-zero, as the null pointer optimization
// guarantees.
unsafe impl<T> Zeroable for ZeroableBorrow<'_, T> {}

/// A `Box<T>` that a wiped value may hold: all-bits-zero is `None`.
///
/// It is `Some` from construction until its holder's drop calls
/// [`Self::free`], which drops `T`, whose own drop wipes it, before the holder
/// wipes itself.
pub(crate) struct ZeroableBox<T>(Option<Box<T>>);

impl<T> ZeroableBox<T> {
    pub(crate) fn new(value: T) -> Self {
        Self(Some(Box::new(value)))
    }

    pub(crate) fn get(&self) -> &T {
        self.0.as_deref().expect("freed only on drop")
    }

    /// Drops and frees the value.
    pub(crate) fn free(&mut self) {
        drop(self.0.take());
    }
}

// SAFETY: `Option<Box<T>>` is `None` at all-bits-zero, as the null pointer
// optimization guarantees.
unsafe impl<T> Zeroable for ZeroableBox<T> {}

// SAFETY: an integer.
unsafe impl Zeroable for u8 {}
// SAFETY: an integer.
unsafe impl Zeroable for i16 {}
// SAFETY: an integer.
unsafe impl Zeroable for u32 {}
// SAFETY: an integer.
unsafe impl Zeroable for u64 {}
// SAFETY: an integer.
unsafe impl Zeroable for u128 {}
// SAFETY: an integer.
unsafe impl Zeroable for usize {}

#[cfg(rind_backend = "x86_64")]
// SAFETY: integer lanes.
unsafe impl Zeroable for core::arch::x86_64::__m128i {}
#[cfg(rind_backend = "x86_64")]
// SAFETY: integer lanes.
unsafe impl Zeroable for core::arch::x86_64::__m256i {}
#[cfg(rind_backend = "x86_64")]
// SAFETY: integer lanes.
unsafe impl Zeroable for core::arch::x86_64::__m512i {}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    #[test]
    fn zero_bytes_clears_only_its_range() {
        for n in 0..1024 {
            for offset in 0..4 {
                zero_bytes_equiv(offset, n);
            }
        }
    }

    // Zeroes `len` bytes from `offset` in, so the wide stores start unaligned
    // too, and checks the bytes either side are untouched.
    fn zero_bytes_equiv(offset: usize, len: usize) {
        let mut expect = vec![0xffu8; offset + len + 1];
        expect[offset..offset + len].fill(0);
        let mut bytes = vec![0xffu8; offset + len + 1];
        // SAFETY: `bytes` holds `len` writable bytes from `offset`.
        unsafe { zero_bytes(bytes[offset..].as_mut_ptr(), len) };
        assert_eq!(expect, bytes);
    }
}
