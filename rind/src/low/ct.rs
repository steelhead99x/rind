// Written for Graviola by Joe Birr-Pixton, 2025.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The constant-time marks: `admin/ctgrind` and `admin/ct-binsec` check that
//! no branch or memory address depends on what `secret_slice` and
//! `into_secret` mark, until `public_slice` or `into_public` marks it public.
//! Outside those builds they compile to nothing.
//!
//! A mark changes only what is at its address: valgrind marks those bytes'
//! shadow state, and BINSEC rewrites the bytes. So the code must go on to read
//! those bytes, not a copy the compiler made before the mark, which would
//! leave a secret unchecked or a public value still secret. The slice marks
//! take `&mut`, so the compiler rereads the bytes after the call; code that
//! holds only a shared reference marks at the owner, or a copy by value.
//! `into_secret` and `into_public` take the value and return it, so the code
//! reads only what the mark wrote. They mark only the value's own bytes, so
//! heap data, such as a `Vec`'s, takes the slice marks.

cfg_if::cfg_if! {
    if #[cfg(feature = "__ctgrind")] {
        use crabgrind::{memcheck, valgrind};
        use core::mem::size_of_val;

        #[inline]
        pub(crate) fn secret_slice<T>(v: &mut [T]) {
            if let valgrind::RunningMode::Valgrind = valgrind::running_mode() {
                memcheck::mark_memory(
                    v.as_mut_ptr().cast_const().cast(),
                    size_of_val(v),
                    memcheck::MemState::Undefined,
                )
                .expect("it fails only outside valgrind, which the mode check rules out");
            }
        }

        #[inline]
        pub(crate) fn public_slice<T>(v: &mut [T]) {
            if let valgrind::RunningMode::Valgrind = valgrind::running_mode() {
                memcheck::mark_memory(
                    v.as_mut_ptr().cast_const().cast(),
                    size_of_val(v),
                    memcheck::MemState::Defined,
                )
                .expect("it fails only outside valgrind, which the mode check rules out");
            }
        }

        #[inline]
        #[must_use]
        pub(crate) fn into_secret<T>(mut v: T) -> T {
            if let valgrind::RunningMode::Valgrind = valgrind::running_mode() {
                memcheck::mark_memory(
                    (&raw mut v).cast_const().cast(),
                    size_of_val(&v),
                    memcheck::MemState::Undefined,
                )
                .expect("it fails only outside valgrind, which the mode check rules out");
            }
            v
        }

        #[inline]
        #[must_use]
        pub(crate) fn into_public<T>(mut v: T) -> T {
            if let valgrind::RunningMode::Valgrind = valgrind::running_mode() {
                memcheck::mark_memory(
                    (&raw mut v).cast_const().cast(),
                    size_of_val(&v),
                    memcheck::MemState::Defined,
                )
                .expect("it fails only outside valgrind, which the mode check rules out");
            }
            v
        }
    } else if #[cfg(test)] {
        // `admin/ct-binsec` replaces these markers with fresh secret or
        // public values, so BINSEC checks the policy valgrind does.
        use super::ct_binsec::{classify, declassify};
        use core::mem::size_of_val;

        #[inline]
        pub(crate) fn secret_slice<T>(v: &mut [T]) {
            classify(v.as_mut_ptr().cast(), size_of_val(v));
        }

        #[inline]
        pub(crate) fn public_slice<T>(v: &mut [T]) {
            declassify(v.as_mut_ptr().cast(), size_of_val(v));
        }

        #[inline]
        #[must_use]
        pub(crate) fn into_secret<T>(mut v: T) -> T {
            classify((&raw mut v).cast(), size_of_val(&v));
            v
        }

        #[inline]
        #[must_use]
        pub(crate) fn into_public<T>(mut v: T) -> T {
            declassify((&raw mut v).cast(), size_of_val(&v));
            v
        }
    } else {
        #[inline]
        pub(crate) fn secret_slice<T>(_v: &mut [T]) {}

        #[inline]
        pub(crate) fn public_slice<T>(_v: &mut [T]) {}

        #[inline]
        #[must_use]
        pub(crate) fn into_secret<T>(v: T) -> T { v }

        #[inline]
        #[must_use]
        pub(crate) fn into_public<T>(v: T) -> T { v }
    }
}
