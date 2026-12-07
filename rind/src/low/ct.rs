// Written for Graviola by Joe Birr-Pixton, 2025.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

cfg_if::cfg_if! {
    if #[cfg(feature = "__ctgrind")] {
        use crabgrind::{memcheck, valgrind};
        use core::mem::size_of_val;

        #[inline]
        pub(crate) fn secret_slice<T>(v: &mut [T]) {
            if let valgrind::RunningMode::Valgrind = valgrind::running_mode() {
                memcheck::mark_memory(
                    v.as_mut_ptr().cast(),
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
                    v.as_mut_ptr().cast(),
                    size_of_val(v),
                    memcheck::MemState::Defined,
                )
                .expect("it fails only outside valgrind, which the mode check rules out");
            }
        }

        #[inline]
        #[must_use]
        pub(crate) fn into_secret<T>(mut v: T) -> T {
            secret_slice(core::slice::from_mut(&mut v));
            v
        }

        #[inline]
        #[must_use]
        pub(crate) fn into_public<T>(mut v: T) -> T {
            public_slice(core::slice::from_mut(&mut v));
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
        // Uninstrumented: these do nothing, so a copy of one tells only
        // which types reach a marker from outside rind's unit tests (which
        // build the `cfg(test)` markers above), and that changes with every
        // caller.
        #[inline]
#[cfg_attr(coverage_nightly, coverage(off))]
        pub(crate) fn secret_slice<T>(_v: &mut [T]) {}

        #[inline]
        #[cfg_attr(coverage_nightly, coverage(off))]
        pub(crate) fn public_slice<T>(_v: &mut [T]) {}

        #[inline]
        #[must_use]
        #[cfg_attr(coverage_nightly, coverage(off))]
        pub(crate) fn into_secret<T>(v: T) -> T { v }

        #[inline]
        #[must_use]
        #[cfg_attr(coverage_nightly, coverage(off))]
        pub(crate) fn into_public<T>(v: T) -> T { v }
    }
}

/// Copies a test output exposed through a shared borrow for public comparisons.
#[cfg(test)]
pub(crate) fn public_bytes(bytes: &[u8]) -> Box<[u8]> {
    let mut copy: Box<[u8]> = bytes.into();
    public_slice(&mut copy);
    copy
}

#[cfg(all(test, feature = "__ctgrind"))]
#[test]
fn marks_follow_copies() {
    use crabgrind::{memcheck, valgrind};

    if valgrind::running_mode() != valgrind::RunningMode::Valgrind {
        return;
    }

    fn shadow(bytes: [u8; 8]) -> [u8; 8] {
        let mut bits = [0; 8];
        memcheck::vbits(bytes.as_ptr().cast(), &mut bits).unwrap();
        bits
    }

    let mut bytes = [0x5a; 8];
    let original = bytes;
    secret_slice(&mut bytes);
    assert_eq!(shadow(original), [0; 8]);
    assert_eq!(shadow(bytes), [0xff; 8]);
    let secret = bytes;
    public_slice(&mut bytes);
    assert_eq!(shadow(bytes), [0; 8]);
    assert_eq!(shadow(secret), [0xff; 8]);
}
