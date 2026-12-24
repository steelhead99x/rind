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
        // A copy of one tells only which types reach a marker, as below.
        use super::ct_binsec::{classify, declassify};
        use core::mem::size_of_val;

        #[inline]
        #[cfg_attr(coverage_nightly, coverage(off))]
        pub(crate) fn secret_slice<T>(v: &mut [T]) {
            classify(v.as_mut_ptr().cast(), size_of_val(v));
        }

        #[inline]
        #[cfg_attr(coverage_nightly, coverage(off))]
        pub(crate) fn public_slice<T>(v: &mut [T]) {
            declassify(v.as_mut_ptr().cast(), size_of_val(v));
        }

        #[inline]
        #[must_use]
        #[cfg_attr(coverage_nightly, coverage(off))]
        pub(crate) fn into_secret<T>(mut v: T) -> T {
            classify((&raw mut v).cast(), size_of_val(&v));
            v
        }

        #[inline]
        #[must_use]
        #[cfg_attr(coverage_nightly, coverage(off))]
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

/// `x`, unchanged, but hidden from the optimiser, which can then neither tell
/// that a mask or flag holds only its two values nor match the arithmetic
/// around it to a comparison. Without it LLVM turns a mask select, or a flag
/// it recognises as a comparison, into a branch on a target with no
/// conditional move, such as riscv64 without Zicond, s390x before z196, and
/// PowerPC without `isel`.
#[inline(always)]
pub(crate) fn opaque<T: Opaque>(x: T) -> T {
    x.opaque()
}

/// The low bit of `bit` as a bool, for a verdict about to be revealed: the
/// bit is hidden, so LLVM cannot match what made it to a comparison. A
/// secret verdict that must stay secret stays a word, 0 or 1, as from
/// [`is_zero`]: PowerPC keeps a bool in a condition register bit, and
/// without `isel` turns one into a value with a branch wherever it is
/// returned, stored, widened, or met from two paths.
// Only the code the portable backend and armv7 share reveals a verdict so.
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
#[inline(always)]
pub(crate) fn flag(bit: u64) -> bool {
    opaque(bit) & 1 == 1
}

/// 1 if `x` is zero, else 0, from the top bit of `x | -x`, with `-x` and the
/// result hidden so LLVM cannot read either as a comparison.
#[inline(always)]
pub(crate) fn is_zero(x: u64) -> u64 {
    opaque(((x | opaque(x.wrapping_neg())) >> 63) ^ 1)
}

/// A word [`opaque`] can hide.
pub(crate) trait Opaque: Copy {
    /// `self`, hidden from the optimiser.
    fn opaque(self) -> Self;
}

cfg_if::cfg_if! {
    // An empty `asm!` hides a register's value at no cost, where inline
    // assembly is stable: the value stays in the register it is tied to, so
    // the compiler can neither see it nor move it anywhere a branch could
    // rebuild it. `black_box` is only a best-effort hint, and works through
    // memory.
    if #[cfg(all(
        not(any(miri, kani)),
        any(
            target_arch = "x86",
            target_arch = "x86_64",
            target_arch = "arm",
            target_arch = "aarch64",
            target_arch = "riscv32",
            target_arch = "riscv64",
            target_arch = "loongarch64",
            target_arch = "s390x",
            rind_asm_powerpc,
        )
    ))] {
        #[inline(always)]
        #[allow(
            asm_sub_register,
            reason = "the operand appears only in a comment, so no register width is printed"
        )]
        fn opaque_u32(mut v: u32) -> u32 {
            // SAFETY: the assembly is empty, so it reads, writes, and
            // clobbers nothing but returns `v` in the register it took it in.
            unsafe {
                core::arch::asm!("/* {0} */", inout(reg) v, options(pure, nomem, nostack, preserves_flags));
            }
            v
        }

        #[inline(always)]
        #[cfg(target_pointer_width = "64")]
        fn opaque_u64(mut v: u64) -> u64 {
            // SAFETY: as in `opaque_u32`.
            unsafe {
                core::arch::asm!("/* {0} */", inout(reg) v, options(pure, nomem, nostack, preserves_flags));
            }
            v
        }

        // A 64-bit word takes two of these targets' 32-bit registers.
        #[inline(always)]
        #[cfg(not(target_pointer_width = "64"))]
        fn opaque_u64(v: u64) -> u64 {
            (u64::from(opaque_u32((v >> 32) as u32)) << 32) | u64::from(opaque_u32(v as u32))
        }
    } else {
        // WebAssembly's inline assembly is unstable, as PowerPC's is before
        // Rust 1.95 (build.rs), and neither Miri nor Kani runs any.
        #[inline(always)]
        fn opaque_u32(v: u32) -> u32 {
            core::hint::black_box(v)
        }

        #[inline(always)]
        fn opaque_u64(v: u64) -> u64 {
            core::hint::black_box(v)
        }
    }
}

macro_rules! opaque_via {
    ($via:ident: $($t:ty),*) => {$(
        impl Opaque for $t {
            #[inline(always)]
            #[allow(
                trivial_numeric_casts,
                clippy::cast_possible_truncation,
                clippy::cast_sign_loss,
                clippy::cast_lossless,
                reason = "the value widens to the barrier's word and back, so it returns unchanged"
            )]
            fn opaque(self) -> Self {
                $via(self as _) as $t
            }
        }
    )*};
}

opaque_via!(opaque_u32: u8, u16, u32, i8, i16, i32);
opaque_via!(opaque_u64: u64, i64);

impl Opaque for usize {
    #[inline(always)]
    fn opaque(self) -> Self {
        opaque_u64(self as u64) as Self
    }
}

// fiat-crypto's arithmetic, which only armv7 and the portable backend run.
#[cfg(any(rind_backend = "arm", rind_backend = "portable", test))]
pub(crate) use wrapping::{wrapping_add, wrapping_mul, wrapping_sub};

// These aliases for integer methods count every arithmetic operation
// twice in generated field code, including billions under armv7 emulation.
// The callers measure the field operations that actually use them.
#[cfg(any(rind_backend = "arm", rind_backend = "portable", test))]
#[cfg_attr(coverage_nightly, coverage(off))]
mod wrapping {
    /// `x + y`, wrapping. This and [`wrapping_sub`] and [`wrapping_mul`] are for
    /// arithmetic proven never to overflow, such as fiat-crypto's: a debug
    /// build's overflow check would branch on each secret result.
    #[inline(always)]
    pub(crate) fn wrapping_add<T: Wrapping>(x: T, y: T) -> T {
        x.add(y)
    }

    /// `x - y`, wrapping.
    #[inline(always)]
    pub(crate) fn wrapping_sub<T: Wrapping>(x: T, y: T) -> T {
        x.sub(y)
    }

    /// `x * y`, wrapping.
    #[inline(always)]
    pub(crate) fn wrapping_mul<T: Wrapping>(x: T, y: T) -> T {
        x.mul(y)
    }

    /// An integer with wrapping arithmetic. A free function over it, unlike a
    /// method, takes an untyped literal operand, as fiat-crypto's `(0x2 * x)`.
    pub(crate) trait Wrapping: Copy {
        /// `self + y`, wrapping.
        fn add(self, y: Self) -> Self;
        /// `self - y`, wrapping.
        fn sub(self, y: Self) -> Self;
        /// `self * y`, wrapping.
        fn mul(self, y: Self) -> Self;
    }

    macro_rules! wrapping {
        ($($t:ty),*) => {$(
            impl Wrapping for $t {
                #[inline(always)]
                fn add(self, y: Self) -> Self {
                    self.wrapping_add(y)
                }
                #[inline(always)]
                fn sub(self, y: Self) -> Self {
                    self.wrapping_sub(y)
                }
                #[inline(always)]
                fn mul(self, y: Self) -> Self {
                    self.wrapping_mul(y)
                }
            }
        )*};
    }

    wrapping!(u8, u16, u32, u64, u128, i8, i16, i32, i64, i128);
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

#[cfg(test)]
mod test;
