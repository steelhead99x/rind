// Written for Graviola by Joe Birr-Pixton, 2025.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(any(rind_ctgrind, test))]
use core::mem::size_of_val;

#[cfg(all(not(rind_ctgrind), test))]
use super::ct_binsec::{classify, declassify};
#[cfg(rind_ctgrind)]
use super::ctgrind::{self, RunningMode};

#[cfg(rind_ctgrind)]
#[inline]
#[expect(
    clippy::expect_used,
    reason = "it fails only outside memcheck, which admin/ctgrind runs"
)]
pub(crate) fn secret_slice<T>(v: &mut [T]) {
    if let RunningMode::Valgrind = ctgrind::running_on_valgrind() {
        ctgrind::make_mem_undefined(v.as_mut_ptr().cast(), size_of_val(v))
            .expect("it fails only outside memcheck, which admin/ctgrind runs");
    }
}

#[cfg(rind_ctgrind)]
#[inline]
#[expect(
    clippy::expect_used,
    reason = "it fails only outside memcheck, which admin/ctgrind runs"
)]
pub(crate) fn public_slice<T>(v: &mut [T]) {
    if let RunningMode::Valgrind = ctgrind::running_on_valgrind() {
        ctgrind::make_mem_defined(v.as_mut_ptr().cast(), size_of_val(v))
            .expect("it fails only outside memcheck, which admin/ctgrind runs");
    }
}

#[cfg(rind_ctgrind)]
#[inline]
#[must_use]
pub(crate) fn into_secret<T>(mut v: T) -> T {
    secret_slice(core::slice::from_mut(&mut v));
    v
}

#[cfg(rind_ctgrind)]
#[inline]
#[must_use]
pub(crate) fn into_public<T>(mut v: T) -> T {
    public_slice(core::slice::from_mut(&mut v));
    v
}

// `admin/ct-binsec` replaces these markers with fresh secret or
// public values, so BINSEC checks the policy valgrind does.
#[cfg(all(not(rind_ctgrind), test))]
#[inline]
pub(crate) fn secret_slice<T>(v: &mut [T]) {
    classify(v.as_mut_ptr().cast(), size_of_val(v));
}

#[cfg(all(not(rind_ctgrind), test))]
#[inline]
pub(crate) fn public_slice<T>(v: &mut [T]) {
    declassify(v.as_mut_ptr().cast(), size_of_val(v));
}

#[cfg(all(not(rind_ctgrind), test))]
#[inline]
#[must_use]
pub(crate) fn into_secret<T>(mut v: T) -> T {
    classify((&raw mut v).cast(), size_of_val(&v));
    v
}

#[cfg(all(not(rind_ctgrind), test))]
#[inline]
#[must_use]
pub(crate) fn into_public<T>(mut v: T) -> T {
    declassify((&raw mut v).cast(), size_of_val(&v));
    v
}

// Uninstrumented: these do nothing.
#[cfg(not(any(rind_ctgrind, test)))]
#[inline]
pub(crate) fn secret_slice<T>(_v: &mut [T]) {}

#[cfg(not(any(rind_ctgrind, test)))]
#[inline]
pub(crate) fn public_slice<T>(_v: &mut [T]) {}

#[cfg(not(any(rind_ctgrind, test)))]
#[inline]
#[must_use]
pub(crate) fn into_secret<T>(v: T) -> T {
    v
}

#[cfg(not(any(rind_ctgrind, test)))]
#[inline]
#[must_use]
pub(crate) fn into_public<T>(v: T) -> T {
    v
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
// Only the portable backend reveals a verdict so.
#[cfg(rind_backend = "portable")]
#[inline(always)]
pub(crate) fn flag(bit: u64) -> bool {
    opaque(bit) & 1 == 1
}

/// 1 if `x` is zero, else 0, from the top bit of `x | -x`, with `-x` and the
/// result hidden so LLVM cannot read either as a comparison.
#[inline(always)]
pub(crate) fn is_zero(x: u64) -> u64 {
    opaque(((x | opaque(0u64.wrapping_sub(x))) >> 63) ^ 1)
}

/// A word [`opaque`] can hide.
pub(crate) trait Opaque: Copy {
    /// `self`, hidden from the optimiser.
    fn opaque(self) -> Self;
}

// An empty `asm!` hides a register's value at no cost, where the compiler
// takes inline assembly (`rind_asm`, build.rs): the value stays in the register it is tied to, so
// the compiler can neither see it nor move it anywhere a branch could
// rebuild it. `black_box` is only a best-effort hint, and works through
// memory.
#[cfg(all(rind_asm, not(miri)))]
#[inline(always)]
#[allow(
    clippy::allow_attributes,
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

#[cfg(all(rind_asm, not(miri), target_pointer_width = "64"))]
#[inline(always)]
fn opaque_u64(mut v: u64) -> u64 {
    // SAFETY: as in `opaque_u32`.
    unsafe {
        core::arch::asm!("/* {0} */", inout(reg) v, options(pure, nomem, nostack, preserves_flags));
    }
    v
}

// A 64-bit word takes two of these targets' 32-bit registers.
#[cfg(all(rind_asm, not(miri), not(target_pointer_width = "64")))]
#[inline(always)]
fn opaque_u64(v: u64) -> u64 {
    (u64::from(opaque_u32((v >> 32) as u32)) << 32) | u64::from(opaque_u32(v as u32))
}

// WebAssembly's inline assembly is unstable, as PowerPC's is before
// Rust 1.95, and Miri runs none.
#[cfg(not(all(rind_asm, not(miri))))]
#[inline(always)]
fn opaque_u32(v: u32) -> u32 {
    core::hint::black_box(v)
}

#[cfg(not(all(rind_asm, not(miri))))]
#[inline(always)]
fn opaque_u64(v: u64) -> u64 {
    core::hint::black_box(v)
}

macro_rules! opaque_via {
    ($via:ident: $($t:ty),*) => {$(
        impl Opaque for $t {
            #[inline(always)]
            #[allow(
                clippy::allow_attributes,
                trivial_numeric_casts,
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

// fiat-crypto's arithmetic, which only the portable backend runs.
#[cfg(any(rind_backend = "portable", test))]
pub(crate) use wrapping::{wrapping_add, wrapping_mul, wrapping_sub};

#[cfg(any(rind_backend = "portable", test))]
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

#[cfg(all(test, rind_ctgrind))]
#[test]
fn marks_follow_copies() {
    if ctgrind::running_on_valgrind() != RunningMode::Valgrind {
        return;
    }

    fn shadow(bytes: [u8; 8]) -> [u8; 8] {
        let mut bits = [0; 8];
        ctgrind::get_vbits(bytes.as_ptr().cast(), &mut bits).unwrap();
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
