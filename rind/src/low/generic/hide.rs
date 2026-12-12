// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! An optimisation barrier for 32-bit values, in a file of its own so the
//! arithmetic it guards may keep its debug assertions
//! (`low::tests::no_debug_assert_beside_unsafe`).

/// `v`, which the compiler cannot see through, without a trip through memory.
///
/// MD5 hides each step's sum so it is not reassociated onto the critical
/// path, where `black_box` measured 9% slower on an i7-8700. Poly1305's
/// 26-bit limbs hide `finish`'s mask, so the compiler cannot turn the select
/// on a secret into a branch, and each 16-bit half `mul16` multiplies, so it
/// cannot fuse the halves back into one long multiply.
#[inline(always)]
#[cfg(not(any(target_family = "wasm", miri)))]
#[allow(
    asm_sub_register,
    reason = "the operand appears only in a comment, so its register width never matters"
)]
pub(crate) fn hide(mut v: u32) -> u32 {
    // SAFETY: the assembly is empty, so it reads, writes, and clobbers
    // nothing but returns `v` in the register it took it in.
    unsafe {
        core::arch::asm!("/* {0} */", inout(reg) v, options(pure, nomem, nostack, preserves_flags));
    }
    v
}

// WebAssembly has no stable inline assembly or general-purpose register
// class, and Miri runs none, so the value goes through memory there.
#[inline(always)]
#[cfg(any(target_family = "wasm", miri))]
pub(crate) fn hide(v: u32) -> u32 {
    core::hint::black_box(v)
}
