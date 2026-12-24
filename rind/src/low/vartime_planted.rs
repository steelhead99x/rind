// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Variable-time operations on a secret that `admin/ct-vartime` must find, so a scan that
//! finds nothing fails, and for the x86_64 backend one under Intel's MXCSR
//! mitigation that it must not, and two beside it that it must. Only that scan builds with `--cfg rind_vartime_planted`.
//! One more switches through a jump table under the mitigation, which the scan must follow.
//! One more counts leading zeros, which `thumbv6m` calls a branching routine for.
//! The rest are the multiplies and the branch the 26-bit Poly1305's scans must
//! refuse where build.rs sets `rind_mul16`, and for Xtensa, `admin/esp32s3-poly1305`'s
//! branch on a stored loaded bit and on one carried round a loop, and the
//! division above, whose routine it must find through a literal.

/// A divide instruction, or on a 32-bit target, a call to the compiler's
/// 64-bit division routine.
fn planted_division(secret: u64, by: u64) -> u64 {
    secret / by
}

/// A call to the compiler's 128-bit division routine, which 32-bit ARM and
/// x86 lack.
fn planted_wide_division(secret: u128, by: u128) -> u128 {
    secret / by
}

/// A floating-point multiply, which is slow for a subnormal operand.
fn planted_float(secret: f64, by: f64) -> f64 {
    secret * by
}

/// A count of leading zeros, which on a core without the instruction, such as
/// ARMv6-M, calls the compiler's `__clzsi2`, which branches on its operand.
fn planted_leading_zeros(secret: u32) -> u32 {
    secret.leading_zeros()
}

/// A 32x32->64-bit multiply, `umull` on 32-bit ARM, which a Cortex-M3 ends
/// early on small operands, and a library call on the cores without it. The
/// scan of the `rind_mul16` builds, which refuses every long multiply in the
/// 26-bit Poly1305's `blocks` and `finish`, must find it.
fn planted_long_multiply(secret: u32, by: u32) -> u64 {
    u64::from(secret) * u64::from(by)
}

/// A `mul` of two raw 16-bit halves, with bit 31 clear. ARM7TDMI and XScale
/// end that multiply early. The ARMv5TE scan must reject it.
#[inline(never)]
fn planted_raw_half_multiply(secret: u32, by: u32) -> u32 {
    (secret & 0xffff).wrapping_mul(by & 0xffff)
}

/// A `mul` by five. The factor is hidden so the compiler does not turn it
/// into a shift and an add, which would not be the multiply the scan looks
/// for. The ARMv5TE scan must reject it: neither operand is an `orr` of
/// `#0x80000000`.
#[inline(never)]
fn planted_multiply_by_five(secret: u32) -> u32 {
    let factor = core::hint::black_box(5u32);
    core::hint::black_box(secret).wrapping_mul(factor)
}

/// The branch RV32I can emit for a select on a secret bit: the mask
/// `bit - 1` of a bit of a secret loaded from memory, tested for zero. The
/// RV32I scan must reject it. The instructions are written out so the
/// compiler cannot turn them back into a shift.
#[cfg(target_arch = "riscv32")]
#[inline(never)]
fn planted_secret_branch(secret: &u32, addend: u32) -> u32 {
    let out: u32;
    // SAFETY: the instructions read `*secret`, a valid `u32`, and write
    // only `out`.
    unsafe {
        core::arch::asm!(
            "lw {out}, 0({secret})",
            "andi {out}, {out}, 1",
            "addi {out}, {out}, -1",
            "bnez {out}, 2f",
            "mv {out}, {addend}",
            "2:",
            out = out(reg) out,
            secret = in(reg) secret,
            addend = in(reg) addend,
            options(nostack, readonly),
        );
    }
    out
}

/// The same branch as Thumb-1, which has no conditional move either, spells
/// it, on the flags a shift sets. The `thumbv6m` scan must reject it.
#[cfg(all(target_arch = "arm", rind_mul16, not(rind_mul16_top)))]
#[inline(never)]
fn planted_secret_branch(secret: &u32, addend: u32) -> u32 {
    let out: u32;
    // SAFETY: the instructions read `*secret`, a valid `u32`, and write
    // only `out` and the flags.
    unsafe {
        core::arch::asm!(
            "ldr {out}, [{secret}]",
            "lsls {out}, {out}, #31",
            "beq 2f",
            "mov {out}, {addend}",
            "2:",
            out = out(reg) out,
            secret = in(reg) secret,
            addend = in(reg) addend,
            options(nostack, readonly),
        );
    }
    out
}

/// A branch on a bit of a secret loaded from memory, which
/// `admin/esp32s3-poly1305` must reject on Xtensa.
#[cfg(target_arch = "xtensa")]
#[inline(never)]
fn planted_xtensa_branch(secret: &u32, addend: u32) -> u32 {
    let out: u32;
    // SAFETY: the instructions read `*secret`, a valid `u32`, and write
    // only `out`.
    unsafe {
        core::arch::asm!(
            "l32i {out}, {secret}, 0",
            "extui {out}, {out}, 0, 1",
            "beqz {out}, 2f",
            "mov {out}, {addend}",
            "2:",
            out = out(reg) out,
            secret = in(reg) secret,
            addend = in(reg) addend,
            options(nostack, readonly),
        );
    }
    out
}

/// The same branch on a loaded bit, with the load stored through a register
/// derived from `a1` (the frame address `slot` is), reloaded through `a1` by
/// the volatile read, and tested. `admin/esp32s3-poly1305` must follow the
/// store, as it does one through `a1`, and reject it.
#[cfg(target_arch = "xtensa")]
#[inline(never)]
fn planted_xtensa_stack_branch(secret: &u32, addend: u32) -> u32 {
    let mut slot = 0u32;
    let slot_address: *mut u32 = &raw mut slot;
    // SAFETY: the instructions read *secret, a valid `u32`, and write
    // only `slot`, through its address.
    unsafe {
        core::arch::asm!(
            "l32i {bit}, {secret}, 0",
            "extui {bit}, {bit}, 0, 1",
            "s32i {bit}, {slot}, 0",
            bit = out(reg) _,
            secret = in(reg) secret,
            slot = in(reg) slot_address,
            options(nostack),
        );
    }
    // SAFETY: `slot` is a valid `u32` that `asm!` wrote.
    let bit = unsafe { core::ptr::read_volatile(&raw const slot) };
    let out: u32;
    // SAFETY: the instructions read and write registers only.
    unsafe {
        core::arch::asm!(
            "beqz {bit}, 2f",
            "mov {out}, {addend}",
            "2:",
            bit = in(reg) bit,
            out = inout(reg) 0u32 => out,
            addend = in(reg) addend,
            options(nostack, nomem),
        );
    }
    out
}

/// A branch on a value an earlier iteration of a zero-overhead loop loaded:
/// the first iteration finds `acc` zero, so only the loop's edge from its end
/// to its start carries the secret to the branch. `admin/esp32s3-poly1305`
/// must give `loopnez` that edge and reject it.
#[cfg(target_arch = "xtensa")]
#[inline(never)]
fn planted_xtensa_loop_branch(secret: &u32, count: u32) -> u32 {
    let out: u32;
    // SAFETY: the instructions read *secret, a valid `u32`, and write only
    // registers.
    unsafe {
        core::arch::asm!(
            "movi {acc}, 0",
            "loopnez {count}, 3f",
            "beqz {acc}, 2f",
            "addi {acc}, {acc}, 1",
            "2:",
            "l32i {acc}, {secret}, 0",
            "3:",
            acc = out(reg) out,
            count = in(reg) count,
            secret = in(reg) secret,
            options(nostack, readonly),
        );
    }
    out
}

// Nothing calls them, so these keep them in rind's rlib.
#[used]
static DIVISION: fn(u64, u64) -> u64 = planted_division;
#[used]
static WIDE_DIVISION: fn(u128, u128) -> u128 = planted_wide_division;
#[used]
static FLOAT: fn(f64, f64) -> f64 = planted_float;
#[used]
static LEADING_ZEROS: fn(u32) -> u32 = planted_leading_zeros;
#[used]
static LONG_MULTIPLY: fn(u32, u32) -> u64 = planted_long_multiply;
#[used]
static RAW_HALF_MULTIPLY: fn(u32, u32) -> u32 = planted_raw_half_multiply;
#[used]
static MULTIPLY_BY_FIVE: fn(u32) -> u32 = planted_multiply_by_five;
#[cfg(any(
    target_arch = "riscv32",
    all(target_arch = "arm", rind_mul16, not(rind_mul16_top))
))]
#[used]
static SECRET_BRANCH: fn(&u32, u32) -> u32 = planted_secret_branch;
#[cfg(target_arch = "xtensa")]
#[used]
static XTENSA_BRANCH: fn(&u32, u32) -> u32 = planted_xtensa_branch;
#[cfg(target_arch = "xtensa")]
#[used]
static XTENSA_STACK_BRANCH: fn(&u32, u32) -> u32 = planted_xtensa_stack_branch;
#[cfg(target_arch = "xtensa")]
#[used]
static XTENSA_LOOP_BRANCH: fn(&u32, u32) -> u32 = planted_xtensa_loop_branch;

#[cfg(rind_backend = "x86_64")]
use core::arch::x86_64::{
    __m128i, _mm_madd_epi16, _mm_mul_epu32, _mm_mulhi_epi16, _mm_mulhi_epu16, _mm_mullo_epi16,
};

/// A `pmuludq`, which Intel's MXCSR mitigation covers, outside it.
#[cfg(rind_backend = "x86_64")]
#[inline(never)]
fn planted_mcdt(secret: __m128i, by: __m128i) -> __m128i {
    // Safe from Rust 1.87 where SSE2 is enabled, `unsafe` before.
    #[allow(
        unused_unsafe,
        reason = "SSE2 intrinsics are safe from Rust 1.87 where SSE2 is enabled, `unsafe` before"
    )]
    // SAFETY: every x86_64 target enables SSE2.
    unsafe {
        _mm_mul_epu32(secret, by)
    }
}

/// The same multiply under the mitigation, which the scan must not report.
#[cfg(rind_backend = "x86_64")]
#[inline(never)]
fn planted_mcdt_mitigated(secret: __m128i, by: __m128i) -> __m128i {
    let _mcdt = super::Mcdt::enter();
    mitigated_mcdt(secret, by)
}

/// The multiply in a function that enters the mitigation, but before it
/// does, which a scan excusing all of such a function would miss.
#[cfg(rind_backend = "x86_64")]
#[inline(never)]
fn planted_mcdt_before(secret: __m128i, by: __m128i) -> __m128i {
    #[allow(
        unused_unsafe,
        reason = "SSE2 intrinsics are safe from Rust 1.87 where SSE2 is enabled, `unsafe` before"
    )]
    // SAFETY: every x86_64 target enables SSE2.
    let early = core::hint::black_box(unsafe { _mm_mul_epu32(secret, by) });
    let _mcdt = super::Mcdt::enter();
    mitigated_mcdt(early, by)
}

/// The multiply after the mitigation ends.
#[cfg(rind_backend = "x86_64")]
#[inline(never)]
fn planted_mcdt_after(secret: __m128i, by: __m128i) -> __m128i {
    let mitigated = {
        let _mcdt = super::Mcdt::enter();
        mitigated_mcdt(secret, by)
    };
    #[allow(
        unused_unsafe,
        reason = "SSE2 intrinsics are safe from Rust 1.87 where SSE2 is enabled, `unsafe` before"
    )]
    // SAFETY: every x86_64 target enables SSE2.
    unsafe {
        _mm_mul_epu32(core::hint::black_box(mitigated), by)
    }
}

/// A different multiply in each arm of a `match` under the mitigation, which
/// LLVM lowers to a jump table, so the scan must follow its targets to find
/// them mitigated.
#[cfg(rind_backend = "x86_64")]
#[inline(never)]
fn planted_mcdt_switch(secret: __m128i, by: __m128i, which: usize) -> __m128i {
    let _mcdt = super::Mcdt::enter();
    #[allow(
        unused_unsafe,
        reason = "SSE2 intrinsics are safe from Rust 1.87 where SSE2 is enabled, `unsafe` before"
    )]
    // SAFETY: every x86_64 target enables SSE2.
    unsafe {
        match which {
            0 => _mm_mul_epu32(secret, by),
            1 => _mm_mullo_epi16(secret, by),
            2 => _mm_mulhi_epi16(secret, by),
            3 => _mm_mulhi_epu16(secret, by),
            _ => _mm_madd_epi16(secret, by),
        }
    }
}

#[cfg(rind_backend = "x86_64")]
#[inline(never)]
fn mitigated_mcdt(secret: __m128i, by: __m128i) -> __m128i {
    #[allow(
        unused_unsafe,
        reason = "SSE2 intrinsics are safe from Rust 1.87 where SSE2 is enabled, `unsafe` before"
    )]
    // SAFETY: every x86_64 target enables SSE2.
    unsafe {
        _mm_mul_epu32(secret, by)
    }
}

// The MXCSR scan starts from the symbols rind exports, so these are.
#[cfg(rind_backend = "x86_64")]
#[unsafe(no_mangle)]
#[used]
static RIND_PLANTED_MCDT: fn(__m128i, __m128i) -> __m128i = planted_mcdt;
#[cfg(rind_backend = "x86_64")]
#[unsafe(no_mangle)]
#[used]
static RIND_PLANTED_MCDT_MITIGATED: fn(__m128i, __m128i) -> __m128i = planted_mcdt_mitigated;
#[cfg(rind_backend = "x86_64")]
#[unsafe(no_mangle)]
#[used]
static RIND_PLANTED_MCDT_BEFORE: fn(__m128i, __m128i) -> __m128i = planted_mcdt_before;
#[cfg(rind_backend = "x86_64")]
#[unsafe(no_mangle)]
#[used]
static RIND_PLANTED_MCDT_AFTER: fn(__m128i, __m128i) -> __m128i = planted_mcdt_after;
#[cfg(rind_backend = "x86_64")]
#[unsafe(no_mangle)]
#[used]
static RIND_PLANTED_MCDT_SWITCH: fn(__m128i, __m128i, usize) -> __m128i = planted_mcdt_switch;
