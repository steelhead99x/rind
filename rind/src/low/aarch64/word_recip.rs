// generated source. do not edit.
#![allow(
    non_upper_case_globals,
    unused_macros,
    unused_imports,
    reason = "generated from assembly: constants keep their assembly names, and a routine uses only some of the shared macros"
)]
use crate::low::macros::*;

// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Single-word reciprocal, underestimate of floor(2^128 / a) - 2^64
// Input a; output function return
//
//    extern uint64_t word_recip(uint64_t a);
//
// Given an input word "a" with its top bit set (i.e. 2^63 <= a < 2^64), the
// result "x" is implicitly augmented with a leading 1 giving x' = 2^64 + x.
// The result is x' = ceil(2^128 / a) - 1, which except for the single
// special case a = 2^63 is the same thing as x' = floor(2^128 / a).
//
// Standard ARM ABI: X0 = a, returns X0
// ----------------------------------------------------------------------------

macro_rules! a {
    () => {
        "x0"
    };
}
macro_rules! x {
    () => {
        "x1"
    };
}

// Some of these are aliased for clarity

macro_rules! b {
    () => {
        "x2"
    };
}

macro_rules! t {
    () => {
        "x3"
    };
}
macro_rules! l {
    () => {
        "x3"
    };
}

macro_rules! d {
    () => {
        "x4"
    };
}
macro_rules! h {
    () => {
        "x4"
    };
}

// Transliterated from s2n-bignum's arm/generic/word_recip.S.
/// Single-word reciprocal, underestimate of floor(2^128 / a) - 2^64
///
/// Input a; output function return
///
/// Given an input word "a" with its top bit set (i.e. 2^63 <= a < 2^64), the
/// result "x" is implicitly augmented with a leading 1 giving x' = 2^64 + x.
/// The result is x' = ceil(2^128 / a) - 1, which except for the single
/// special case a = 2^63 is the same thing as x' = floor(2^128 / a).
#[inline(never)]
pub(crate) fn word_recip(a: u64) -> u64 {
    let ret: u64;
    // SAFETY: inline assembly. see [crate::low::inline_assembly_safety] for safety info.
    unsafe {
        core::arch::asm!(

        // Scale the input down: b overestimates a/2^16 with b <= 2^48 and
        // x underestimates 2^64/b with b * x =~= 2^64, accurate to ~2 bits.

        Q!("    lsr             " b!() ", " a!() ", #16"),
        Q!("    eor             " x!() ", " b!() ", #0x1FFFFFFFFFFFF"),
        Q!("    add             " b!() ", " b!() ", #1"),
        Q!("    lsr             " x!() ", " x!() ", #32"),

        // Suppose x = 2^64/b * (1 - e). and get scaled error d = 2^64 * e

        Q!("    msub            " d!() ", " b!() ", " x!() ", xzr"),

        // Rescale to give c = 2^15 * e (so c <= 2^13) and compute
        // e + e^2 + e^3 + e^4 = (1 + e^2) (e + e^2)
        // = (2^30 + c^2) * (2^15 * c + c^2) / 2^60
        // and then x * (1 + e + e^2 + e^3 + e^4)
        // = (2^30 * x + x * (2^30 + c^2) * (2^30 * c + c^2) / 2^30) / 2^30

        Q!("    lsr             " t!() ", " d!() ", #49"),
        Q!("    mul             " t!() ", " t!() ", " t!()),
        Q!("    lsr             " d!() ", " d!() ", #34"),
        Q!("    add             " d!() ", " t!() ", " d!()),
        Q!("    orr             " t!() ", " t!() ", #0x40000000"),
        Q!("    mul             " t!() ", " d!() ", " t!()),
        Q!("    lsr             " t!() ", " t!() ", #30"),
        Q!("    lsl             " d!() ", " x!() ", #30"),
        Q!("    madd            " x!() ", " x!() ", " t!() ", " d!()),
        Q!("    lsr             " x!() ", " x!() ", #30"),

        // Now b * x =~= 2^64, accurate to ~10 bits.
        // Do a 64-bit Newton step, scaling up x by 16 bits in the process.

        Q!("    msub            " d!() ", " b!() ", " x!() ", xzr"),
        Q!("    lsr             " d!() ", " d!() ", #24"),
        Q!("    mul             " d!() ", " d!() ", " x!()),
        Q!("    lsl             " x!() ", " x!() ", #16"),
        Q!("    lsr             " d!() ", " d!() ", #24"),
        Q!("    add             " x!() ", " x!() ", " d!()),

        // Now b * x =~= 2^80, accurate to ~20 bits.
        // Do a 64-bit Newton step, scaling up x by 31 bits in the process

        Q!("    msub            " d!() ", " b!() ", " x!() ", xzr"),
        Q!("    lsr             " d!() ", " d!() ", #32"),
        Q!("    mul             " d!() ", " d!() ", " x!()),
        Q!("    lsl             " x!() ", " x!() ", #31"),
        Q!("    lsr             " d!() ", " d!() ", #17"),
        Q!("    add             " x!() ", " x!() ", " d!()),

        // Now a * x =~= 2^127, accurate to ~40 bits. Do a Newton step at full size.
        // Instead of literally negating the product (h,l) we complement bits in
        // the extracted bitfield, which is close enough and a bit faster.
        // At the end we also shift x one more bit left, losing the known-1 top bit
        // so that a * (2^64 + x) =~= 2^128.

        Q!("    mul             " l!() ", " a!() ", " x!()),
        Q!("    umulh           " h!() ", " a!() ", " x!()),
        Q!("    extr            " l!() ", " h!() ", " l!() ", #60"),
        Q!("    lsr             " h!() ", " x!() ", #33"),
        Q!("    mvn             " l!() ", " l!()),
        Q!("    mul             " l!() ", " h!() ", " l!()),
        Q!("    lsl             " x!() ", " x!() ", #1"),
        Q!("    lsr             " l!() ", " l!() ", #33"),
        Q!("    add             " x!() ", " x!() ", " l!()),

        // Test if (x' + 1) * a < 2^128 where x' = 2^64 + x, catching the special
        // case where x + 1 would wrap, corresponding to input a = 2^63.

        Q!("    adds            " t!() ", " x!() ", #1"),
        Q!("    cinv            " t!() ", " t!() ", eq"),
        Q!("    umulh           " h!() ", " a!() ", " t!()),
        Q!("    adds            " h!() ", " h!() ", " a!()),

        // Select either x or x + 1 accordingly as the final answer

        Q!("    csel            " "x0, " x!() ", " t!() ", cs"),
        inout("x0") a => ret,
        // clobbers
        out("x1") _,
        out("x2") _,
        out("x3") _,
        out("x4") _,
            )
    };
    ret
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
#[test]
fn abi() {
    crate::low::abi::call!(word_recip, 0);
}
