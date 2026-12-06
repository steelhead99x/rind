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
// Single-word reciprocal, underestimate of 2^128 / a with implicit 1 added
// Input a; output function return
//
//    extern uint64_t word_recip(uint64_t a);
//
// Given an input word "a" with its top bit set (i.e. 2^63 <= a < 2^64), the
// result "x" is implicitly augmented with a leading 1 giving x' = 2^64 + x.
// The result is x' = ceil(2^128 / a) - 1, which except for the single
// special case a = 2^63 is the same thing as x' = floor(2^128 / a).
//
// Standard x86-64 ABI: RDI = a, returns RAX
// Microsoft x64 ABI:   RCX = a, returns RAX
// ----------------------------------------------------------------------------

macro_rules! a {
    () => {
        "rdi"
    };
}
macro_rules! x {
    () => {
        "rcx"
    };
}
macro_rules! b {
    () => {
        "rsi"
    };
}

// Some aliasing here

macro_rules! t {
    () => {
        "rax"
    };
}
macro_rules! l {
    () => {
        "rax"
    };
}

macro_rules! d {
    () => {
        "rdx"
    };
}
macro_rules! h {
    () => {
        "rdx"
    };
}

// Transliterated from s2n-bignum's x86/generic/word_recip.S.
/// Single-word reciprocal, underestimate of 2^128 / a with implicit 1 added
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

        Q!("    endbr64         " ),

        // Scale the input down: b overestimates a/2^16 with b <= 2^48 and
        // x underestimates 2^64/b with b * x =~= 2^64, accurate to ~2 bits.

        Q!("    mov             " b!() ", " a!()),
        Q!("    mov             " x!() ", 0x1FFFFFFFFFFFF"),
        Q!("    shr             " b!() ", 16"),
        Q!("    xor             " x!() ", " b!()),
        Q!("    inc             " b!()),
        Q!("    shr             " x!() ", 32"),

        // Suppose x = 2^64/b * (1 - e). and get scaled error d = 2^64 * e

        Q!("    mov             " d!() ", " b!()),
        Q!("    imul            " d!() ", " x!()),
        Q!("    neg             " d!()),

        // Rescale to give c = 2^15 * e (so c <= 2^13) and compute
        // e + e^2 + e^3 + e^4 = (1 + e^2) (e + e^2)
        // = (2^30 + c^2) * (2^15 * c + c^2) / 2^60
        // and then x * (1 + e + e^2 + e^3 + e^4)
        // = (2^30 * x + x * (2^30 + c^2) * (2^30 * c + c^2) / 2^30) / 2^30

        Q!("    mov             " t!() ", " d!()),
        Q!("    shr             " t!() ", 49"),
        Q!("    imul            " t!() ", " t!()),
        Q!("    shr             " d!() ", 34"),
        Q!("    add             " d!() ", " t!()),
        Q!("    or              " t!() ", 0x40000000"),
        Q!("    imul            " t!() ", " d!()),
        Q!("    shr             " t!() ", 30"),
        Q!("    imul            " t!() ", " x!()),
        Q!("    shl             " x!() ", 30"),
        Q!("    add             " x!() ", " t!()),
        Q!("    shr             " x!() ", 30"),

        // Now b * x =~= 2^64, accurate to ~10 bits.
        // Do a 64-bit Newton step, scaling up x by 16 bits in the process.

        Q!("    mov             " d!() ", " b!()),
        Q!("    imul            " d!() ", " x!()),
        Q!("    neg             " d!()),
        Q!("    shr             " d!() ", 24"),
        Q!("    imul            " d!() ", " x!()),
        Q!("    shl             " x!() ", 16"),
        Q!("    shr             " d!() ", 24"),
        Q!("    add             " x!() ", " d!()),

        // Now b * x =~= 2^80, accurate to ~20 bits.
        // Do a 64-bit Newton step, scaling up x by 31 bits in the process

        Q!("    mov             " d!() ", " b!()),
        Q!("    imul            " d!() ", " x!()),
        Q!("    neg             " d!()),
        Q!("    shr             " d!() ", 32"),
        Q!("    imul            " d!() ", " x!()),
        Q!("    shl             " x!() ", 31"),
        Q!("    shr             " d!() ", 17"),
        Q!("    add             " x!() ", " d!()),

        // Now a * x =~= 2^127, accurate to ~40 bits. Do a Newton step at full size.
        // Instead of literally negating the product (h,l) we complement bits in
        // the extracted bitfield, which is close enough and a bit faster.
        // At the end we also shift x one more bit left, losing the known-1 top bit
        // so that a * (2^64 + x) =~= 2^128.

        Q!("    mov             " l!() ", " a!()),
        Q!("    mul             " x!()),
        Q!("    shrd            " l!() ", " h!() ", 60"),
        Q!("    mov             " h!() ", " x!()),
        Q!("    shr             " h!() ", 33"),
        Q!("    not             " l!()),
        Q!("    imul            " l!() ", " h!()),
        Q!("    shl             " x!() ", 1"),
        Q!("    shr             " l!() ", 33"),
        Q!("    add             " x!() ", " l!()),

        // Test if (x' + 1) * a < 2^128 where x' = 2^64 + x, catching the special
        // case where x + 1 would wrap, corresponding to input a = 2^63.

        Q!("    add             " x!() ", 1"),
        Q!("    mov             " l!() ", " a!()),
        Q!("    sbb             " x!() ", 0"),
        Q!("    mul             " x!()),
        Q!("    mov             " "rax, " x!()),
        Q!("    add             " h!() ", " a!()),

        // Select either x or x + 1 accordingly as the final answer

        Q!("    sbb             " "rax, 0"),
        inout("rdi") a => _,
        out("rax") ret,
        // clobbers
        out("rcx") _,
        out("rdx") _,
        out("rsi") _,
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
