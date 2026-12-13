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
// Add modulo m, z := (x + y) mod m, assuming x and y reduced
// Inputs x[k], y[k], m[k]; output z[k]
//
//    extern void bignum_modadd(uint64_t k, uint64_t *z, const uint64_t *x,
//                              const uint64_t *y, const uint64_t *m);
//
// Standard ARM ABI: X0 = k, X1 = z, X2 = x, X3 = y, X4 = m
// ----------------------------------------------------------------------------

macro_rules! k {
    () => {
        "x0"
    };
}
macro_rules! z {
    () => {
        "x1"
    };
}
macro_rules! x {
    () => {
        "x2"
    };
}
macro_rules! y {
    () => {
        "x3"
    };
}
macro_rules! m {
    () => {
        "x4"
    };
}
macro_rules! i {
    () => {
        "x5"
    };
}
macro_rules! j {
    () => {
        "x6"
    };
}
macro_rules! a {
    () => {
        "x7"
    };
}
macro_rules! b {
    () => {
        "x8"
    };
}
macro_rules! c {
    () => {
        "x9"
    };
}

/// Add modulo m, z := (x + y) mod m, assuming x and y reduced
///
/// Inputs x[k], y[k], m[k]; output z[k]
pub(crate) fn bignum_modadd(z: &mut [u64], x: &[u64], y: &[u64], m: &[u64]) {
    assert!(z.len() == x.len());
    assert!(z.len() == y.len());
    assert!(z.len() == m.len());
    // SAFETY: the arguments passed the assertions `bignum_modadd_unchecked` needs.
    unsafe { bignum_modadd_unchecked(z, x, y, m) }
}

// Transliterated from s2n-bignum's arm/generic/bignum_modadd.S.
/// `bignum_modadd` without its assertions: the `asm!` block alone, which
/// `admin/prove` leaves opaque while it translates the checks.
///
/// # Safety
///
/// The arguments pass `bignum_modadd`'s assertions.
#[inline(never)]
unsafe fn bignum_modadd_unchecked(z: &mut [u64], x: &[u64], y: &[u64], m: &[u64]) {
    // SAFETY: inline assembly. see [crate::low::inline_assembly_safety] for safety info.
    unsafe {
        core::arch::asm!(

        Q!("    adds            " j!() ", " k!() ", xzr"),
        Q!("    beq             " Label!("Lbignum_modadd_end", 2, After)),
        Q!("    adds            " i!() ", xzr, xzr"),

        // First just add (c::z) := x + y

        Q!(Label!("Lbignum_modadd_addloop", 3) ":"),
        Q!("    ldr             " a!() ", [" x!() ", " i!() "]"),
        Q!("    ldr             " b!() ", [" y!() ", " i!() "]"),
        Q!("    adcs            " a!() ", " a!() ", " b!()),
        Q!("    str             " a!() ", [" z!() ", " i!() "]"),
        Q!("    add             " i!() ", " i!() ", #8"),
        Q!("    sub             " j!() ", " j!() ", #1"),
        Q!("    cbnz            " j!() ", " Label!("Lbignum_modadd_addloop", 3, Before)),
        Q!("    cset            " c!() ", cs"),

        // Now do a comparison subtraction (c::z) - m, recording mask for (c::z) >= m

        Q!("    mov             " j!() ", " k!()),
        Q!("    subs            " i!() ", xzr, xzr"),
        Q!(Label!("Lbignum_modadd_cmploop", 4) ":"),
        Q!("    ldr             " a!() ", [" z!() ", " i!() "]"),
        Q!("    ldr             " b!() ", [" m!() ", " i!() "]"),
        Q!("    sbcs            " "xzr, " a!() ", " b!()),
        Q!("    add             " i!() ", " i!() ", #8"),
        Q!("    sub             " j!() ", " j!() ", #1"),
        Q!("    cbnz            " j!() ", " Label!("Lbignum_modadd_cmploop", 4, Before)),
        Q!("    sbcs            " c!() ", " c!() ", xzr"),
        Q!("    mvn             " c!() ", " c!()),

        // Now do a masked subtraction z := z - [c] * m

        Q!("    mov             " j!() ", " k!()),
        Q!("    subs            " i!() ", xzr, xzr"),
        Q!(Label!("Lbignum_modadd_subloop", 5) ":"),
        Q!("    ldr             " a!() ", [" z!() ", " i!() "]"),
        Q!("    ldr             " b!() ", [" m!() ", " i!() "]"),
        Q!("    and             " b!() ", " b!() ", " c!()),
        Q!("    sbcs            " a!() ", " a!() ", " b!()),
        Q!("    str             " a!() ", [" z!() ", " i!() "]"),
        Q!("    add             " i!() ", " i!() ", #8"),
        Q!("    sub             " j!() ", " j!() ", #1"),
        Q!("    cbnz            " j!() ", " Label!("Lbignum_modadd_subloop", 5, Before)),

        Q!(Label!("Lbignum_modadd_end", 2) ":"),
        inout("x0") m.len() => _,
        inout("x1") z.as_mut_ptr() => _,
        inout("x2") x.as_ptr() => _,
        inout("x3") y.as_ptr() => _,
        inout("x4") m.as_ptr() => _,
        // clobbers
        out("x5") _,
        out("x6") _,
        out("x7") _,
        out("x8") _,
        out("x9") _,
            )
    };
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
#[test]
fn abi() {
    // SAFETY: the arguments pass `bignum_modadd`'s assertions.
    unsafe {
        crate::low::abi::call!(unsafe bignum_modadd_unchecked, &mut [0; 4], &[1; 4], &[2; 4], &[u64::MAX; 4]);
    }
}
