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
// Multiplex/select z := x (if p nonzero) or z := y (if p zero)
// Inputs p, x[k], y[k]; output z[k]
//
//    extern void bignum_mux(uint64_t p, uint64_t k, uint64_t *z, const uint64_t *x,
//                           const uint64_t *y);
//
// It is assumed that all numbers x, y and z have the same size k digits.
//
// Standard ARM ABI: X0 = p, X1 = k, X2 = z, X3 = x, X4 = y
// ----------------------------------------------------------------------------

macro_rules! b {
    () => {
        "x0"
    };
}
macro_rules! k {
    () => {
        "x1"
    };
}
macro_rules! z {
    () => {
        "x2"
    };
}
macro_rules! x {
    () => {
        "x3"
    };
}
macro_rules! y {
    () => {
        "x4"
    };
}
macro_rules! a {
    () => {
        "x5"
    };
}

/// Multiplex/select z := x (if p nonzero) or z := y (if p zero)
///
/// Inputs p, x[k], y[k]; output z[k]
///
/// It is assumed that all numbers x, y and z have the same size k digits.
pub(crate) fn bignum_mux(p: u64, z: &mut [u64], x_if_p: &[u64], y_if_not_p: &[u64]) {
    assert!(z.len() == x_if_p.len());
    assert!(z.len() == y_if_not_p.len());
    // SAFETY: the arguments passed the assertions `bignum_mux_unchecked` needs.
    unsafe { bignum_mux_unchecked(p, z, x_if_p, y_if_not_p) }
}

// Transliterated from s2n-bignum's arm/generic/bignum_mux.S.
/// `bignum_mux` without its assertions: the `asm!` block alone, which
/// `admin/prove` leaves opaque while it translates the checks.
///
/// # Safety
///
/// The arguments pass `bignum_mux`'s assertions.
#[inline(never)]
unsafe fn bignum_mux_unchecked(p: u64, z: &mut [u64], x_if_p: &[u64], y_if_not_p: &[u64]) {
    // SAFETY: inline assembly. see [crate::low::inline_assembly_safety] for safety info.
    unsafe {
        core::arch::asm!(

        Q!("    cbz             " k!() ", " Label!("Lbignum_mux_end", 2, After)),
        Q!("    cmp             " b!() ", #0"),

        // We've set cc's from b once and for all and can now re-use "b" as a temporary

        Q!(Label!("Lbignum_mux_loop", 3) ":"),
        Q!("    sub             " k!() ", " k!() ", #1"),
        Q!("    ldr             " a!() ", [" x!() ", " k!() ", lsl #3]"),
        Q!("    ldr             " b!() ", [" y!() ", " k!() ", lsl #3]"),
        Q!("    csel            " a!() ", " a!() ", " b!() ", ne"),
        Q!("    str             " a!() ", [" z!() ", " k!() ", lsl #3]"),
        Q!("    cbnz            " k!() ", " Label!("Lbignum_mux_loop", 3, Before)),

        Q!(Label!("Lbignum_mux_end", 2) ":"),
        inout("x0") p => _,
        inout("x1") z.len() => _,
        inout("x2") z.as_mut_ptr() => _,
        inout("x3") x_if_p.as_ptr() => _,
        inout("x4") y_if_not_p.as_ptr() => _,
        // clobbers
        out("x5") _,
            )
    };
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
#[test]
fn abi() {
    // SAFETY: the arguments pass `bignum_mux`'s assertions.
    unsafe {
        crate::low::abi::call!(unsafe bignum_mux_unchecked, 1, &mut [0; 4], &[1; 4], &[2; 4]);
    }
}
