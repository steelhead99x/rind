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
// Point doubling on NIST curve P-521 in Jacobian coordinates
//
//    extern void p521_jdouble(uint64_t p3[static 27], const uint64_t p1[static 27]);
//
// Does p3 := 2 * p1 where all points are regarded as Jacobian triples.
// A Jacobian triple (x,y,z) represents affine point (x/z^2,y/z^3).
// It is assumed that all coordinates of the input point are fully
// reduced mod p_521 and that the z coordinate is not zero.
//
// Standard ARM ABI: X0 = p3, X1 = p1
// ----------------------------------------------------------------------------

// Size of individual field elements

macro_rules! NUMSIZE {
    () => {
        "72"
    };
}

// Stable homes for input arguments during main code sequence

macro_rules! input_z {
    () => {
        "x27"
    };
}
macro_rules! input_x {
    () => {
        "x28"
    };
}

// Pointer-offset pairs for inputs and outputs

macro_rules! x_1 { () => { Q!(input_x!() ", #0") } }
macro_rules! y_1 { () => { Q!(input_x!() ", # " NUMSIZE!()) } }
macro_rules! z_1 { () => { Q!(input_x!() ", # (2 * " NUMSIZE!() ")") } }

macro_rules! x_3 { () => { Q!(input_z!() ", #0") } }
macro_rules! y_3 { () => { Q!(input_z!() ", # " NUMSIZE!()) } }
macro_rules! z_3 { () => { Q!(input_z!() ", # (2 * " NUMSIZE!() ")") } }

// Pointer-offset pairs for temporaries

macro_rules! z2 { () => { Q!("sp, # (" NUMSIZE!() "* 0)") } }
macro_rules! y2 { () => { Q!("sp, # (" NUMSIZE!() "* 1)") } }
macro_rules! x2p { () => { Q!("sp, # (" NUMSIZE!() "* 2)") } }
macro_rules! xy2 { () => { Q!("sp, # (" NUMSIZE!() "* 3)") } }

macro_rules! y4 { () => { Q!("sp, # (" NUMSIZE!() "* 4)") } }
macro_rules! t2 { () => { Q!("sp, # (" NUMSIZE!() "* 4)") } }

macro_rules! dx2 { () => { Q!("sp, # (" NUMSIZE!() "* 5)") } }
macro_rules! t1 { () => { Q!("sp, # (" NUMSIZE!() "* 5)") } }

macro_rules! d_ { () => { Q!("sp, # (" NUMSIZE!() "* 6)") } }
macro_rules! x4p { () => { Q!("sp, # (" NUMSIZE!() "* 6)") } }

// NUMSIZE*7 is not 16-aligned so we round it up

macro_rules! NSPACE {
    () => {
        "512"
    };
}

// For the two "big" field operations, we use subroutines not inlining.
// Call local code very close to bignum_mul_p521 and bignum_sqr_p521.

macro_rules! mul_p521 {
    ($P0:expr, $P1:expr, $P2:expr) => { Q!(
        "add x0, " $P0 ";\n"
        "add x1, " $P1 ";\n"
        "add x2, " $P2 ";\n"
        "bl " Label!("Lp521_jdouble_local_mul_p521", 3, After)
    )}
}

// Call local code equivalent to bignum_sqr_p521

macro_rules! sqr_p521 {
    ($P0:expr, $P1:expr) => { Q!(
        "add x0, " $P0 ";\n"
        "add x1, " $P1 ";\n"
        "bl " Label!("Lp521_jdouble_local_sqr_p521", 4, After)
    )}
}

// Corresponds exactly to bignum_add_p521

macro_rules! add_p521 {
    ($P0:expr, $P1:expr, $P2:expr) => { Q!(
        "cmp xzr, xzr;\n"
        "ldp x5, x6, [" $P1 "];\n"
        "ldp x4, x3, [" $P2 "];\n"
        "adcs x5, x5, x4;\n"
        "adcs x6, x6, x3;\n"
        "ldp x7, x8, [" $P1 "+ 16];\n"
        "ldp x4, x3, [" $P2 "+ 16];\n"
        "adcs x7, x7, x4;\n"
        "adcs x8, x8, x3;\n"
        "ldp x9, x10, [" $P1 "+ 32];\n"
        "ldp x4, x3, [" $P2 "+ 32];\n"
        "adcs x9, x9, x4;\n"
        "adcs x10, x10, x3;\n"
        "ldp x11, x12, [" $P1 "+ 48];\n"
        "ldp x4, x3, [" $P2 "+ 48];\n"
        "adcs x11, x11, x4;\n"
        "adcs x12, x12, x3;\n"
        "ldr x13, [" $P1 "+ 64];\n"
        "ldr x4, [" $P2 "+ 64];\n"
        "adc x13, x13, x4;\n"
        "subs x4, x13, #512;\n"
        "csetm x4, hs;\n"
        "sbcs x5, x5, xzr;\n"
        "and x4, x4, #0x200;\n"
        "sbcs x6, x6, xzr;\n"
        "sbcs x7, x7, xzr;\n"
        "sbcs x8, x8, xzr;\n"
        "sbcs x9, x9, xzr;\n"
        "sbcs x10, x10, xzr;\n"
        "sbcs x11, x11, xzr;\n"
        "sbcs x12, x12, xzr;\n"
        "sbc x13, x13, x4;\n"
        "stp x5, x6, [" $P0 "];\n"
        "stp x7, x8, [" $P0 "+ 16];\n"
        "stp x9, x10, [" $P0 "+ 32];\n"
        "stp x11, x12, [" $P0 "+ 48];\n"
        "str x13, [" $P0 "+ 64]"
    )}
}

// Corresponds exactly to bignum_sub_p521

macro_rules! sub_p521 {
    ($P0:expr, $P1:expr, $P2:expr) => { Q!(
        "ldp x5, x6, [" $P1 "];\n"
        "ldp x4, x3, [" $P2 "];\n"
        "subs x5, x5, x4;\n"
        "sbcs x6, x6, x3;\n"
        "ldp x7, x8, [" $P1 "+ 16];\n"
        "ldp x4, x3, [" $P2 "+ 16];\n"
        "sbcs x7, x7, x4;\n"
        "sbcs x8, x8, x3;\n"
        "ldp x9, x10, [" $P1 "+ 32];\n"
        "ldp x4, x3, [" $P2 "+ 32];\n"
        "sbcs x9, x9, x4;\n"
        "sbcs x10, x10, x3;\n"
        "ldp x11, x12, [" $P1 "+ 48];\n"
        "ldp x4, x3, [" $P2 "+ 48];\n"
        "sbcs x11, x11, x4;\n"
        "sbcs x12, x12, x3;\n"
        "ldr x13, [" $P1 "+ 64];\n"
        "ldr x4, [" $P2 "+ 64];\n"
        "sbcs x13, x13, x4;\n"
        "sbcs x5, x5, xzr;\n"
        "sbcs x6, x6, xzr;\n"
        "sbcs x7, x7, xzr;\n"
        "sbcs x8, x8, xzr;\n"
        "sbcs x9, x9, xzr;\n"
        "sbcs x10, x10, xzr;\n"
        "sbcs x11, x11, xzr;\n"
        "sbcs x12, x12, xzr;\n"
        "sbcs x13, x13, xzr;\n"
        "and x13, x13, #0x1ff;\n"
        "stp x5, x6, [" $P0 "];\n"
        "stp x7, x8, [" $P0 "+ 16];\n"
        "stp x9, x10, [" $P0 "+ 32];\n"
        "stp x11, x12, [" $P0 "+ 48];\n"
        "str x13, [" $P0 "+ 64]"
    )}
}

// P0 = C * P1 - D * P2 == C * P1 + D * (p_521 - P2)

macro_rules! cmsub_p521 {
    ($P0:expr, $C:expr, $P1:expr, $D:expr, $P2:expr) => { Q!(
        "ldp x6, x7, [" $P1 "];\n"
        "mov x1, # (" $C ");\n"
        "mul x3, x1, x6;\n"
        "mul x4, x1, x7;\n"
        "umulh x6, x1, x6;\n"
        "adds x4, x4, x6;\n"
        "umulh x7, x1, x7;\n"
        "ldp x8, x9, [" $P1 "+ 16];\n"
        "mul x5, x1, x8;\n"
        "mul x6, x1, x9;\n"
        "umulh x8, x1, x8;\n"
        "adcs x5, x5, x7;\n"
        "umulh x9, x1, x9;\n"
        "adcs x6, x6, x8;\n"
        "ldp x10, x11, [" $P1 "+ 32];\n"
        "mul x7, x1, x10;\n"
        "mul x8, x1, x11;\n"
        "umulh x10, x1, x10;\n"
        "adcs x7, x7, x9;\n"
        "umulh x11, x1, x11;\n"
        "adcs x8, x8, x10;\n"
        "ldp x12, x13, [" $P1 "+ 48];\n"
        "mul x9, x1, x12;\n"
        "mul x10, x1, x13;\n"
        "umulh x12, x1, x12;\n"
        "adcs x9, x9, x11;\n"
        "umulh x13, x1, x13;\n"
        "adcs x10, x10, x12;\n"
        "ldr x14, [" $P1 "+ 64];\n"
        "mul x11, x1, x14;\n"
        "adc x11, x11, x13;\n"
        "mov x1, # (" $D ");\n"
        "ldp x20, x21, [" $P2 "];\n"
        "mvn x20, x20;\n"
        "mul x0, x1, x20;\n"
        "umulh x20, x1, x20;\n"
        "adds x3, x3, x0;\n"
        "mvn x21, x21;\n"
        "mul x0, x1, x21;\n"
        "umulh x21, x1, x21;\n"
        "adcs x4, x4, x0;\n"
        "ldp x22, x23, [" $P2 "+ 16];\n"
        "mvn x22, x22;\n"
        "mul x0, x1, x22;\n"
        "umulh x22, x1, x22;\n"
        "adcs x5, x5, x0;\n"
        "mvn x23, x23;\n"
        "mul x0, x1, x23;\n"
        "umulh x23, x1, x23;\n"
        "adcs x6, x6, x0;\n"
        "ldp x17, x19, [" $P2 "+ 32];\n"
        "mvn x17, x17;\n"
        "mul x0, x1, x17;\n"
        "umulh x17, x1, x17;\n"
        "adcs x7, x7, x0;\n"
        "mvn x19, x19;\n"
        "mul x0, x1, x19;\n"
        "umulh x19, x1, x19;\n"
        "adcs x8, x8, x0;\n"
        "ldp x2, x16, [" $P2 "+ 48];\n"
        "mvn x2, x2;\n"
        "mul x0, x1, x2;\n"
        "umulh x2, x1, x2;\n"
        "adcs x9, x9, x0;\n"
        "mvn x16, x16;\n"
        "mul x0, x1, x16;\n"
        "umulh x16, x1, x16;\n"
        "adcs x10, x10, x0;\n"
        "ldr x0, [" $P2 "+ 64];\n"
        "eor x0, x0, #0x1ff;\n"
        "mul x0, x1, x0;\n"
        "adc x11, x11, x0;\n"
        "adds x4, x4, x20;\n"
        "adcs x5, x5, x21;\n"
        "and x15, x4, x5;\n"
        "adcs x6, x6, x22;\n"
        "and x15, x15, x6;\n"
        "adcs x7, x7, x23;\n"
        "and x15, x15, x7;\n"
        "adcs x8, x8, x17;\n"
        "and x15, x15, x8;\n"
        "adcs x9, x9, x19;\n"
        "and x15, x15, x9;\n"
        "adcs x10, x10, x2;\n"
        "and x15, x15, x10;\n"
        "adc x11, x11, x16;\n"
        "lsr x12, x11, #9;\n"
        "orr x11, x11, #0xfffffffffffffe00;\n"
        "cmp xzr, xzr;\n"
        "adcs xzr, x3, x12;\n"
        "adcs xzr, x15, xzr;\n"
        "adcs xzr, x11, xzr;\n"
        "adcs x3, x3, x12;\n"
        "adcs x4, x4, xzr;\n"
        "adcs x5, x5, xzr;\n"
        "adcs x6, x6, xzr;\n"
        "adcs x7, x7, xzr;\n"
        "adcs x8, x8, xzr;\n"
        "adcs x9, x9, xzr;\n"
        "adcs x10, x10, xzr;\n"
        "adc x11, x11, xzr;\n"
        "and x11, x11, #0x1ff;\n"
        "stp x3, x4, [" $P0 "];\n"
        "stp x5, x6, [" $P0 "+ 16];\n"
        "stp x7, x8, [" $P0 "+ 32];\n"
        "stp x9, x10, [" $P0 "+ 48];\n"
        "str x11, [" $P0 "+ 64]"
    )}
}

// P0 = 3 * P1 - 8 * P2 == 3 * P1 + 8 * (p_521 - P2)

macro_rules! cmsub38_p521 {
    ($P0:expr, $P1:expr, $P2:expr) => { Q!(
        "ldp x6, x7, [" $P1 "];\n"
        "lsl x3, x6, #1;\n"
        "adds x3, x3, x6;\n"
        "extr x4, x7, x6, #63;\n"
        "adcs x4, x4, x7;\n"
        "ldp x8, x9, [" $P1 "+ 16];\n"
        "extr x5, x8, x7, #63;\n"
        "adcs x5, x5, x8;\n"
        "extr x6, x9, x8, #63;\n"
        "adcs x6, x6, x9;\n"
        "ldp x10, x11, [" $P1 "+ 32];\n"
        "extr x7, x10, x9, #63;\n"
        "adcs x7, x7, x10;\n"
        "extr x8, x11, x10, #63;\n"
        "adcs x8, x8, x11;\n"
        "ldp x12, x13, [" $P1 "+ 48];\n"
        "extr x9, x12, x11, #63;\n"
        "adcs x9, x9, x12;\n"
        "extr x10, x13, x12, #63;\n"
        "adcs x10, x10, x13;\n"
        "ldr x14, [" $P1 "+ 64];\n"
        "extr x11, x14, x13, #63;\n"
        "adc x11, x11, x14;\n"
        "ldp x20, x21, [" $P2 "];\n"
        "mvn x20, x20;\n"
        "lsl x0, x20, #3;\n"
        "adds x3, x3, x0;\n"
        "mvn x21, x21;\n"
        "extr x0, x21, x20, #61;\n"
        "adcs x4, x4, x0;\n"
        "ldp x22, x23, [" $P2 "+ 16];\n"
        "mvn x22, x22;\n"
        "extr x0, x22, x21, #61;\n"
        "adcs x5, x5, x0;\n"
        "and x15, x4, x5;\n"
        "mvn x23, x23;\n"
        "extr x0, x23, x22, #61;\n"
        "adcs x6, x6, x0;\n"
        "and x15, x15, x6;\n"
        "ldp x20, x21, [" $P2 "+ 32];\n"
        "mvn x20, x20;\n"
        "extr x0, x20, x23, #61;\n"
        "adcs x7, x7, x0;\n"
        "and x15, x15, x7;\n"
        "mvn x21, x21;\n"
        "extr x0, x21, x20, #61;\n"
        "adcs x8, x8, x0;\n"
        "and x15, x15, x8;\n"
        "ldp x22, x23, [" $P2 "+ 48];\n"
        "mvn x22, x22;\n"
        "extr x0, x22, x21, #61;\n"
        "adcs x9, x9, x0;\n"
        "and x15, x15, x9;\n"
        "mvn x23, x23;\n"
        "extr x0, x23, x22, #61;\n"
        "adcs x10, x10, x0;\n"
        "and x15, x15, x10;\n"
        "ldr x0, [" $P2 "+ 64];\n"
        "eor x0, x0, #0x1ff;\n"
        "extr x0, x0, x23, #61;\n"
        "adc x11, x11, x0;\n"
        "lsr x12, x11, #9;\n"
        "orr x11, x11, #0xfffffffffffffe00;\n"
        "cmp xzr, xzr;\n"
        "adcs xzr, x3, x12;\n"
        "adcs xzr, x15, xzr;\n"
        "adcs xzr, x11, xzr;\n"
        "adcs x3, x3, x12;\n"
        "adcs x4, x4, xzr;\n"
        "adcs x5, x5, xzr;\n"
        "adcs x6, x6, xzr;\n"
        "adcs x7, x7, xzr;\n"
        "adcs x8, x8, xzr;\n"
        "adcs x9, x9, xzr;\n"
        "adcs x10, x10, xzr;\n"
        "adc x11, x11, xzr;\n"
        "and x11, x11, #0x1ff;\n"
        "stp x3, x4, [" $P0 "];\n"
        "stp x5, x6, [" $P0 "+ 16];\n"
        "stp x7, x8, [" $P0 "+ 32];\n"
        "stp x9, x10, [" $P0 "+ 48];\n"
        "str x11, [" $P0 "+ 64]"
    )}
}

// P0 = 4 * P1 - P2 = 4 * P1 + (p_521 - P2)

macro_rules! cmsub41_p521 {
    ($P0:expr, $P1:expr, $P2:expr) => { Q!(
        "ldp x6, x7, [" $P1 "];\n"
        "lsl x3, x6, #2;\n"
        "extr x4, x7, x6, #62;\n"
        "ldp x8, x9, [" $P1 "+ 16];\n"
        "extr x5, x8, x7, #62;\n"
        "extr x6, x9, x8, #62;\n"
        "ldp x10, x11, [" $P1 "+ 32];\n"
        "extr x7, x10, x9, #62;\n"
        "extr x8, x11, x10, #62;\n"
        "ldp x12, x13, [" $P1 "+ 48];\n"
        "extr x9, x12, x11, #62;\n"
        "extr x10, x13, x12, #62;\n"
        "ldr x14, [" $P1 "+ 64];\n"
        "extr x11, x14, x13, #62;\n"
        "ldp x0, x1, [" $P2 "];\n"
        "mvn x0, x0;\n"
        "adds x3, x3, x0;\n"
        "sbcs x4, x4, x1;\n"
        "ldp x0, x1, [" $P2 "+ 16];\n"
        "sbcs x5, x5, x0;\n"
        "and x15, x4, x5;\n"
        "sbcs x6, x6, x1;\n"
        "and x15, x15, x6;\n"
        "ldp x0, x1, [" $P2 "+ 32];\n"
        "sbcs x7, x7, x0;\n"
        "and x15, x15, x7;\n"
        "sbcs x8, x8, x1;\n"
        "and x15, x15, x8;\n"
        "ldp x0, x1, [" $P2 "+ 48];\n"
        "sbcs x9, x9, x0;\n"
        "and x15, x15, x9;\n"
        "sbcs x10, x10, x1;\n"
        "and x15, x15, x10;\n"
        "ldr x0, [" $P2 "+ 64];\n"
        "eor x0, x0, #0x1ff;\n"
        "adc x11, x11, x0;\n"
        "lsr x12, x11, #9;\n"
        "orr x11, x11, #0xfffffffffffffe00;\n"
        "cmp xzr, xzr;\n"
        "adcs xzr, x3, x12;\n"
        "adcs xzr, x15, xzr;\n"
        "adcs xzr, x11, xzr;\n"
        "adcs x3, x3, x12;\n"
        "adcs x4, x4, xzr;\n"
        "adcs x5, x5, xzr;\n"
        "adcs x6, x6, xzr;\n"
        "adcs x7, x7, xzr;\n"
        "adcs x8, x8, xzr;\n"
        "adcs x9, x9, xzr;\n"
        "adcs x10, x10, xzr;\n"
        "adc x11, x11, xzr;\n"
        "and x11, x11, #0x1ff;\n"
        "stp x3, x4, [" $P0 "];\n"
        "stp x5, x6, [" $P0 "+ 16];\n"
        "stp x7, x8, [" $P0 "+ 32];\n"
        "stp x9, x10, [" $P0 "+ 48];\n"
        "str x11, [" $P0 "+ 64]"
    )}
}

// Transliterated from s2n-bignum's arm/p521/p521_jdouble.S.
/// Point doubling on NIST curve P-521 in Jacobian coordinates
///
/// Does p3 := 2 * p1 where all points are regarded as Jacobian triples.
/// A Jacobian triple (x,y,z) represents affine point (x/z^2,y/z^3).
/// It is assumed that all coordinates of the input point are fully
/// reduced mod p_521 and that the z coordinate is not zero.
#[inline(never)]
pub(crate) fn p521_jdouble(p3: &mut [u64; 27], p1: &[u64; 27]) {
    // SAFETY: inline assembly. see [crate::low::inline_assembly_safety] for safety info.
    unsafe {
        core::arch::asm!(

        // Save regs and make room on stack for temporary variables

        Q!("    stp             " "x19, x20, [sp, #-16] !"),
        Q!("    stp             " "x21, x22, [sp, #-16] !"),
        Q!("    stp             " "x23, x24, [sp, #-16] !"),
        Q!("    stp             " "x25, x26, [sp, #-16] !"),
        Q!("    stp             " "x27, x28, [sp, #-16] !"),
        Q!("    stp             " "x29, x30, [sp, #-16] !"),
        Q!("    sub             " "sp, sp, # (" NSPACE!() "+ 0)"),

        // Move the input arguments to stable places

        Q!("    mov             " input_z!() ", x0"),
        Q!("    mov             " input_x!() ", x1"),

        // Main code, just a sequence of basic field operations

        // z2 = z^2
        // y2 = y^2

        sqr_p521!(z2!(), z_1!()),
        sqr_p521!(y2!(), y_1!()),

        // x2p = x^2 - z^4 = (x + z^2) * (x - z^2)

        add_p521!(t1!(), x_1!(), z2!()),
        sub_p521!(t2!(), x_1!(), z2!()),
        mul_p521!(x2p!(), t1!(), t2!()),

        // t1 = y + z
        // x4p = x2p^2
        // xy2 = x * y^2

        add_p521!(t1!(), y_1!(), z_1!()),
        sqr_p521!(x4p!(), x2p!()),
        mul_p521!(xy2!(), x_1!(), y2!()),

        // t2 = (y + z)^2

        sqr_p521!(t2!(), t1!()),

        // d = 12 * xy2 - 9 * x4p
        // t1 = y^2 + 2 * y * z

        cmsub_p521!(d_!(), "12", xy2!(), "9", x4p!()),
        sub_p521!(t1!(), t2!(), z2!()),

        // y4 = y^4

        sqr_p521!(y4!(), y2!()),

        // z_3' = 2 * y * z
        // dx2 = d * x2p

        sub_p521!(z_3!(), t1!(), y2!()),
        mul_p521!(dx2!(), d_!(), x2p!()),

        // x' = 4 * xy2 - d

        cmsub41_p521!(x_3!(), xy2!(), d_!()),

        // y' = 3 * dx2 - 8 * y4

        cmsub38_p521!(y_3!(), dx2!(), y4!()),

        // Restore stack and registers

        Q!("    add             " "sp, sp, # (" NSPACE!() "+ 0)"),

        Q!("    ldp             " "x29, x30, [sp], #16"),
        Q!("    ldp             " "x27, x28, [sp], #16"),
        Q!("    ldp             " "x25, x26, [sp], #16"),
        Q!("    ldp             " "x23, x24, [sp], #16"),
        Q!("    ldp             " "x21, x22, [sp], #16"),
        Q!("    ldp             " "x19, x20, [sp], #16"),
        // proc hoisting in -> ret after Lp521_jdouble_local_sqr_p521
        Q!("    b               " Label!("hoist_finish", 2, After)),

        // Local versions of the two "big" field operations, identical to
        // bignum_mul_p521 and bignum_sqr_p521.

        Q!(Label!("Lp521_jdouble_local_mul_p521", 3) ":"),

        Q!("    stp             " "x19, x20, [sp, #-16] !"),
        Q!("    stp             " "x21, x22, [sp, #-16] !"),
        Q!("    stp             " "x23, x24, [sp, #-16] !"),
        Q!("    stp             " "x25, x26, [sp, #-16] !"),
        Q!("    sub             " "sp, sp, # (80 + 0)"),
        Q!("    ldr             " "q6, [x2]"),
        Q!("    ldp             " "x10, x17, [x1, #16]"),
        Q!("    ldr             " "q4, [x1]"),
        Q!("    ldr             " "q16, [x2, #32]"),
        Q!("    ldp             " "x5, x20, [x2, #16]"),
        Q!("    ldr             " "q2, [x1, #32]"),
        Q!("    movi            " "v31.2D, #0x00000000ffffffff"),
        Q!("    uzp2            " "v17.4S, v6.4S, v6.4S"),
        Q!("    rev64           " "v7.4S, v6.4S"),
        Q!("    ldp             " "x15, x21, [x1]"),
        Q!("    xtn             " "v25.2S, v6.2D"),
        Q!("    xtn             " "v22.2S, v4.2D"),
        Q!("    subs            " "x14, x10, x17"),
        Q!("    mul             " "v7.4S, v7.4S, v4.4S"),
        Q!("    csetm           " "x8, cc"),
        Q!("    rev64           " "v3.4S, v16.4S"),
        Q!("    xtn             " "v1.2S, v16.2D"),
        Q!("    ldp             " "x13, x16, [x2]"),
        Q!("    mul             " "x26, x10, x5"),
        Q!("    uzp2            " "v16.4S, v16.4S, v16.4S"),
        Q!("    uaddlp          " "v26.2D, v7.4S"),
        Q!("    cneg            " "x4, x14, cc"),
        Q!("    subs            " "x24, x15, x21"),
        Q!("    xtn             " "v5.2S, v2.2D"),
        Q!("    mul             " "v28.4S, v3.4S, v2.4S"),
        Q!("    shl             " "v26.2D, v26.2D, #32"),
        Q!("    mul             " "x22, x17, x20"),
        Q!("    umull           " "v20.2D, v22.2S, v25.2S"),
        Q!("    uzp2            " "v6.4S, v4.4S, v4.4S"),
        Q!("    umull           " "v18.2D, v22.2S, v17.2S"),
        Q!("    uzp2            " "v4.4S, v2.4S, v2.4S"),
        Q!("    cneg            " "x14, x24, cc"),
        Q!("    csetm           " "x7, cc"),
        Q!("    umulh           " "x11, x17, x20"),
        Q!("    usra            " "v18.2D, v20.2D, #32"),
        Q!("    uaddlp          " "v7.2D, v28.4S"),
        Q!("    subs            " "x19, x16, x13"),
        Q!("    umlal           " "v26.2D, v22.2S, v25.2S"),
        Q!("    cneg            " "x19, x19, cc"),
        Q!("    shl             " "v28.2D, v7.2D, #32"),
        Q!("    umull           " "v7.2D, v5.2S, v1.2S"),
        Q!("    umull           " "v30.2D, v5.2S, v16.2S"),
        Q!("    cinv            " "x6, x7, cc"),
        Q!("    mul             " "x25, x14, x19"),
        Q!("    umlal           " "v28.2D, v5.2S, v1.2S"),
        Q!("    umull           " "v21.2D, v6.2S, v17.2S"),
        Q!("    umulh           " "x14, x14, x19"),
        Q!("    usra            " "v30.2D, v7.2D, #32"),
        Q!("    subs            " "x9, x20, x5"),
        Q!("    and             " "v29.16B, v18.16B, v31.16B"),
        Q!("    cinv            " "x23, x8, cc"),
        Q!("    mov             " "x8, v26.d[1]"),
        Q!("    cneg            " "x12, x9, cc"),
        Q!("    usra            " "v21.2D, v18.2D, #32"),
        Q!("    umlal           " "v29.2D, v6.2S, v25.2S"),
        Q!("    mul             " "x24, x4, x12"),
        Q!("    umull           " "v18.2D, v4.2S, v16.2S"),
        Q!("    movi            " "v25.2D, #0x00000000ffffffff"),
        Q!("    eor             " "x9, x14, x6"),
        Q!("    and             " "v7.16B, v30.16B, v25.16B"),
        Q!("    usra            " "v21.2D, v29.2D, #32"),
        Q!("    umulh           " "x7, x10, x5"),
        Q!("    usra            " "v18.2D, v30.2D, #32"),
        Q!("    umlal           " "v7.2D, v4.2S, v1.2S"),
        Q!("    mov             " "x19, v21.d[0]"),
        Q!("    umulh           " "x3, x4, x12"),
        Q!("    mov             " "x14, v21.d[1]"),
        Q!("    usra            " "v18.2D, v7.2D, #32"),
        Q!("    adds            " "x4, x8, x19"),
        Q!("    mov             " "x8, v26.d[0]"),
        Q!("    adcs            " "x19, x26, x14"),
        Q!("    adcs            " "x14, x22, x7"),
        Q!("    adc             " "x12, x11, xzr"),
        Q!("    adds            " "x11, x4, x8"),
        Q!("    adcs            " "x26, x19, x4"),
        Q!("    adcs            " "x22, x14, x19"),
        Q!("    eor             " "x4, x24, x23"),
        Q!("    adcs            " "x14, x12, x14"),
        Q!("    eor             " "x7, x25, x6"),
        Q!("    adc             " "x25, xzr, x12"),
        Q!("    eor             " "x19, x3, x23"),
        Q!("    adds            " "x3, x26, x8"),
        Q!("    adcs            " "x24, x22, x11"),
        Q!("    adcs            " "x12, x14, x26"),
        Q!("    adcs            " "x22, x25, x22"),
        Q!("    adcs            " "x26, xzr, x14"),
        Q!("    adc             " "x14, xzr, x25"),
        Q!("    cmn             " "x23, #0x1"),
        Q!("    adcs            " "x22, x22, x4"),
        Q!("    adcs            " "x19, x26, x19"),
        Q!("    adc             " "x25, x14, x23"),
        Q!("    subs            " "x14, x21, x17"),
        Q!("    cneg            " "x23, x14, cc"),
        Q!("    csetm           " "x26, cc"),
        Q!("    subs            " "x4, x20, x16"),
        Q!("    cneg            " "x14, x4, cc"),
        Q!("    cinv            " "x4, x26, cc"),
        Q!("    cmn             " "x6, #0x1"),
        Q!("    adcs            " "x11, x11, x7"),
        Q!("    mul             " "x7, x23, x14"),
        Q!("    adcs            " "x9, x3, x9"),
        Q!("    adcs            " "x26, x24, x6"),
        Q!("    umulh           " "x3, x23, x14"),
        Q!("    adcs            " "x14, x12, x6"),
        Q!("    adcs            " "x22, x22, x6"),
        Q!("    adcs            " "x12, x19, x6"),
        Q!("    extr            " "x24, x11, x8, #55"),
        Q!("    adc             " "x6, x25, x6"),
        Q!("    subs            " "x19, x15, x17"),
        Q!("    csetm           " "x17, cc"),
        Q!("    cneg            " "x23, x19, cc"),
        Q!("    subs            " "x19, x20, x13"),
        Q!("    lsl             " "x25, x8, #9"),
        Q!("    eor             " "x8, x7, x4"),
        Q!("    cneg            " "x20, x19, cc"),
        Q!("    umulh           " "x7, x23, x20"),
        Q!("    cinv            " "x19, x17, cc"),
        Q!("    subs            " "x17, x15, x10"),
        Q!("    csetm           " "x15, cc"),
        Q!("    stp             " "x25, x24, [sp, #32]"),
        Q!("    cneg            " "x24, x17, cc"),
        Q!("    mul             " "x20, x23, x20"),
        Q!("    subs            " "x25, x5, x13"),
        Q!("    cneg            " "x13, x25, cc"),
        Q!("    cinv            " "x15, x15, cc"),
        Q!("    mul             " "x25, x24, x13"),
        Q!("    subs            " "x21, x21, x10"),
        Q!("    csetm           " "x23, cc"),
        Q!("    cneg            " "x17, x21, cc"),
        Q!("    subs            " "x21, x5, x16"),
        Q!("    umulh           " "x13, x24, x13"),
        Q!("    cinv            " "x10, x23, cc"),
        Q!("    cneg            " "x23, x21, cc"),
        Q!("    cmn             " "x4, #0x1"),
        Q!("    adcs            " "x14, x14, x8"),
        Q!("    eor             " "x21, x3, x4"),
        Q!("    adcs            " "x21, x22, x21"),
        Q!("    eor             " "x5, x20, x19"),
        Q!("    adcs            " "x24, x12, x4"),
        Q!("    mul             " "x12, x17, x23"),
        Q!("    eor             " "x8, x25, x15"),
        Q!("    adc             " "x25, x6, x4"),
        Q!("    cmn             " "x15, #0x1"),
        Q!("    adcs            " "x6, x9, x8"),
        Q!("    ldp             " "x20, x8, [x2, #48]"),
        Q!("    eor             " "x9, x13, x15"),
        Q!("    adcs            " "x4, x26, x9"),
        Q!("    umulh           " "x26, x17, x23"),
        Q!("    ldp             " "x17, x13, [x1, #48]"),
        Q!("    adcs            " "x9, x14, x15"),
        Q!("    adcs            " "x16, x21, x15"),
        Q!("    adcs            " "x14, x24, x15"),
        Q!("    eor             " "x21, x7, x19"),
        Q!("    mul             " "x23, x17, x20"),
        Q!("    adc             " "x24, x25, x15"),
        Q!("    cmn             " "x19, #0x1"),
        Q!("    adcs            " "x7, x4, x5"),
        Q!("    adcs            " "x9, x9, x21"),
        Q!("    umulh           " "x3, x13, x8"),
        Q!("    adcs            " "x16, x16, x19"),
        Q!("    adcs            " "x22, x14, x19"),
        Q!("    eor             " "x5, x12, x10"),
        Q!("    adc             " "x12, x24, x19"),
        Q!("    cmn             " "x10, #0x1"),
        Q!("    adcs            " "x19, x7, x5"),
        Q!("    eor             " "x14, x26, x10"),
        Q!("    mov             " "x7, v28.d[1]"),
        Q!("    adcs            " "x24, x9, x14"),
        Q!("    extr            " "x4, x19, x6, #55"),
        Q!("    umulh           " "x15, x17, x20"),
        Q!("    mov             " "x14, v18.d[1]"),
        Q!("    lsr             " "x9, x19, #55"),
        Q!("    adcs            " "x5, x16, x10"),
        Q!("    mov             " "x16, v18.d[0]"),
        Q!("    adcs            " "x19, x22, x10"),
        Q!("    str             " "x9, [sp, #64]"),
        Q!("    extr            " "x25, x6, x11, #55"),
        Q!("    adc             " "x21, x12, x10"),
        Q!("    subs            " "x26, x17, x13"),
        Q!("    stp             " "x25, x4, [sp, #48]"),
        Q!("    stp             " "x19, x21, [sp, #16]"),
        Q!("    csetm           " "x6, cc"),
        Q!("    cneg            " "x4, x26, cc"),
        Q!("    mul             " "x19, x13, x8"),
        Q!("    subs            " "x11, x8, x20"),
        Q!("    stp             " "x24, x5, [sp]"),
        Q!("    ldp             " "x21, x10, [x1, #32]"),
        Q!("    cinv            " "x12, x6, cc"),
        Q!("    cneg            " "x6, x11, cc"),
        Q!("    mov             " "x9, v28.d[0]"),
        Q!("    umulh           " "x25, x4, x6"),
        Q!("    adds            " "x22, x7, x16"),
        Q!("    ldp             " "x16, x5, [x2, #32]"),
        Q!("    adcs            " "x14, x23, x14"),
        Q!("    adcs            " "x11, x19, x15"),
        Q!("    adc             " "x24, x3, xzr"),
        Q!("    adds            " "x3, x22, x9"),
        Q!("    adcs            " "x15, x14, x22"),
        Q!("    mul             " "x22, x4, x6"),
        Q!("    adcs            " "x6, x11, x14"),
        Q!("    adcs            " "x4, x24, x11"),
        Q!("    eor             " "x14, x25, x12"),
        Q!("    adc             " "x26, xzr, x24"),
        Q!("    subs            " "x7, x21, x10"),
        Q!("    csetm           " "x23, cc"),
        Q!("    cneg            " "x19, x7, cc"),
        Q!("    subs            " "x24, x5, x16"),
        Q!("    cneg            " "x11, x24, cc"),
        Q!("    cinv            " "x7, x23, cc"),
        Q!("    adds            " "x25, x15, x9"),
        Q!("    eor             " "x23, x22, x12"),
        Q!("    adcs            " "x22, x6, x3"),
        Q!("    mul             " "x24, x19, x11"),
        Q!("    adcs            " "x15, x4, x15"),
        Q!("    adcs            " "x6, x26, x6"),
        Q!("    umulh           " "x19, x19, x11"),
        Q!("    adcs            " "x11, xzr, x4"),
        Q!("    adc             " "x26, xzr, x26"),
        Q!("    cmn             " "x12, #0x1"),
        Q!("    adcs            " "x4, x6, x23"),
        Q!("    eor             " "x6, x24, x7"),
        Q!("    adcs            " "x14, x11, x14"),
        Q!("    adc             " "x26, x26, x12"),
        Q!("    subs            " "x11, x10, x13"),
        Q!("    cneg            " "x12, x11, cc"),
        Q!("    csetm           " "x11, cc"),
        Q!("    eor             " "x19, x19, x7"),
        Q!("    subs            " "x24, x8, x5"),
        Q!("    cinv            " "x11, x11, cc"),
        Q!("    cneg            " "x24, x24, cc"),
        Q!("    cmn             " "x7, #0x1"),
        Q!("    adcs            " "x3, x3, x6"),
        Q!("    mul             " "x23, x12, x24"),
        Q!("    adcs            " "x25, x25, x19"),
        Q!("    adcs            " "x6, x22, x7"),
        Q!("    umulh           " "x19, x12, x24"),
        Q!("    adcs            " "x22, x15, x7"),
        Q!("    adcs            " "x12, x4, x7"),
        Q!("    eor             " "x24, x23, x11"),
        Q!("    adcs            " "x4, x14, x7"),
        Q!("    adc             " "x26, x26, x7"),
        Q!("    eor             " "x19, x19, x11"),
        Q!("    subs            " "x14, x21, x17"),
        Q!("    cneg            " "x7, x14, cc"),
        Q!("    csetm           " "x14, cc"),
        Q!("    subs            " "x23, x20, x16"),
        Q!("    cinv            " "x14, x14, cc"),
        Q!("    cneg            " "x23, x23, cc"),
        Q!("    cmn             " "x11, #0x1"),
        Q!("    adcs            " "x22, x22, x24"),
        Q!("    mul             " "x24, x7, x23"),
        Q!("    adcs            " "x15, x12, x19"),
        Q!("    adcs            " "x4, x4, x11"),
        Q!("    adc             " "x19, x26, x11"),
        Q!("    umulh           " "x26, x7, x23"),
        Q!("    subs            " "x7, x21, x13"),
        Q!("    eor             " "x11, x24, x14"),
        Q!("    cneg            " "x23, x7, cc"),
        Q!("    csetm           " "x12, cc"),
        Q!("    subs            " "x7, x8, x16"),
        Q!("    cneg            " "x7, x7, cc"),
        Q!("    cinv            " "x12, x12, cc"),
        Q!("    cmn             " "x14, #0x1"),
        Q!("    eor             " "x26, x26, x14"),
        Q!("    adcs            " "x11, x25, x11"),
        Q!("    mul             " "x25, x23, x7"),
        Q!("    adcs            " "x26, x6, x26"),
        Q!("    adcs            " "x6, x22, x14"),
        Q!("    adcs            " "x24, x15, x14"),
        Q!("    umulh           " "x23, x23, x7"),
        Q!("    adcs            " "x4, x4, x14"),
        Q!("    adc             " "x22, x19, x14"),
        Q!("    eor             " "x14, x25, x12"),
        Q!("    eor             " "x7, x23, x12"),
        Q!("    cmn             " "x12, #0x1"),
        Q!("    adcs            " "x14, x26, x14"),
        Q!("    ldp             " "x19, x25, [x2]"),
        Q!("    ldp             " "x15, x23, [x2, #16]"),
        Q!("    adcs            " "x26, x6, x7"),
        Q!("    adcs            " "x24, x24, x12"),
        Q!("    adcs            " "x7, x4, x12"),
        Q!("    adc             " "x4, x22, x12"),
        Q!("    subs            " "x19, x19, x16"),
        Q!("    ldp             " "x16, x22, [x1]"),
        Q!("    sbcs            " "x6, x25, x5"),
        Q!("    ldp             " "x12, x25, [x1, #16]"),
        Q!("    sbcs            " "x15, x15, x20"),
        Q!("    sbcs            " "x8, x23, x8"),
        Q!("    csetm           " "x23, cc"),
        Q!("    subs            " "x21, x21, x16"),
        Q!("    eor             " "x16, x19, x23"),
        Q!("    sbcs            " "x19, x10, x22"),
        Q!("    eor             " "x22, x6, x23"),
        Q!("    eor             " "x8, x8, x23"),
        Q!("    sbcs            " "x6, x17, x12"),
        Q!("    sbcs            " "x13, x13, x25"),
        Q!("    csetm           " "x12, cc"),
        Q!("    subs            " "x10, x10, x17"),
        Q!("    cneg            " "x17, x10, cc"),
        Q!("    csetm           " "x25, cc"),
        Q!("    subs            " "x5, x20, x5"),
        Q!("    eor             " "x10, x19, x12"),
        Q!("    cneg            " "x19, x5, cc"),
        Q!("    eor             " "x20, x15, x23"),
        Q!("    eor             " "x21, x21, x12"),
        Q!("    cinv            " "x15, x25, cc"),
        Q!("    mul             " "x25, x17, x19"),
        Q!("    subs            " "x16, x16, x23"),
        Q!("    sbcs            " "x5, x22, x23"),
        Q!("    eor             " "x6, x6, x12"),
        Q!("    sbcs            " "x20, x20, x23"),
        Q!("    eor             " "x22, x13, x12"),
        Q!("    sbc             " "x8, x8, x23"),
        Q!("    subs            " "x21, x21, x12"),
        Q!("    umulh           " "x19, x17, x19"),
        Q!("    sbcs            " "x10, x10, x12"),
        Q!("    sbcs            " "x17, x6, x12"),
        Q!("    eor             " "x6, x19, x15"),
        Q!("    eor             " "x19, x25, x15"),
        Q!("    umulh           " "x25, x17, x20"),
        Q!("    sbc             " "x13, x22, x12"),
        Q!("    cmn             " "x15, #0x1"),
        Q!("    adcs            " "x22, x14, x19"),
        Q!("    adcs            " "x19, x26, x6"),
        Q!("    ldp             " "x6, x26, [sp]"),
        Q!("    adcs            " "x14, x24, x15"),
        Q!("    umulh           " "x24, x21, x16"),
        Q!("    adcs            " "x7, x7, x15"),
        Q!("    adc             " "x15, x4, x15"),
        Q!("    adds            " "x4, x9, x6"),
        Q!("    eor             " "x9, x23, x12"),
        Q!("    adcs            " "x12, x3, x26"),
        Q!("    stp             " "x4, x12, [sp]"),
        Q!("    ldp             " "x4, x26, [sp, #16]"),
        Q!("    umulh           " "x12, x10, x5"),
        Q!("    ldp             " "x6, x23, [sp, #32]"),
        Q!("    adcs            " "x3, x11, x4"),
        Q!("    mul             " "x4, x13, x8"),
        Q!("    adcs            " "x26, x22, x26"),
        Q!("    ldp             " "x22, x11, [sp, #48]"),
        Q!("    adcs            " "x6, x19, x6"),
        Q!("    stp             " "x3, x26, [sp, #16]"),
        Q!("    mul             " "x26, x10, x5"),
        Q!("    adcs            " "x14, x14, x23"),
        Q!("    stp             " "x6, x14, [sp, #32]"),
        Q!("    ldr             " "x6, [sp, #64]"),
        Q!("    adcs            " "x22, x7, x22"),
        Q!("    adcs            " "x14, x15, x11"),
        Q!("    mul             " "x11, x17, x20"),
        Q!("    adc             " "x19, x6, xzr"),
        Q!("    stp             " "x22, x14, [sp, #48]"),
        Q!("    adds            " "x14, x26, x24"),
        Q!("    str             " "x19, [sp, #64]"),
        Q!("    umulh           " "x19, x13, x8"),
        Q!("    adcs            " "x7, x11, x12"),
        Q!("    adcs            " "x22, x4, x25"),
        Q!("    mul             " "x6, x21, x16"),
        Q!("    adc             " "x19, x19, xzr"),
        Q!("    subs            " "x11, x17, x13"),
        Q!("    cneg            " "x12, x11, cc"),
        Q!("    csetm           " "x11, cc"),
        Q!("    subs            " "x24, x8, x20"),
        Q!("    cinv            " "x11, x11, cc"),
        Q!("    cneg            " "x24, x24, cc"),
        Q!("    adds            " "x4, x14, x6"),
        Q!("    adcs            " "x14, x7, x14"),
        Q!("    mul             " "x3, x12, x24"),
        Q!("    adcs            " "x7, x22, x7"),
        Q!("    adcs            " "x22, x19, x22"),
        Q!("    umulh           " "x12, x12, x24"),
        Q!("    adc             " "x24, xzr, x19"),
        Q!("    adds            " "x19, x14, x6"),
        Q!("    eor             " "x3, x3, x11"),
        Q!("    adcs            " "x26, x7, x4"),
        Q!("    adcs            " "x14, x22, x14"),
        Q!("    adcs            " "x25, x24, x7"),
        Q!("    adcs            " "x23, xzr, x22"),
        Q!("    eor             " "x7, x12, x11"),
        Q!("    adc             " "x12, xzr, x24"),
        Q!("    subs            " "x22, x21, x10"),
        Q!("    cneg            " "x24, x22, cc"),
        Q!("    csetm           " "x22, cc"),
        Q!("    subs            " "x15, x5, x16"),
        Q!("    cinv            " "x22, x22, cc"),
        Q!("    cneg            " "x15, x15, cc"),
        Q!("    cmn             " "x11, #0x1"),
        Q!("    adcs            " "x3, x25, x3"),
        Q!("    mul             " "x25, x24, x15"),
        Q!("    adcs            " "x23, x23, x7"),
        Q!("    adc             " "x11, x12, x11"),
        Q!("    subs            " "x7, x10, x13"),
        Q!("    umulh           " "x15, x24, x15"),
        Q!("    cneg            " "x12, x7, cc"),
        Q!("    csetm           " "x7, cc"),
        Q!("    eor             " "x24, x25, x22"),
        Q!("    eor             " "x25, x15, x22"),
        Q!("    cmn             " "x22, #0x1"),
        Q!("    adcs            " "x24, x4, x24"),
        Q!("    adcs            " "x19, x19, x25"),
        Q!("    adcs            " "x15, x26, x22"),
        Q!("    adcs            " "x4, x14, x22"),
        Q!("    adcs            " "x26, x3, x22"),
        Q!("    adcs            " "x25, x23, x22"),
        Q!("    adc             " "x23, x11, x22"),
        Q!("    subs            " "x14, x21, x17"),
        Q!("    cneg            " "x3, x14, cc"),
        Q!("    csetm           " "x11, cc"),
        Q!("    subs            " "x14, x8, x5"),
        Q!("    cneg            " "x14, x14, cc"),
        Q!("    cinv            " "x7, x7, cc"),
        Q!("    subs            " "x13, x21, x13"),
        Q!("    cneg            " "x21, x13, cc"),
        Q!("    csetm           " "x13, cc"),
        Q!("    mul             " "x22, x12, x14"),
        Q!("    subs            " "x8, x8, x16"),
        Q!("    cinv            " "x13, x13, cc"),
        Q!("    umulh           " "x14, x12, x14"),
        Q!("    cneg            " "x12, x8, cc"),
        Q!("    subs            " "x8, x20, x16"),
        Q!("    cneg            " "x8, x8, cc"),
        Q!("    cinv            " "x16, x11, cc"),
        Q!("    eor             " "x22, x22, x7"),
        Q!("    cmn             " "x7, #0x1"),
        Q!("    eor             " "x14, x14, x7"),
        Q!("    adcs            " "x4, x4, x22"),
        Q!("    mul             " "x11, x3, x8"),
        Q!("    adcs            " "x22, x26, x14"),
        Q!("    adcs            " "x14, x25, x7"),
        Q!("    eor             " "x25, x24, x9"),
        Q!("    adc             " "x26, x23, x7"),
        Q!("    umulh           " "x7, x3, x8"),
        Q!("    subs            " "x17, x10, x17"),
        Q!("    cneg            " "x24, x17, cc"),
        Q!("    eor             " "x3, x11, x16"),
        Q!("    csetm           " "x11, cc"),
        Q!("    subs            " "x20, x20, x5"),
        Q!("    cneg            " "x5, x20, cc"),
        Q!("    cinv            " "x11, x11, cc"),
        Q!("    cmn             " "x16, #0x1"),
        Q!("    mul             " "x17, x21, x12"),
        Q!("    eor             " "x8, x7, x16"),
        Q!("    adcs            " "x10, x19, x3"),
        Q!("    and             " "x19, x9, #0x1ff"),
        Q!("    adcs            " "x20, x15, x8"),
        Q!("    umulh           " "x15, x21, x12"),
        Q!("    eor             " "x12, x10, x9"),
        Q!("    eor             " "x8, x6, x9"),
        Q!("    adcs            " "x6, x4, x16"),
        Q!("    adcs            " "x4, x22, x16"),
        Q!("    adcs            " "x21, x14, x16"),
        Q!("    adc             " "x7, x26, x16"),
        Q!("    mul             " "x10, x24, x5"),
        Q!("    cmn             " "x13, #0x1"),
        Q!("    ldp             " "x3, x14, [x1]"),
        Q!("    eor             " "x17, x17, x13"),
        Q!("    umulh           " "x5, x24, x5"),
        Q!("    adcs            " "x20, x20, x17"),
        Q!("    eor             " "x17, x15, x13"),
        Q!("    adcs            " "x16, x6, x17"),
        Q!("    eor             " "x22, x10, x11"),
        Q!("    adcs            " "x23, x4, x13"),
        Q!("    extr            " "x10, x14, x3, #52"),
        Q!("    and             " "x26, x3, #0xfffffffffffff"),
        Q!("    adcs            " "x24, x21, x13"),
        Q!("    and             " "x15, x10, #0xfffffffffffff"),
        Q!("    adc             " "x6, x7, x13"),
        Q!("    cmn             " "x11, #0x1"),
        Q!("    adcs            " "x17, x20, x22"),
        Q!("    eor             " "x4, x5, x11"),
        Q!("    ldp             " "x21, x10, [sp]"),
        Q!("    adcs            " "x7, x16, x4"),
        Q!("    eor             " "x16, x17, x9"),
        Q!("    eor             " "x13, x7, x9"),
        Q!("    ldp             " "x3, x17, [sp, #16]"),
        Q!("    adcs            " "x7, x23, x11"),
        Q!("    eor             " "x23, x7, x9"),
        Q!("    ldp             " "x5, x22, [sp, #32]"),
        Q!("    adcs            " "x7, x24, x11"),
        Q!("    adc             " "x24, x6, x11"),
        Q!("    ldr             " "x6, [x2, #64]"),
        Q!("    adds            " "x20, x8, x21"),
        Q!("    lsl             " "x11, x20, #9"),
        Q!("    eor             " "x4, x7, x9"),
        Q!("    orr             " "x7, x11, x19"),
        Q!("    eor             " "x8, x24, x9"),
        Q!("    adcs            " "x11, x25, x10"),
        Q!("    mul             " "x26, x6, x26"),
        Q!("    ldp             " "x19, x24, [sp, #48]"),
        Q!("    adcs            " "x12, x12, x3"),
        Q!("    adcs            " "x16, x16, x17"),
        Q!("    adcs            " "x9, x13, x5"),
        Q!("    ldr             " "x25, [sp, #64]"),
        Q!("    extr            " "x20, x11, x20, #55"),
        Q!("    adcs            " "x13, x23, x22"),
        Q!("    adcs            " "x4, x4, x19"),
        Q!("    extr            " "x23, x12, x11, #55"),
        Q!("    adcs            " "x8, x8, x24"),
        Q!("    adc             " "x11, x25, xzr"),
        Q!("    adds            " "x21, x9, x21"),
        Q!("    extr            " "x9, x16, x12, #55"),
        Q!("    lsr             " "x12, x16, #55"),
        Q!("    adcs            " "x10, x13, x10"),
        Q!("    mul             " "x15, x6, x15"),
        Q!("    adcs            " "x13, x4, x3"),
        Q!("    ldp             " "x16, x4, [x2]"),
        Q!("    ldr             " "x3, [x1, #64]"),
        Q!("    adcs            " "x17, x8, x17"),
        Q!("    adcs            " "x5, x5, x7"),
        Q!("    adcs            " "x20, x22, x20"),
        Q!("    adcs            " "x8, x19, x23"),
        Q!("    and             " "x22, x16, #0xfffffffffffff"),
        Q!("    ldp             " "x19, x7, [x1, #16]"),
        Q!("    adcs            " "x9, x24, x9"),
        Q!("    extr            " "x24, x4, x16, #52"),
        Q!("    adc             " "x16, x12, x25"),
        Q!("    mul             " "x22, x3, x22"),
        Q!("    and             " "x25, x24, #0xfffffffffffff"),
        Q!("    extr            " "x14, x19, x14, #40"),
        Q!("    and             " "x12, x14, #0xfffffffffffff"),
        Q!("    extr            " "x23, x7, x19, #28"),
        Q!("    ldp             " "x19, x24, [x2, #16]"),
        Q!("    mul             " "x14, x3, x25"),
        Q!("    and             " "x23, x23, #0xfffffffffffff"),
        Q!("    add             " "x22, x26, x22"),
        Q!("    lsl             " "x11, x11, #48"),
        Q!("    lsr             " "x26, x22, #52"),
        Q!("    lsl             " "x25, x22, #12"),
        Q!("    mul             " "x22, x6, x12"),
        Q!("    extr            " "x12, x19, x4, #40"),
        Q!("    add             " "x4, x15, x14"),
        Q!("    mul             " "x15, x6, x23"),
        Q!("    add             " "x4, x4, x26"),
        Q!("    extr            " "x23, x24, x19, #28"),
        Q!("    ldp             " "x14, x19, [x1, #32]"),
        Q!("    and             " "x26, x12, #0xfffffffffffff"),
        Q!("    extr            " "x12, x4, x25, #12"),
        Q!("    and             " "x25, x23, #0xfffffffffffff"),
        Q!("    adds            " "x21, x21, x12"),
        Q!("    mul             " "x12, x3, x26"),
        Q!("    extr            " "x23, x14, x7, #16"),
        Q!("    and             " "x23, x23, #0xfffffffffffff"),
        Q!("    mul             " "x7, x3, x25"),
        Q!("    ldp             " "x25, x26, [x2, #32]"),
        Q!("    add             " "x12, x22, x12"),
        Q!("    extr            " "x22, x19, x14, #56"),
        Q!("    mul             " "x23, x6, x23"),
        Q!("    lsr             " "x14, x14, #4"),
        Q!("    extr            " "x24, x25, x24, #16"),
        Q!("    add             " "x7, x15, x7"),
        Q!("    and             " "x15, x24, #0xfffffffffffff"),
        Q!("    and             " "x22, x22, #0xfffffffffffff"),
        Q!("    lsr             " "x24, x4, #52"),
        Q!("    mul             " "x15, x3, x15"),
        Q!("    and             " "x14, x14, #0xfffffffffffff"),
        Q!("    add             " "x12, x12, x24"),
        Q!("    lsl             " "x24, x4, #12"),
        Q!("    lsr             " "x4, x12, #52"),
        Q!("    extr            " "x24, x12, x24, #24"),
        Q!("    adcs            " "x10, x10, x24"),
        Q!("    lsl             " "x24, x12, #12"),
        Q!("    add             " "x12, x7, x4"),
        Q!("    mul             " "x22, x6, x22"),
        Q!("    add             " "x4, x23, x15"),
        Q!("    extr            " "x7, x12, x24, #36"),
        Q!("    adcs            " "x13, x13, x7"),
        Q!("    lsl             " "x15, x12, #12"),
        Q!("    add             " "x7, x4, x11"),
        Q!("    lsr             " "x24, x12, #52"),
        Q!("    ldp             " "x23, x11, [x2, #48]"),
        Q!("    add             " "x4, x7, x24"),
        Q!("    mul             " "x12, x6, x14"),
        Q!("    extr            " "x7, x26, x25, #56"),
        Q!("    extr            " "x14, x4, x15, #48"),
        Q!("    and             " "x2, x7, #0xfffffffffffff"),
        Q!("    extr            " "x24, x11, x23, #32"),
        Q!("    ldp             " "x15, x7, [x1, #48]"),
        Q!("    and             " "x1, x24, #0xfffffffffffff"),
        Q!("    lsr             " "x24, x4, #52"),
        Q!("    mul             " "x2, x3, x2"),
        Q!("    extr            " "x26, x23, x26, #44"),
        Q!("    lsr             " "x23, x25, #4"),
        Q!("    and             " "x23, x23, #0xfffffffffffff"),
        Q!("    and             " "x25, x26, #0xfffffffffffff"),
        Q!("    extr            " "x26, x7, x15, #32"),
        Q!("    extr            " "x19, x15, x19, #44"),
        Q!("    mul             " "x23, x3, x23"),
        Q!("    and             " "x15, x26, #0xfffffffffffff"),
        Q!("    lsl             " "x26, x4, #12"),
        Q!("    and             " "x4, x19, #0xfffffffffffff"),
        Q!("    lsr             " "x11, x11, #20"),
        Q!("    mul             " "x19, x6, x4"),
        Q!("    adcs            " "x17, x17, x14"),
        Q!("    add             " "x14, x22, x2"),
        Q!("    add             " "x22, x12, x23"),
        Q!("    lsr             " "x7, x7, #20"),
        Q!("    add             " "x22, x22, x24"),
        Q!("    extr            " "x2, x22, x26, #60"),
        Q!("    mul             " "x24, x3, x25"),
        Q!("    lsr             " "x22, x22, #52"),
        Q!("    add             " "x14, x14, x22"),
        Q!("    lsl             " "x22, x2, #8"),
        Q!("    extr            " "x22, x14, x22, #8"),
        Q!("    lsl             " "x2, x14, #12"),
        Q!("    mul             " "x1, x3, x1"),
        Q!("    adcs            " "x12, x5, x22"),
        Q!("    mul             " "x5, x6, x15"),
        Q!("    and             " "x26, x10, x13"),
        Q!("    and             " "x4, x26, x17"),
        Q!("    add             " "x23, x19, x24"),
        Q!("    lsr             " "x14, x14, #52"),
        Q!("    mul             " "x22, x3, x11"),
        Q!("    add             " "x11, x23, x14"),
        Q!("    extr            " "x25, x11, x2, #20"),
        Q!("    lsl             " "x19, x11, #12"),
        Q!("    adcs            " "x25, x20, x25"),
        Q!("    and             " "x14, x4, x12"),
        Q!("    add             " "x1, x5, x1"),
        Q!("    and             " "x14, x14, x25"),
        Q!("    mul             " "x15, x6, x7"),
        Q!("    add             " "x26, x15, x22"),
        Q!("    mul             " "x6, x6, x3"),
        Q!("    lsr             " "x22, x11, #52"),
        Q!("    add             " "x4, x1, x22"),
        Q!("    lsr             " "x1, x4, #52"),
        Q!("    extr            " "x3, x4, x19, #32"),
        Q!("    lsl             " "x15, x4, #12"),
        Q!("    add             " "x7, x26, x1"),
        Q!("    adcs            " "x23, x8, x3"),
        Q!("    extr            " "x20, x7, x15, #44"),
        Q!("    and             " "x3, x14, x23"),
        Q!("    lsr             " "x19, x7, #44"),
        Q!("    adcs            " "x7, x9, x20"),
        Q!("    add             " "x11, x6, x19"),
        Q!("    adc             " "x4, x16, x11"),
        Q!("    lsr             " "x14, x4, #9"),
        Q!("    cmp             " "xzr, xzr"),
        Q!("    and             " "x15, x3, x7"),
        Q!("    orr             " "x3, x4, #0xfffffffffffffe00"),
        Q!("    adcs            " "xzr, x21, x14"),
        Q!("    adcs            " "xzr, x15, xzr"),
        Q!("    adcs            " "xzr, x3, xzr"),
        Q!("    adcs            " "x11, x21, x14"),
        Q!("    and             " "x14, x11, #0x1ff"),
        Q!("    adcs            " "x1, x10, xzr"),
        Q!("    extr            " "x10, x1, x11, #9"),
        Q!("    str             " "x14, [x0, #64]"),
        Q!("    adcs            " "x14, x13, xzr"),
        Q!("    extr            " "x11, x14, x1, #9"),
        Q!("    adcs            " "x1, x17, xzr"),
        Q!("    extr            " "x4, x1, x14, #9"),
        Q!("    stp             " "x10, x11, [x0]"),
        Q!("    adcs            " "x11, x12, xzr"),
        Q!("    extr            " "x14, x11, x1, #9"),
        Q!("    adcs            " "x10, x25, xzr"),
        Q!("    extr            " "x11, x10, x11, #9"),
        Q!("    stp             " "x4, x14, [x0, #16]"),
        Q!("    adcs            " "x14, x23, xzr"),
        Q!("    extr            " "x10, x14, x10, #9"),
        Q!("    adcs            " "x1, x7, xzr"),
        Q!("    stp             " "x11, x10, [x0, #32]"),
        Q!("    extr            " "x14, x1, x14, #9"),
        Q!("    adc             " "x10, x3, xzr"),
        Q!("    extr            " "x26, x10, x1, #9"),
        Q!("    stp             " "x14, x26, [x0, #48]"),
        Q!("    add             " "sp, sp, # (80 + 0)"),
        Q!("    ldp             " "x25, x26, [sp], #16"),
        Q!("    ldp             " "x23, x24, [sp], #16"),
        Q!("    ldp             " "x21, x22, [sp], #16"),
        Q!("    ldp             " "x19, x20, [sp], #16"),
        Q!("    ret             " ),

        Q!(Label!("Lp521_jdouble_local_sqr_p521", 4) ":"),

        Q!("    stp             " "x19, x20, [sp, #-16] !"),
        Q!("    stp             " "x21, x22, [sp, #-16] !"),
        Q!("    stp             " "x23, x24, [sp, #-16] !"),
        Q!("    ldr             " "q23, [x1, #32]"),
        Q!("    ldp             " "x9, x2, [x1, #32]"),
        Q!("    ldr             " "q16, [x1, #32]"),
        Q!("    ldr             " "q20, [x1, #48]"),
        Q!("    ldp             " "x6, x13, [x1, #48]"),
        Q!("    rev64           " "v2.4S, v23.4S"),
        Q!("    mul             " "x14, x9, x2"),
        Q!("    ldr             " "q31, [x1, #48]"),
        Q!("    subs            " "x22, x9, x2"),
        Q!("    uzp2            " "v26.4S, v23.4S, v23.4S"),
        Q!("    mul             " "v30.4S, v2.4S, v16.4S"),
        Q!("    xtn             " "v0.2S, v20.2D"),
        Q!("    csetm           " "x12, cc"),
        Q!("    xtn             " "v21.2S, v16.2D"),
        Q!("    xtn             " "v23.2S, v23.2D"),
        Q!("    umulh           " "x10, x9, x6"),
        Q!("    rev64           " "v27.4S, v31.4S"),
        Q!("    umull           " "v2.2D, v21.2S, v26.2S"),
        Q!("    cneg            " "x23, x22, cc"),
        Q!("    uaddlp          " "v25.2D, v30.4S"),
        Q!("    umull           " "v18.2D, v21.2S, v23.2S"),
        Q!("    mul             " "x22, x9, x6"),
        Q!("    mul             " "v6.4S, v27.4S, v20.4S"),
        Q!("    uzp2            " "v17.4S, v20.4S, v20.4S"),
        Q!("    shl             " "v20.2D, v25.2D, #32"),
        Q!("    uzp2            " "v27.4S, v31.4S, v31.4S"),
        Q!("    mul             " "x16, x2, x13"),
        Q!("    umlal           " "v20.2D, v21.2S, v23.2S"),
        Q!("    usra            " "v2.2D, v18.2D, #32"),
        Q!("    adds            " "x8, x22, x10"),
        Q!("    umull           " "v25.2D, v17.2S, v27.2S"),
        Q!("    xtn             " "v31.2S, v31.2D"),
        Q!("    movi            " "v1.2D, #0xffffffff"),
        Q!("    adc             " "x3, x10, xzr"),
        Q!("    umulh           " "x21, x2, x13"),
        Q!("    uzp2            " "v21.4S, v16.4S, v16.4S"),
        Q!("    umull           " "v18.2D, v0.2S, v27.2S"),
        Q!("    subs            " "x19, x13, x6"),
        Q!("    and             " "v7.16B, v2.16B, v1.16B"),
        Q!("    umull           " "v27.2D, v0.2S, v31.2S"),
        Q!("    cneg            " "x20, x19, cc"),
        Q!("    movi            " "v30.2D, #0xffffffff"),
        Q!("    umull           " "v16.2D, v21.2S, v26.2S"),
        Q!("    umlal           " "v7.2D, v21.2S, v23.2S"),
        Q!("    mul             " "x19, x23, x20"),
        Q!("    cinv            " "x7, x12, cc"),
        Q!("    uaddlp          " "v6.2D, v6.4S"),
        Q!("    eor             " "x12, x19, x7"),
        Q!("    adds            " "x11, x8, x16"),
        Q!("    umulh           " "x10, x23, x20"),
        Q!("    ldr             " "q1, [x1]"),
        Q!("    usra            " "v16.2D, v2.2D, #32"),
        Q!("    adcs            " "x19, x3, x21"),
        Q!("    shl             " "v2.2D, v6.2D, #32"),
        Q!("    adc             " "x20, x21, xzr"),
        Q!("    adds            " "x17, x19, x16"),
        Q!("    usra            " "v18.2D, v27.2D, #32"),
        Q!("    adc             " "x19, x20, xzr"),
        Q!("    cmn             " "x7, #0x1"),
        Q!("    umlal           " "v2.2D, v0.2S, v31.2S"),
        Q!("    umulh           " "x16, x9, x2"),
        Q!("    adcs            " "x8, x11, x12"),
        Q!("    usra            " "v16.2D, v7.2D, #32"),
        Q!("    ldr             " "x12, [x1, #64]"),
        Q!("    eor             " "x20, x10, x7"),
        Q!("    umulh           " "x10, x6, x13"),
        Q!("    mov             " "x23, v2.d[0]"),
        Q!("    mov             " "x3, v2.d[1]"),
        Q!("    adcs            " "x21, x17, x20"),
        Q!("    usra            " "v25.2D, v18.2D, #32"),
        Q!("    and             " "v23.16B, v18.16B, v30.16B"),
        Q!("    adc             " "x7, x19, x7"),
        Q!("    adds            " "x22, x22, x22"),
        Q!("    ldr             " "q7, [x1, #16]"),
        Q!("    adcs            " "x17, x8, x8"),
        Q!("    umlal           " "v23.2D, v17.2S, v31.2S"),
        Q!("    mov             " "x19, v16.d[0]"),
        Q!("    mul             " "x11, x12, x12"),
        Q!("    ldr             " "q4, [x1]"),
        Q!("    usra            " "v25.2D, v23.2D, #32"),
        Q!("    add             " "x5, x12, x12"),
        Q!("    adcs            " "x15, x21, x21"),
        Q!("    ldr             " "q28, [x1]"),
        Q!("    mov             " "x12, v20.d[1]"),
        Q!("    adcs            " "x24, x7, x7"),
        Q!("    mov             " "x21, v16.d[1]"),
        Q!("    adc             " "x4, xzr, xzr"),
        Q!("    adds            " "x19, x19, x14"),
        Q!("    ldr             " "q18, [x1, #16]"),
        Q!("    xtn             " "v26.2S, v1.2D"),
        Q!("    adcs            " "x8, x12, x16"),
        Q!("    adc             " "x21, x21, xzr"),
        Q!("    adds            " "x7, x19, x14"),
        Q!("    xtn             " "v23.2S, v7.2D"),
        Q!("    rev64           " "v21.4S, v28.4S"),
        Q!("    adcs            " "x12, x8, x16"),
        Q!("    ldp             " "x20, x19, [x1]"),
        Q!("    mov             " "x16, v25.d[1]"),
        Q!("    xtn             " "v22.2S, v28.2D"),
        Q!("    adc             " "x14, x21, xzr"),
        Q!("    adds            " "x8, x22, x12"),
        Q!("    uzp2            " "v24.4S, v28.4S, v28.4S"),
        Q!("    rev64           " "v28.4S, v18.4S"),
        Q!("    mul             " "x12, x6, x13"),
        Q!("    mul             " "v16.4S, v21.4S, v1.4S"),
        Q!("    shrn            " "v31.2S, v7.2D, #32"),
        Q!("    adcs            " "x22, x17, x14"),
        Q!("    mov             " "x14, v25.d[0]"),
        Q!("    and             " "x21, x20, #0xfffffffffffff"),
        Q!("    umull           " "v17.2D, v26.2S, v24.2S"),
        Q!("    ldr             " "q2, [x1, #32]"),
        Q!("    adcs            " "x17, x15, xzr"),
        Q!("    ldr             " "q30, [x1, #48]"),
        Q!("    umull           " "v7.2D, v26.2S, v22.2S"),
        Q!("    adcs            " "x15, x24, xzr"),
        Q!("    ldr             " "q0, [x1, #16]"),
        Q!("    movi            " "v6.2D, #0xffffffff"),
        Q!("    adc             " "x4, x4, xzr"),
        Q!("    adds            " "x14, x14, x12"),
        Q!("    uzp1            " "v27.4S, v18.4S, v4.4S"),
        Q!("    uzp2            " "v19.4S, v1.4S, v1.4S"),
        Q!("    adcs            " "x24, x3, x10"),
        Q!("    mul             " "x3, x5, x21"),
        Q!("    umull           " "v29.2D, v23.2S, v31.2S"),
        Q!("    ldr             " "q5, [x1]"),
        Q!("    adc             " "x21, x16, xzr"),
        Q!("    adds            " "x16, x14, x12"),
        Q!("    extr            " "x12, x19, x20, #52"),
        Q!("    umull           " "v18.2D, v19.2S, v24.2S"),
        Q!("    adcs            " "x24, x24, x10"),
        Q!("    and             " "x10, x12, #0xfffffffffffff"),
        Q!("    ldp             " "x14, x12, [x1, #16]"),
        Q!("    usra            " "v17.2D, v7.2D, #32"),
        Q!("    adc             " "x21, x21, xzr"),
        Q!("    adds            " "x23, x23, x17"),
        Q!("    mul             " "x17, x5, x10"),
        Q!("    shl             " "v21.2D, v29.2D, #33"),
        Q!("    lsl             " "x10, x3, #12"),
        Q!("    lsr             " "x1, x3, #52"),
        Q!("    rev64           " "v29.4S, v2.4S"),
        Q!("    uaddlp          " "v25.2D, v16.4S"),
        Q!("    add             " "x17, x17, x1"),
        Q!("    adcs            " "x16, x16, x15"),
        Q!("    extr            " "x3, x14, x19, #40"),
        Q!("    mov             " "x15, v20.d[0]"),
        Q!("    extr            " "x10, x17, x10, #12"),
        Q!("    and             " "x3, x3, #0xfffffffffffff"),
        Q!("    shl             " "v3.2D, v25.2D, #32"),
        Q!("    and             " "v6.16B, v17.16B, v6.16B"),
        Q!("    mul             " "x1, x5, x3"),
        Q!("    usra            " "v18.2D, v17.2D, #32"),
        Q!("    adcs            " "x3, x24, x4"),
        Q!("    extr            " "x4, x12, x14, #28"),
        Q!("    umlal           " "v6.2D, v19.2S, v22.2S"),
        Q!("    xtn             " "v20.2S, v2.2D"),
        Q!("    umlal           " "v3.2D, v26.2S, v22.2S"),
        Q!("    movi            " "v26.2D, #0xffffffff"),
        Q!("    lsr             " "x24, x17, #52"),
        Q!("    and             " "x4, x4, #0xfffffffffffff"),
        Q!("    uzp2            " "v19.4S, v2.4S, v2.4S"),
        Q!("    add             " "x1, x1, x24"),
        Q!("    mul             " "x24, x5, x4"),
        Q!("    lsl             " "x4, x17, #12"),
        Q!("    xtn             " "v24.2S, v5.2D"),
        Q!("    extr            " "x17, x1, x4, #24"),
        Q!("    adc             " "x21, x21, xzr"),
        Q!("    umlal           " "v21.2D, v23.2S, v23.2S"),
        Q!("    adds            " "x4, x15, x10"),
        Q!("    lsl             " "x10, x1, #12"),
        Q!("    adcs            " "x15, x7, x17"),
        Q!("    mul             " "v23.4S, v28.4S, v4.4S"),
        Q!("    and             " "x7, x4, #0x1ff"),
        Q!("    lsr             " "x17, x1, #52"),
        Q!("    umulh           " "x1, x19, x12"),
        Q!("    uzp2            " "v17.4S, v5.4S, v5.4S"),
        Q!("    extr            " "x4, x15, x4, #9"),
        Q!("    add             " "x24, x24, x17"),
        Q!("    mul             " "v29.4S, v29.4S, v5.4S"),
        Q!("    extr            " "x17, x24, x10, #36"),
        Q!("    extr            " "x10, x9, x12, #16"),
        Q!("    uzp1            " "v28.4S, v4.4S, v4.4S"),
        Q!("    adcs            " "x17, x8, x17"),
        Q!("    and             " "x8, x10, #0xfffffffffffff"),
        Q!("    umull           " "v16.2D, v24.2S, v20.2S"),
        Q!("    extr            " "x10, x17, x15, #9"),
        Q!("    mul             " "x15, x5, x8"),
        Q!("    stp             " "x4, x10, [x0]"),
        Q!("    lsl             " "x4, x24, #12"),
        Q!("    lsr             " "x8, x9, #4"),
        Q!("    uaddlp          " "v4.2D, v23.4S"),
        Q!("    and             " "x8, x8, #0xfffffffffffff"),
        Q!("    umull           " "v23.2D, v24.2S, v19.2S"),
        Q!("    mul             " "x8, x5, x8"),
        Q!("    extr            " "x10, x2, x9, #56"),
        Q!("    lsr             " "x24, x24, #52"),
        Q!("    and             " "x10, x10, #0xfffffffffffff"),
        Q!("    add             " "x15, x15, x24"),
        Q!("    extr            " "x4, x15, x4, #48"),
        Q!("    mul             " "x24, x5, x10"),
        Q!("    lsr             " "x10, x15, #52"),
        Q!("    usra            " "v23.2D, v16.2D, #32"),
        Q!("    add             " "x10, x8, x10"),
        Q!("    shl             " "v4.2D, v4.2D, #32"),
        Q!("    adcs            " "x22, x22, x4"),
        Q!("    extr            " "x4, x6, x2, #44"),
        Q!("    lsl             " "x15, x15, #12"),
        Q!("    lsr             " "x8, x10, #52"),
        Q!("    extr            " "x15, x10, x15, #60"),
        Q!("    and             " "x10, x4, #0xfffffffffffff"),
        Q!("    umlal           " "v4.2D, v28.2S, v27.2S"),
        Q!("    add             " "x8, x24, x8"),
        Q!("    extr            " "x4, x13, x6, #32"),
        Q!("    mul             " "x24, x5, x10"),
        Q!("    uzp2            " "v16.4S, v30.4S, v30.4S"),
        Q!("    lsl             " "x10, x15, #8"),
        Q!("    rev64           " "v28.4S, v30.4S"),
        Q!("    and             " "x15, x4, #0xfffffffffffff"),
        Q!("    extr            " "x4, x8, x10, #8"),
        Q!("    mul             " "x10, x5, x15"),
        Q!("    lsl             " "x15, x8, #12"),
        Q!("    adcs            " "x23, x23, x4"),
        Q!("    lsr             " "x4, x8, #52"),
        Q!("    lsr             " "x8, x13, #20"),
        Q!("    add             " "x4, x24, x4"),
        Q!("    mul             " "x8, x5, x8"),
        Q!("    lsr             " "x24, x4, #52"),
        Q!("    extr            " "x15, x4, x15, #20"),
        Q!("    lsl             " "x4, x4, #12"),
        Q!("    add             " "x10, x10, x24"),
        Q!("    adcs            " "x15, x16, x15"),
        Q!("    extr            " "x4, x10, x4, #32"),
        Q!("    umulh           " "x5, x20, x14"),
        Q!("    adcs            " "x3, x3, x4"),
        Q!("    usra            " "v18.2D, v6.2D, #32"),
        Q!("    lsl             " "x16, x10, #12"),
        Q!("    extr            " "x24, x15, x23, #9"),
        Q!("    lsr             " "x10, x10, #52"),
        Q!("    uzp2            " "v27.4S, v0.4S, v0.4S"),
        Q!("    add             " "x8, x8, x10"),
        Q!("    extr            " "x10, x3, x15, #9"),
        Q!("    extr            " "x4, x22, x17, #9"),
        Q!("    and             " "v25.16B, v23.16B, v26.16B"),
        Q!("    lsr             " "x17, x8, #44"),
        Q!("    extr            " "x15, x8, x16, #44"),
        Q!("    extr            " "x16, x23, x22, #9"),
        Q!("    xtn             " "v7.2S, v30.2D"),
        Q!("    mov             " "x8, v4.d[0]"),
        Q!("    stp             " "x24, x10, [x0, #32]"),
        Q!("    uaddlp          " "v30.2D, v29.4S"),
        Q!("    stp             " "x4, x16, [x0, #16]"),
        Q!("    umulh           " "x24, x20, x19"),
        Q!("    adcs            " "x15, x21, x15"),
        Q!("    adc             " "x16, x11, x17"),
        Q!("    subs            " "x11, x20, x19"),
        Q!("    xtn             " "v5.2S, v0.2D"),
        Q!("    csetm           " "x17, cc"),
        Q!("    extr            " "x3, x15, x3, #9"),
        Q!("    mov             " "x22, v4.d[1]"),
        Q!("    cneg            " "x21, x11, cc"),
        Q!("    subs            " "x10, x12, x14"),
        Q!("    mul             " "v31.4S, v28.4S, v0.4S"),
        Q!("    cneg            " "x10, x10, cc"),
        Q!("    cinv            " "x11, x17, cc"),
        Q!("    shl             " "v4.2D, v30.2D, #32"),
        Q!("    umull           " "v28.2D, v5.2S, v16.2S"),
        Q!("    extr            " "x23, x16, x15, #9"),
        Q!("    adds            " "x4, x8, x5"),
        Q!("    mul             " "x17, x21, x10"),
        Q!("    umull           " "v22.2D, v5.2S, v7.2S"),
        Q!("    adc             " "x15, x5, xzr"),
        Q!("    adds            " "x4, x4, x22"),
        Q!("    uaddlp          " "v2.2D, v31.4S"),
        Q!("    lsr             " "x5, x16, #9"),
        Q!("    adcs            " "x16, x15, x1"),
        Q!("    mov             " "x15, v18.d[0]"),
        Q!("    adc             " "x1, x1, xzr"),
        Q!("    umulh           " "x10, x21, x10"),
        Q!("    adds            " "x22, x16, x22"),
        Q!("    umlal           " "v4.2D, v24.2S, v20.2S"),
        Q!("    umull           " "v30.2D, v27.2S, v16.2S"),
        Q!("    stp             " "x3, x23, [x0, #48]"),
        Q!("    add             " "x3, x7, x5"),
        Q!("    adc             " "x16, x1, xzr"),
        Q!("    usra            " "v28.2D, v22.2D, #32"),
        Q!("    mul             " "x23, x20, x19"),
        Q!("    eor             " "x1, x17, x11"),
        Q!("    cmn             " "x11, #0x1"),
        Q!("    mov             " "x17, v18.d[1]"),
        Q!("    umull           " "v18.2D, v17.2S, v19.2S"),
        Q!("    adcs            " "x7, x4, x1"),
        Q!("    eor             " "x1, x10, x11"),
        Q!("    umlal           " "v25.2D, v17.2S, v20.2S"),
        Q!("    movi            " "v16.2D, #0xffffffff"),
        Q!("    adcs            " "x22, x22, x1"),
        Q!("    usra            " "v18.2D, v23.2D, #32"),
        Q!("    umulh           " "x4, x14, x14"),
        Q!("    adc             " "x1, x16, x11"),
        Q!("    adds            " "x10, x8, x8"),
        Q!("    shl             " "v23.2D, v2.2D, #32"),
        Q!("    str             " "x3, [x0, #64]"),
        Q!("    adcs            " "x5, x7, x7"),
        Q!("    and             " "v16.16B, v28.16B, v16.16B"),
        Q!("    usra            " "v30.2D, v28.2D, #32"),
        Q!("    adcs            " "x7, x22, x22"),
        Q!("    mov             " "x21, v3.d[1]"),
        Q!("    adcs            " "x11, x1, x1"),
        Q!("    umlal           " "v16.2D, v27.2S, v7.2S"),
        Q!("    adc             " "x22, xzr, xzr"),
        Q!("    adds            " "x16, x15, x23"),
        Q!("    mul             " "x8, x14, x12"),
        Q!("    umlal           " "v23.2D, v5.2S, v7.2S"),
        Q!("    usra            " "v18.2D, v25.2D, #32"),
        Q!("    umulh           " "x15, x14, x12"),
        Q!("    adcs            " "x21, x21, x24"),
        Q!("    usra            " "v30.2D, v16.2D, #32"),
        Q!("    adc             " "x1, x17, xzr"),
        Q!("    adds            " "x3, x16, x23"),
        Q!("    adcs            " "x21, x21, x24"),
        Q!("    adc             " "x1, x1, xzr"),
        Q!("    adds            " "x24, x10, x21"),
        Q!("    umulh           " "x21, x12, x12"),
        Q!("    adcs            " "x16, x5, x1"),
        Q!("    adcs            " "x10, x7, xzr"),
        Q!("    mov             " "x17, v21.d[1]"),
        Q!("    adcs            " "x23, x11, xzr"),
        Q!("    adc             " "x5, x22, xzr"),
        Q!("    adds            " "x1, x4, x8"),
        Q!("    adcs            " "x22, x17, x15"),
        Q!("    ldp             " "x17, x4, [x0]"),
        Q!("    mov             " "x11, v21.d[0]"),
        Q!("    adc             " "x21, x21, xzr"),
        Q!("    adds            " "x1, x1, x8"),
        Q!("    adcs            " "x15, x22, x15"),
        Q!("    adc             " "x8, x21, xzr"),
        Q!("    adds            " "x22, x11, x10"),
        Q!("    mov             " "x21, v3.d[0]"),
        Q!("    adcs            " "x11, x1, x23"),
        Q!("    ldp             " "x1, x10, [x0, #16]"),
        Q!("    adcs            " "x15, x15, x5"),
        Q!("    adc             " "x7, x8, xzr"),
        Q!("    adds            " "x8, x17, x21"),
        Q!("    mov             " "x23, v4.d[1]"),
        Q!("    ldp             " "x5, x21, [x0, #32]"),
        Q!("    adcs            " "x17, x4, x3"),
        Q!("    ldr             " "x4, [x0, #64]"),
        Q!("    mov             " "x3, v18.d[0]"),
        Q!("    adcs            " "x24, x1, x24"),
        Q!("    stp             " "x8, x17, [x0]"),
        Q!("    adcs            " "x17, x10, x16"),
        Q!("    ldp             " "x1, x16, [x0, #48]"),
        Q!("    adcs            " "x5, x5, x22"),
        Q!("    adcs            " "x8, x21, x11"),
        Q!("    stp             " "x5, x8, [x0, #32]"),
        Q!("    adcs            " "x1, x1, x15"),
        Q!("    mov             " "x15, v23.d[1]"),
        Q!("    adcs            " "x21, x16, x7"),
        Q!("    stp             " "x1, x21, [x0, #48]"),
        Q!("    adc             " "x10, x4, xzr"),
        Q!("    subs            " "x7, x14, x12"),
        Q!("    mov             " "x16, v18.d[1]"),
        Q!("    cneg            " "x5, x7, cc"),
        Q!("    csetm           " "x4, cc"),
        Q!("    subs            " "x11, x13, x6"),
        Q!("    mov             " "x8, v23.d[0]"),
        Q!("    cneg            " "x7, x11, cc"),
        Q!("    cinv            " "x21, x4, cc"),
        Q!("    mov             " "x11, v30.d[0]"),
        Q!("    adds            " "x4, x23, x3"),
        Q!("    mul             " "x22, x5, x7"),
        Q!("    mov             " "x23, v30.d[1]"),
        Q!("    adcs            " "x8, x8, x16"),
        Q!("    adcs            " "x16, x15, x11"),
        Q!("    adc             " "x11, x23, xzr"),
        Q!("    umulh           " "x3, x5, x7"),
        Q!("    stp             " "x24, x17, [x0, #16]"),
        Q!("    mov             " "x5, v4.d[0]"),
        Q!("    subs            " "x15, x20, x19"),
        Q!("    cneg            " "x7, x15, cc"),
        Q!("    str             " "x10, [x0, #64]"),
        Q!("    csetm           " "x1, cc"),
        Q!("    subs            " "x24, x2, x9"),
        Q!("    cneg            " "x17, x24, cc"),
        Q!("    cinv            " "x15, x1, cc"),
        Q!("    adds            " "x23, x4, x5"),
        Q!("    umulh           " "x1, x7, x17"),
        Q!("    adcs            " "x24, x8, x4"),
        Q!("    adcs            " "x10, x16, x8"),
        Q!("    eor             " "x8, x22, x21"),
        Q!("    adcs            " "x16, x11, x16"),
        Q!("    mul             " "x22, x7, x17"),
        Q!("    eor             " "x17, x1, x15"),
        Q!("    adc             " "x1, xzr, x11"),
        Q!("    adds            " "x11, x24, x5"),
        Q!("    eor             " "x7, x3, x21"),
        Q!("    adcs            " "x3, x10, x23"),
        Q!("    adcs            " "x24, x16, x24"),
        Q!("    adcs            " "x4, x1, x10"),
        Q!("    eor             " "x10, x22, x15"),
        Q!("    adcs            " "x16, xzr, x16"),
        Q!("    adc             " "x1, xzr, x1"),
        Q!("    cmn             " "x21, #0x1"),
        Q!("    adcs            " "x8, x4, x8"),
        Q!("    adcs            " "x22, x16, x7"),
        Q!("    adc             " "x7, x1, x21"),
        Q!("    subs            " "x21, x19, x12"),
        Q!("    csetm           " "x4, cc"),
        Q!("    cneg            " "x1, x21, cc"),
        Q!("    subs            " "x21, x13, x2"),
        Q!("    cinv            " "x16, x4, cc"),
        Q!("    cneg            " "x4, x21, cc"),
        Q!("    cmn             " "x15, #0x1"),
        Q!("    adcs            " "x21, x23, x10"),
        Q!("    mul             " "x23, x1, x4"),
        Q!("    adcs            " "x11, x11, x17"),
        Q!("    adcs            " "x3, x3, x15"),
        Q!("    umulh           " "x1, x1, x4"),
        Q!("    adcs            " "x24, x24, x15"),
        Q!("    adcs            " "x8, x8, x15"),
        Q!("    adcs            " "x22, x22, x15"),
        Q!("    eor             " "x17, x23, x16"),
        Q!("    adc             " "x15, x7, x15"),
        Q!("    subs            " "x7, x20, x14"),
        Q!("    cneg            " "x7, x7, cc"),
        Q!("    csetm           " "x4, cc"),
        Q!("    subs            " "x10, x20, x12"),
        Q!("    cneg            " "x23, x10, cc"),
        Q!("    csetm           " "x10, cc"),
        Q!("    subs            " "x12, x6, x9"),
        Q!("    cinv            " "x20, x4, cc"),
        Q!("    cneg            " "x12, x12, cc"),
        Q!("    cmn             " "x16, #0x1"),
        Q!("    eor             " "x1, x1, x16"),
        Q!("    adcs            " "x17, x24, x17"),
        Q!("    mul             " "x4, x7, x12"),
        Q!("    adcs            " "x8, x8, x1"),
        Q!("    umulh           " "x1, x7, x12"),
        Q!("    adcs            " "x24, x22, x16"),
        Q!("    adc             " "x7, x15, x16"),
        Q!("    subs            " "x12, x13, x9"),
        Q!("    cneg            " "x12, x12, cc"),
        Q!("    cinv            " "x13, x10, cc"),
        Q!("    subs            " "x19, x19, x14"),
        Q!("    mul             " "x9, x23, x12"),
        Q!("    cneg            " "x19, x19, cc"),
        Q!("    csetm           " "x10, cc"),
        Q!("    eor             " "x16, x1, x20"),
        Q!("    subs            " "x22, x6, x2"),
        Q!("    umulh           " "x12, x23, x12"),
        Q!("    eor             " "x1, x4, x20"),
        Q!("    cinv            " "x4, x10, cc"),
        Q!("    cneg            " "x22, x22, cc"),
        Q!("    cmn             " "x20, #0x1"),
        Q!("    adcs            " "x15, x11, x1"),
        Q!("    eor             " "x6, x12, x13"),
        Q!("    adcs            " "x10, x3, x16"),
        Q!("    adcs            " "x17, x17, x20"),
        Q!("    eor             " "x23, x9, x13"),
        Q!("    adcs            " "x2, x8, x20"),
        Q!("    mul             " "x11, x19, x22"),
        Q!("    adcs            " "x24, x24, x20"),
        Q!("    adc             " "x7, x7, x20"),
        Q!("    cmn             " "x13, #0x1"),
        Q!("    adcs            " "x3, x10, x23"),
        Q!("    umulh           " "x22, x19, x22"),
        Q!("    adcs            " "x17, x17, x6"),
        Q!("    eor             " "x12, x22, x4"),
        Q!("    extr            " "x22, x15, x21, #63"),
        Q!("    adcs            " "x8, x2, x13"),
        Q!("    extr            " "x21, x21, x5, #63"),
        Q!("    ldp             " "x16, x23, [x0]"),
        Q!("    adcs            " "x20, x24, x13"),
        Q!("    eor             " "x1, x11, x4"),
        Q!("    adc             " "x6, x7, x13"),
        Q!("    cmn             " "x4, #0x1"),
        Q!("    ldp             " "x2, x7, [x0, #16]"),
        Q!("    adcs            " "x1, x3, x1"),
        Q!("    extr            " "x19, x1, x15, #63"),
        Q!("    adcs            " "x14, x17, x12"),
        Q!("    extr            " "x1, x14, x1, #63"),
        Q!("    lsl             " "x17, x5, #1"),
        Q!("    adcs            " "x8, x8, x4"),
        Q!("    extr            " "x12, x8, x14, #8"),
        Q!("    ldp             " "x15, x11, [x0, #32]"),
        Q!("    adcs            " "x9, x20, x4"),
        Q!("    adc             " "x3, x6, x4"),
        Q!("    adds            " "x16, x12, x16"),
        Q!("    extr            " "x6, x9, x8, #8"),
        Q!("    ldp             " "x14, x12, [x0, #48]"),
        Q!("    extr            " "x8, x3, x9, #8"),
        Q!("    adcs            " "x20, x6, x23"),
        Q!("    ldr             " "x24, [x0, #64]"),
        Q!("    lsr             " "x6, x3, #8"),
        Q!("    adcs            " "x8, x8, x2"),
        Q!("    and             " "x2, x1, #0x1ff"),
        Q!("    and             " "x1, x20, x8"),
        Q!("    adcs            " "x4, x6, x7"),
        Q!("    adcs            " "x3, x17, x15"),
        Q!("    and             " "x1, x1, x4"),
        Q!("    adcs            " "x9, x21, x11"),
        Q!("    and             " "x1, x1, x3"),
        Q!("    adcs            " "x6, x22, x14"),
        Q!("    and             " "x1, x1, x9"),
        Q!("    and             " "x21, x1, x6"),
        Q!("    adcs            " "x14, x19, x12"),
        Q!("    adc             " "x1, x24, x2"),
        Q!("    cmp             " "xzr, xzr"),
        Q!("    orr             " "x12, x1, #0xfffffffffffffe00"),
        Q!("    lsr             " "x1, x1, #9"),
        Q!("    adcs            " "xzr, x16, x1"),
        Q!("    and             " "x21, x21, x14"),
        Q!("    adcs            " "xzr, x21, xzr"),
        Q!("    adcs            " "xzr, x12, xzr"),
        Q!("    adcs            " "x21, x16, x1"),
        Q!("    adcs            " "x1, x20, xzr"),
        Q!("    adcs            " "x19, x8, xzr"),
        Q!("    stp             " "x21, x1, [x0]"),
        Q!("    adcs            " "x1, x4, xzr"),
        Q!("    adcs            " "x21, x3, xzr"),
        Q!("    stp             " "x19, x1, [x0, #16]"),
        Q!("    adcs            " "x1, x9, xzr"),
        Q!("    stp             " "x21, x1, [x0, #32]"),
        Q!("    adcs            " "x21, x6, xzr"),
        Q!("    adcs            " "x1, x14, xzr"),
        Q!("    stp             " "x21, x1, [x0, #48]"),
        Q!("    adc             " "x1, x12, xzr"),
        Q!("    and             " "x1, x1, #0x1ff"),
        Q!("    str             " "x1, [x0, #64]"),
        Q!("    ldp             " "x23, x24, [sp], #16"),
        Q!("    ldp             " "x21, x22, [sp], #16"),
        Q!("    ldp             " "x19, x20, [sp], #16"),
        Q!("    ret             " ),
        Q!(Label!("hoist_finish", 2) ":"),
        inout("x0") p3.as_mut_ptr() => _,
        inout("x1") p1.as_ptr() => _,
        // clobbers
        out("v0") _,
        out("v1") _,
        out("v16") _,
        out("v17") _,
        out("v18") _,
        out("v19") _,
        out("v2") _,
        out("v20") _,
        out("v21") _,
        out("v22") _,
        out("v23") _,
        out("v24") _,
        out("v25") _,
        out("v26") _,
        out("v27") _,
        out("v28") _,
        out("v29") _,
        out("v3") _,
        out("v30") _,
        out("v31") _,
        out("v4") _,
        out("v5") _,
        out("v6") _,
        out("v7") _,
        out("x10") _,
        out("x11") _,
        out("x12") _,
        out("x13") _,
        out("x14") _,
        out("x15") _,
        out("x16") _,
        out("x17") _,
        out("x2") _,
        out("x20") _,
        out("x21") _,
        out("x22") _,
        out("x23") _,
        out("x24") _,
        out("x25") _,
        out("x26") _,
        out("x27") _,
        out("x28") _,
        out("x3") _,
        out("x30") _,
        out("x4") _,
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
    crate::low::abi::call!(
        p521_jdouble,
        &mut crate::low::abi::Aligned([0; 27]).0,
        &crate::low::abi::Aligned([0; 27]).0
    );
}
