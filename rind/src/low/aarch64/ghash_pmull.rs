// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! GHASH on PMULL's 64-bit carry-less multiply.
//!
//! Written for rind over the table layout of aws-lc's `gcm_init_v8`, which
//! s2n-bignum's AES-GCM kernels also read. Each 128-bit product takes three
//! PMULLs (Karatsuba), and one reduction folds the products of up to eight
//! blocks. `Rind/Aarch64/GhashPmullAsm.lean` proves that the routines build
//! the key's powers and compute SP 800-38D's GHASH, and that their branch and
//! address traces depend only on public arguments and machine addresses.
//!
//! REV64 leaves a block with its 64-bit halves swapped, as the table stores a
//! power, and a reduction returns them in order. A product takes both its
//! factors in either form.

/// The steps both routines share, as assembler macros over vector register
/// numbers. [`purge!`] ends their scope.
macro_rules! steps {
    () => {
        r"
        // Fills v31 with the word gcm_reduce multiplies by, GHASH's polynomial.
        .macro gcm_polynomial
        movz x9, #0xc200, lsl #48
        dup v31.2d, x9
        .endm

        // Fills both halves of m with the XOR of x's, Karatsuba's middle term.
        .macro gcm_middle m, x
        ext v\m\().16b, v\x\().16b, v\x\().16b, #8
        eor v\m\().16b, v\m\().16b, v\x\().16b
        .endm

        // Reduces the sums of the low (v5), middle (v6), and high (v7) products
        // into out: adds the first and last to the middle, then folds the low
        // half in twice.
        .macro gcm_reduce out
        eor v6.16b, v6.16b, v5.16b
        eor v6.16b, v6.16b, v7.16b
        ext v28.16b, v5.16b, v5.16b, #8
        pmull v5.1q, v5.1d, v31.1d
        eor v6.16b, v6.16b, v28.16b
        eor v6.16b, v6.16b, v5.16b
        pmull v5.1q, v6.1d, v31.1d
        ext v6.16b, v6.16b, v6.16b, #8
        eor v7.16b, v7.16b, v5.16b
        eor v\out\().16b, v7.16b, v6.16b
        .endm

        // out = a * b, given the low half of each one's middle term. v5 and v7
        // take the products of the halves in lanes l and h: 5 and 7 when lane
        // 0 is the low half, 7 and 5 when a and b are swapped.
        .macro gcm_multiply out, a, am, b, bm, l, h
        pmull v\l\().1q, v\a\().1d, v\b\().1d
        pmull v6.1q, v\am\().1d, v\bm\().1d
        pmull2 v\h\().1q, v\a\().2d, v\b\().2d
        gcm_reduce \out
        .endm

        // out = a * a. The sum of a's halves squares to the sum of their
        // squares, so gcm_reduce's first step would cancel the middle term.
        .macro gcm_square out, a
        pmull v5.1q, v\a\().1d, v\a\().1d
        pmull2 v7.1q, v\a\().2d, v\a\().2d
        ext v6.16b, v5.16b, v5.16b, #8
        pmull v28.1q, v5.1d, v31.1d
        eor v6.16b, v6.16b, v28.16b
        pmull v5.1q, v6.1d, v31.1d
        ext v6.16b, v6.16b, v6.16b, #8
        eor v7.16b, v7.16b, v5.16b
        eor v\out\().16b, v7.16b, v6.16b
        .endm

        // Loads the two blocks at offset at.
        .macro gcm_load_pair at
        ldp q0, q1, [x2, #\at]
        rev64 v0.16b, v0.16b
        rev64 v1.16b, v1.16b
        .endm

        // Adds v0 times a and v1 times b to gcm_reduce's sums. m holds b's
        // middle term in its low half and a's in its high.
        .macro gcm_accumulate_pair a, m, b
        zip1 v2.2d, v1.2d, v0.2d
        zip2 v3.2d, v1.2d, v0.2d
        eor v2.16b, v2.16b, v3.16b
        pmull2 v28.1q, v0.2d, v\a\().2d
        pmull2 v29.1q, v2.2d, v\m\().2d
        pmull v30.1q, v0.1d, v\a\().1d
        eor v5.16b, v5.16b, v28.16b
        eor v6.16b, v6.16b, v29.16b
        eor v7.16b, v7.16b, v30.16b
        pmull2 v28.1q, v1.2d, v\b\().2d
        pmull v29.1q, v2.1d, v\m\().1d
        pmull v30.1q, v1.1d, v\b\().1d
        eor v5.16b, v5.16b, v28.16b
        eor v6.16b, v6.16b, v29.16b
        eor v7.16b, v7.16b, v30.16b
        .endm
        "
    };
}

macro_rules! purge {
    () => {
        ".irp name,polynomial,middle,reduce,multiply,square,load_pair,accumulate_pair
        .purgem gcm_\\name
        .endr"
    };
}

/// Writes H to H^8, multiplied as a tree: the longest chain of dependent
/// products is three rather than seven.
#[unsafe(naked)]
#[cfg_attr(
    target_vendor = "apple",
    unsafe(link_section = "__TEXT,__text_gcm_init")
)]
unsafe extern "C" fn gcm_init_pmull(htable: *mut [[u64; 2]; 12], h: *const [u8; 16]) {
    core::arch::naked_asm!(
        ".arch_extension aes",
        steps!(),
        r"
        gcm_polynomial
        ldr q0, [x1]
        rev64 v0.16b, v0.16b
        ext v0.16b, v0.16b, v0.16b, #8

        // Shift H left, and fold the bit carried out back in: the shift aligns
        // GHASH's bit-reflected products.
        movi v1.2d, #0
        mov v1.d[1], x9
        sshr v2.2d, v0.2d, #63
        ushr v3.2d, v0.2d, #63
        shl v0.2d, v0.2d, #1
        and v2.16b, v2.16b, v1.16b
        ext v3.16b, v3.16b, v3.16b, #8
        eor v0.16b, v0.16b, v2.16b
        eor v16.16b, v0.16b, v3.16b

        // H to H^8 in v16 to v23, and their middle terms in v0 to v3 and v24
        // to v27. H^4 comes before H^3, as four products wait on it.
        gcm_middle 0, 16
        gcm_square 17, 16
        gcm_middle 1, 17
        gcm_square 19, 17
        gcm_middle 3, 19
        gcm_multiply 18, 17, 1, 16, 0, 5, 7
        gcm_middle 2, 18
        gcm_multiply 20, 19, 3, 16, 0, 5, 7
        gcm_middle 24, 20
        gcm_multiply 21, 19, 3, 17, 1, 5, 7
        gcm_middle 25, 21
        gcm_multiply 22, 19, 3, 18, 2, 5, 7
        gcm_middle 26, 22
        gcm_square 23, 19
        gcm_middle 27, 23

        .irp k,16,17,18,19,20,21,22,23
        ext v\k\().16b, v\k\().16b, v\k\().16b, #8
        .endr
        zip1 v0.2d, v0.2d, v1.2d
        zip1 v2.2d, v2.2d, v3.2d
        zip1 v24.2d, v24.2d, v25.2d
        zip1 v26.2d, v26.2d, v27.2d
        stp q16, q0, [x0]
        stp q17, q18, [x0, #32]
        stp q2, q19, [x0, #64]
        stp q20, q24, [x0, #96]
        stp q21, q22, [x0, #128]
        stp q26, q23, [x0, #160]
        ret
        ",
        purge!(),
    )
}

/// Folds `blocks` blocks of `input` into `xi`, eight and then one at a time.
#[unsafe(naked)]
#[cfg_attr(
    target_vendor = "apple",
    unsafe(link_section = "__TEXT,__text_gcm_ghash")
)]
unsafe extern "C" fn gcm_ghash_pmull(
    xi: *mut [u8; 16],
    htable: *const [[u64; 2]; 12],
    input: *const [u8; 16],
    blocks: usize,
) {
    core::arch::naked_asm!(
        ".arch_extension aes",
        steps!(),
        r"
        gcm_polynomial
        ldr q4, [x0]
        rev64 v4.16b, v4.16b
        lsr x4, x3, #3
        and x5, x3, #7
        cbz x4, 2f
        ldp q16, q17, [x1]
        ldp q18, q19, [x1, #32]
        ldp q20, q21, [x1, #64]
        ldp q22, q23, [x1, #96]
        ldp q24, q25, [x1, #128]
        ldp q26, q27, [x1, #160]
        1:
        movi v5.2d, #0
        movi v6.2d, #0
        movi v7.2d, #0
        gcm_load_pair 0
        eor v0.16b, v0.16b, v4.16b
        gcm_accumulate_pair 27, 26, 25
        gcm_load_pair 32
        gcm_accumulate_pair 24, 23, 22
        gcm_load_pair 64
        gcm_accumulate_pair 21, 20, 19
        gcm_load_pair 96
        gcm_accumulate_pair 18, 17, 16
        gcm_reduce 4
        ext v4.16b, v4.16b, v4.16b, #8
        add x2, x2, #128
        subs x4, x4, #1
        b.ne 1b
        2:
        cbz x5, 4f
        ldp q16, q17, [x1]
        3:
        ldr q0, [x2]
        rev64 v0.16b, v0.16b
        eor v0.16b, v0.16b, v4.16b
        gcm_middle 1, 0
        gcm_multiply 4, 0, 1, 16, 17, 7, 5
        ext v4.16b, v4.16b, v4.16b, #8
        add x2, x2, #16
        subs x5, x5, #1
        b.ne 3b
        4:
        rev64 v4.16b, v4.16b
        str q4, [x0]
        ret
        ",
        purge!(),
    )
}

/// Writes [`PmullTable::htable`] for the GHASH key `h`, AES's encryption of the
/// zero block.
///
/// # Safety
///
/// The CPU must have PMULL.
///
/// [`PmullTable::htable`]: super::ghash::PmullTable::htable
#[inline(always)]
pub(super) unsafe fn init_asm(htable: &mut [[u64; 2]; 12], h: &[u8; 16]) {
    // SAFETY: `htable` and `h` have the sizes the routine writes and reads.
    unsafe { asm_call!(unsafe extern "C" gcm_init_pmull(htable, h)) }
}

/// Folds whole blocks of `input` into the GHASH state `xi`, held in the byte
/// order of a block.
///
/// # Safety
///
/// The CPU must have PMULL.
#[inline(always)]
pub(super) unsafe fn ghash_asm(xi: &mut [u8; 16], htable: &[[u64; 2]; 12], input: &[[u8; 16]]) {
    // SAFETY: `input` is `input.len()` readable blocks.
    unsafe { asm_call!(unsafe extern "C" gcm_ghash_pmull(xi, htable, input.as_ptr(), input.len())) }
}
