// Copyright (c) 2019, Google Inc.
// SPDX-License-Identifier: ISC

//! Bitsliced AES in plain integer Rust, for x86_64 CPUs without SSSE3, armv7
//! ones without NEON, and the portable backend.
//!
//! A lane holds two blocks in eight 32-bit words, laid out as BearSSL's
//! `aes_ct` does (<https://bearssl.org/constanttime.html#aes>): bit
//! `8 * r + 2 * c + i` of word `j` is bit `j` of the byte in row `r` and
//! column `c` of block `i`. Every step of a round then stays inside its lane,
//! so four lanes side by side, eight blocks, are one loop of four iterations,
//! which LLVM turns into one pass over 128-bit vectors where the target has
//! them. One or two blocks take a single lane in integer registers, which is
//! faster than four.
//!
//! The S-box is a circuit of ANDs and XORs, so no branch or memory index
//! depends on the key or data. The forward circuit is Boyar and Peralta's, from aws-lc's
//! `crypto/fipsmodule/aes/aes_nohw.c` at 5ed12cce0fd4453f2f63300d44325ed14f845d6f. The inverse
//! keeps its nonlinear middle and merges the inverse affine map into the linear layers around it,
//! found by a greedy search for shared XORs. `proofs/Rind/X86_64/AesNohw*.lean`
//! proves this file against FIPS 197, both circuits included, on each target
//! `admin/prove` copies it for.

#![expect(
    clippy::needless_range_loop,
    reason = "Aeneas translates no loop that writes through an iterator's references"
)]

use crate::low;

/// Two blocks as bit planes, or as the words of both, alternating, before
/// [`transpose`].
type Lane = [u32; 8];

/// `N` lanes, by plane and then lane, so that a loop over the lanes reads
/// and writes consecutive words.
type Lanes<const N: usize> = [[u32; N]; 8];

/// The lanes a pass over more than two blocks takes: four on targets whose
/// every CPU has 128-bit vectors, for LLVM to run them in, and one elsewhere,
/// where four would cost as much for three blocks as for eight.
const LANES: usize = if cfg!(any(
    target_feature = "sse2",
    target_feature = "neon",
    target_feature = "lsx"
)) {
    4
} else {
    1
};

/// The most blocks a pass takes.
pub(crate) const BATCH: usize = 2 * LANES;

#[inline(always)]
#[expect(clippy::indexing_slicing, reason = "callers loop l below N")]
fn lane<const N: usize>(w: &Lanes<N>, l: usize) -> Lane {
    [
        w[0][l], w[1][l], w[2][l], w[3][l], w[4][l], w[5][l], w[6][l], w[7][l],
    ]
}

#[inline(always)]
#[expect(clippy::indexing_slicing, reason = "callers loop l below N")]
fn set_lane<const N: usize>(w: &mut Lanes<N>, l: usize, lane: Lane) {
    let [a0, a1, a2, a3, a4, a5, a6, a7] = lane;
    w[0][l] = a0;
    w[1][l] = a1;
    w[2][l] = a2;
    w[3][l] = a3;
    w[4][l] = a4;
    w[5][l] = a5;
    w[6][l] = a6;
    w[7][l] = a7;
}

/// Swaps the bits in `a & (mask << SHIFT)` with those in `b & mask`, which
/// must not overlap.
#[inline(always)]
fn swap_bits<const SHIFT: u32>(a: u32, b: u32, mask: u32) -> (u32, u32) {
    let swap = ((a >> SHIFT) ^ b) & mask;
    (a ^ (swap << SHIFT), b ^ swap)
}

/// Transposes the eight by eight bits that byte `r` of the eight words
/// holds, for each `r`: from the blocks' words to bit planes, and back.
#[inline(always)]
fn transpose(words: Lane) -> Lane {
    let [w0, w1, w2, w3, w4, w5, w6, w7] = words;
    let (w0, w1) = swap_bits::<1>(w0, w1, 0x55555555);
    let (w2, w3) = swap_bits::<1>(w2, w3, 0x55555555);
    let (w4, w5) = swap_bits::<1>(w4, w5, 0x55555555);
    let (w6, w7) = swap_bits::<1>(w6, w7, 0x55555555);

    let (w0, w2) = swap_bits::<2>(w0, w2, 0x33333333);
    let (w1, w3) = swap_bits::<2>(w1, w3, 0x33333333);
    let (w4, w6) = swap_bits::<2>(w4, w6, 0x33333333);
    let (w5, w7) = swap_bits::<2>(w5, w7, 0x33333333);

    let (w0, w4) = swap_bits::<4>(w0, w4, 0x0f0f0f0f);
    let (w1, w5) = swap_bits::<4>(w1, w5, 0x0f0f0f0f);
    let (w2, w6) = swap_bits::<4>(w2, w6, 0x0f0f0f0f);
    let (w3, w7) = swap_bits::<4>(w3, w7, 0x0f0f0f0f);
    [w0, w1, w2, w3, w4, w5, w6, w7]
}

#[inline(always)]
fn add_round_key(planes: Lane, key: &Lane) -> Lane {
    let [a0, a1, a2, a3, a4, a5, a6, a7] = planes;
    let [k0, k1, k2, k3, k4, k5, k6, k7] = *key;
    [
        a0 ^ k0,
        a1 ^ k1,
        a2 ^ k2,
        a3 ^ k3,
        a4 ^ k4,
        a5 ^ k5,
        a6 ^ k6,
        a7 ^ k7,
    ]
}

/// The S-box circuit's nonlinear middle, which its inverse shares:
/// <https://eprint.iacr.org/2009/191.pdf>, Figure 3, from `y1` to `y21` and
/// `x7` to `z0` to `z17`.
#[inline(always)]
fn sbox_middle(y: [u32; 21], x7: u32) -> [u32; 18] {
    let [
        y1,
        y2,
        y3,
        y4,
        y5,
        y6,
        y7,
        y8,
        y9,
        y10,
        y11,
        y12,
        y13,
        y14,
        y15,
        y16,
        y17,
        y18,
        y19,
        y20,
        y21,
    ] = y;
    let t2 = y12 & y15;
    let t3 = y3 & y6;
    let t4 = t3 ^ t2;
    let t5 = y4 & x7;
    let t6 = t5 ^ t2;
    let t7 = y13 & y16;
    let t8 = y5 & y1;
    let t9 = t8 ^ t7;
    let t10 = y2 & y7;
    let t11 = t10 ^ t7;
    let t12 = y9 & y11;
    let t13 = y14 & y17;
    let t14 = t13 ^ t12;
    let t15 = y8 & y10;
    let t16 = t15 ^ t12;
    let t17 = t4 ^ t14;
    let t18 = t6 ^ t16;
    let t19 = t9 ^ t14;
    let t20 = t11 ^ t16;
    let t21 = t17 ^ y20;
    let t22 = t18 ^ y19;
    let t23 = t19 ^ y21;
    let t24 = t20 ^ y18;
    let t25 = t21 ^ t22;
    let t26 = t21 & t23;
    let t27 = t24 ^ t26;
    let t28 = t25 & t27;
    let t29 = t28 ^ t22;
    let t30 = t23 ^ t24;
    let t31 = t22 ^ t26;
    let t32 = t31 & t30;
    let t33 = t32 ^ t24;
    let t34 = t23 ^ t33;
    let t35 = t27 ^ t33;
    let t36 = t24 & t35;
    let t37 = t36 ^ t34;
    let t38 = t27 ^ t36;
    let t39 = t29 & t38;
    let t40 = t25 ^ t39;
    let t41 = t40 ^ t37;
    let t42 = t29 ^ t33;
    let t43 = t29 ^ t40;
    let t44 = t33 ^ t37;
    let t45 = t42 ^ t41;
    let z0 = t44 & y15;
    let z1 = t37 & y6;
    let z2 = t33 & x7;
    let z3 = t43 & y16;
    let z4 = t40 & y1;
    let z5 = t29 & y7;
    let z6 = t42 & y11;
    let z7 = t45 & y17;
    let z8 = t41 & y10;
    let z9 = t44 & y12;
    let z10 = t37 & y3;
    let z11 = t33 & y4;
    let z12 = t43 & y13;
    let z13 = t40 & y5;
    let z14 = t29 & y2;
    let z15 = t42 & y9;
    let z16 = t45 & y14;
    let z17 = t41 & y8;
    [
        z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17,
    ]
}

/// The S-box on every byte: <https://eprint.iacr.org/2009/191.pdf>,
/// Appendix C.
#[inline(always)]
fn sub_bytes(planes: Lane) -> Lane {
    let [x7, x6, x5, x4, x3, x2, x1, x0] = planes;

    // Figure 2, the top linear transformation.
    let y14 = x3 ^ x5;
    let y13 = x0 ^ x6;
    let y9 = x0 ^ x3;
    let y8 = x0 ^ x5;
    let t0 = x1 ^ x2;
    let y1 = t0 ^ x7;
    let y4 = y1 ^ x3;
    let y12 = y13 ^ y14;
    let y2 = y1 ^ x0;
    let y5 = y1 ^ x6;
    let y3 = y5 ^ y8;
    let t1 = x4 ^ y12;
    let y15 = t1 ^ x5;
    let y20 = t1 ^ x1;
    let y6 = y15 ^ x7;
    let y10 = y15 ^ t0;
    let y11 = y20 ^ y9;
    let y7 = x7 ^ y11;
    let y17 = y10 ^ y11;
    let y19 = y10 ^ y8;
    let y16 = t0 ^ y11;
    let y21 = y13 ^ y16;
    let y18 = x0 ^ y16;

    let [
        z0,
        z1,
        z2,
        z3,
        z4,
        z5,
        z6,
        z7,
        z8,
        z9,
        z10,
        z11,
        z12,
        z13,
        z14,
        z15,
        z16,
        z17,
    ] = sbox_middle(
        [
            y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19,
            y20, y21,
        ],
        x7,
    );

    // Figure 4, bottom linear transformation.
    let t46 = z15 ^ z16;
    let t47 = z10 ^ z11;
    let t48 = z5 ^ z13;
    let t49 = z9 ^ z10;
    let t50 = z2 ^ z12;
    let t51 = z2 ^ z5;
    let t52 = z7 ^ z8;
    let t53 = z0 ^ z3;
    let t54 = z6 ^ z7;
    let t55 = z16 ^ z17;
    let t56 = z12 ^ t48;
    let t57 = t50 ^ t53;
    let t58 = z4 ^ t46;
    let t59 = z3 ^ t54;
    let t60 = t46 ^ t57;
    let t61 = z14 ^ t57;
    let t62 = t52 ^ t58;
    let t63 = t49 ^ t58;
    let t64 = z4 ^ t59;
    let t65 = t61 ^ t62;
    let t66 = z1 ^ t63;
    let s0 = t59 ^ t63;
    let s6 = t56 ^ !t62;
    let s7 = t48 ^ !t60;
    let t67 = t64 ^ t65;
    let s3 = t53 ^ t66;
    let s4 = t51 ^ t66;
    let s5 = t47 ^ t65;
    let s1 = t64 ^ !s3;
    let s2 = t55 ^ !t67;

    [s7, s6, s5, s4, s3, s2, s1, s0]
}

/// The inverse S-box on every byte. The S-box is the field's inversion and
/// then an affine map, so its inverse undoes that map on both sides of the
/// same circuit.
#[inline(always)]
fn inv_sub_bytes(planes: Lane) -> Lane {
    // XOR 0x63, the affine map's constant.
    let [w0, w1, w2, w3, w4, w5, w6, w7] = planes;
    let (w0, w1, w5, w6) = (!w0, !w1, !w5, !w6);

    // The inverse linear map and then the forward circuit's top.
    let a1 = w0 ^ w3;
    let a2 = w4 ^ a1;
    let a3 = w1 ^ a2;
    let a4 = w4 ^ w7;
    let a5 = w4 ^ w6;
    let a6 = a3 ^ a5;
    let a7 = w6 ^ a4;
    let a8 = a2 ^ a7;
    let a9 = w3 ^ a7;
    let a10 = a3 ^ a9;
    let a11 = a4 ^ a10;
    let a12 = w5 ^ a11;
    let a13 = a2 ^ a12;
    let a14 = a6 ^ a12;
    let a15 = w1 ^ a12;
    let a16 = w4 ^ a7;
    let a17 = w0 ^ a2;
    let a18 = w2 ^ w7;
    let a19 = w5 ^ a18;
    let a20 = a11 ^ a18;
    let a21 = a7 ^ a19;
    let a22 = a8 ^ a20;
    let a23 = a6 ^ a18;

    let [
        z0,
        z1,
        z2,
        z3,
        z4,
        z5,
        z6,
        z7,
        z8,
        z9,
        z10,
        z11,
        z12,
        z13,
        z14,
        z15,
        z16,
        z17,
    ] = sbox_middle(
        [
            a2, a6, a4, a11, a5, a7, a12, a16, a17, a8, a20, a10, a3, a9, a21, a13, a22, a14, a1,
            a23, a15,
        ],
        a19,
    );

    // The forward circuit's bottom, without its complements, and then the
    // inverse linear map.
    let b1 = z6 ^ z15;
    let b2 = z12 ^ b1;
    let b3 = z16 ^ b2;
    let b4 = z13 ^ b3;
    let b5 = z4 ^ z8;
    let b6 = z1 ^ b5;
    let b7 = z2 ^ z10;
    let b8 = z13 ^ z17;
    let b9 = z8 ^ b4;
    let b10 = z0 ^ z5;
    let b11 = z11 ^ b7;
    let b12 = z3 ^ z14;
    let b13 = z4 ^ z7;
    let b14 = b6 ^ b12;
    let b15 = z15 ^ z17;
    let b16 = b8 ^ b14;
    let b17 = z9 ^ b1;
    let b18 = b7 ^ b17;
    let b19 = b3 ^ b11;
    let b20 = b10 ^ b11;
    let b21 = b6 ^ b10;
    let b22 = b14 ^ b19;
    let b23 = b2 ^ b8;
    let b24 = b4 ^ b21;
    let b25 = z3 ^ z5;
    let b26 = z0 ^ z2;
    let b27 = z3 ^ b13;
    let b28 = b9 ^ b26;
    let b29 = b16 ^ b18;
    let b30 = b13 ^ b23;
    let b31 = z9 ^ z11;
    let b32 = b20 ^ b30;
    let b33 = b9 ^ b25;
    let b34 = b15 ^ b31;
    let b35 = b4 ^ b27;
    [b34, b35, b24, b32, b28, b22, b29, b33]
}

/// ShiftRows on one plane: row `r`, byte `r`, rotates by `r` columns.
#[inline(always)]
fn shift_rows_word(w: u32) -> u32 {
    // Rows 2 and 3 by two columns, then rows 1 and 3 by one.
    let swap = ((w >> 4) ^ w) & 0x0f0f0000;
    let w = w ^ swap ^ (swap << 4);
    (w & 0x00ff00ff) | ((w >> 2) & 0x3f003f00) | ((w << 6) & 0xc000c000)
}

#[inline(always)]
fn inv_shift_rows_word(w: u32) -> u32 {
    let swap = ((w >> 4) ^ w) & 0x0f0f0000;
    let w = w ^ swap ^ (swap << 4);
    (w & 0x00ff00ff) | ((w << 2) & 0xfc00fc00) | ((w >> 6) & 0x03000300)
}

#[inline(always)]
fn shift_rows(planes: Lane) -> Lane {
    let [a0, a1, a2, a3, a4, a5, a6, a7] = planes;
    [
        shift_rows_word(a0),
        shift_rows_word(a1),
        shift_rows_word(a2),
        shift_rows_word(a3),
        shift_rows_word(a4),
        shift_rows_word(a5),
        shift_rows_word(a6),
        shift_rows_word(a7),
    ]
}

#[inline(always)]
fn inv_shift_rows(planes: Lane) -> Lane {
    let [a0, a1, a2, a3, a4, a5, a6, a7] = planes;
    [
        inv_shift_rows_word(a0),
        inv_shift_rows_word(a1),
        inv_shift_rows_word(a2),
        inv_shift_rows_word(a3),
        inv_shift_rows_word(a4),
        inv_shift_rows_word(a5),
        inv_shift_rows_word(a6),
        inv_shift_rows_word(a7),
    ]
}

/// MixColumns, whose row rotations are the word's:
/// <https://eprint.iacr.org/2009/129.pdf>, section 4.4 and appendix A.
#[inline(always)]
fn mix_columns(planes: Lane) -> Lane {
    let [a0, a1, a2, a3, a4, a5, a6, a7] = planes;
    let r0 = a0.rotate_right(8);
    let r1 = a1.rotate_right(8);
    let r2 = a2.rotate_right(8);
    let r3 = a3.rotate_right(8);
    let r4 = a4.rotate_right(8);
    let r5 = a5.rotate_right(8);
    let r6 = a6.rotate_right(8);
    let r7 = a7.rotate_right(8);
    let b0 = a0 ^ r0;
    let b1 = a1 ^ r1;
    let b2 = a2 ^ r2;
    let b3 = a3 ^ r3;
    let b4 = a4 ^ r4;
    let b5 = a5 ^ r5;
    let b6 = a6 ^ r6;
    let b7 = a7 ^ r7;
    [
        b7 ^ r0 ^ b0.rotate_right(16),
        b0 ^ b7 ^ r1 ^ b1.rotate_right(16),
        b1 ^ r2 ^ b2.rotate_right(16),
        b2 ^ b7 ^ r3 ^ b3.rotate_right(16),
        b3 ^ b7 ^ r4 ^ b4.rotate_right(16),
        b4 ^ r5 ^ b5.rotate_right(16),
        b5 ^ r6 ^ b6.rotate_right(16),
        b6 ^ r7 ^ b7.rotate_right(16),
    ]
}

/// InvMixColumns, by bsaes-x86_64's decomposition, credited to Jussi
/// Kivilinna, into a [05 00 04 00] step and then MixColumns:
///
/// ```text
/// | 0e 0b 0d 09 |   | 02 03 01 01 |   | 05 00 04 00 |
/// | 09 0e 0b 0d | = | 01 02 03 01 | x | 00 05 00 04 |
/// | 0d 09 0e 0b |   | 01 01 02 03 |   | 04 00 05 00 |
/// | 0b 0d 09 0e |   | 03 01 01 02 |   | 00 04 00 05 |
/// ```
#[inline(always)]
fn inv_mix_columns(planes: Lane) -> Lane {
    let [a0, a1, a2, a3, a4, a5, a6, a7] = planes;
    // Each byte becomes 04 times its XOR with the byte two rows down, and
    // then itself again.
    let b0 = a0 ^ a0.rotate_right(16);
    let b1 = a1 ^ a1.rotate_right(16);
    let b2 = a2 ^ a2.rotate_right(16);
    let b3 = a3 ^ a3.rotate_right(16);
    let b4 = a4 ^ a4.rotate_right(16);
    let b5 = a5 ^ a5.rotate_right(16);
    let b6 = a6 ^ a6.rotate_right(16);
    let b7 = a7 ^ a7.rotate_right(16);
    mix_columns([
        a0 ^ b6,
        a1 ^ b6 ^ b7,
        a2 ^ b0 ^ b7,
        a3 ^ b1 ^ b6,
        a4 ^ b2 ^ b6 ^ b7,
        a5 ^ b3 ^ b7,
        a6 ^ b4,
        a7 ^ b5,
    ])
}

/// The first `blocks.len()` of the lanes' blocks, as words, the rest zero:
/// word `2 * c + i % 2` of lane `i / 2` is column `c` of block `i`.
#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < blocks.len() <= 2 * N, so i / 2 < N, and 2 * 3 + i % 2 < 8"
)]
fn load<const N: usize>(blocks: &[[u8; 16]]) -> Lanes<N> {
    let mut w = [[0; N]; 8];
    for i in 0..blocks.len() {
        let [
            b0,
            b1,
            b2,
            b3,
            b4,
            b5,
            b6,
            b7,
            b8,
            b9,
            b10,
            b11,
            b12,
            b13,
            b14,
            b15,
        ] = blocks[i];
        w[i % 2][i / 2] = u32::from_le_bytes([b0, b1, b2, b3]);
        w[2 + i % 2][i / 2] = u32::from_le_bytes([b4, b5, b6, b7]);
        w[4 + i % 2][i / 2] = u32::from_le_bytes([b8, b9, b10, b11]);
        w[6 + i % 2][i / 2] = u32::from_le_bytes([b12, b13, b14, b15]);
    }
    w
}

/// Writes the lanes' first `blocks.len()` blocks, as [`load`] reads them.
#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < blocks.len() <= 2 * N, so i / 2 < N, and 2 * 3 + i % 2 < 8"
)]
fn store<const N: usize>(blocks: &mut [[u8; 16]], w: &Lanes<N>) {
    for i in 0..blocks.len() {
        let [b0, b1, b2, b3] = w[i % 2][i / 2].to_le_bytes();
        let [b4, b5, b6, b7] = w[2 + i % 2][i / 2].to_le_bytes();
        let [b8, b9, b10, b11] = w[4 + i % 2][i / 2].to_le_bytes();
        let [b12, b13, b14, b15] = w[6 + i % 2][i / 2].to_le_bytes();
        blocks[i] = [
            b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
        ];
    }
}

#[inline(always)]
#[expect(clippy::indexing_slicing, reason = "j < 16")]
fn xor_block(block: &mut [u8; 16], with: &[u8; 16]) {
    for j in 0..16 {
        block[j] ^= with[j];
    }
}

const RCON: [u8; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];

/// SubWord, the S-box on a word's four bytes. Bit `8 * r` of plane `j` is
/// bit `j` of byte `r`, and the planes' other bits go unused.
#[inline(always)]
fn sub_word(word: u32) -> u32 {
    let [s0, s1, s2, s3, s4, s5, s6, s7] = sub_bytes([
        word,
        word >> 1,
        word >> 2,
        word >> 3,
        word >> 4,
        word >> 5,
        word >> 6,
        word >> 7,
    ]);
    (s0 & 0x01010101)
        | ((s1 & 0x01010101) << 1)
        | ((s2 & 0x01010101) << 2)
        | ((s3 & 0x01010101) << 3)
        | ((s4 & 0x01010101) << 4)
        | ((s5 & 0x01010101) << 5)
        | ((s6 & 0x01010101) << 6)
        | ((s7 & 0x01010101) << 7)
}

/// An expanded AES-128, AES-192, or AES-256 key: FIPS 197's words, each a
/// column's bytes in little-endian order, and the round count, which
/// encryption and decryption share.
#[derive(Clone)]
pub(crate) struct NohwKey {
    words: [u32; 60],
    rounds: usize,
}

impl NohwKey {
    /// Expands a 16-, 24-, or 32-byte key.
    pub(crate) fn new(key: &[u8]) -> Self {
        Self::expand(key.as_chunks().0)
    }

    /// FIPS 197's KeyExpansion. Its rotation and round constants are for
    /// words with the first byte lowest.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "callers pass a key of nk = 4, 6, or 8 words, so the 4 * (nk + 7) <= 60 = words.len() words are in bounds, i >= nk in the second loop, column < nk, and round = i / nk - 1 < 10 = RCON.len() while i < 4 * (nk + 7)"
    )]
    fn expand(key: &[[u8; 4]]) -> Self {
        let nk = key.len();
        let rounds = nk + 6;
        let mut words = [0; 60];
        // Each word needs the one before it, which a register holds for less
        // than a load from `words`.
        let mut last = 0;
        for i in 0..nk {
            last = u32::from_le_bytes(key[i]);
            words[i] = last;
        }
        // `i % nk` and `i / nk - 1`, without a division, slow on these CPUs.
        let mut column = 0;
        let mut round = 0;
        for i in nk..4 * (rounds + 1) {
            let mut word = last;
            if column == 0 {
                word = sub_word(word).rotate_right(8) ^ u32::from(RCON[round]);
            } else if nk > 6 && column == 4 {
                word = sub_word(word);
            }
            last = words[i - nk] ^ word;
            words[i] = last;
            column += 1;
            if column == nk {
                column = 0;
                round += 1;
            }
        }
        Self { words, rounds }
    }

    /// The bitsliced round keys, to encrypt and decrypt with.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "rounds <= 14, so r < 15 = keys.len() and 4 * r + 3 < 60 = words.len()"
    )]
    pub(crate) fn schedule(&self) -> Schedule {
        let mut keys = [[0; 8]; 15];
        for r in 0..self.rounds + 1 {
            let k0 = self.words[4 * r];
            let k1 = self.words[4 * r + 1];
            let k2 = self.words[4 * r + 2];
            let k3 = self.words[4 * r + 3];
            keys[r] = transpose([k0, k0, k1, k1, k2, k2, k3, k3]);
        }
        Schedule {
            keys,
            rounds: self.rounds,
        }
    }
}

/// x86_64 keeps the words and makes the bitsliced round keys again on each
/// call, as aws-lc does: holding them would add half a kilobyte to every
/// `AesKey`, on every CPU.
#[cfg(rind_backend = "x86_64")]
impl NohwKey {
    /// As [`Schedule::key_len`].
    pub(crate) fn key_len(&self) -> usize {
        self.schedule().key_len()
    }

    /// Encrypts one block.
    ///
    /// Out of line: the bitsliced round keys take half a kilobyte of stack,
    /// which would otherwise land on every caller of `AesKey`'s.
    #[must_use]
    #[inline(never)]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        self.schedule().encrypt_block(block)
    }

    /// Decrypts one block in place.
    pub(crate) fn decrypt_block(&self, inout: &mut [u8; 16]) {
        self.schedule().decrypt_block(inout);
    }

    /// As [`Schedule::ctr32`].
    pub(crate) fn ctr32(&self, ivec: &[u8; 16], blocks: &mut [[u8; 16]]) {
        if !blocks.is_empty() {
            self.schedule().ctr32(ivec, blocks);
        }
    }

    /// As [`Schedule::cbc_encrypt`].
    pub(crate) fn cbc_encrypt(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        self.schedule().cbc_encrypt(iv, blocks);
    }

    /// As [`Schedule::cbc_decrypt`].
    pub(crate) fn cbc_decrypt(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        self.schedule().cbc_decrypt(iv, blocks);
    }
}

impl Drop for NohwKey {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

// SAFETY: integers only.
unsafe impl low::Zeroable for NohwKey {}

/// Bitsliced round keys, both of a lane's blocks holding the same one. It
/// does not wipe itself: the key types that hold one do.
#[derive(Clone)]
pub(crate) struct Schedule {
    keys: [Lane; 15],
    rounds: usize,
}

// SAFETY: integers only.
unsafe impl low::Zeroable for Schedule {}

impl Schedule {
    /// The key's length in bytes, from its 10, 12, or 14 rounds.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "rounds is 10, 12, or 14, so rounds * 4 - 24 is 16, 24, or 32"
    )]
    pub(crate) fn key_len(&self) -> usize {
        self.rounds * 4 - 24
    }

    /// Encrypts one block.
    #[must_use]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut blocks = [*block];
        self.encrypt_batch(&mut blocks);
        let [block] = blocks;
        block
    }

    /// Decrypts one block in place.
    pub(crate) fn decrypt_block(&self, inout: &mut [u8; 16]) {
        self.decrypt_batch(core::slice::from_mut(inout));
    }

    /// XORs counter-mode keystream into whole blocks. The counter blocks are
    /// `ivec`, then `ivec` with its last four bytes, a big-endian counter,
    /// incremented with 32-bit wrapping.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "n < chunks.len(), so n * BATCH is less than the block count"
    )]
    pub(crate) fn ctr32(&self, ivec: &[u8; 16], blocks: &mut [[u8; 16]]) {
        let [.., c0, c1, c2, c3] = *ivec;
        let ctr = u32::from_be_bytes([c0, c1, c2, c3]);
        let (chunks, tail) = blocks.as_chunks_mut::<BATCH>();
        for n in 0..chunks.len() {
            self.ctr32_batch(ivec, ctr.wrapping_add((n * BATCH) as u32), &mut chunks[n]);
        }
        if !tail.is_empty() {
            self.ctr32_batch(ivec, ctr.wrapping_add((chunks.len() * BATCH) as u32), tail);
        }
    }

    /// Encrypts whole blocks in place in CBC mode, the first chained from
    /// `iv`.
    #[expect(clippy::indexing_slicing, reason = "n < blocks.len()")]
    pub(crate) fn cbc_encrypt(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        let mut prev = *iv;
        for n in 0..blocks.len() {
            let mut block = [blocks[n]];
            xor_block(&mut block[0], &prev);
            self.encrypt_batch(&mut block);
            [prev] = block;
            blocks[n] = prev;
        }
    }

    /// Decrypts whole blocks in place in CBC mode, the first chained from
    /// `iv`.
    #[expect(clippy::indexing_slicing, reason = "n < chunks.len()")]
    pub(crate) fn cbc_decrypt(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        let mut prev = *iv;
        let (chunks, tail) = blocks.as_chunks_mut::<BATCH>();
        for n in 0..chunks.len() {
            prev = self.cbc_decrypt_batch(prev, &mut chunks[n]);
        }
        if !tail.is_empty() {
            self.cbc_decrypt_batch(prev, tail);
        }
    }

    /// Encrypts up to `BATCH` blocks in place.
    #[inline(always)]
    fn encrypt_batch(&self, blocks: &mut [[u8; 16]]) {
        if blocks.len() <= 2 {
            self.encrypt_lanes::<1>(blocks)
        } else {
            self.encrypt_lanes::<LANES>(blocks)
        }
    }

    /// Decrypts up to `BATCH` blocks in place.
    #[inline(always)]
    fn decrypt_batch(&self, blocks: &mut [[u8; 16]]) {
        if blocks.len() <= 2 {
            self.decrypt_lanes::<1>(blocks)
        } else {
            self.decrypt_lanes::<LANES>(blocks)
        }
    }

    /// Each loop over the lanes runs a whole round, which gives LLVM a body
    /// too large to unroll before its vectorizer reaches the loop.
    #[inline(never)]
    #[expect(
        clippy::indexing_slicing,
        reason = "round < rounds <= 14 < 15 = keys.len()"
    )]
    fn encrypt_lanes<const N: usize>(&self, blocks: &mut [[u8; 16]]) {
        let mut w = load::<N>(blocks);
        let key = &self.keys[0];
        for l in 0..N {
            let planes = add_round_key(transpose(lane(&w, l)), key);
            set_lane(&mut w, l, planes);
        }
        for round in 1..self.rounds {
            let key = &self.keys[round];
            for l in 0..N {
                let planes = mix_columns(shift_rows(sub_bytes(lane(&w, l))));
                set_lane(&mut w, l, add_round_key(planes, key));
            }
        }
        let key = &self.keys[self.rounds];
        for l in 0..N {
            let planes = shift_rows(sub_bytes(lane(&w, l)));
            set_lane(&mut w, l, transpose(add_round_key(planes, key)));
        }
        store(blocks, &w);
    }

    /// As [`Self::encrypt_lanes`].
    #[inline(never)]
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "1 <= round < rounds, so rounds - round is as well, and rounds <= 14 < 15 = keys.len()"
    )]
    fn decrypt_lanes<const N: usize>(&self, blocks: &mut [[u8; 16]]) {
        let mut w = load::<N>(blocks);
        let key = &self.keys[self.rounds];
        for l in 0..N {
            let planes = add_round_key(transpose(lane(&w, l)), key);
            set_lane(&mut w, l, inv_sub_bytes(inv_shift_rows(planes)));
        }
        for round in 1..self.rounds {
            let key = &self.keys[self.rounds - round];
            for l in 0..N {
                let planes = inv_mix_columns(add_round_key(lane(&w, l), key));
                set_lane(&mut w, l, inv_sub_bytes(inv_shift_rows(planes)));
            }
        }
        let key = &self.keys[0];
        for l in 0..N {
            let planes = add_round_key(lane(&w, l), key);
            set_lane(&mut w, l, transpose(planes));
        }
        store(blocks, &w);
    }

    /// XORs the keystream of up to `BATCH` counter blocks from `ivec` with
    /// `ctr` as its counter into `blocks`.
    #[inline(always)]
    #[expect(
        clippy::indexing_slicing,
        reason = "ctr32 passes blocks.len() <= BATCH = stream.len()"
    )]
    fn ctr32_batch(&self, ivec: &[u8; 16], ctr: u32, blocks: &mut [[u8; 16]]) {
        let mut stream = [*ivec; BATCH];
        for i in 0..blocks.len() {
            let [c0, c1, c2, c3] = ctr.wrapping_add(i as u32).to_be_bytes();
            stream[i][12] = c0;
            stream[i][13] = c1;
            stream[i][14] = c2;
            stream[i][15] = c3;
        }
        self.encrypt_batch(&mut stream[..blocks.len()]);
        for i in 0..blocks.len() {
            xor_block(&mut blocks[i], &stream[i]);
        }
    }

    /// Decrypts up to `BATCH` blocks chained from `prev`, and returns the
    /// last ciphertext block, which the next batch chains from.
    #[inline(always)]
    #[expect(
        clippy::indexing_slicing,
        reason = "cbc_decrypt passes blocks.len() <= BATCH = copy.len()"
    )]
    fn cbc_decrypt_batch(&self, mut prev: [u8; 16], blocks: &mut [[u8; 16]]) -> [u8; 16] {
        // Each block chains from the ciphertext before it, which decrypting
        // in place overwrites.
        let mut copy = [[0; 16]; BATCH];
        copy[..blocks.len()].copy_from_slice(blocks);
        self.decrypt_batch(blocks);
        for i in 0..blocks.len() {
            xor_block(&mut blocks[i], &prev);
            prev = copy[i];
        }
        prev
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
#[path = "aes_nohw/test.rs"]
mod test;
