// Copyright (c) 2014, Google Inc.
// SPDX-License-Identifier: ISC
//
// Poly1305 with NEON: aws-lc's `crypto/poly1305/poly1305_arm.c` at commit
// 5ed12cce0fd4453f2f63300d44325ed14f845d6f, in Rust, around the assembly
// `admin/import-aws-lc` imports beside it. Both come from the public
// domain neon2 version in SUPERCOP by D. J. Bernstein and Peter Schwabe,
// which computes two interleaved Poly1305 lanes in 26-bit limbs.
//
// proofs/hol-light/armv7/poly1305_arm.ml proves that both routines' branch and
// memory access traces depend only on public addresses and lengths, and that
// addmulmod computes (x + c) * y in both lanes. It also proves that blocks
// folds the complete pairs before the buffered suffix into both lanes.
// proofs/Rind/Armv7/Poly1305Mac.lean proves the translated constructor,
// streaming updates, and finalizer return the RFC 8439 tag for any split.

use super::cpu::HaveNeon;

/// Two field elements in 26-bit limbs, interleaved: lane 0 in the even words
/// and lane 1 in the odd ones. The last two words only pad it to 16 bytes,
/// which the assembly's aligned loads need.
#[repr(C, align(16))]
#[derive(Clone, Copy)]
struct Fe1305x2 {
    v: [u32; 12],
}

static ZERO: Fe1305x2 = Fe1305x2 { v: [0; 12] };

unsafe extern "C" {
    /// `r = (x + c) * y`, per lane, modulo 2^130 - 5.
    #[link_name = aws_lc_symbol!("openssl_poly1305_neon2_addmulmod")]
    fn openssl_poly1305_neon2_addmulmod(
        r: *mut Fe1305x2,
        x: *const Fe1305x2,
        y: *const Fe1305x2,
        c: *const Fe1305x2,
    );

    /// Absorbs 32-byte pairs of blocks while more than 32 bytes remain, and
    /// returns how many remain.
    #[link_name = aws_lc_symbol!("openssl_poly1305_neon2_blocks")]
    fn openssl_poly1305_neon2_blocks(
        h: *mut Fe1305x2,
        precomp: *const [Fe1305x2; 2],
        input: *const u8,
        len: usize,
    ) -> usize;
}

// As in `aesv8_armx`: ARM mode with NEON, then the target's `.fpu` again.
core::arch::global_asm!(
    ".text",
    ".fpu neon",
    ".code 32",
    include_str!("aws_lc/poly1305_arm_asm.s"),
    ".size {openssl_poly1305_neon2_addmulmod}, .-{openssl_poly1305_neon2_addmulmod}",
    ".fpu vfpv3",
    openssl_poly1305_neon2_blocks = sym openssl_poly1305_neon2_blocks,
    openssl_poly1305_neon2_addmulmod = sym openssl_poly1305_neon2_addmulmod,
);

/// Squares each lane into a distinct field element.
fn square(out: &mut Fe1305x2, x: &Fe1305x2) {
    // SAFETY: the references are live and aligned, and only a HaveNeon token builds the state.
    unsafe { asm_call!(unsafe extern "C" openssl_poly1305_neon2_addmulmod(out, x, x, &ZERO)) }
}

/// Updates the accumulator in place, as permitted by the assembly.
fn addmulmod(h: &mut Fe1305x2, y: &Fe1305x2, c: &Fe1305x2) {
    let ptr: *mut Fe1305x2 = h;
    // SAFETY: all arguments are aligned. The routine reads both inputs before writing the result.
    unsafe { asm_call!(unsafe extern "C" openssl_poly1305_neon2_addmulmod(ptr, ptr, y, c)) }
}

/// Absorbs at most one MiB and returns the number of bytes consumed.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "the assembly leaves at most len bytes"
)]
fn blocks(h: &mut Fe1305x2, precomp: &[Fe1305x2; 2], input: &[u8]) -> usize {
    let len = input.len().min(1 << 20);
    // SAFETY: len is at most input's length, and the caller has NEON.
    len - unsafe { neon2_blocks(h, precomp, input, len) }
}

/// Absorbs whole pairs of the first `len` bytes of `input` and returns the
/// number of bytes left.
///
/// # Safety
///
/// `len` must be at most `input.len()`, and the CPU must have NEON.
unsafe fn neon2_blocks(
    h: &mut Fe1305x2,
    precomp: &[Fe1305x2; 2],
    input: &[u8],
    len: usize,
) -> usize {
    // SAFETY: the caller upholds this function's contract.
    unsafe {
        asm_call!(unsafe extern "C" openssl_poly1305_neon2_blocks(h, precomp, input.as_ptr(), len))
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "each call consumes at most the supplied byte count"
)]
fn absorb_blocks<'a>(h: &mut Fe1305x2, precomp: &[Fe1305x2; 2], mut input: &'a [u8]) -> &'a [u8] {
    while input.len() > 32 {
        let used = blocks(h, precomp, input);
        input = &input[used..];
    }
    input
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "the odd lane occupies words 1 through 9"
)]
fn copy_odd(dest: &mut Fe1305x2, src: &Fe1305x2) {
    for j in 0..5 {
        let i = 2 * j + 1;
        dest.v[i] = src.v[i];
    }
}

/// Adds the pad to the canonical residue before truncation to 128 bits.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "the even lane occupies words 0 through 8"
)]
fn add_pad(h: &mut Fe1305x2, pad: &Fe1305x2) {
    for j in 0..5 {
        let i = 2 * j;
        h.v[i] = h.v[i].wrapping_add(pad.v[i]);
    }
}

fn freeze(r: &mut Fe1305x2) {
    let mut x0 = r.v[0];
    let mut x1 = r.v[2];
    let mut x2 = r.v[4];
    let mut x3 = r.v[6];
    let mut x4 = r.v[8];

    for _ in 0..3 {
        x1 = x1.wrapping_add(x0 >> 26);
        x0 &= 0x3ffffff;
        x2 = x2.wrapping_add(x1 >> 26);
        x1 &= 0x3ffffff;
        x3 = x3.wrapping_add(x2 >> 26);
        x2 &= 0x3ffffff;
        x4 = x4.wrapping_add(x3 >> 26);
        x3 &= 0x3ffffff;
        x0 = x0.wrapping_add(5u32.wrapping_mul(x4 >> 26));
        x4 &= 0x3ffffff;
    }

    let mut y0 = x0.wrapping_add(5);
    let mut y1 = x1.wrapping_add(y0 >> 26);
    y0 &= 0x3ffffff;
    let mut y2 = x2.wrapping_add(y1 >> 26);
    y1 &= 0x3ffffff;
    let mut y3 = x3.wrapping_add(y2 >> 26);
    y2 &= 0x3ffffff;
    let mut y4 = x4.wrapping_add(y3 >> 26);
    y3 &= 0x3ffffff;
    let swap = 0u32.wrapping_sub(y4 >> 26);
    y4 &= 0x3ffffff;

    y0 ^= x0;
    y1 ^= x1;
    y2 ^= x2;
    y3 ^= x3;
    y4 ^= x4;

    y0 &= swap;
    y1 &= swap;
    y2 &= swap;
    y3 &= swap;
    y4 &= swap;

    y0 ^= x0;
    y1 ^= x1;
    y2 ^= x2;
    y3 ^= x3;
    y4 ^= x4;

    r.v[0] = y0;
    r.v[2] = y1;
    r.v[4] = y2;
    r.v[6] = y3;
    r.v[8] = y4;
}

#[expect(
    clippy::indexing_slicing,
    reason = "callers pass at least 4 bytes: from offsets up to 13 of load_lane's 17-byte t, and up to 12 of the \
              32-byte key"
)]
fn load32(t: &[u8]) -> u32 {
    u32::from_le_bytes([t[0], t[1], t[2], t[3]])
}

fn fe1305x2_tobytearray(r: &mut [u8; 16], x: &Fe1305x2) {
    let mut x0 = x.v[0];
    let mut x1 = x.v[2];
    let mut x2 = x.v[4];
    let mut x3 = x.v[6];
    let mut x4 = x.v[8];

    x1 = x1.wrapping_add(x0 >> 26);
    x0 &= 0x3ffffff;
    x2 = x2.wrapping_add(x1 >> 26);
    x1 &= 0x3ffffff;
    x3 = x3.wrapping_add(x2 >> 26);
    x2 &= 0x3ffffff;
    x4 = x4.wrapping_add(x3 >> 26);
    x3 &= 0x3ffffff;

    r[0..4].copy_from_slice(&x0.wrapping_add(x1 << 26).to_le_bytes());
    r[4..8].copy_from_slice(&(x1 >> 6).wrapping_add(x2 << 20).to_le_bytes());
    r[8..12].copy_from_slice(&(x2 >> 12).wrapping_add(x3 << 14).to_le_bytes());
    r[12..16].copy_from_slice(&(x3 >> 18).wrapping_add(x4 << 8).to_le_bytes());
}

/// Loads up to two blocks from `x`, at most 32 bytes, each with its final 1
/// bit; lane 1 is zero when `x` has 16 bytes or fewer.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "each i <= 9 < 12 = r.v.len()"
)]
fn fe1305x2_frombytearray(r: &mut Fe1305x2, x: &[u8]) {
    let (first, second) = x.split_at(x.len().min(16));
    load_lane(r, 0, first);
    if second.is_empty() {
        for j in 0..5 {
            let i = 2 * j + 1;
            r.v[i] = 0;
        }
    } else {
        load_lane(r, 1, second);
    }
}

/// Loads `block`, at most 16 bytes, and its final 1 bit into `lane`.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "block is at most 16 bytes, under t's 17, and lane is 0 or 1, so lane + 8 < 12 = r.v.len()"
)]
fn load_lane(r: &mut Fe1305x2, lane: usize, block: &[u8]) {
    let mut t = [0u8; 17];
    t[..block.len()].copy_from_slice(block);
    t[block.len()] = 1;

    r.v[lane] = 0x3ffffff & load32(&t[0..]);
    r.v[lane + 2] = 0x3ffffff & (load32(&t[3..]) >> 2);
    r.v[lane + 4] = 0x3ffffff & (load32(&t[6..]) >> 4);
    r.v[lane + 6] = 0x3ffffff & (load32(&t[9..]) >> 6);
    r.v[lane + 8] = load32(&t[13..]);
}

pub(crate) struct Poly1305Neon {
    r: Fe1305x2,
    h: Fe1305x2,
    c: Fe1305x2,
    /// r^2 and r^4, in both lanes.
    precomp: [Fe1305x2; 2],
    buf: [u8; 32],
    buf_used: usize,
    key: [u8; 16],
}

// All zeroes is a valid state: integers only.
impl crate::low::Zeroable for Poly1305Neon {}

impl Poly1305Neon {
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "i <= 8, so i + 1 < 12 = r.v.len(), and i < 16, so 16 + i < 32 = key.len()"
    )]
    pub(crate) fn new(key: &[u8; 32], _: HaveNeon) -> Self {
        let mut r = Fe1305x2 { v: [0; 12] };
        r.v[0] = 0x3ffffff & load32(&key[0..]);
        r.v[2] = 0x3ffff03 & (load32(&key[3..]) >> 2);
        r.v[4] = 0x3ffc0ff & (load32(&key[6..]) >> 4);
        r.v[6] = 0x3f03fff & (load32(&key[9..]) >> 6);
        r.v[8] = 0x00fffff & (load32(&key[12..]) >> 8);
        for j in 0..5 {
            let i = 2 * j;
            r.v[i + 1] = r.v[i];
        }

        let mut st = Self {
            r,
            h: ZERO,
            c: ZERO,
            precomp: [ZERO; 2],
            buf: [0; 32],
            buf_used: 0,
            key: core::array::from_fn(|i| key[16 + i]),
        };
        let (first, second) = st.precomp.split_at_mut(1);
        square(&mut first[0], &st.r);
        square(&mut second[0], &first[0]);
        st
    }

    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "buf_used <= 32 = buf.len() always, so todo fits the buffer's free bytes; the routine returns \
                  left <= len, the bytes it left; the loop leaves input at most 32 bytes; i < 10 < 12 = v.len()"
    )]
    pub(crate) fn add_bytes(&mut self, mut input: &[u8]) {
        if self.buf_used != 0 {
            let todo = (self.buf.len() - self.buf_used).min(input.len());
            let (head, rest) = input.split_at(todo);
            self.buf[self.buf_used..self.buf_used + todo].copy_from_slice(head);
            self.buf_used += todo;
            input = rest;

            if self.buf_used == self.buf.len() && !input.is_empty() {
                addmulmod(&mut self.h, &self.precomp[0], &ZERO);
                fe1305x2_frombytearray(&mut self.c, &self.buf);
                for i in 0..10 {
                    self.h.v[i] = self.h.v[i].wrapping_add(self.c.v[i]);
                }
                self.buf_used = 0;
            }
        }

        input = absorb_blocks(&mut self.h, &self.precomp, input);

        if !input.is_empty() {
            self.buf[..input.len()].copy_from_slice(input);
            self.buf_used = input.len();
        }
    }

    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "buf_used <= 32 = buf.len() always, and each i <= 9, so i + 1 < 12 = v.len()"
    )]
    pub(crate) fn finish(mut self) -> [u8; 16] {
        addmulmod(&mut self.h, &self.precomp[0], &ZERO);

        if self.buf_used > 16 {
            fe1305x2_frombytearray(&mut self.c, &self.buf[..self.buf_used]);
            copy_odd(&mut self.precomp[0], &self.r);
            addmulmod(&mut self.h, &self.precomp[0], &self.c);
        } else if self.buf_used > 0 {
            fe1305x2_frombytearray(&mut self.c, &self.buf[..self.buf_used]);
            self.r.v[1] = 1;
            for j in 1..5 {
                let i = 2 * j + 1;
                self.r.v[i] = 0;
            }
            addmulmod(&mut self.h, &self.r, &self.c);
        }

        for j in 0..5 {
            let i = 2 * j;
            self.h.v[i] = self.h.v[i].wrapping_add(self.h.v[i + 1]);
        }
        freeze(&mut self.h);

        fe1305x2_frombytearray(&mut self.c, &self.key);
        self.c.v[8] ^= 1 << 24;

        add_pad(&mut self.h, &self.c);
        let mut mac = [0u8; 16];
        fe1305x2_tobytearray(&mut mac, &self.h);
        mac
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    /// Lane 0 of `freeze`'s result, from lane 0's 26-bit limbs.
    fn frozen(limbs: [u32; 5]) -> [u32; 5] {
        let mut fe = Fe1305x2 { v: [0; 12] };
        for (i, limb) in limbs.into_iter().enumerate() {
            fe.v[2 * i] = limb;
        }
        freeze(&mut fe);
        [fe.v[0], fe.v[2], fe.v[4], fe.v[6], fe.v[8]]
    }

    // Random inputs leave `h` in `[p, 2^130)` with probability about 2^-128,
    // so only these reach the subtraction of `p`.
    #[test]
    fn freeze_reduces_below_p() {
        const MAX: u32 = 0x3ffffff;
        // p is 0, and 2^130 - 1 is 4.
        assert_eq!(frozen([MAX - 4, MAX, MAX, MAX, MAX]), [0; 5]);
        assert_eq!(frozen([MAX, MAX, MAX, MAX, MAX]), [4, 0, 0, 0, 0]);
        // p - 1 stays.
        assert_eq!(
            frozen([MAX - 5, MAX, MAX, MAX, MAX]),
            [MAX - 5, MAX, MAX, MAX, MAX]
        );
        // Carries out of each limb, and 2^130 as 5.
        assert_eq!(frozen([MAX + 1, MAX, MAX, MAX, 0]), [0, 0, 0, 0, 1]);
        assert_eq!(frozen([0, 0, 0, 0, MAX + 1]), [5, 0, 0, 0, 0]);
    }
}
