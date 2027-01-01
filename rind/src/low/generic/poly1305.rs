// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
// Originally from cifra, but later adopting the 64x64
// multiplication layout from aws-lc.

use super::blockwise::Blockwise;
use crate::low::ct;

pub(crate) struct Poly1305 {
    /// Current accumulator, 131 bits split into limbs of 64, 64, and 3 bits
    pub(super) h: [u64; 3],

    /// First half of key: block multiplier
    pub(super) r: [u64; 2],

    /// Second half of key: added to result
    s: [u64; 2],

    /// Unprocessed input
    pub(super) bw: Blockwise<16>,
}

// SAFETY: all zeroes is a valid state: integers and an empty buffer.
unsafe impl crate::low::Zeroable for Poly1305 {}

impl Poly1305 {
    pub(crate) fn new(key: &[u8; 32]) -> Self {
        let h = [0; 3];
        // Clamp r by ANDing it with 0x0ffffffc0ffffffc0ffffffc0fffffff (RFC 8439 section 2.5.1)
        let r = [
            read64(&key[0..8]) & 0x0ffffffc0fffffff,
            read64(&key[8..16]) & 0x0ffffffc0ffffffc,
        ];
        let s = [read64(&key[16..24]), read64(&key[24..32])];
        Self {
            h,
            r,
            s,
            bw: Blockwise::new(),
        }
    }

    pub(crate) fn add_bytes(&mut self, bytes: &[u8]) {
        let bytes = self.bw.add_leading(bytes);

        if let Some(block) = self.bw.take() {
            self.process_whole_block(&block);
        }

        let (full_blocks, remainder) = bytes.as_chunks::<16>();
        for block in full_blocks {
            self.process_whole_block(block);
        }

        self.bw.add_trailing(remainder);
    }

    /// As `add_bytes`, but hashes the whole blocks that follow the buffered
    /// bytes with `blocks`, which takes the accumulator reduced below
    /// 2^130 - 5, the clamped `r`, and the blocks, and returns the
    /// accumulator after them, below 5 * 2^128.
    #[cfg(rind_backend = "x86_64")]
    pub(crate) fn add_bytes_by<F>(&mut self, bytes: &[u8], blocks: F)
    where
        F: FnOnce([u64; 3], [u64; 2], &[[u8; 16]]) -> [u64; 3],
    {
        let bytes = self.bw.add_leading(bytes);

        if let Some(block) = self.bw.take() {
            self.process_whole_block(&block);
        }

        let (full_blocks, remainder) = bytes.as_chunks::<16>();
        self.h = blocks(canonical(self.h), self.r, full_blocks);

        self.bw.add_trailing(remainder);
    }

    pub(crate) fn finish(mut self) -> [u8; 16] {
        if let Some(block) = self.bw.clone().peek_remaining() {
            self.process_last_block(block);
        }

        full_reduce(&mut self.h);

        // add s with carry
        let (h0, carry) = add_carry(self.h[0], self.s[0], 0);
        self.h[0] = h0;
        self.h[1] = self.h[1].wrapping_add(self.s[1]).wrapping_add(carry);

        let mut r = [0u8; 16];
        r[0..8].copy_from_slice(&self.h[0].to_le_bytes());
        r[8..16].copy_from_slice(&self.h[1].to_le_bytes());
        r
    }

    pub(super) fn process_whole_block(&mut self, inp: &[u8; 16]) {
        let block = [read64(&inp[0..8]), read64(&inp[8..16]), 0x01];
        self.process_block(&block);
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Blockwise<16> leaves fewer than 16 bytes, so inp.len() < 16"
    )]
    fn process_last_block(&mut self, inp: &[u8]) {
        let mut bytes = [0u8; 16];
        bytes[..inp.len()].copy_from_slice(inp);
        bytes[inp.len()] = 0x01;

        let block = [read64(&bytes[0..8]), read64(&bytes[8..16]), 0];
        self.process_block(&block);
    }

    fn process_block(&mut self, block: &[u64; 3]) {
        add(&mut self.h, block);
        mul(&mut self.h, &self.r);
    }
}

#[expect(clippy::expect_used, reason = "callers pass 8-byte ranges")]
pub(super) fn read64(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes.try_into().expect("callers pass 8-byte ranges"))
}

fn add(h: &mut [u64; 3], x: &[u64; 3]) {
    let (lo, carry) = h[0].overflowing_add(x[0]);
    let (mid, carry) = adc(h[1], x[1], carry);
    *h = [lo, mid, h[2].wrapping_add(x[2]).wrapping_add(carry as u64)];
}

// u64::carrying_add on Rust 1.90. If x + y overflows, the wrapped
// sum is at most u64::MAX - 1, so adding the carry cannot overflow too.
fn adc(x: u64, y: u64, carry: bool) -> (u64, bool) {
    let (sum, a) = x.overflowing_add(y);
    let (sum, b) = sum.overflowing_add(carry as u64);
    (sum, a | b)
}

pub(super) fn mul(h: &mut [u64; 3], r: &[u64; 2]) {
    fn mul64(a: u64, b: u64) -> (u64, u64) {
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "a 64-bit by 64-bit product fits in 128 bits"
        )]
        let product = (a as u128) * (b as u128);
        (product as u64, (product >> 64) as u64)
    }

    // Multiply t = r * h
    // The following implementation depends on these invariants to ensure that
    // certain 64-bit addition and multiplication results fit in a u64:
    //  * h uses at most 131 bits, and thus h[2] uses at most 3 bits
    //  * r[0] uses at most 60 bits
    //  * r[1] uses at most 60 bits
    // Hence wrapping arithmetic: a debug build's overflow check would branch on
    // the secret, as would these assertions without declassifying.
    debug_assert!(ct::into_public(h[2]) < 1 << 3);
    debug_assert!(ct::into_public(r[0]) < 1 << 60);
    debug_assert!(ct::into_public(r[1]) < 1 << 60);

    //         h[2] h[1] h[0]
    // x                 r[0]
    // ----------------------
    //               d1   d0
    //          d3   d2
    //          d4
    // ----------------------
    //          e2   e1   e0
    let (d0, d1) = mul64(r[0], h[0]);
    let (d2, d3) = mul64(r[0], h[1]);
    let d4 = r[0].wrapping_mul(h[2]);
    let e0 = d0;
    let (e1, carry) = d1.overflowing_add(d2);
    let e2 = d3.wrapping_add(d4).wrapping_add(carry as u64);

    //         h[2] h[1] h[0]
    // x            r[1]
    // ----------------------
    //          d1   d0
    //     d3   d2
    //     d4
    // ----------------------
    //     e5   e4   e3
    let (d0, d1) = mul64(r[1], h[0]);
    let (d2, d3) = mul64(r[1], h[1]);
    let d4 = r[1].wrapping_mul(h[2]);
    let e3 = d0;
    let (e4, carry) = d1.overflowing_add(d2);
    let e5 = d3.wrapping_add(d4).wrapping_add(carry as u64);

    //          e2   e1   e0
    // +   e5   e4   e3
    // ----------------------
    //     f3   f2   f1   f0
    let f0 = e0;
    let (f1, carry) = e1.overflowing_add(e3);
    let (f2, carry) = adc(e2, e4, carry);
    let f3 = e5.wrapping_add(carry as u64);
    debug_assert!(ct::into_public(f3) < 1u64 << 63);

    // Fold q = product >> 130 back into the low 130 bits as 5q.
    // Add 4q, then q, propagating each carry through all three limbs.
    // Poly1305Scalar.lean proves the result stays below 5 * 2^128.
    let (lo, carry) = f0.overflowing_add(f2 & !3);
    let (mid, carry) = adc(f1, f3.wrapping_add(f3 >> 2), carry);
    let hi = (f2 & 3).wrapping_add(carry as u64);
    let (lo, carry) = lo.overflowing_add((f3 << 62) | (f2 >> 2));
    let (mid, carry) = mid.overflowing_add(carry as u64);
    *h = [lo, mid, hi.wrapping_add(carry as u64)];
}

fn full_reduce(h: &mut [u64; 3]) {
    // h - p, with each borrow a word from the top bits, so the compiler sees
    // no comparison to turn into a branch.
    let (g0, borrow) = sub_borrow(h[0], 0u64.wrapping_sub(5), 0);
    let (g1, borrow) = sub_borrow(h[1], u64::MAX, borrow);
    let (_, negative) = sub_borrow(h[2], 3, borrow);

    let positive_mask = ct::opaque(negative.wrapping_sub(1));
    let negative_mask = !positive_mask;
    h[0] = (h[0] & negative_mask) | (g0 & positive_mask);
    h[1] = (h[1] & negative_mask) | (g1 & positive_mask);
    // `finish` reads only the low 128 bits, so `h[2]` is left as it is.
}

/// `h` modulo 2^130 - 5 in all three limbs, for `h < 2 * (2^130 - 5)`:
/// `full_reduce`, but also keeping the top limb of `h - p`.
#[cfg(rind_backend = "x86_64")]
fn canonical(h: [u64; 3]) -> [u64; 3] {
    let (g0, borrow) = sub_borrow(h[0], 0u64.wrapping_sub(5), 0);
    let (g1, borrow) = sub_borrow(h[1], u64::MAX, borrow);
    let (g2, negative) = sub_borrow(h[2], 3, borrow);

    let positive_mask = ct::opaque(negative.wrapping_sub(1));
    let negative_mask = !positive_mask;
    [
        (h[0] & negative_mask) | (g0 & positive_mask),
        (h[1] & negative_mask) | (g1 & positive_mask),
        (h[2] & negative_mask) | (g2 & positive_mask),
    ]
}

/// `x + y + carry`, where `carry` is 0 or 1, and its carry out, from the top
/// bits of the operands and the sum (Hacker's Delight 2-13), hidden: an
/// `overflowing_add` flag or a compare is a branch where the target has no
/// conditional move.
#[inline(always)]
fn add_carry(x: u64, y: u64, carry: u64) -> (u64, u64) {
    let sum = x.wrapping_add(y).wrapping_add(carry);
    (sum, ct::opaque(((x & y) | ((x | y) & !sum)) >> 63))
}

/// `x - y - borrow`, where `borrow` is 0 or 1, and its borrow out, as
/// `add_carry` computes its carry.
#[inline(always)]
fn sub_borrow(x: u64, y: u64, borrow: u64) -> (u64, u64) {
    let diff = x.wrapping_sub(y).wrapping_sub(borrow);
    (diff, ct::opaque(((!x & y) | (!(x ^ y) & diff)) >> 63))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test::file_test;

    // aws-lc's vectors, of every length and carry. The fused assembly that
    // x86_64 and aarch64 run with ChaCha20 meets them through the AEAD files.
    #[test]
    fn aws_lc() {
        for test in file_test::tests("aws-lc/crypto/poly1305/poly1305_tests.txt") {
            let mut p = Poly1305::new(&test.bytes("Key").try_into().unwrap());
            let input = test.bytes("Input");
            // Split, so the buffering of partial blocks runs too.
            let (head, tail) = input.split_at(input.len() / 3);
            p.add_bytes(head);
            p.add_bytes(tail);
            assert_eq!(p.finish(), &test.bytes("MAC")[..], "{test}");
        }
    }

    // Each split of a message, so updates start partway into a block and
    // run past its end, gives the one-shot tag.
    #[test]
    fn split_updates() {
        let key: [u8; 32] = core::array::from_fn(|i| i as u8 * 7 + 1);
        let message: Vec<u8> = (0..80u8).map(|i| i.wrapping_mul(29)).collect();
        let mut p = Poly1305::new(&key);
        p.add_bytes(&message);
        let want = p.finish();
        for first in 0..=message.len() {
            for second in first..=message.len().min(first + 40) {
                let mut p = Poly1305::new(&key);
                p.add_bytes(&message[..first]);
                p.add_bytes(&message[first..second]);
                p.add_bytes(&message[second..]);
                assert_eq!(p.finish(), want, "{first}, {second}");
            }
        }
    }

    #[test]
    fn test_vectors() {
        // From draft-agl-tls-chacha20poly1305-04 section 7
        let key = &[
            0x74, 0x68, 0x69, 0x73, 0x20, 0x69, 0x73, 0x20, 0x33, 0x32, 0x2d, 0x62, 0x79, 0x74,
            0x65, 0x20, 0x6b, 0x65, 0x79, 0x20, 0x66, 0x6f, 0x72, 0x20, 0x50, 0x6f, 0x6c, 0x79,
            0x31, 0x33, 0x30, 0x35,
        ];

        let mut p = Poly1305::new(key);
        p.add_bytes(&[0u8; 32]);
        assert_eq!(
            p.finish(),
            [
                0x49, 0xec, 0x78, 0x09, 0x0e, 0x48, 0x1e, 0xc6, 0xc2, 0x6b, 0x33, 0xb9, 0x1c, 0xcc,
                0x03, 0x07
            ]
        );

        let mut p = Poly1305::new(key);
        p.add_bytes(&[
            0x48, 0x65, 0x6c, 0x6c, 0x6f, 0x20, 0x77, 0x6f, 0x72, 0x6c, 0x64, 0x21,
        ]);
        assert_eq!(
            p.finish(),
            [
                0xa6, 0xf7, 0x45, 0x00, 0x8f, 0x81, 0xc9, 0x16, 0xa2, 0x0d, 0xcc, 0x74, 0xee, 0xf2,
                0xb2, 0xf0
            ]
        );

        // From RFC 8439 appendix A.3 test vector #1
        let key = &[0; 32];
        let mut p = Poly1305::new(key);
        p.add_bytes(&[0; 64]);
        assert_eq!(p.finish(), [0; 16]);

        // From RFC 8439 appendix A.3 test vector #5
        let key = &[
            0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00,
        ];
        let mut p = Poly1305::new(key);
        p.add_bytes(&[0xff; 16]);
        assert_eq!(
            p.finish(),
            [
                0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                0x00, 0x00
            ]
        );

        // From RFC 8439 appendix A.3 test vector #6
        let key = &[
            0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff,
        ];
        let mut p = Poly1305::new(key);
        p.add_bytes(&[
            0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00,
        ]);
        assert_eq!(
            p.finish(),
            [
                0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                0x00, 0x00
            ]
        );

        // From RFC 8439 appendix A.3 test vector #7
        let key = &[
            0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00,
        ];
        let mut p = Poly1305::new(key);
        p.add_bytes(&[
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xf0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0x11, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        ]);
        assert_eq!(
            p.finish(),
            [
                0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                0x00, 0x00
            ]
        );

        // From RFC 8439 appendix A.3 test vector #8
        let key = &[
            0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00,
        ];
        let mut p = Poly1305::new(key);
        p.add_bytes(&[
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xfb, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe, 0xfe,
            0xfe, 0xfe, 0xfe, 0xfe, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
            0x01, 0x01, 0x01, 0x01, 0x01, 0x01,
        ]);
        assert_eq!(p.finish(), [0; 16]);

        // From RFC 8439 appendix A.3 test vector #9
        let key = &[
            0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00,
        ];
        let mut p = Poly1305::new(key);
        p.add_bytes(&[
            0xfd, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff,
        ]);
        assert_eq!(
            p.finish(),
            [
                0xfa, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                0xff, 0xff
            ]
        );

        // From RFC 8439 appendix A.3 test vector #10
        let key = &[
            0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00,
        ];
        let mut p = Poly1305::new(key);
        p.add_bytes(&[
            0xE3, 0x35, 0x94, 0xD7, 0x50, 0x5E, 0x43, 0xB9, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x33, 0x94, 0xD7, 0x50, 0x5E, 0x43, 0x79, 0xCD, 0x01, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        ]);
        assert_eq!(
            p.finish(),
            [
                0x14, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x55, 0x00, 0x00, 0x00, 0x00, 0x00,
                0x00, 0x00
            ]
        );

        // From RFC 8439 appendix A.3 test vector #11
        let key = &[
            0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00,
        ];
        let mut p = Poly1305::new(key);
        p.add_bytes(&[
            0xE3, 0x35, 0x94, 0xD7, 0x50, 0x5E, 0x43, 0xB9, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x33, 0x94, 0xD7, 0x50, 0x5E, 0x43, 0x79, 0xCD, 0x01, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        ]);
        assert_eq!(
            p.finish(),
            [
                0x13, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                0x00, 0x00
            ]
        );
    }
}
