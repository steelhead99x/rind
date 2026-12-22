// Copyright (c) 2019, Google Inc.
// SPDX-License-Identifier: ISC

//! Bitsliced AES for CPUs without AES instructions: aws-lc's
//! `crypto/fipsmodule/aes/aes_nohw.c` at commit
//! 5ed12cce0fd4453f2f63300d44325ed14f845d6f, in Rust. It bitslices eight
//! blocks into 128-bit SSE2 words wherever the target enables SSE2 at compile
//! time: on x86_64 CPUs without SSSE3, and in the portable backend on x86 and
//! x86_64, since AGENTS.md lets a backend require the CPU features its target
//! enables at compile time. Where little-endian aarch64 runs the portable
//! backend with NEON enabled at compile time, it bitslices eight into NEON
//! words the same way. Elsewhere in the portable backend, which armv7
//! without the crypto extension runs, it bitslices four blocks into 64-bit
//! words on 64-bit targets and two into 32-bit words otherwise, as aws-lc's
//! configurations do.
//!
//! The S-box is a circuit of ANDs and XORs, so no branch or memory index
//! depends on the key or data. In 32-bit words, its key schedule, rounds,
//! and counter mode are proven in Lean, in `proofs/Rind/Armv7/AesNohw*.lean`;
//! the wider words rest on its use and testing in BoringSSL and aws-lc, and
//! on rind's tests of it against FIPS-197, Wycheproof, aws-lc-rs, and each
//! CPU's faster AES.
//! It follows <https://bearssl.org/constanttime.html#aes>,
//! <https://eprint.iacr.org/2009/129.pdf>, and
//! <https://eprint.iacr.org/2009/191.pdf>.
//!
//! Bits and bytes are ordered little-endian, though "left" and "right" shifts
//! match the operations themselves. A word's bits fall in 16 "logical bytes"
//! of `BATCH_SIZE` bits each, which stand for a block's 16 bytes in AES's
//! column-major order. In a bitsliced batch, word `j` holds bit `j` of each
//! block byte, and bit `i` of each logical byte comes from block `i`. With
//! narrower words a block spans several, and aws-lc's "compact" form permutes
//! its bits so that word `k` of a block holds bits `k * BATCH_SIZE` to
//! `(k + 1) * BATCH_SIZE - 1` of each byte: the transpose between compact and
//! bitsliced form then stays within each `BATCH_SIZE` square of bits.

use word::*;

// Every x86_64 target the x86_64 backend builds for enables SSE2, and so do
// the x86 and x86_64 targets that run the portable backend with it, so its
// intrinsics need no run-time check.
#[cfg(rind_sse2)]
mod word {
    #[cfg(target_arch = "x86")]
    use core::arch::x86::*;
    #[cfg(target_arch = "x86_64")]
    use core::arch::x86_64::*;

    pub(super) type Word = __m128i;
    pub(super) const BATCH_SIZE: usize = 8;
    pub(super) const BLOCK_WORDS: usize = 1;

    #[cfg_attr(coverage_nightly, coverage(off))] // const-evaluated only
    const fn splat(mask: [u32; 4]) -> Word {
        // SAFETY: `__m128i` is 16 bytes, any bits of which are valid.
        unsafe { core::mem::transmute(mask) }
    }

    pub(super) const ZERO: Word = splat([0; 4]);
    pub(super) const ROW0: Word = splat([0x000000ff; 4]);
    pub(super) const ROW1: Word = splat([0x0000ff00; 4]);
    pub(super) const ROW2: Word = splat([0x00ff0000; 4]);
    pub(super) const ROW3: Word = splat([0xff000000; 4]);
    pub(super) const COL01: Word = splat([!0, !0, 0, 0]);
    pub(super) const COL2: Word = splat([0, 0, !0, 0]);
    pub(super) const COL3: Word = splat([0, 0, 0, !0]);

    #[inline(always)]
    pub(super) fn and(a: Word, b: Word) -> Word {
        // SAFETY: the target enables SSE2.
        unsafe { _mm_and_si128(a, b) }
    }

    #[inline(always)]
    pub(super) fn or(a: Word, b: Word) -> Word {
        // SAFETY: the target enables SSE2.
        unsafe { _mm_or_si128(a, b) }
    }

    #[inline(always)]
    pub(super) fn xor(a: Word, b: Word) -> Word {
        // SAFETY: the target enables SSE2.
        unsafe { _mm_xor_si128(a, b) }
    }

    #[inline(always)]
    pub(super) fn not(a: Word) -> Word {
        // SAFETY: the target enables SSE2.
        unsafe { _mm_xor_si128(a, _mm_set1_epi32(-1)) }
    }

    /// Shifts left by `N` logical bytes.
    #[inline(always)]
    pub(super) fn shift_left<const N: i32>(a: Word) -> Word {
        // SAFETY: the target enables SSE2.
        unsafe { _mm_slli_si128::<N>(a) }
    }

    /// Shifts right by `N` logical bytes.
    #[inline(always)]
    pub(super) fn shift_right<const N: i32>(a: Word) -> Word {
        // SAFETY: the target enables SSE2.
        unsafe { _mm_srli_si128::<N>(a) }
    }

    /// Rotates the rows in each column down by one.
    #[inline(always)]
    pub(super) fn rotate_rows_down(v: Word) -> Word {
        // SAFETY: the target enables SSE2.
        unsafe { or(_mm_srli_epi32::<8>(v), _mm_slli_epi32::<24>(v)) }
    }

    /// Rotates the rows in each column by two.
    #[inline(always)]
    pub(super) fn rotate_rows_twice(v: Word) -> Word {
        // SAFETY: the target enables SSE2.
        unsafe { or(_mm_srli_epi32::<16>(v), _mm_slli_epi32::<16>(v)) }
    }

    /// Swaps the bits in `a & (mask << SHIFT)` with those in `b & mask`,
    /// `mask` repeated in every 32-bit lane. `mask` and `mask << SHIFT` must
    /// not overlap.
    #[inline(always)]
    pub(super) fn swap_bits<const SHIFT: i32>(a: Word, b: Word, mask: u32) -> (Word, Word) {
        // SAFETY: the target enables SSE2.
        unsafe {
            let swap = and(
                xor(_mm_srli_epi32::<SHIFT>(a), b),
                _mm_set1_epi32(mask as i32),
            );
            (xor(a, _mm_slli_epi32::<SHIFT>(swap)), xor(b, swap))
        }
    }

    /// The `i`th group of `BATCH_SIZE` bits of `rcon`: with 128-bit words,
    /// all of it, in the first logical byte.
    #[inline(always)]
    pub(super) fn rcon_slice(rcon: u8, _i: usize) -> Word {
        // SAFETY: the target enables SSE2.
        unsafe { _mm_set_epi32(0, 0, 0, rcon.into()) }
    }

    /// A block in compact form, which with 128-bit words is its bytes.
    #[inline(always)]
    pub(super) fn compact_block(input: &[u8; 16]) -> [Word; 1] {
        // SAFETY: `input` is 16 readable bytes, and the target enables SSE2.
        [unsafe { _mm_loadu_si128(input.as_ptr().cast()) }]
    }

    #[inline(always)]
    pub(super) fn uncompact_block(out: &mut [u8; 16], input: &[Word; 1]) {
        // SAFETY: `out` is 16 writable bytes, and the target enables SSE2.
        unsafe { _mm_storeu_si128(out.as_mut_ptr().cast(), input[0]) }
    }
}

// `rind_neon_words` is set only where the target enables NEON at compile time,
// so its intrinsics need no run-time check. The masks and lane shifts assume a
// little-endian target, which the cfg requires too.
#[cfg(rind_neon_words)]
mod word {
    use core::arch::aarch64::*;

    pub(super) type Word = uint8x16_t;
    pub(super) const BATCH_SIZE: usize = 8;
    pub(super) const BLOCK_WORDS: usize = 1;

    #[cfg_attr(coverage_nightly, coverage(off))] // const-evaluated only
    const fn splat(mask: [u32; 4]) -> Word {
        // SAFETY: `uint8x16_t` is 16 bytes, any bits of which are valid.
        unsafe { core::mem::transmute(mask) }
    }

    pub(super) const ZERO: Word = splat([0; 4]);
    pub(super) const ROW0: Word = splat([0x000000ff; 4]);
    pub(super) const ROW1: Word = splat([0x0000ff00; 4]);
    pub(super) const ROW2: Word = splat([0x00ff0000; 4]);
    pub(super) const ROW3: Word = splat([0xff000000; 4]);
    pub(super) const COL01: Word = splat([!0, !0, 0, 0]);
    pub(super) const COL2: Word = splat([0, 0, !0, 0]);
    pub(super) const COL3: Word = splat([0, 0, 0, !0]);

    #[inline(always)]
    pub(super) fn and(a: Word, b: Word) -> Word {
        // SAFETY: the target enables NEON.
        unsafe { vandq_u8(a, b) }
    }

    #[inline(always)]
    pub(super) fn or(a: Word, b: Word) -> Word {
        // SAFETY: the target enables NEON.
        unsafe { vorrq_u8(a, b) }
    }

    #[inline(always)]
    pub(super) fn xor(a: Word, b: Word) -> Word {
        // SAFETY: the target enables NEON.
        unsafe { veorq_u8(a, b) }
    }

    #[inline(always)]
    pub(super) fn not(a: Word) -> Word {
        // SAFETY: the target enables NEON.
        unsafe { vmvnq_u8(a) }
    }

    /// Shifts left by `N` logical bytes: 4, 8, or 12, since `vextq_u8` takes
    /// `16 - N`, which stable Rust cannot compute from a const parameter.
    #[inline(always)]
    pub(super) fn shift_left<const N: i32>(a: Word) -> Word {
        const { assert!(N == 4 || N == 8 || N == 12) };
        // SAFETY: the target enables NEON.
        unsafe {
            match N {
                4 => vextq_u8::<12>(ZERO, a),
                8 => vextq_u8::<8>(ZERO, a),
                _ => vextq_u8::<4>(ZERO, a),
            }
        }
    }

    /// Shifts right by `N` logical bytes.
    #[inline(always)]
    pub(super) fn shift_right<const N: i32>(a: Word) -> Word {
        // SAFETY: the target enables NEON.
        unsafe { vextq_u8::<N>(a, ZERO) }
    }

    /// Rotates the rows in each column down by one.
    #[inline(always)]
    pub(super) fn rotate_rows_down(v: Word) -> Word {
        // SAFETY: the target enables NEON.
        unsafe {
            let v = vreinterpretq_u32_u8(v);
            vreinterpretq_u8_u32(vorrq_u32(vshrq_n_u32::<8>(v), vshlq_n_u32::<24>(v)))
        }
    }

    /// Rotates the rows in each column by two.
    #[inline(always)]
    pub(super) fn rotate_rows_twice(v: Word) -> Word {
        // SAFETY: the target enables NEON.
        unsafe {
            let v = vreinterpretq_u32_u8(v);
            vreinterpretq_u8_u32(vorrq_u32(vshrq_n_u32::<16>(v), vshlq_n_u32::<16>(v)))
        }
    }

    /// Swaps the bits in `a & (mask << SHIFT)` with those in `b & mask`,
    /// `mask` repeated in every 32-bit lane. `mask` and `mask << SHIFT` must
    /// not overlap.
    #[inline(always)]
    pub(super) fn swap_bits<const SHIFT: i32>(a: Word, b: Word, mask: u32) -> (Word, Word) {
        // SAFETY: the target enables NEON.
        unsafe {
            let (a, b) = (vreinterpretq_u32_u8(a), vreinterpretq_u32_u8(b));
            let swap = vandq_u32(veorq_u32(vshrq_n_u32::<SHIFT>(a), b), vdupq_n_u32(mask));
            (
                vreinterpretq_u8_u32(veorq_u32(a, vshlq_n_u32::<SHIFT>(swap))),
                vreinterpretq_u8_u32(veorq_u32(b, swap)),
            )
        }
    }

    /// The `i`th group of `BATCH_SIZE` bits of `rcon`: with 128-bit words,
    /// all of it, in the first logical byte.
    #[inline(always)]
    pub(super) fn rcon_slice(rcon: u8, _i: usize) -> Word {
        // SAFETY: the target enables NEON.
        unsafe { vsetq_lane_u8::<0>(rcon, ZERO) }
    }

    /// A block in compact form, which with 128-bit words is its bytes.
    #[inline(always)]
    pub(super) fn compact_block(input: &[u8; 16]) -> [Word; 1] {
        // SAFETY: `input` is 16 readable bytes, and the target enables NEON.
        [unsafe { vld1q_u8(input.as_ptr()) }]
    }

    #[inline(always)]
    pub(super) fn uncompact_block(out: &mut [u8; 16], input: &[Word; 1]) {
        // SAFETY: `out` is 16 writable bytes, and the target enables NEON.
        unsafe { vst1q_u8(out.as_mut_ptr(), input[0]) }
    }
}

/// Plain integer words, whose operations are Rust's own; the masks and
/// shifts then differ by width.
#[cfg(not(any(rind_sse2, rind_neon_words)))]
macro_rules! integer_word_ops {
    () => {
        pub(super) const ZERO: Word = 0;

        #[inline(always)]
        pub(super) fn and(a: Word, b: Word) -> Word {
            a & b
        }

        #[inline(always)]
        pub(super) fn or(a: Word, b: Word) -> Word {
            a | b
        }

        #[inline(always)]
        pub(super) fn xor(a: Word, b: Word) -> Word {
            a ^ b
        }

        #[inline(always)]
        pub(super) fn not(a: Word) -> Word {
            !a
        }

        /// Shifts left by `N` logical bytes.
        #[inline(always)]
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "N is 4, 8, or 12, so N * BATCH_SIZE <= 48 is below Word::BITS"
        )]
        pub(super) fn shift_left<const N: i32>(a: Word) -> Word {
            a << (N as usize * BATCH_SIZE)
        }

        /// Shifts right by `N` logical bytes.
        #[inline(always)]
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "N is 4, 8, or 12, so N * BATCH_SIZE <= 48 is below Word::BITS"
        )]
        pub(super) fn shift_right<const N: i32>(a: Word) -> Word {
            a >> (N as usize * BATCH_SIZE)
        }

        /// Swaps the bits in `a & (mask << SHIFT)` with those in `b & mask`,
        /// `mask` repeated to the word's width. `mask` and `mask << SHIFT`
        /// must not overlap.
        #[inline(always)]
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "Word::MAX / u32::MAX is 1 or 2^32 + 1, so mask times it is at most 2^64 - 1 and fits Word"
        )]
        pub(super) fn swap_bits<const SHIFT: i32>(a: Word, b: Word, mask: u32) -> (Word, Word) {
            let mask = Word::from(mask) * (Word::MAX / Word::from(u32::MAX));
            let swap = ((a >> SHIFT) ^ b) & mask;
            (a ^ (swap << SHIFT), b ^ swap)
        }

        /// The `i`th group of `BATCH_SIZE` bits of `rcon`.
        #[inline(always)]
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "i < BLOCK_WORDS, so i * BATCH_SIZE < 8, and BATCH_SIZE is 2 or 4"
        )]
        pub(super) fn rcon_slice(rcon: u8, i: usize) -> Word {
            Word::from((rcon >> (i * BATCH_SIZE)) & ((1 << BATCH_SIZE) - 1))
        }

        /// Returns `a` with the bits in `a & mask` and `a & (mask << shift)`
        /// swapped, which must not overlap. See
        /// <https://reflectionsonsecurity.wordpress.com/2014/05/11/efficient-bit-permutation-using-delta-swaps/>.
        #[inline(always)]
        fn delta_swap(a: Word, mask: Word, shift: u32) -> Word {
            let b = (a ^ (a >> shift)) & mask;
            a ^ b ^ (b << shift)
        }
    };
}

#[cfg(all(
    not(any(rind_sse2, rind_neon_words)),
    target_pointer_width = "64"
))]
mod word {
    pub(super) type Word = u64;
    pub(super) const BATCH_SIZE: usize = 4;
    pub(super) const BLOCK_WORDS: usize = 2;

    pub(super) const ROW0: Word = 0x000f000f000f000f;
    pub(super) const ROW1: Word = 0x00f000f000f000f0;
    pub(super) const ROW2: Word = 0x0f000f000f000f00;
    pub(super) const ROW3: Word = 0xf000f000f000f000;
    pub(super) const COL01: Word = 0x00000000ffffffff;
    pub(super) const COL2: Word = 0x0000ffff00000000;
    pub(super) const COL3: Word = 0xffff000000000000;

    integer_word_ops!();

    #[inline(always)]
    pub(super) fn rotate_rows_down(v: Word) -> Word {
        ((v >> 4) & 0x0fff0fff0fff0fff) | ((v << 12) & 0xf000f000f000f000)
    }

    #[inline(always)]
    pub(super) fn rotate_rows_twice(v: Word) -> Word {
        ((v >> 8) & 0x00ff00ff00ff00ff) | ((v << 8) & 0xff00ff00ff00ff00)
    }

    /// Permutes the 16 nibbles of `a`, least significant first, from
    /// `0 1 2 3 | 4 5 6 7 | 8 9 10 11 | 12 13 14 15` to
    /// `0 2 4 6 | 8 10 12 14 | 1 3 5 7 | 9 11 13 15`.
    #[inline(always)]
    fn compact_word(a: Word) -> Word {
        let a = delta_swap(a, 0x00f000f000f000f0, 4);
        let a = delta_swap(a, 0x0000ff000000ff00, 8);
        delta_swap(a, 0x00000000ffff0000, 16)
    }

    #[inline(always)]
    fn uncompact_word(a: Word) -> Word {
        let a = delta_swap(a, 0x00000000ffff0000, 16);
        let a = delta_swap(a, 0x0000ff000000ff00, 8);
        delta_swap(a, 0x00f000f000f000f0, 4)
    }

    #[inline(always)]
    pub(super) fn compact_block(input: &[u8; 16]) -> [Word; 2] {
        let (lo, hi) = input.split_at(8);
        let a0 = compact_word(Word::from_le_bytes(
            lo.try_into()
                .expect("a 16-byte block splits into two 8-byte halves"),
        ));
        let a1 = compact_word(Word::from_le_bytes(
            hi.try_into()
                .expect("a 16-byte block splits into two 8-byte halves"),
        ));
        [
            (a0 & 0x00000000ffffffff) | (a1 << 32),
            (a1 & 0xffffffff00000000) | (a0 >> 32),
        ]
    }

    #[inline(always)]
    pub(super) fn uncompact_block(out: &mut [u8; 16], input: &[Word; 2]) {
        let [a0, a1] = *input;
        let b0 = uncompact_word((a0 & 0x00000000ffffffff) | (a1 << 32));
        let b1 = uncompact_word((a1 & 0xffffffff00000000) | (a0 >> 32));
        out[..8].copy_from_slice(&b0.to_le_bytes());
        out[8..].copy_from_slice(&b1.to_le_bytes());
    }
}

#[cfg(all(
    not(any(rind_sse2, rind_neon_words)),
    not(target_pointer_width = "64")
))]
mod word {
    pub(super) type Word = u32;
    pub(super) const BATCH_SIZE: usize = 2;
    pub(super) const BLOCK_WORDS: usize = 4;

    pub(super) const ROW0: Word = 0x03030303;
    pub(super) const ROW1: Word = 0x0c0c0c0c;
    pub(super) const ROW2: Word = 0x30303030;
    pub(super) const ROW3: Word = 0xc0c0c0c0;
    pub(super) const COL01: Word = 0x0000ffff;
    pub(super) const COL2: Word = 0x00ff0000;
    pub(super) const COL3: Word = 0xff000000;

    integer_word_ops!();

    #[inline(always)]
    pub(super) fn rotate_rows_down(v: Word) -> Word {
        ((v >> 2) & 0x3f3f3f3f) | ((v << 6) & 0xc0c0c0c0)
    }

    #[inline(always)]
    pub(super) fn rotate_rows_twice(v: Word) -> Word {
        ((v >> 4) & 0x0f0f0f0f) | ((v << 4) & 0xf0f0f0f0)
    }

    /// Permutes the 16 bit pairs of `a`, least significant first, from
    /// `0 1 2 3 | 4 5 6 7 | 8 9 10 11 | 12 13 14 15` to
    /// `0 4 8 12 | 1 5 9 13 | 2 6 10 14 | 3 7 11 15`.
    #[inline(always)]
    fn compact_word(a: Word) -> Word {
        let a = delta_swap(a, 0x00cc00cc, 6);
        delta_swap(a, 0x0000f0f0, 12)
    }

    #[inline(always)]
    fn uncompact_word(a: Word) -> Word {
        let a = delta_swap(a, 0x0000f0f0, 12);
        delta_swap(a, 0x00cc00cc, 6)
    }

    /// Byte `k` of each of `a`, as a word.
    #[inline(always)]
    #[expect(clippy::arithmetic_side_effects, reason = "k < 4, so 8 * k < 32")]
    fn byte_column(a: &[Word; 4], k: u32) -> Word {
        let [a0, a1, a2, a3] = *a;
        ((a0 >> (8 * k)) & 0xff)
            | (((a1 >> (8 * k)) & 0xff) << 8)
            | (((a2 >> (8 * k)) & 0xff) << 16)
            | (((a3 >> (8 * k)) & 0xff) << 24)
    }

    /// Four bytes as a word, the first its least significant.
    #[inline(always)]
    fn word(b0: u8, b1: u8, b2: u8, b3: u8) -> Word {
        Word::from(b0) | (Word::from(b1) << 8) | (Word::from(b2) << 16) | (Word::from(b3) << 24)
    }

    // Both written out a word at a time, and the words by shifts: Aeneas
    // translates a closure or an iterator's loop into a model no proof of
    // this file needs otherwise, and its `from_le_bytes` is a list's.
    #[inline(always)]
    pub(super) fn compact_block(input: &[u8; 16]) -> [Word; 4] {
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
        ] = *input;
        let a = [
            compact_word(word(b0, b1, b2, b3)),
            compact_word(word(b4, b5, b6, b7)),
            compact_word(word(b8, b9, b10, b11)),
            compact_word(word(b12, b13, b14, b15)),
        ];
        [
            byte_column(&a, 0),
            byte_column(&a, 1),
            byte_column(&a, 2),
            byte_column(&a, 3),
        ]
    }

    #[inline(always)]
    pub(super) fn uncompact_block(out: &mut [u8; 16], input: &[Word; 4]) {
        let a0 = uncompact_word(byte_column(input, 0));
        let a1 = uncompact_word(byte_column(input, 1));
        let a2 = uncompact_word(byte_column(input, 2));
        let a3 = uncompact_word(byte_column(input, 3));
        *out = [
            a0 as u8,
            (a0 >> 8) as u8,
            (a0 >> 16) as u8,
            (a0 >> 24) as u8,
            a1 as u8,
            (a1 >> 8) as u8,
            (a1 >> 16) as u8,
            (a1 >> 24) as u8,
            a2 as u8,
            (a2 >> 8) as u8,
            (a2 >> 16) as u8,
            (a2 >> 24) as u8,
            a3 as u8,
            (a3 >> 8) as u8,
            (a3 >> 16) as u8,
            (a3 >> 24) as u8,
        ];
    }
}

// `BLOCK_WORDS` words hold a block.
const _: () = assert!(BLOCK_WORDS * size_of::<Word>() == 16);

/// A block in compact form.
type Compact = [Word; BLOCK_WORDS];

/// `BATCH_SIZE` blocks, bitsliced unless said otherwise: aws-lc's
/// `AES_NOHW_BATCH`.
#[derive(Clone, Copy)]
struct Batch {
    w: [Word; 8],
}

const EMPTY: Batch = Batch { w: [ZERO; 8] };

// Block representations.

impl Batch {
    /// Sets block `i` of a compact batch. A block's words go `BATCH_SIZE`
    /// apart, which puts the bits along the diagonals of each `BATCH_SIZE`
    /// square where the transpose expects them.
    #[inline(always)]
    #[allow(
        clippy::needless_range_loop,
        reason = "Aeneas translates no loop that writes through an iterator's references"
    )]
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "i < BATCH_SIZE and k < BLOCK_WORDS, so i + k * BATCH_SIZE < BATCH_SIZE * BLOCK_WORDS = 8 = w.len()"
    )]
    fn set(&mut self, block: &Compact, i: usize) {
        for k in 0..BLOCK_WORDS {
            self.w[i + k * BATCH_SIZE] = block[k];
        }
    }

    /// Block `i` of a compact batch.
    #[inline(always)]
    #[allow(
        clippy::needless_range_loop,
        reason = "Aeneas translates no loop that writes through an iterator's references"
    )]
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "i < BATCH_SIZE and k < BLOCK_WORDS, so i + k * BATCH_SIZE < BATCH_SIZE * BLOCK_WORDS = 8 = w.len()"
    )]
    fn get(&self, i: usize) -> Compact {
        let mut block = [ZERO; BLOCK_WORDS];
        for k in 0..BLOCK_WORDS {
            block[k] = self.w[i + k * BATCH_SIZE];
        }
        block
    }
}

/// Converts `batch` to and from bitsliced form, transposing each `BATCH_SIZE`
/// by `BATCH_SIZE` square of bits.
#[inline(always)]
fn transpose(batch: &mut Batch) {
    let [w0, w1, w2, w3, w4, w5, w6, w7] = batch.w;
    // Swap bits with index 0 and 1 mod 2 (0x55 = 0b01010101).
    let (w0, w1) = swap_bits::<1>(w0, w1, 0x55555555);
    let (w2, w3) = swap_bits::<1>(w2, w3, 0x55555555);
    let (w4, w5) = swap_bits::<1>(w4, w5, 0x55555555);
    let (w6, w7) = swap_bits::<1>(w6, w7, 0x55555555);
    batch.w = [w0, w1, w2, w3, w4, w5, w6, w7];

    if BATCH_SIZE >= 4 {
        // Swap bits with index 0-1 and 2-3 mod 4 (0x33 = 0b00110011).
        let (w0, w2) = swap_bits::<2>(w0, w2, 0x33333333);
        let (w1, w3) = swap_bits::<2>(w1, w3, 0x33333333);
        let (w4, w6) = swap_bits::<2>(w4, w6, 0x33333333);
        let (w5, w7) = swap_bits::<2>(w5, w7, 0x33333333);
        batch.w = [w0, w1, w2, w3, w4, w5, w6, w7];

        if BATCH_SIZE >= 8 {
            // Swap bits with index 0-3 and 4-7 mod 8 (0x0f = 0b00001111).
            let (w0, w4) = swap_bits::<4>(w0, w4, 0x0f0f0f0f);
            let (w1, w5) = swap_bits::<4>(w1, w5, 0x0f0f0f0f);
            let (w2, w6) = swap_bits::<4>(w2, w6, 0x0f0f0f0f);
            let (w3, w7) = swap_bits::<4>(w3, w7, 0x0f0f0f0f);
            batch.w = [w0, w1, w2, w3, w4, w5, w6, w7];
        }
    }
}

/// Bitslices up to `BATCH_SIZE` blocks, leaving the rest zero.
#[inline(always)]
#[allow(
    clippy::needless_range_loop,
    reason = "Aeneas translates no loop that writes through an iterator's references"
)]
#[expect(clippy::indexing_slicing, reason = "i < input.len()")]
fn to_batch(input: &[[u8; 16]]) -> Batch {
    assert!(input.len() <= BATCH_SIZE);
    let mut out = EMPTY;
    for i in 0..input.len() {
        out.set(&compact_block(&input[i]), i);
    }
    transpose(&mut out);
    out
}

/// Writes the first `out.len()` blocks of `batch`.
#[inline(always)]
#[allow(
    clippy::needless_range_loop,
    reason = "Aeneas translates no loop that writes through an iterator's references"
)]
#[expect(clippy::indexing_slicing, reason = "i < out.len()")]
fn from_batch(out: &mut [[u8; 16]], batch: &Batch) {
    assert!(out.len() <= BATCH_SIZE);
    let mut copy = *batch;
    transpose(&mut copy);
    for i in 0..out.len() {
        uncompact_block(&mut out[i], &copy.get(i));
    }
}

// AES round steps.

#[inline(always)]
fn add_round_key(batch: &mut Batch, key: &Batch) {
    let [a0, a1, a2, a3, a4, a5, a6, a7] = batch.w;
    let [k0, k1, k2, k3, k4, k5, k6, k7] = key.w;
    batch.w = [
        xor(a0, k0),
        xor(a1, k1),
        xor(a2, k2),
        xor(a3, k3),
        xor(a4, k4),
        xor(a5, k5),
        xor(a6, k6),
        xor(a7, k7),
    ];
}

#[inline(always)]
fn sub_bytes(batch: &mut Batch) {
    // See https://eprint.iacr.org/2009/191.pdf, Appendix C.
    let x0 = batch.w[7];
    let x1 = batch.w[6];
    let x2 = batch.w[5];
    let x3 = batch.w[4];
    let x4 = batch.w[3];
    let x5 = batch.w[2];
    let x6 = batch.w[1];
    let x7 = batch.w[0];

    // Figure 2, the top linear transformation.
    let y14 = xor(x3, x5);
    let y13 = xor(x0, x6);
    let y9 = xor(x0, x3);
    let y8 = xor(x0, x5);
    let t0 = xor(x1, x2);
    let y1 = xor(t0, x7);
    let y4 = xor(y1, x3);
    let y12 = xor(y13, y14);
    let y2 = xor(y1, x0);
    let y5 = xor(y1, x6);
    let y3 = xor(y5, y8);
    let t1 = xor(x4, y12);
    let y15 = xor(t1, x5);
    let y20 = xor(t1, x1);
    let y6 = xor(y15, x7);
    let y10 = xor(y15, t0);
    let y11 = xor(y20, y9);
    let y7 = xor(x7, y11);
    let y17 = xor(y10, y11);
    let y19 = xor(y10, y8);
    let y16 = xor(t0, y11);
    let y21 = xor(y13, y16);
    let y18 = xor(x0, y16);

    // Figure 3, the middle non-linear section.
    let t2 = and(y12, y15);
    let t3 = and(y3, y6);
    let t4 = xor(t3, t2);
    let t5 = and(y4, x7);
    let t6 = xor(t5, t2);
    let t7 = and(y13, y16);
    let t8 = and(y5, y1);
    let t9 = xor(t8, t7);
    let t10 = and(y2, y7);
    let t11 = xor(t10, t7);
    let t12 = and(y9, y11);
    let t13 = and(y14, y17);
    let t14 = xor(t13, t12);
    let t15 = and(y8, y10);
    let t16 = xor(t15, t12);
    let t17 = xor(t4, t14);
    let t18 = xor(t6, t16);
    let t19 = xor(t9, t14);
    let t20 = xor(t11, t16);
    let t21 = xor(t17, y20);
    let t22 = xor(t18, y19);
    let t23 = xor(t19, y21);
    let t24 = xor(t20, y18);
    let t25 = xor(t21, t22);
    let t26 = and(t21, t23);
    let t27 = xor(t24, t26);
    let t28 = and(t25, t27);
    let t29 = xor(t28, t22);
    let t30 = xor(t23, t24);
    let t31 = xor(t22, t26);
    let t32 = and(t31, t30);
    let t33 = xor(t32, t24);
    let t34 = xor(t23, t33);
    let t35 = xor(t27, t33);
    let t36 = and(t24, t35);
    let t37 = xor(t36, t34);
    let t38 = xor(t27, t36);
    let t39 = and(t29, t38);
    let t40 = xor(t25, t39);
    let t41 = xor(t40, t37);
    let t42 = xor(t29, t33);
    let t43 = xor(t29, t40);
    let t44 = xor(t33, t37);
    let t45 = xor(t42, t41);
    let z0 = and(t44, y15);
    let z1 = and(t37, y6);
    let z2 = and(t33, x7);
    let z3 = and(t43, y16);
    let z4 = and(t40, y1);
    let z5 = and(t29, y7);
    let z6 = and(t42, y11);
    let z7 = and(t45, y17);
    let z8 = and(t41, y10);
    let z9 = and(t44, y12);
    let z10 = and(t37, y3);
    let z11 = and(t33, y4);
    let z12 = and(t43, y13);
    let z13 = and(t40, y5);
    let z14 = and(t29, y2);
    let z15 = and(t42, y9);
    let z16 = and(t45, y14);
    let z17 = and(t41, y8);

    // Figure 4, bottom linear transformation.
    let t46 = xor(z15, z16);
    let t47 = xor(z10, z11);
    let t48 = xor(z5, z13);
    let t49 = xor(z9, z10);
    let t50 = xor(z2, z12);
    let t51 = xor(z2, z5);
    let t52 = xor(z7, z8);
    let t53 = xor(z0, z3);
    let t54 = xor(z6, z7);
    let t55 = xor(z16, z17);
    let t56 = xor(z12, t48);
    let t57 = xor(t50, t53);
    let t58 = xor(z4, t46);
    let t59 = xor(z3, t54);
    let t60 = xor(t46, t57);
    let t61 = xor(z14, t57);
    let t62 = xor(t52, t58);
    let t63 = xor(t49, t58);
    let t64 = xor(z4, t59);
    let t65 = xor(t61, t62);
    let t66 = xor(z1, t63);
    let s0 = xor(t59, t63);
    let s6 = xor(t56, not(t62));
    let s7 = xor(t48, not(t60));
    let t67 = xor(t64, t65);
    let s3 = xor(t53, t66);
    let s4 = xor(t51, t66);
    let s5 = xor(t47, t65);
    let s1 = xor(t64, not(s3));
    let s2 = xor(t55, not(t67));

    batch.w = [s7, s6, s5, s4, s3, s2, s1, s0];
}

/// Inverts the affine transform of the S-box, FIPS 197 section 5.1.1 step 2.
#[inline(always)]
fn sub_bytes_inv_affine(batch: &mut Batch) {
    let [a0, a1, a2, a3, a4, a5, a6, a7] = batch.w;

    // Apply the circulant [0 0 1 0 0 1 0 1], the inverse of the circulant
    // [1 0 0 0 1 1 1 1].
    let b0 = xor(a2, xor(a5, a7));
    let b1 = xor(a3, xor(a6, a0));
    let b2 = xor(a4, xor(a7, a1));
    let b3 = xor(a5, xor(a0, a2));
    let b4 = xor(a6, xor(a1, a3));
    let b5 = xor(a7, xor(a2, a4));
    let b6 = xor(a0, xor(a3, a5));
    let b7 = xor(a1, xor(a4, a6));

    // XOR 0x05, the circulant applied to 0x63, which has lower Hamming
    // weight than XORing 0x63 before it.
    batch.w = [not(b0), b1, not(b2), b3, b4, b5, b6, b7];
}

/// The inverse S-box from the forward one, as
/// <https://www.bearssl.org/constanttime.html#aes> describes: the S-box is
/// `S(x) = A(Inv(x))`, so `InvS(x) = Inv(InvA(x)) = InvA(S(InvA(x)))`.
#[inline(always)]
fn inv_sub_bytes(batch: &mut Batch) {
    sub_bytes_inv_affine(batch);
    sub_bytes(batch);
    sub_bytes_inv_affine(batch);
}

/// Rotates the columns in row `r` of each logical byte's square right by
/// `r`.
#[inline(always)]
fn shift_rows_word(w: Word) -> Word {
    let row0 = and(w, ROW0);
    let row1 = and(w, ROW1);
    let row2 = and(w, ROW2);
    let row3 = and(w, ROW3);
    let row1 = or(shift_right::<4>(row1), shift_left::<12>(row1));
    let row2 = or(shift_right::<8>(row2), shift_left::<8>(row2));
    let row3 = or(shift_right::<12>(row3), shift_left::<4>(row3));
    or(or(row0, row1), or(row2, row3))
}

#[inline(always)]
fn shift_rows(batch: &mut Batch) {
    let [a0, a1, a2, a3, a4, a5, a6, a7] = batch.w;
    batch.w = [
        shift_rows_word(a0),
        shift_rows_word(a1),
        shift_rows_word(a2),
        shift_rows_word(a3),
        shift_rows_word(a4),
        shift_rows_word(a5),
        shift_rows_word(a6),
        shift_rows_word(a7),
    ];
}

/// Rotates the columns in row `r` right by `4 - r`.
#[inline(always)]
fn inv_shift_rows_word(w: Word) -> Word {
    let row0 = and(w, ROW0);
    let row1 = and(w, ROW1);
    let row2 = and(w, ROW2);
    let row3 = and(w, ROW3);
    let row1 = or(shift_right::<12>(row1), shift_left::<4>(row1));
    let row2 = or(shift_right::<8>(row2), shift_left::<8>(row2));
    let row3 = or(shift_right::<4>(row3), shift_left::<12>(row3));
    or(or(row0, row1), or(row2, row3))
}

#[inline(always)]
fn inv_shift_rows(batch: &mut Batch) {
    let [a0, a1, a2, a3, a4, a5, a6, a7] = batch.w;
    batch.w = [
        inv_shift_rows_word(a0),
        inv_shift_rows_word(a1),
        inv_shift_rows_word(a2),
        inv_shift_rows_word(a3),
        inv_shift_rows_word(a4),
        inv_shift_rows_word(a5),
        inv_shift_rows_word(a6),
        inv_shift_rows_word(a7),
    ];
}

#[inline(always)]
fn mix_columns(batch: &mut Batch) {
    // See https://eprint.iacr.org/2009/129.pdf, section 4.4 and appendix A.
    let [a0, a1, a2, a3, a4, a5, a6, a7] = batch.w;

    let r0 = rotate_rows_down(a0);
    let a0_r0 = xor(a0, r0);
    let r1 = rotate_rows_down(a1);
    let a1_r1 = xor(a1, r1);
    let r2 = rotate_rows_down(a2);
    let a2_r2 = xor(a2, r2);
    let r3 = rotate_rows_down(a3);
    let a3_r3 = xor(a3, r3);
    let r4 = rotate_rows_down(a4);
    let a4_r4 = xor(a4, r4);
    let r5 = rotate_rows_down(a5);
    let a5_r5 = xor(a5, r5);
    let r6 = rotate_rows_down(a6);
    let a6_r6 = xor(a6, r6);
    let r7 = rotate_rows_down(a7);
    let a7_r7 = xor(a7, r7);

    batch.w = [
        xor(xor(a7_r7, r0), rotate_rows_twice(a0_r0)),
        xor(xor(a0_r0, a7_r7), xor(r1, rotate_rows_twice(a1_r1))),
        xor(xor(a1_r1, r2), rotate_rows_twice(a2_r2)),
        xor(xor(a2_r2, a7_r7), xor(r3, rotate_rows_twice(a3_r3))),
        xor(xor(a3_r3, a7_r7), xor(r4, rotate_rows_twice(a4_r4))),
        xor(xor(a4_r4, r5), rotate_rows_twice(a5_r5)),
        xor(xor(a5_r5, r6), rotate_rows_twice(a6_r6)),
        xor(xor(a6_r6, r7), rotate_rows_twice(a7_r7)),
    ];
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
fn inv_mix_columns(batch: &mut Batch) {
    let [a0, a1, a2, a3, a4, a5, a6, a7] = batch.w;

    // Each byte becomes 05·a_ij ⊕ 04·a_i(j+2) = 04·(a_ij ⊕ a_i(j+2)) ⊕ a_ij,
    // where a_i(j+2) is a rotation of the rows by two, and multiplying by
    // 04 maps bits (b0..b7) to (a6, a6^a7, a0^a7, a1^a6, a2^a6^a7, a3^a7,
    // a4, a5).
    let a0_r0 = xor(a0, rotate_rows_twice(a0));
    let a1_r1 = xor(a1, rotate_rows_twice(a1));
    let a2_r2 = xor(a2, rotate_rows_twice(a2));
    let a3_r3 = xor(a3, rotate_rows_twice(a3));
    let a4_r4 = xor(a4, rotate_rows_twice(a4));
    let a5_r5 = xor(a5, rotate_rows_twice(a5));
    let a6_r6 = xor(a6, rotate_rows_twice(a6));
    let a7_r7 = xor(a7, rotate_rows_twice(a7));

    batch.w = [
        xor(a0, a6_r6),
        xor(a1, xor(a6_r6, a7_r7)),
        xor(a2, xor(a0_r0, a7_r7)),
        xor(a3, xor(a1_r1, a6_r6)),
        xor(xor(a4, a2_r2), xor(a6_r6, a7_r7)),
        xor(a5, xor(a3_r3, a7_r7)),
        xor(a6, a4_r4),
        xor(a7, a5_r5),
    ];

    mix_columns(batch);
}

// Key schedule.

const RCON: [u8; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];

/// Applies the S-box to each byte of a compact block.
#[inline(always)]
fn sub_block(input: &Compact) -> Compact {
    let mut batch = EMPTY;
    batch.set(input, 0);
    transpose(&mut batch);
    sub_bytes(&mut batch);
    transpose(&mut batch);
    batch.get(0)
}

/// XORs each word of `v` into the words after it, as each round key word
/// is the previous one XORed with the word a key length back. This is
/// reordered from the usual formulation to need no masks.
#[inline(always)]
fn propagate(v: Word) -> Word {
    xor(
        xor(v, shift_left::<4>(v)),
        xor(shift_left::<8>(v), shift_left::<12>(v)),
    )
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i in 1..=10, so i - 1 < 10 = RCON.len() and i < 15 = rd_key.len(); j < BLOCK_WORDS"
)]
fn setup_key_128(rd_key: &mut [Compact; 15], input: &[u8; 16]) {
    let mut block = compact_block(input);
    rd_key[0] = block;

    for i in 1..=10 {
        let sub = sub_block(&block);
        for j in 0..BLOCK_WORDS {
            // Incorporate `rcon` and the transformed word into the first word.
            let w = xor(block[j], rcon_slice(RCON[i - 1], j));
            let w = xor(w, shift_right::<12>(rotate_rows_down(sub[j])));
            block[j] = propagate(w);
        }
        rd_key[i] = block;
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    reason = "input is 24 bytes, so split_at(16) leaves 16 and 8; i < 4, so 2 * i + 1 < 10 = RCON.len() and 3 * i + 3 < 15 = rd_key.len(); j < BLOCK_WORDS"
)]
fn setup_key_192(rd_key: &mut [Compact; 15], input: &[u8; 24]) {
    // Each key schedule iteration produces six words, but each block holds
    // four, so this keeps a sliding window of two blocks, filled to 1.5
    // blocks at a time, and loops every three blocks or two iterations. On
    // entry to the loop, `block1` and the first half of `block2` hold the
    // previous iteration; `block1` is written to `rd_key`, but `block2`,
    // incomplete, is not.
    let (lo, hi) = input.split_at(16);
    let mut block1 = compact_block(lo.try_into().unwrap());
    rd_key[0] = block1;
    let mut half_block = [0u8; 16];
    half_block[..8].copy_from_slice(hi);
    let mut block2 = compact_block(&half_block);

    for i in 0..4 {
        let sub = sub_block(&block2);
        for j in 0..BLOCK_WORDS {
            let (b1, b2) = (&mut block1[j], &mut block2[j]);
            // The first two words of the next iteration, which go in the
            // second half of `block2`, from the first two of the previous,
            // in the first half of `block1`. `rcon` goes in here too, since
            // the shifts match.
            *b2 = or(*b2, shift_left::<8>(xor(*b1, rcon_slice(RCON[2 * i], j))));
            // Incorporate the transformed word and propagate. The previous
            // iteration's last word is the second word of `sub`, which goes
            // into the next iteration's first, the third word of `block2`.
            *b2 = xor(*b2, and(shift_left::<4>(rotate_rows_down(sub[j])), COL2));
            *b2 = xor(*b2, and(shift_left::<4>(*b2), COL3));

            // The remaining four words, which fill `block1`, from the
            // previous iteration's words in the second half of `block1` and
            // the first half of `block2`.
            *b1 = or(shift_right::<8>(*b1), shift_left::<8>(*b2));
            // Incorporate the second word, computed above in `block2`, and
            // propagate.
            *b1 = propagate(xor(*b1, shift_right::<12>(*b2)));
        }

        // Two round keys are done, `block2`'s half of them from the
        // previous iteration.
        rd_key[3 * i + 1] = block2;
        rd_key[3 * i + 2] = block1;

        let sub = sub_block(&block1);
        for j in 0..BLOCK_WORDS {
            let (b1, b2) = (&mut block1[j], &mut block2[j]);
            // The first four words of the next iteration in `block2`, from
            // the previous iteration's in the second half of `block2` and the
            // first half of `block1`.
            *b2 = or(shift_right::<8>(*b2), shift_left::<8>(*b1));
            // Incorporate `rcon` and the transformed word, from the previous
            // iteration's last word, the last word of `sub`, and propagate.
            *b2 = xor(*b2, rcon_slice(RCON[2 * i + 1], j));
            *b2 = propagate(xor(*b2, shift_right::<12>(rotate_rows_down(sub[j]))));

            // The last two words, in the first half of `block1`, from the
            // previous iteration's last two, in its second half. Propagate,
            // then mask off the excess.
            *b1 = shift_right::<8>(*b1);
            *b1 = xor(*b1, shift_right::<12>(*b2));
            *b1 = xor(*b1, shift_left::<4>(*b1));
            *b1 = and(*b1, COL01);
        }

        // `block2` is a whole round key; `block1` completes in the next
        // iteration.
        rd_key[3 * i + 3] = block2;

        // Swap the blocks to restore the invariant.
        (block1, block2) = (block2, block1);
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    reason = "input is 32 bytes, so split_at(16) leaves two 16-byte halves; half in 1..8, so half - 1 < 10 = RCON.len() and i = 2 * half <= 14, with i + 1 <= 13 as i = 14 breaks first; j < BLOCK_WORDS"
)]
fn setup_key_256(rd_key: &mut [Compact; 15], input: &[u8; 32]) {
    // Each key schedule iteration produces two round keys.
    let (lo, hi) = input.split_at(16);
    let mut block1 = compact_block(lo.try_into().unwrap());
    rd_key[0] = block1;
    let mut block2 = compact_block(hi.try_into().unwrap());
    rd_key[1] = block2;

    for half in 1..8 {
        let i = 2 * half;
        let sub = sub_block(&block2);
        for j in 0..BLOCK_WORDS {
            // Incorporate `rcon` and the transformed word into the first word.
            let w = xor(block1[j], rcon_slice(RCON[half - 1], j));
            block1[j] = propagate(xor(w, shift_right::<12>(rotate_rows_down(sub[j]))));
        }
        rd_key[i] = block1;

        if i == 14 {
            break;
        }

        let sub = sub_block(&block1);
        for j in 0..BLOCK_WORDS {
            // Incorporate the transformed word into the first word.
            block2[j] = propagate(xor(block2[j], shift_right::<12>(sub[j])));
        }
        rd_key[i + 1] = block2;
    }
}

/// An expanded AES-128, AES-192, or AES-256 key: aws-lc's `AES_KEY`, the
/// compact round keys and the round count, which encryption and decryption
/// share. [`Self::schedule`] bitslices it for use.
#[derive(Clone)]
pub(crate) struct NohwKey {
    rd_key: [Compact; 15],
    rounds: usize,
}

impl NohwKey {
    /// Expands a 16-, 24-, or 32-byte key.
    #[expect(
        clippy::unwrap_used,
        reason = "each arm matched key.len() to its array's length"
    )]
    pub(crate) fn new(key: &[u8]) -> Self {
        let mut rd_key = [[ZERO; BLOCK_WORDS]; 15];
        let rounds = match key.len() {
            16 => {
                setup_key_128(&mut rd_key, key.try_into().unwrap());
                10
            }
            24 => {
                setup_key_192(&mut rd_key, key.try_into().unwrap());
                12
            }
            32 => {
                setup_key_256(&mut rd_key, key.try_into().unwrap());
                14
            }
            _ => unreachable!("callers check the AES key length"),
        };
        Self { rd_key, rounds }
    }

    /// The key's length in bytes, from its 10, 12, or 14 rounds.
    #[cfg(rind_backend = "x86_64")]
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "rounds is 10, 12, or 14, so rounds * 4 - 24 is 16, 24, or 32"
    )]
    pub(crate) fn key_len(&self) -> usize {
        self.rounds * 4 - 24
    }

    /// The bitsliced round keys, aws-lc's `AES_NOHW_SCHEDULE`: `BATCH_SIZE`
    /// copies of each.
    #[allow(
        clippy::needless_range_loop,
        reason = "Aeneas translates no loop that writes through an iterator's references"
    )]
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "rounds <= 14, so r < 15 = keys.len() = rd_key.len()"
    )]
    pub(crate) fn schedule(&self) -> Schedule {
        let mut keys = [EMPTY; 15];
        for r in 0..self.rounds + 1 {
            for i in 0..BATCH_SIZE {
                keys[r].set(&self.rd_key[r], i);
            }
            transpose(&mut keys[r]);
        }
        Schedule {
            keys,
            rounds: self.rounds,
        }
    }
}

/// x86_64's AES for CPUs without SSSE3 bitslices the round keys again each
/// call, as aws-lc does: holding them bitsliced would take 1.9 KiB, which
/// every `AesKey` would then occupy, on every CPU.
#[cfg(rind_backend = "x86_64")]
impl NohwKey {
    /// Encrypts one block.
    ///
    /// Out of line: the bitsliced round keys take a 1.9 KiB frame, which
    /// would otherwise land on every caller of `AesKey`'s.
    #[must_use]
    #[inline(never)]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        self.schedule().encrypt_block(block)
    }

    /// Decrypts one block in place.
    pub(crate) fn decrypt_block(&self, inout: &mut [u8; 16]) {
        self.schedule().decrypt_block(inout)
    }

    /// XORs counter-mode keystream into whole blocks, as [`Schedule::ctr32`].
    pub(crate) fn ctr32(&self, ivec: &[u8; 16], inout: &mut [[u8; 16]]) {
        if !inout.is_empty() {
            self.schedule().ctr32(ivec, inout.as_flattened_mut());
        }
    }

    /// Encrypts whole blocks in place in CBC mode, the first chained from
    /// `iv`.
    pub(crate) fn cbc_encrypt(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        if !blocks.is_empty() {
            self.schedule().cbc_encrypt(iv, blocks);
        }
    }

    /// Decrypts whole blocks in place in CBC mode, the first chained from
    /// `iv`.
    pub(crate) fn cbc_decrypt(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        if !blocks.is_empty() {
            self.schedule().cbc_decrypt(iv, blocks);
        }
    }
}

impl Drop for NohwKey {
    fn drop(&mut self) {
        crate::low::zeroise_value(self);
    }
}

impl crate::low::Zeroable for NohwKey {}

/// Bitsliced round keys, which encrypt and decrypt `BATCH_SIZE` blocks a
/// pass. It does not wipe itself: the key types that hold one do.
#[derive(Clone)]
pub(crate) struct Schedule {
    keys: [Batch; 15],
    rounds: usize,
}

impl crate::low::Zeroable for Schedule {}

impl Schedule {
    /// The key's length in bytes, from its 10, 12, or 14 rounds.
    #[cfg(any(not(rind_backend = "x86_64"), test))]
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "rounds is 10, 12, or 14, so rounds * 4 - 24 is 16, 24, or 32"
    )]
    pub(crate) fn key_len(&self) -> usize {
        self.rounds * 4 - 24
    }

    #[inline(always)]
    #[expect(
        clippy::indexing_slicing,
        reason = "round < rounds <= 14 < 15 = keys.len()"
    )]
    #[allow(
        clippy::needless_range_loop,
        reason = "Aeneas cannot translate the iterator it suggests"
    )]
    fn encrypt_batch(&self, batch: &mut Batch) {
        add_round_key(batch, &self.keys[0]);
        for round in 1..self.rounds {
            sub_bytes(batch);
            shift_rows(batch);
            mix_columns(batch);
            add_round_key(batch, &self.keys[round]);
        }
        sub_bytes(batch);
        shift_rows(batch);
        add_round_key(batch, &self.keys[self.rounds]);
    }

    #[inline(always)]
    #[expect(
        clippy::indexing_slicing,
        clippy::unwrap_used,
        reason = "rounds <= 14 < 15 = keys.len(), so the rounds + 1 >= 11 keys have a first and a last"
    )]
    fn decrypt_batch(&self, batch: &mut Batch) {
        let keys = &self.keys[..=self.rounds];
        let (first, rest) = keys.split_first().unwrap();
        let (last, middle) = rest.split_last().unwrap();
        add_round_key(batch, last);
        inv_shift_rows(batch);
        inv_sub_bytes(batch);
        for round_key in middle.iter().rev() {
            add_round_key(batch, round_key);
            inv_mix_columns(batch);
            inv_shift_rows(batch);
            inv_sub_bytes(batch);
        }
        add_round_key(batch, first);
    }

    /// Encrypts one block.
    #[must_use]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut out = [*block];
        let mut batch = to_batch(&out);
        self.encrypt_batch(&mut batch);
        from_batch(&mut out, &batch);
        out[0]
    }

    /// Decrypts one block in place.
    pub(crate) fn decrypt_block(&self, inout: &mut [u8; 16]) {
        let inout = core::slice::from_mut(inout);
        let mut batch = to_batch(inout);
        self.decrypt_batch(&mut batch);
        from_batch(inout, &batch);
    }

    /// XORs counter-mode keystream into `inout`, whose last block may be
    /// partial.
    ///
    /// The counter blocks are `ivec`, then `ivec` with its last four bytes,
    /// a big-endian counter, incremented with 32-bit wrapping.
    #[allow(
        clippy::needless_range_loop,
        reason = "Aeneas translates no loop that writes through an iterator's references"
    )]
    #[expect(
        clippy::indexing_slicing,
        reason = "n < chunks.len(), and i < 16 * BATCH_SIZE in a whole chunk and i < tail.len() < 16 * BATCH_SIZE in the tail, so i / 16 < BATCH_SIZE = stream.len()"
    )]
    pub(crate) fn ctr32(&self, ivec: &[u8; 16], inout: &mut [u8]) {
        let [.., c0, c1, c2, c3] = *ivec;
        let mut ctr = u32::from_be_bytes([c0, c1, c2, c3]);
        // By index, a whole batch at a time and then the rest: Aeneas
        // translates no loop that writes through an iterator's references.
        let (chunks, tail) = inout.as_chunks_mut::<{ 16 * BATCH_SIZE }>();
        for n in 0..chunks.len() {
            let stream = self.keystream(ivec, ctr, BATCH_SIZE);
            for i in 0..16 * BATCH_SIZE {
                chunks[n][i] ^= stream[i / 16][i % 16];
            }
            ctr = ctr.wrapping_add(BATCH_SIZE as u32);
        }

        if !tail.is_empty() {
            let stream = self.keystream(ivec, ctr, tail.len().div_ceil(16));
            for i in 0..tail.len() {
                tail[i] ^= stream[i / 16][i % 16];
            }
        }
    }

    /// The keystream of the `todo` counter blocks from `ivec` with `ctr` as
    /// its counter, at most `BATCH_SIZE`; the blocks past them are zero.
    #[inline(always)]
    #[allow(
        clippy::needless_range_loop,
        reason = "Aeneas translates no loop that writes through an iterator's references"
    )]
    #[expect(
        clippy::indexing_slicing,
        reason = "i < BATCH_SIZE = ivs.len(), and ctr32 passes todo <= BATCH_SIZE"
    )]
    fn keystream(&self, ivec: &[u8; 16], ctr: u32, todo: usize) -> [[u8; 16]; BATCH_SIZE] {
        let mut ivs = [*ivec; BATCH_SIZE];
        for i in 0..BATCH_SIZE {
            let [c0, c1, c2, c3] = ctr.wrapping_add(i as u32).to_be_bytes();
            ivs[i][12] = c0;
            ivs[i][13] = c1;
            ivs[i][14] = c2;
            ivs[i][15] = c3;
        }

        let mut batch = to_batch(&ivs[..todo]);
        self.encrypt_batch(&mut batch);
        let mut stream = [[0u8; 16]; BATCH_SIZE];
        from_batch(&mut stream[..todo], &batch);
        stream
    }

    /// Encrypts whole blocks in place in CBC mode, the first chained from
    /// `iv`. CBC encryption is serial, so each block takes a batch of its
    /// own.
    #[expect(
        clippy::indexing_slicing,
        reason = "each block is one block, from slice::from_mut"
    )]
    pub(crate) fn cbc_encrypt(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        let mut prev = *iv;
        for block in blocks {
            for (b, p) in block.iter_mut().zip(prev) {
                *b ^= p;
            }
            let block = core::slice::from_mut(block);
            let mut batch = to_batch(block);
            self.encrypt_batch(&mut batch);
            from_batch(block, &batch);
            prev = block[0];
        }
    }

    /// Decrypts whole blocks in place in CBC mode, the first chained from
    /// `iv`.
    #[expect(
        clippy::indexing_slicing,
        reason = "chunks_mut(BATCH_SIZE) gives chunk.len() <= BATCH_SIZE = copy.len()"
    )]
    pub(crate) fn cbc_decrypt(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        let mut prev = *iv;
        for chunk in blocks.chunks_mut(BATCH_SIZE) {
            // Copy the ciphertext, which the next block chains from, before
            // decrypting in place.
            let mut copy = [[0u8; 16]; BATCH_SIZE];
            copy[..chunk.len()].copy_from_slice(chunk);

            let mut batch = to_batch(chunk);
            self.decrypt_batch(&mut batch);
            from_batch(chunk, &batch);

            for (block, ct) in chunk.iter_mut().zip(&copy) {
                for (b, p) in block.iter_mut().zip(prev) {
                    *b ^= p;
                }
                prev = *ct;
            }
        }
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    // vpaes is the arm above this one on x86_64, so the two must agree for
    // every key size: on single blocks, and on CTR runs around the batch
    // size and across the counter's 32-bit wrap.
    #[cfg(rind_backend = "x86_64")]
    #[test]
    fn matches_vpaes() {
        use crate::low::x86_64::cpu::HaveSsse3;
        use crate::low::x86_64::vpaes_x86_64::VpaesKey;

        let Some(token) = HaveSsse3::check() else {
            crate::test::skipped("needs HaveSsse3");
            return;
        };
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        for (key_len, seed) in [16, 24, 32].into_iter().zip(1..) {
            let key = bytes(key_len, seed);
            let nohw = NohwKey::new(&key);
            let vpaes = VpaesKey::new(&key, token);

            let block: [u8; 16] = bytes(16, seed).try_into().unwrap();
            assert_eq!(
                nohw.encrypt_block(&block),
                vpaes.encrypt_block(&block),
                "{key_len}-byte key, one block"
            );

            for counter in [0, u32::MAX - 3] {
                let mut ivec: [u8; 16] = bytes(16, counter).try_into().unwrap();
                ivec[12..].copy_from_slice(&counter.to_be_bytes());
                for blocks in [0, 1, 7, 8, 9, 17] {
                    let input: Vec<[u8; 16]> = bytes(16 * blocks, seed).as_chunks().0.to_vec();
                    let mut want = input.clone();
                    vpaes.ctr32(&ivec, &mut want);
                    let mut got = input;
                    nohw.ctr32(&ivec, &mut got);
                    assert_eq!(
                        got, want,
                        "{key_len}-byte key, counter {counter}, {blocks} blocks"
                    );
                }
            }
        }
    }

    // Every word configuration, SSE2's and NEON's eight blocks, 64-bit words' four, and
    // 32-bit words' two, must give these outputs, so each target's run of
    // this test checks its configuration against the others': CTR for
    // every key size from counters whose 32-bit wrap lands at each block of
    // a pass, over lengths around each batch size with partial final
    // blocks, and CBC both ways around them. The digest is FNV-1a's, over
    // the outputs in order.
    #[test]
    fn configurations_agree() {
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        let mut digest = 0xcbf29ce484222325u64;
        let mut fold = |out: &[u8]| {
            for b in out {
                digest = (digest ^ u64::from(*b)).wrapping_mul(0x100000001b3);
            }
        };
        for (key_len, seed) in [16, 24, 32].into_iter().zip(1..) {
            let schedule = NohwKey::new(&bytes(key_len, seed)).schedule();
            let iv: [u8; 16] = bytes(16, seed + 7).try_into().unwrap();
            for counter in (0..=8).map(|k| u32::MAX - k).chain([0]) {
                let mut ivec = iv;
                ivec[12..].copy_from_slice(&counter.to_be_bytes());
                for len in [
                    0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 143, 255, 256, 257,
                    1200,
                ] {
                    let mut buf = bytes(len, seed + len as u32);
                    schedule.ctr32(&ivec, &mut buf);
                    fold(&buf);
                }
            }
            for blocks in [0, 1, 2, 3, 4, 5, 7, 8, 9, 16, 17, 75] {
                let mut buf: Vec<[u8; 16]> = bytes(16 * blocks, seed).as_chunks().0.to_vec();
                schedule.cbc_encrypt(&iv, &mut buf);
                fold(buf.as_flattened());
                schedule.cbc_decrypt(&iv, &mut buf);
                fold(buf.as_flattened());
                buf.iter_mut().for_each(|b| b[0] ^= 0x5a);
                schedule.cbc_decrypt(&iv, &mut buf);
                fold(buf.as_flattened());
            }
        }
        assert_eq!(digest, 0xaf710d0533059451, "{digest:#018x}");
    }

    // FIPS-197 Appendix C.1 to C.3, which hold the circuit to AES itself
    // rather than to another implementation, and decryption inverts them.
    #[test]
    fn fips197() {
        let plaintext = 0x00112233_44556677_8899aabb_ccddeeffu128.to_be_bytes();
        for (key, ciphertext) in [
            (
                &(0..16).collect::<Vec<u8>>(),
                0x69c4e0d8_6a7b0430_d8cdb780_70b4c55au128,
            ),
            (
                &(0..24).collect::<Vec<u8>>(),
                0xdda97ca4_864cdfe0_6eaf70a0_ec0d7191u128,
            ),
            (
                &(0..32).collect::<Vec<u8>>(),
                0x8ea2b7ca_516745bf_eafc4990_4b496089u128,
            ),
        ] {
            let schedule = NohwKey::new(key).schedule();
            assert_eq!(schedule.key_len(), key.len());
            let mut block = schedule.encrypt_block(&plaintext);
            assert_eq!(block, ciphertext.to_be_bytes(), "{}-byte key", key.len());
            schedule.decrypt_block(&mut block);
            assert_eq!(block, plaintext, "{}-byte key", key.len());
        }
    }

    // Counter mode and CBC against the single-block cipher, around the batch
    // size, with partial final blocks, and across the counter's 32-bit wrap,
    // which lands mid-batch and then wraps the batch counter too.
    #[test]
    fn modes_match_blocks() {
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        let add = |ivec: &[u8; 16], n: u32| {
            let mut out = *ivec;
            let ctr = u32::from_be_bytes(ivec[12..].try_into().unwrap()).wrapping_add(n);
            out[12..].copy_from_slice(&ctr.to_be_bytes());
            out
        };
        for (key_len, seed) in [16, 24, 32].into_iter().zip(1..) {
            let schedule = NohwKey::new(&bytes(key_len, seed)).schedule();
            let iv: [u8; 16] = bytes(16, seed + 7).try_into().unwrap();
            for counter in [0, u32::MAX - 3] {
                let mut ivec = iv;
                ivec[12..].copy_from_slice(&counter.to_be_bytes());
                for len in [
                    0,
                    1,
                    15,
                    16,
                    17,
                    16 * BATCH_SIZE - 1,
                    16 * BATCH_SIZE + 1,
                    300,
                ] {
                    let input = bytes(len, seed);
                    let mut want = input.clone();
                    for (i, chunk) in (0..).zip(want.chunks_mut(16)) {
                        let ks = schedule.encrypt_block(&add(&ivec, i));
                        chunk.iter_mut().zip(ks).for_each(|(b, k)| *b ^= k);
                    }
                    let mut got = input;
                    schedule.ctr32(&ivec, &mut got);
                    assert_eq!(
                        got, want,
                        "{key_len}-byte key, counter {counter}, {len} bytes"
                    );
                }
            }

            for blocks in [0, 1, BATCH_SIZE - 1, BATCH_SIZE, BATCH_SIZE + 1, 17] {
                let pt: Vec<[u8; 16]> = bytes(16 * blocks, seed).as_chunks().0.to_vec();
                let mut ct = pt.clone();
                schedule.cbc_encrypt(&iv, &mut ct);
                let mut prev = iv;
                for (c, p) in ct.iter().zip(&pt) {
                    let mut x = *p;
                    x.iter_mut().zip(prev).for_each(|(b, v)| *b ^= v);
                    assert_eq!(*c, schedule.encrypt_block(&x), "{key_len}-byte key");
                    prev = *c;
                }
                schedule.cbc_decrypt(&iv, &mut ct);
                assert_eq!(ct, pt, "{key_len}-byte key, {blocks} blocks");
            }
        }
    }
}
