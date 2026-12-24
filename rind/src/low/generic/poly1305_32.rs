// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Poly1305 in five 26-bit limbs held in `u32`s, for the portable backend on
//! the 32-bit cores build.rs selects it for (`rind_poly1305_32`), and for
//! `aead::Sealer` on other 32-bit targets without NEON. Each limb
//! product is one 32x32->64-bit multiply, which a 32-bit core does in one or
//! two instructions (`mull` and `muluh` on Xtensa), where HACL*'s 26-bit
//! limbs, which `portable::mac_poly1305` keeps in `u64`s, take 64-bit
//! multiplies and adds a 32-bit compiler cannot always narrow.
//!
//! The radix and the carry chain are Andrew Moon's poly1305-donna-32 (public
//! domain or MIT). proofs/Rind/Mcu/Poly1305Stream.lean proves the Xtensa
//! path against RFC 8439, including split products and both block loads.
//! Tests cover RFC 8439's and aws-lc's vectors, every carry out of the final
//! reduction, and agreement with HACL*'s verified Poly1305 and Graviola's
//! 64-bit one over random keys, messages and splits.
//!
//! It adds, multiplies, shifts and masks, and branches on no secret: the final
//! choice between `h` and `h - p` is a mask. Its time depends on no secret on
//! a core whose 32x32->64-bit multiply takes the same time for every operand,
//! which the ESP32-S3's is assumed to, since nobody documents its timing
//! (docs/platforms.md). Where that multiply ends early, is missing, or is
//! a library call, `rind_mul16` (see build.rs) builds each limb product from
//! 16-bit halves (`generic::mul16`): a 32-bit `mul` on the Cortex-M0, the same
//! `mul` with bit 31 set on ARMv4T and ARMv5TE so the early-out takes its long
//! path.
//! Those cores keep HACL*'s until a board times this one faster there, so
//! only `admin/ct-vartime` builds that path today. MIPS and 32-bit PowerPC
//! are not in that list: this widening multiply is what they would run, and
//! it can finish early (docs/platforms.md).
//!
//! Xtensa sums in `u32` halves (`reduce_split`, `add_s_split`), since LLVM
//! adds two `u64`s there with a branch on the carry (UPSTREAM.md, "The esp
//! LLVM adds two `u64`s on Xtensa with a branch on the carry"), which
//! `admin/esp32s3-poly1305` checks for. Every other target sums
//! in `u64`s (`reduce_wide`, `add_s_wide`); host tests run both and check that
//! they agree.

use super::blockwise::Blockwise;
use super::hide::hide;
use crate::low::{Zeroable, ct, zeroise_value};

/// The low 26 bits.
const MASK: u32 = 0x3ff_ffff;

pub(crate) struct Poly1305 {
    /// The accumulator, 130 bits and a few more in five 26-bit limbs, least
    /// significant first.
    h: [u32; 5],

    /// The clamped first half of the key, in five 26-bit limbs.
    r: [u32; 5],

    /// The second half of the key, added to the result, in four 32-bit words.
    s: [u32; 4],

    /// Unprocessed input.
    bw: Blockwise<16>,
}

impl Poly1305 {
    pub(crate) fn new(key: &[u8; 32]) -> Self {
        let mut r = [0u8; 16];
        r.copy_from_slice(&key[..16]);
        let mut s = [0u8; 16];
        s.copy_from_slice(&key[16..]);
        // Clamp r by ANDing it with 0x0ffffffc0ffffffc0ffffffc0fffffff (RFC
        // 8439 section 2.5.1), limb by limb: so r[0], r[1], r[2] and r[3]
        // < 2^26, and r[4] < 2^20.
        let [r0, r1, r2, r3, r4] = limbs(le_words(r));
        let r = [
            r0 & 0x3ff_ffff,
            r1 & 0x3ff_ff03,
            r2 & 0x3ff_c0ff,
            r3 & 0x3f0_3fff,
            r4 & 0x00f_ffff,
        ];
        Self {
            h: [0; 5],
            r,
            s: le_words(s),
            bw: Blockwise::new(),
        }
    }

    pub(crate) fn add_bytes(&mut self, bytes: &[u8]) {
        let bytes = self.bw.add_leading(bytes);

        if let Some(block) = self.bw.take() {
            self.blocks(&[block], 1 << 24);
        }

        let (full_blocks, remainder) = bytes.as_chunks::<16>();
        self.blocks(full_blocks, 1 << 24);

        self.bw.add_trailing(remainder);
    }

    /// The tag: the padded last block, then `tag`.
    #[inline(never)]
    #[expect(
        clippy::indexing_slicing,
        reason = "Blockwise<16> leaves fewer than 16 bytes, so tail.len() < 16"
    )]
    pub(crate) fn finish(mut self) -> [u8; 16] {
        // The short last block's 1 goes after its bytes, not at bit 128.
        if let Some(tail) = self.bw.peek_remaining() {
            let mut block = [0u8; 16];
            block[..tail.len()].copy_from_slice(tail);
            block[tail.len()] = 0x01;
            self.blocks(&[block], 0);
        }
        tag(&self.h, &self.s)
    }

    /// h = (h + block) * r for each block, where `hibit` is 2^24 in the top
    /// limb, the 2^128 RFC 8439 sets above a whole block, or 0 for a padded
    /// last block, which carries its own 1.
    ///
    /// On Xtensa, which has no misaligned load, blocks that start on a word
    /// load as words; others, and every block elsewhere, byte by byte. Where
    /// they start is public. Only Xtensa tests it: RISC-V keeps the byte
    /// loads its secret-branch proof in `admin/ct-vartime` checks; host tests
    /// run both loads.
    ///
    /// Never inlined, so `admin/ct-vartime` finds it by name, as it finds
    /// `finish`, and checks that with `rind_mul16` it holds no variable-time
    /// multiply. It runs once per update, over every block of it.
    #[inline(never)]
    fn blocks(&mut self, blocks: &[[u8; 16]], hibit: u32) {
        let mut st = Blocks::new(self, hibit);
        #[cfg(any(rind_poly1305_split, test))]
        let words = words::aligned(blocks.as_flattened());
        #[cfg(not(any(rind_poly1305_split, test)))]
        let words: Option<&[u32]> = None;
        if let Some(words) = words {
            for &block in words.as_chunks::<4>().0 {
                #[cfg(target_endian = "big")]
                let block = block.map(u32::from_le);
                st.block(block);
            }
        } else {
            for b in blocks {
                st.block(le_words(*b));
            }
        }
        self.h = st.h;
    }
}

/// `Poly1305::blocks`' working state, kept in registers across its loop.
struct Blocks {
    h: [u32; 5],
    r: [u32; 5],
    /// 5 * r[1..], for the products at or above 2^130.
    s: [u32; 4],
    hibit: u32,
}

impl Blocks {
    #[inline(always)]
    fn new(p: &Poly1305, hibit: u32) -> Self {
        let [_, r1, r2, r3, r4] = p.r;
        // 2^130 = 5 (mod p), so a product's part at or above 2^130 folds
        // back in multiplied by 5: s1..s4 < 5 * 2^26 < 2^29.
        Self {
            h: p.h,
            r: p.r,
            s: [times5(r1), times5(r2), times5(r3), times5(r4)],
            hibit,
        }
    }

    /// h = (h + m) * r for the block `m`, as four little-endian words.
    #[inline(always)]
    fn block(&mut self, m: [u32; 4]) {
        let [mut h0, mut h1, mut h2, mut h3, mut h4] = self.h;

        // On entry, h0, h2, h3 and h4 < 2^26 and h1 < 2^26 + 2^6 (from
        // the last block's carries, or 0), and each limb of the block is
        // under 2^26, or 2^25 for the top one, so each sum is under 2^27
        // but h1, which is under 2^27 + 2^6.
        // A debug build's overflow checks would branch on the secret, as
        // these assertions would without declassifying, hence wrapping
        // arithmetic, here and below.
        let [m0, m1, m2, m3, m4] = limbs(m);
        h0 = h0.wrapping_add(m0);
        h1 = h1.wrapping_add(m1);
        h2 = h2.wrapping_add(m2);
        h3 = h3.wrapping_add(m3);
        h4 = h4.wrapping_add(m4 | self.hibit);
        debug_assert!(ct::into_public(h0 | h2 | h3 | h4) < 1 << 27);
        debug_assert!(ct::into_public(h1) < (1 << 27) + (1 << 6));

        // The product, folded and carried; see `reduce`.
        [h0, h1, h2, h3, h4] = reduce([h0, h1, h2, h3, h4], self.r, self.s);

        self.h = [h0, h1, h2, h3, h4];
    }
}

/// `h` fully reduced mod p, plus `s` mod 2^128, as the tag's bytes. Apart
/// from `finish`, whose only branch is on the public length of the last
/// block, and never inlined, so `admin/ct-vartime` and
/// `admin/esp32s3-poly1305` find it by name: it holds no branch at all, and
/// its only product is five times a carry, not a widening multiply.
#[inline(never)]
fn tag(h: &[u32; 5], s: &[u32; 4]) -> [u8; 16] {
    let [mut h0, mut h1, mut h2, mut h3, mut h4] = *h;

    // Carry fully: each limb below 2^26, and h4's carry folded into h0
    // as 5, since 2^130 = 5 (mod p), as poly1305-donna-32 does. One pass
    // is enough. `blocks` leaves h0, h2, h3 and h4 under 2^26 and h1
    // under 2^26 + 2^6, so h1's carry is 0 or 1, and h4 carries only if
    // h1 did, leaving h1 under 2^6. h0 then exceeds 2^26 - 1 only by
    // that carry's 5, so its carry is 0 or 1, and 1 only when h1 is
    // under 2^6, so adding it leaves h1 under 2^26. `finish_carries_far`
    // takes every carry here.
    let mut c;
    c = h1 >> 26;
    h1 &= MASK;
    h2 = h2.wrapping_add(c);
    c = h2 >> 26;
    h2 &= MASK;
    h3 = h3.wrapping_add(c);
    c = h3 >> 26;
    h3 &= MASK;
    h4 = h4.wrapping_add(c);
    c = h4 >> 26;
    h4 &= MASK;
    h0 = h0.wrapping_add(times5(c));
    c = h0 >> 26;
    h0 &= MASK;
    h1 = h1.wrapping_add(c);
    debug_assert!(ct::into_public(h0 | h1 | h2 | h3 | h4) < 1 << 26);

    // g = h + 5 - 2^130, which is h - p, and is not negative exactly
    // when h >= p. Its sign is the top bit of g4, so the mask picks g
    // then and h otherwise. `hide` keeps the compiler from turning that
    // select into a branch on h, which RISC-V, with no cmov, would emit.
    let mut g0 = h0.wrapping_add(5);
    c = g0 >> 26;
    g0 &= MASK;
    let mut g1 = h1.wrapping_add(c);
    c = g1 >> 26;
    g1 &= MASK;
    let mut g2 = h2.wrapping_add(c);
    c = g2 >> 26;
    g2 &= MASK;
    let mut g3 = h3.wrapping_add(c);
    c = g3 >> 26;
    g3 &= MASK;
    let g4 = h4.wrapping_add(c).wrapping_sub(1 << 26);

    let use_g = hide((g4 >> 31).wrapping_sub(1));
    let use_h = !use_g;
    h0 = (h0 & use_h) | (g0 & use_g);
    h1 = (h1 & use_h) | (g1 & use_g);
    h2 = (h2 & use_h) | (g2 & use_g);
    h3 = (h3 & use_h) | (g3 & use_g);
    h4 = (h4 & use_h) | (g4 & use_g);

    // Repack the low 128 bits into 32-bit words, and add s mod 2^128.
    let words = [
        h0 | (h1 << 26),
        (h1 >> 6) | (h2 << 20),
        (h2 >> 12) | (h3 << 14),
        (h3 >> 18) | (h4 << 8),
    ];
    add_s(words, *s)
}

/// `words` plus `s` mod 2^128, as the tag's bytes. Xtensa takes `add_s_split`,
/// and every other target `add_s_wide`; host tests take `add_s_wide`, or the
/// split form when they force it. The two agree on every input, which a test
/// checks.
#[inline(always)]
fn add_s(words: [u32; 4], s: [u32; 4]) -> [u8; 16] {
    #[cfg(rind_poly1305_split)]
    return add_s_split(words, s);
    #[cfg(all(not(rind_poly1305_split), not(test)))]
    return add_s_wide(words, s);
    #[cfg(all(not(rind_poly1305_split), test))]
    return if tests::FORCE_SPLIT.with(|f| f.get()) {
        add_s_split(words, s)
    } else {
        add_s_wide(words, s)
    };
}

/// The sum with a `u64` carry, the plain form `add_s_split` is checked against.
#[cfg(any(not(rind_poly1305_split), test))]
#[inline(always)]
fn add_s_wide(words: [u32; 4], s: [u32; 4]) -> [u8; 16] {
    let mut tag = [0u8; 16];
    let mut carry = 0u64;
    for ((out, word), s) in tag.as_chunks_mut::<4>().0.iter_mut().zip(words).zip(s) {
        let sum = u64::from(word)
            .wrapping_add(u64::from(s))
            .wrapping_add(carry);
        *out = (sum as u32).to_le_bytes();
        carry = sum >> 32;
    }
    tag
}

/// The sum in 16-bit halves, so the carry is a shift of a `u32` sum: a `u64`
/// add is a branch on its carry on Xtensa.
#[cfg(any(rind_poly1305_split, test))]
#[inline(always)]
fn add_s_split([w0, w1, w2, w3]: [u32; 4], [s0, s1, s2, s3]: [u32; 4]) -> [u8; 16] {
    // Written out for each word, as a loop at opt-level s is a call to the
    // iterator and a branch per word.
    let ([t0, t1, t2, t3], c) = add(w0, s0, 0);
    let ([t4, t5, t6, t7], c) = add(w1, s1, c);
    let ([t8, t9, t10, t11], c) = add(w2, s2, c);
    let ([t12, t13, t14, t15], _) = add(w3, s3, c);
    [
        t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15,
    ]
}

/// `word + s + carry` mod 2^32, as bytes, and its carry out. A closure would
/// be a call at opt-level z.
#[cfg(any(rind_poly1305_split, test))]
#[inline(always)]
fn add(word: u32, s: u32, carry: u32) -> ([u8; 4], u32) {
    let lo = (word & 0xffff).wrapping_add(s & 0xffff).wrapping_add(carry);
    let hi = (word >> 16).wrapping_add(s >> 16).wrapping_add(lo >> 16);
    (((lo & 0xffff) | (hi << 16)).to_le_bytes(), hi >> 16)
}

/// h * r partially reduced: the limbs of `h` times `r`, with the products at
/// or above 2^130 folded back through `s` = 5 * r[1..], then carried so each
/// limb is under 2^26 but the second, which is under 2^26 + 2^6. Xtensa takes
/// `reduce_split`, and every other target `reduce_wide`; host tests take
/// `reduce_wide`, or the split form when they force it. The two agree on every
/// input within the bounds in `Blocks::block`, which a test checks.
#[inline(always)]
fn reduce(h: [u32; 5], r: [u32; 5], s: [u32; 4]) -> [u32; 5] {
    #[cfg(rind_poly1305_split)]
    return reduce_split(h, r, s);
    #[cfg(all(not(rind_poly1305_split), not(test)))]
    return reduce_wide(h, r, s);
    // A test can force the split form on the host, so the RFC 8439, aws-lc and
    // HACL* tests run it end to end.
    #[cfg(all(not(rind_poly1305_split), test))]
    return if tests::FORCE_SPLIT.with(|f| f.get()) {
        reduce_split(h, r, s)
    } else {
        reduce_wide(h, r, s)
    };
}

/// `reduce` over 64-bit sums: five 26-bit products' sums in `u64`s, then
/// the carry chain.
#[cfg(any(not(rind_poly1305_split), test))]
#[inline(always)]
fn reduce_wide(
    [mut h0, mut h1, mut h2, mut h3, mut h4]: [u32; 5],
    r: [u32; 5],
    s: [u32; 4],
) -> [u32; 5] {
    let [r0, r1, r2, r3, r4] = r;
    let [s1, s2, s3, s4] = s;
    // Schoolbook multiplication, with the products at or above 2^130
    // folded back through s. Each product is under
    // (2^27 + 2^6) * 5 * 2^26, so each sum of five is under 2^58. Each is
    // `mul`, four 16-bit halves under `rind_mul16`.
    let h = [h0, h1, h2, h3, h4];
    let d0 = dot(h, [r0, s4, s3, s2, s1]);
    let d1 = dot(h, [r1, r0, s4, s3, s2]);
    let d2 = dot(h, [r2, r1, r0, s4, s3]);
    let d3 = dot(h, [r3, r2, r1, r0, s4]);
    let d4 = dot(h, [r4, r3, r2, r1, r0]);

    // Partially reduce: carry each limb into the next. Each carry is
    // the sum shifted down 26 bits, plus the carry before, so under
    // 2^32. d4 holds no product with s, so with d3's carry it is under
    // 2^27 * (2^20 + 4 * 2^26) + 2^32, its carry under 2^29 + 2^22, and
    // h0, under 2^26, plus 5 times that carry is under 2^32.
    let mut c;
    c = (d0 >> 26) as u32;
    h0 = d0 as u32 & MASK;
    let d1 = d1.wrapping_add(u64::from(c));
    c = (d1 >> 26) as u32;
    h1 = d1 as u32 & MASK;
    let d2 = d2.wrapping_add(u64::from(c));
    c = (d2 >> 26) as u32;
    h2 = d2 as u32 & MASK;
    let d3 = d3.wrapping_add(u64::from(c));
    c = (d3 >> 26) as u32;
    h3 = d3 as u32 & MASK;
    let d4 = d4.wrapping_add(u64::from(c));
    c = (d4 >> 26) as u32;
    h4 = d4 as u32 & MASK;
    h0 = h0.wrapping_add(times5(c));
    c = h0 >> 26;
    h0 &= MASK;
    h1 = h1.wrapping_add(c);
    [h0, h1, h2, h3, h4]
}

/// `reduce` with every sum in `u32`s, for Xtensa, where LLVM adds two `u64`s
/// as an `add` and a conditional branch on the carry: a branch on secret
/// data, and a taken one costs cycles. Nothing here is wider than 32 bits
/// but the multiplies, `mull` and `muluh`.
///
/// Each product `h * r`, with `h` under 2^28 and `r` or `s` under 5 * 2^26 (about 2^28.3), is split at bit 28 into
/// `lo = h * r mod 2^28` and `hi = h * r >> 28`, from `h << 4` times `r`:
/// its low word is `16 * lo` and its high word is `hi`. A limb's sum is then
/// `a + 2^28 * b`, `a` the five `lo`s (under 5 * 2^28) and `b` the five `hi`s,
/// each in a `u32`. Its carry into the next limb is `(a >> 26) + 4 * b`, which
/// is under 2^32: `h` is under 2^27 + 2^6 and `r` and `s` under 5 * 2^26, so a
/// `hi` is under (2^27 + 2^6) * 5 * 2^26 / 2^28 < 1.7 * 10^8, `b` under
/// 8.4 * 10^8 and `4 * b` under 3.4 * 10^9. The carry in is split at bit 26
/// so its low part adds to `a` without overflow. Every limb and carry equals
/// `reduce_wide`'s.
#[cfg(any(rind_poly1305_split, test))]
#[inline(always)]
fn reduce_split(h: [u32; 5], r: [u32; 5], s: [u32; 4]) -> [u32; 5] {
    let [r0, r1, r2, r3, r4] = r;
    let [s1, s2, s3, s4] = s;
    let [h0, h1, h2, h3, h4] = h;
    let h = [h0 << 4, h1 << 4, h2 << 4, h3 << 4, h4 << 4];
    // Written out, with no loop or array map, which opt-level s and z leave
    // as calls and branches.
    let (a0, b0) = split(h, [r0, s4, s3, s2, s1]);
    let (a1, b1) = split(h, [r1, r0, s4, s3, s2]);
    let (a2, b2) = split(h, [r2, r1, r0, s4, s3]);
    let (a3, b3) = split(h, [r3, r2, r1, r0, s4]);
    let (a4, b4) = split(h, [r4, r3, r2, r1, r0]);
    let (o0, c) = carry(a0, b0, 0);
    let (o1, c) = carry(a1, b1, c);
    let (o2, c) = carry(a2, b2, c);
    let (o3, c) = carry(a3, b3, c);
    let (o4, c) = carry(a4, b4, c);
    // h4's carry folds into h0 as 5, as 2^130 = 5 (mod p); h0 is under 2^26
    // and 5 * c under 2^32.
    let o0 = o0.wrapping_add(times5(c));
    [o0 & MASK, o1.wrapping_add(o0 >> 26), o2, o3, o4]
}

/// A limb of `a + 2^28 * b` plus the carry in `c`, and its carry out: see
/// `reduce_split`.
#[cfg(any(rind_poly1305_split, test))]
#[inline(always)]
fn carry(a: u32, b: u32, c: u32) -> (u32, u32) {
    let t = a.wrapping_add(c & MASK);
    (
        t & MASK,
        (t >> 26).wrapping_add(c >> 26).wrapping_add(b << 2),
    )
}

/// The sums of the low 28 bits of `h[i] * t[i] / 16` and of their high words,
/// `h` already shifted up four bits, for `reduce_split`.
#[cfg(any(rind_poly1305_split, test))]
#[inline(always)]
fn split([h0, h1, h2, h3, h4]: [u32; 5], [t0, t1, t2, t3, t4]: [u32; 5]) -> (u32, u32) {
    let a = mullo(h0, t0)
        .wrapping_add(mullo(h1, t1))
        .wrapping_add(mullo(h2, t2))
        .wrapping_add(mullo(h3, t3))
        .wrapping_add(mullo(h4, t4));
    let b = mulhi(h0, t0)
        .wrapping_add(mulhi(h1, t1))
        .wrapping_add(mulhi(h2, t2))
        .wrapping_add(mulhi(h3, t3))
        .wrapping_add(mulhi(h4, t4));
    (a, b)
}

/// The low word of `a * b` shifted down four bits, `mull` on Xtensa.
#[cfg(any(rind_poly1305_split, test))]
#[inline(always)]
fn mullo(a: u32, b: u32) -> u32 {
    a.wrapping_mul(b) >> 4
}

/// The high word of `a * b`, `muluh` on Xtensa.
#[cfg(any(rind_poly1305_split, test))]
#[inline(always)]
fn mulhi(a: u32, b: u32) -> u32 {
    (u64::from(a).wrapping_mul(u64::from(b)) >> 32) as u32
}

/// The sum of the 64-bit products of `a`'s and `b`'s limbs, pairwise, each
/// one [`mul`].
#[cfg(any(not(rind_poly1305_split), test))]
#[inline(always)]
fn dot(a: [u32; 5], b: [u32; 5]) -> u64 {
    mul(a[0], b[0])
        .wrapping_add(mul(a[1], b[1]))
        .wrapping_add(mul(a[2], b[2]))
        .wrapping_add(mul(a[3], b[3]))
        .wrapping_add(mul(a[4], b[4]))
}

/// The 64-bit product of two 32-bit limbs: one `mull`/`muluh` pair on
/// Xtensa, one `umull` on a Cortex-M4 or 32-bit ARM application core.
///
/// On `powerpc-unknown-linux-gnu` this lowers to `mulhwu` and `mullw`, and a
/// 16-bit half lowers to `mullw` after the top half is cleared. `rind_mul16`
/// is not set there: that `mullw` is the instruction that finishes early, and
/// a sequence that holds the early exit off was not checked. 32-bit `mips`
/// is the same choice. Rust 1.98.1 ships no prebuilt MIPS standard library,
/// so that codegen was not checked. See docs/platforms.md.
// Xtensa's `reduce_split` multiplies directly, so it has no use for this.
#[cfg(all(not(rind_mul16), any(not(rind_poly1305_split), test)))]
#[inline(always)]
fn mul(a: u32, b: u32) -> u64 {
    u64::from(a).wrapping_mul(u64::from(b))
}

// Where the 32x32->64-bit multiply ends early, is missing, or is a library
// call, four 16-bit halves.
#[cfg(rind_mul16)]
use super::mul16::mul16 as mul;

/// `5 * x`. A core whose 32-bit `mul` takes the same time for every operand
/// keeps that multiply. Where it ends early, two hidden adds stand in, and
/// the two barriers are separate so the compiler cannot turn them back into
/// `mul`.
#[inline(always)]
fn times5(x: u32) -> u32 {
    #[cfg(rind_mul16_top)]
    {
        let y = hide(x);
        y.wrapping_add(hide(x << 2))
    }
    #[cfg(not(rind_mul16_top))]
    {
        x.wrapping_mul(5)
    }
}

/// 16 bytes as four little-endian words.
#[inline(always)]
fn le_words(bytes: [u8; 16]) -> [u32; 4] {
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
    ] = bytes;
    [
        u32::from_le_bytes([b0, b1, b2, b3]),
        u32::from_le_bytes([b4, b5, b6, b7]),
        u32::from_le_bytes([b8, b9, b10, b11]),
        u32::from_le_bytes([b12, b13, b14, b15]),
    ]
}

/// 128 bits, as four little-endian words, in five 26-bit limbs, the top one
/// 24 bits.
#[inline(always)]
fn limbs([w0, w1, w2, w3]: [u32; 4]) -> [u32; 5] {
    [
        w0 & MASK,
        ((w0 >> 26) | (w1 << 6)) & MASK,
        ((w1 >> 20) | (w2 << 12)) & MASK,
        ((w2 >> 14) | (w3 << 18)) & MASK,
        w3 >> 8,
    ]
}

impl Drop for Poly1305 {
    fn drop(&mut self) {
        // The clamped `r` and the pad `s` are the key, `h` is a function of
        // it and the message, and `bw` holds message bytes: one wipe of the
        // whole value, as AGENTS.md has a key type do.
        zeroise_value(self);
    }
}

// SAFETY: integers only.
unsafe impl Zeroable for Poly1305 {}

// The word load's `unsafe` lives apart, as this file's `debug_assert!`s keep
// it from sharing a file with any (`low::tests::no_debug_assert_beside_unsafe`).
#[cfg(any(rind_poly1305_split, test))]
#[path = "poly1305_32_words.rs"]
mod words;

// Apart from `tests`, which has no `unsafe`: this file's `debug_assert!`s keep
// it from sharing a file with any (`low::tests::no_debug_assert_beside_unsafe`).
#[cfg(test)]
#[path = "poly1305_32_zeroing.rs"]
mod zeroing;

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use core::cell::Cell;

    use super::*;
    #[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
    use crate::low::portable::poly1305::Hacl;
    use crate::test::file_test;

    thread_local! {
        /// Makes `reduce` and `add_s` take their split forms, as Xtensa does.
        pub(super) static FORCE_SPLIT: Cell<bool> = const { Cell::new(false) };
    }

    // Every test below that checks a tag, with `reduce_split` and
    // `add_s_split` doing the arithmetic, as they do on Xtensa.
    #[test]
    fn through_split() {
        FORCE_SPLIT.with(|f| f.set(true));
        aws_lc();
        rfc8439();
        finish_carries_far();
        split_updates();
        matches_hacl_and_generic();
        FORCE_SPLIT.with(|f| f.set(false));
    }

    // aws-lc's vectors, of every length and carry.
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

    // RFC 8439 section 2.5.2, and appendix A.3's vectors #5 to #11, which
    // reach the final reduction's edges: an accumulator at or just past p,
    // s carrying out of the top word, and carries across every limb.
    #[test]
    fn rfc8439() {
        let mut key = [0u8; 32];
        hex_into(
            "85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b",
            &mut key,
        );
        let mut p = Poly1305::new(&key);
        p.add_bytes(b"Cryptographic Forum Research Group");
        assert_eq!(p.finish(), hex16("a8061dc1305136c6c22b8baf0c0127a9"));

        let one = |r: &str, s: &str, msg: &str, tag: &str| {
            let mut key = [0u8; 32];
            hex_into(r, &mut key[..16]);
            hex_into(s, &mut key[16..]);
            let msg = hex(msg);
            let mut p = Poly1305::new(&key);
            p.add_bytes(&msg);
            assert_eq!(p.finish(), hex16(tag), "{r} {s} {msg:02x?}");
        };
        let zero = "00000000000000000000000000000000";
        let two = "02000000000000000000000000000000";
        let ones = "ffffffffffffffffffffffffffffffff";
        // #5
        one(two, zero, ones, "03000000000000000000000000000000");
        // #6
        one(two, ones, two, "03000000000000000000000000000000");
        // #7
        one(
            "01000000000000000000000000000000",
            zero,
            "fffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffff\
             11000000000000000000000000000000",
            "05000000000000000000000000000000",
        );
        // #8
        one(
            "01000000000000000000000000000000",
            zero,
            "fffffffffffffffffffffffffffffffffbfefefefefefefefefefefefefefefe\
             01010101010101010101010101010101",
            zero,
        );
        // #9
        one(
            two,
            zero,
            "fdffffffffffffffffffffffffffffff",
            "faffffffffffffffffffffffffffffff",
        );
        // #10
        one(
            "01000000000000000400000000000000",
            zero,
            "e33594d7505e43b900000000000000003394d7505e4379cd01000000000000000000000000000000000000000000000001000000000000000000000000000000",
            "14000000000000005500000000000000",
        );
        // #11
        one(
            "01000000000000000400000000000000",
            zero,
            "e33594d7505e43b900000000000000003394d7505e4379cd010000000000000000000000000000000000000000000000",
            "13000000000000000000000000000000",
        );
    }

    // Blocks that leave the accumulator as [2^26 - 5, 2^26, 2^26 - 1,
    // 2^26 - 1, 2^26 - 1] before `finish`, 2^130 + 2^26 - 5, so `finish`
    // carries out of every limb, folds h4's carry into h0 as 5, and carries
    // out of h0 into h1, and as [4, 2^26, 2^26 - 1, 2^26 - 1, 2^26 - 1],
    // whose fold carries no further. No other test takes the carry out of
    // h0. Each tag is (h mod p + s) mod 2^128, which Python's integers
    // computed, with s zero and all ones, so adding s carries through every
    // word too.
    #[test]
    fn finish_carries_far() {
        const M: u32 = MASK;
        let cases: [(&str, &str, [u32; 5], &str, &str); 2] = [
            (
                "00000008fcff0f000000000000000000",
                "24fcb28d4e41852590bd93a959856f84",
                [M - 4, M + 1, M, M, M],
                "00000004000000000000000000000000",
                "ffffff03000000000000000000000000",
            ),
            (
                "00000004000000000000000000000000",
                "feffffffffffffffffffcccc8c999999ffffffffffffffffffffffffff000000",
                [4, M + 1, M, M, M],
                "09000000000000000000000000000000",
                "08000000000000000000000000000000",
            ),
        ];
        for (r, msg, h, with_zero, with_ones) in cases {
            for (s, tag) in [("00", with_zero), ("ff", with_ones)] {
                let mut key = [0u8; 32];
                hex_into(r, &mut key[..16]);
                key[16..].fill(u8::from_str_radix(s, 16).unwrap());
                let msg = hex(msg);
                let mut p = Poly1305::new(&key);
                p.add_bytes(&msg);
                assert_eq!(p.h, h, "{r}");
                assert_eq!(p.finish(), hex16(tag), "{r} {s}");

                let mut generic = crate::low::generic::poly1305::Poly1305::new(&key);
                generic.add_bytes(&msg);
                assert_eq!(generic.finish(), hex16(tag), "generic {r} {s}");
                #[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
                {
                    let mut hacl = Hacl::new(&key);
                    hacl.add_bytes(&msg);
                    assert_eq!(hacl.finish(), hex16(tag), "HACL* {r} {s}");
                }
            }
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

    // Against Graviola's 64-bit Poly1305 and, where the portable backend
    // builds, HACL*'s verified one, which 32-bit targets ran before:
    // random keys and messages of random lengths up to 16 KiB, fed in
    // random pieces, plus every length up to 300 bytes and keys and
    // messages of all ones, which push the accumulator to its largest
    // values before the final reduction, and of all zeros. The key and
    // message are secret, so under `admin/ctgrind` this also checks this
    // Poly1305 is constant time in both.
    #[test]
    fn matches_hacl_and_generic() {
        let mut rng = Rng(0x1305_5eed_0f90_1730);
        let mut cases: Vec<([u8; 32], Vec<u8>)> = Vec::new();
        for (key, byte) in [([0xff; 32], 0xff), ([0; 32], 0)] {
            cases.push((key, vec![byte; 16 * 1024 + 15]));
        }
        let long: Vec<u8> = (0..300).map(|_| rng.next() as u8).collect();
        for len in 0..=long.len() {
            cases.push((key(&mut rng), long[..len].to_vec()));
        }
        let seeds = if cfg!(debug_assertions) { 96 } else { 512 };
        for _ in 0..seeds {
            let len = rng.below(16 * 1024 + 1);
            let msg: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
            cases.push((key(&mut rng), msg));
        }

        for (i, (mut key, msg)) in cases.into_iter().enumerate() {
            // At `i % 4` bytes past a word, so both of `blocks`' loads run.
            let mut buf = vec![0u8; msg.len() + 8];
            let start = buf.as_ptr().addr().wrapping_neg() % 4 + i % 4;
            let at = &mut buf[start..start + msg.len()];
            at.copy_from_slice(&msg);
            ct::secret_slice(&mut key);
            ct::secret_slice(at);
            let (key, msg) = (&key, &*at);
            // The 64-bit-limb Poly1305 ships only on 64-bit targets. A 32-bit
            // one, such as PowerPC, builds its `u64` carries from compares
            // and branches, so there it reads public copies.
            let want = {
                let (mut key, mut msg) = (*key, msg.to_vec());
                if cfg!(target_pointer_width = "32") {
                    ct::public_slice(&mut key);
                    ct::public_slice(&mut msg);
                }
                let mut want = crate::low::generic::poly1305::Poly1305::new(&key);
                want.add_bytes(&msg);
                ct::into_public(want.finish())
            };

            // HACL*'s builds only where the portable backend's dependencies
            // do.
            #[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
            {
                let mut hacl = Hacl::new(key);
                hacl.add_bytes(msg);
                assert_eq!(ct::into_public(hacl.finish()), want, "HACL*");
            }

            // Whole, then in random pieces, some of them empty.
            let mut got = Poly1305::new(key);
            got.add_bytes(msg);
            assert_eq!(ct::into_public(got.finish()), want, "{} bytes", msg.len());
            let mut got = Poly1305::new(key);
            let mut rest = msg;
            while !rest.is_empty() {
                let (piece, tail) = rest.split_at(rng.below(rest.len().min(70) + 1));
                got.add_bytes(piece);
                rest = tail;
            }
            assert_eq!(
                ct::into_public(got.finish()),
                want,
                "{} bytes in pieces",
                msg.len()
            );
        }
    }

    // `add_s_split`, which Xtensa runs, against `add_s_wide`: edges (all ones,
    // carry through every word) and random words.
    #[test]
    fn add_s_split_matches_wide() {
        let mut rng = 0x1305_5eed_f00d_cafeu64;
        let mut next = move || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng as u32
        };
        let edges = [0, 1, 0xffff, 0x1_0000, 0x7fff_ffff, 0x8000_0000, u32::MAX];
        for a in edges {
            for b in edges {
                let (w, s) = ([a, b, a, b], [b, a, b, a]);
                assert_eq!(add_s_split(w, s), add_s_wide(w, s), "{w:x?} {s:x?}");
                let (w, s) = ([u32::MAX; 4], [a, b, a, b]);
                assert_eq!(add_s_split(w, s), add_s_wide(w, s), "{w:x?} {s:x?}");
            }
        }
        for _ in 0..20_000 {
            let w = [(); 4].map(|()| next());
            let s = [(); 4].map(|()| next());
            assert_eq!(add_s_split(w, s), add_s_wide(w, s), "{w:x?} {s:x?}");
        }
    }

    // `reduce_split`, which Xtensa runs, against `reduce_wide` on states at
    // the edges of `Blocks::block`'s bounds (h under 2^27, h1 under
    // 2^27 + 2^6, r the largest a clamped key gives) and at random within
    // them: every limb must match, so the carries do.
    #[test]
    fn split_matches_wide() {
        let mut rng = 0x5eed_1305_cafe_f00du64;
        let mut next = move || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng as u32
        };
        let top = [
            (1 << 27) - 1,
            (1 << 27) + 63,
            (1 << 27) - 1,
            (1 << 27) - 1,
            (1 << 26) + (1 << 25) - 1,
        ];
        let rmax = [
            MASK,
            MASK & 0x3ff_ff03,
            MASK & 0x3ff_c0ff,
            MASK & 0x3f0_3fff,
            0xf_ffff,
        ];
        let mut cases = vec![(top, rmax), ([0; 5], rmax), (top, [0; 5])];
        for i in 0..20_000 {
            let h = core::array::from_fn(|k| {
                let v = next() & (top[k] | (1 << 26));
                if i % 4 == 0 {
                    top[k] - (v & 7)
                } else {
                    v.min(top[k])
                }
            });
            let r: [u32; 5] = core::array::from_fn(|k| {
                let v = next() & rmax[k];
                if i % 3 == 0 {
                    (rmax[k] - (v & 3 & rmax[k])) & rmax[k]
                } else {
                    v
                }
            });
            cases.push((h, r));
        }
        for (h, r) in cases {
            let s = [1, 2, 3, 4].map(|i| r[i].wrapping_mul(5));
            assert_eq!(reduce_split(h, r, s), reduce_wide(h, r, s), "{h:x?} {r:x?}");
        }
    }

    use super::super::splitmix::Rng;

    fn key(rng: &mut Rng) -> [u8; 32] {
        core::array::from_fn(|_| rng.next() as u8)
    }

    fn hex(s: &str) -> Vec<u8> {
        hex::decode(s).unwrap()
    }

    fn hex_into(s: &str, out: &mut [u8]) {
        out.copy_from_slice(&hex(s));
    }

    fn hex16(s: &str) -> [u8; 16] {
        hex(s).try_into().unwrap()
    }
}
