// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
// Originally from cifra

//! ChaCha20. pyca/verified-garbage's SVE2 and NEON routines, imported by
//! `admin/import-vg`, at the lengths where they took less time than rind's
//! NEON code (see `cipher`); elsewhere, rind's NEON code, four blocks at a
//! time, then cifra's one block at a time in general-purpose registers;
//! HACL*'s rounds in its place took 1.07x its time at 32 bytes on Neoverse
//! N2. Both of VG's routines set up a 768-byte streaming state, which loses
//! to rind's code on short buffers, below each routine's first range, and
//! both lose between their ranges, where the NEON routine takes what follows
//! its wide loops one block at a time, XORing byte by byte.
//!
//! verified-garbage proves its routines correct and constant time in Lean,
//! over its own models of the instructions, which `admin/prove vg`
//! cosimulates. `proofs/Rind/Aarch64/VgChaCha20.lean` restates VG's theorems
//! as axioms and proves the bytes `cipher` writes from them where it runs
//! VG's routines, and `proofs/Rind/Aarch64/ChaCha20Neon.lean` proves rind's
//! code against RFC 8439 through Aeneas, the NEON code over models of the
//! intrinsics it calls that `admin/neon-vectors.rs` tests against the CPU, so
//! `cipher` is proven at every length.

use core::arch::aarch64::{
    uint8x16_t, uint32x4_t, vaddq_u32, vdupq_n_u32, veorq_u32, vorrq_u32, vqtbl1q_u8,
    vreinterpretq_u8_u32, vreinterpretq_u16_u32, vreinterpretq_u32_u8, vreinterpretq_u32_u16,
    vreinterpretq_u32_u64, vreinterpretq_u64_u32, vrev32q_u16, vshlq_n_u32, vshrq_n_u32,
    vzip1q_u32, vzip1q_u64, vzip2q_u32, vzip2q_u64,
};
use core::mem::{self, MaybeUninit};

use super::cpu::HaveSve2;
use super::vg::vg_chacha20_apply_neon::vg_chacha20_apply_neon;
use super::vg::vg_chacha20_apply_sve2::vg_chacha20_apply_sve2;
use super::vg::vg_chacha20_init::vg_chacha20_init;

pub(crate) struct ChaCha20 {
    /// As little-endian words, which on aarch64 are also the bytes VG reads.
    key: [u32; 8],
    /// The block counter, then the 96-bit nonce.
    counter_nonce: [u32; 4],
    sve2: Option<HaveSve2>,
}

/// `bytes` as little-endian words.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "i < W and B = 4 * W, so 4 * i + 3 < B"
)]
fn words<const B: usize, const W: usize>(bytes: &[u8; B]) -> [u32; W] {
    const { assert!(B == 4 * W) };
    let mut words = [0; W];
    for i in 0..W {
        words[i] = u32::from_le_bytes([
            bytes[4 * i],
            bytes[4 * i + 1],
            bytes[4 * i + 2],
            bytes[4 * i + 3],
        ]);
    }
    words
}

impl ChaCha20 {
    /// `nonce` is the little-endian block counter followed by the 96-bit nonce.
    pub(crate) fn new(key: &[u8; 32], nonce: &[u8; 16]) -> Self {
        Self {
            key: words(key),
            counter_nonce: words(nonce),
            sve2: HaveSve2::check(),
        }
    }

    /// XORs the keystream into `buffer`, starting at the current block, then
    /// moves the counter past every block it touched.
    ///
    /// The 32-bit counter must not pass 2^32 - 1, which callers rule out
    /// with `mid::chacha20::check_counter`.
    pub(crate) fn cipher(&mut self, buffer: &mut [u8]) {
        // VG's routines run at the lengths where they took less time than
        // rind's code at VG `7768cb5e`, in an interleaved sweep of every
        // length to 2112 bytes: its SVE2 routine where it did on a Neoverse
        // N2 (0.53-0.997 of rind's time; up to 2.3x slower below 192 bytes,
        // 1.22x from 256 to 383, and 1.02x from 416 to 447), and its NEON routine where it did on
        // both an Apple M5 Pro and the N2 with SVE2 unused (0.57-0.998; on
        // the N2 up to 2.3x slower below 512 bytes and 1.07x between the
        // ranges).
        match (self.sve2, buffer.len()) {
            (Some(_), 192..=255 | 384..=415 | 448..)
            | (None, 512..=543 | 640..=655 | 704..=815 | 896..=927 | 960..) => {
                cipher_vg(self.sve2, &self.key, &self.counter_nonce, buffer)
            }
            _ => cipher_neon(&self.key, &self.counter_nonce, buffer),
        }
        self.counter_nonce[0] =
            self.counter_nonce[0].wrapping_add(buffer.len().div_ceil(64) as u32);
    }
}

/// rind's NEON code: four blocks at a time, then cifra's one block at a time
/// in general-purpose registers.
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "key is 8 words, so key[..4] and key[4..] are 4 each; the first loop runs while 256 <= buffer.len() - done, so done + 256 <= buffer.len(); the second while done < buffer.len(), and n <= min(64, buffer.len() - done), so done + n <= buffer.len() and i < n = block.len() = stream.len()"
)]
fn cipher_neon(key: &[u32; 8], counter_nonce: &[u32; 4], buffer: &mut [u8]) {
    let (key0, key1) = (key[..4].try_into().unwrap(), key[4..].try_into().unwrap());
    let mut counter_nonce = *counter_nonce;
    let mut done = 0;
    while buffer.len() - done >= 256 {
        // SAFETY: this crate depends on the `neon` cpu feature.
        unsafe {
            core_x4(
                key0,
                key1,
                &counter_nonce,
                (&mut buffer[done..done + 256]).try_into().unwrap(),
            )
        };
        counter_nonce[0] = counter_nonce[0].wrapping_add(4);
        done += 256;
    }
    while done < buffer.len() {
        let mut stream = [0u8; 64];
        core(key0, key1, &counter_nonce, &mut stream);
        let n = if buffer.len() - done < 64 {
            buffer.len() - done
        } else {
            64
        };
        let block = &mut buffer[done..done + n];
        let stream = &stream[..n];
        for i in 0..stream.len() {
            block[i] ^= stream[i];
        }
        counter_nonce[0] = counter_nonce[0].wrapping_add(1);
        done += n;
    }
}

/// verified-garbage's streaming state, which only its routines read or
/// write, and which they read only where they have written: 768 bytes,
/// aligned to a cache line as VG's own wrapper aligns it.
#[repr(C, align(64))]
struct VgState(MaybeUninit<[u64; 96]>);

// One wrapper per routine, each a single call, so that a proof can state
// each routine's contract about its own wrapper.
impl VgState {
    /// A state for `init` to start.
    #[inline(always)]
    fn uninit() -> Self {
        Self(MaybeUninit::uninit())
    }

    /// verified-garbage's `vg_chacha20_init`: starts the keystream for the
    /// key at the block counter and nonce `nonce`.
    #[inline(always)]
    fn init(&mut self, key: &[u32; 8], nonce: &[u32; 4]) {
        // Little-endian words are the bytes VG reads.
        let (key, nonce) = (
            key.as_ptr().cast::<[u8; 32]>(),
            nonce.as_ptr().cast::<[u8; 16]>(),
        );
        // SAFETY: `self` is 768 writable bytes, `key` 32 readable bytes, and
        // `nonce` 16. `self` is exclusively borrowed, so it overlaps neither
        // input, and no object wraps the address space.
        unsafe { asm_call!(unsafe extern "C" vg_chacha20_init(self.0.as_mut_ptr(), key, nonce)) }
    }

    /// verified-garbage's `vg_chacha20_apply_neon`: XORs the next
    /// `buffer.len()` bytes of the keystream into `buffer` and returns 1, or
    /// returns 0 and changes nothing if fewer are left.
    ///
    /// # Safety
    ///
    /// `init` must have started the state: the routine branches on the count
    /// of keystream left that `init` writes.
    #[inline(always)]
    unsafe fn apply_neon(&mut self, buffer: &mut [u8]) -> u32 {
        // SAFETY: `self` is 768 readable and writable bytes, of which the
        // routine reads only those `init`, which the caller ensures has run,
        // or the routine itself wrote, and `buffer` is `len`; they are
        // distinct objects, so neither overlaps the other, and no object
        // wraps the address space. rind requires NEON.
        unsafe {
            asm_call!(unsafe extern "C" vg_chacha20_apply_neon(self.0.as_mut_ptr(), buffer.as_mut_ptr(), buffer.len()))
        }
    }

    /// verified-garbage's `vg_chacha20_apply_sve2`, as `apply_neon`.
    ///
    /// # Safety
    ///
    /// As `apply_neon`'s.
    #[inline(always)]
    unsafe fn apply_sve2(&mut self, _: HaveSve2, buffer: &mut [u8]) -> u32 {
        // SAFETY: as `apply_neon`'s; the token proves SVE2.
        unsafe {
            asm_call!(unsafe extern "C" vg_chacha20_apply_sve2(self.0.as_mut_ptr(), buffer.as_mut_ptr(), buffer.len()))
        }
    }
}

/// XORs the keystream for `key` and `nonce` into `buffer` on
/// verified-garbage's routines: `init` starts the keystream at the block
/// counter, and `apply` XORs it in, on SVE2 where `sve2` proves it and on
/// NEON otherwise. Out of line, so the paths that don't run it don't set
/// up its 768-byte, cache-aligned frame.
#[inline(never)]
fn cipher_vg(sve2: Option<HaveSve2>, key: &[u32; 8], nonce: &[u32; 4], buffer: &mut [u8]) {
    let mut state = VgState::uninit();
    state.init(key, nonce);
    let ok = match sve2 {
        // SAFETY: `init` has started the state.
        Some(t) => unsafe { state.apply_sve2(t, buffer) },
        // SAFETY: `init` has started the state.
        None => unsafe { state.apply_neon(buffer) },
    };
    // `apply` refuses, leaving `buffer` as it was, only a keystream past
    // block 2^32 - 1, which the callers rule out: never pass on plaintext.
    assert_eq!(ok, 1, "ChaCha20 block counter would overflow");
}

/// `TBL`'s indices that rotate each 32-bit lane left by 8 bits.
const ROTATE_LEFT_8: uint8x16_t =
    // SAFETY: the memory layout of [u8; 16] is compatible with uint8x16_t.
    unsafe {
        mem::transmute::<[u8; 16], uint8x16_t>([
            3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14,
        ])
    };

// Rotate each element of a uint32x4_t left by a specified number of bits.
macro_rules! rotate_left {
    ($reg:expr, 8) => {
        vreinterpretq_u32_u8(vqtbl1q_u8(vreinterpretq_u8_u32($reg), ROTATE_LEFT_8))
    };
    ($reg:expr, 16) => {
        vreinterpretq_u32_u16(vrev32q_u16(vreinterpretq_u16_u32($reg)))
    };
    ($reg:expr, $rot:literal) => {
        vorrq_u32(vshlq_n_u32($reg, $rot), vshrq_n_u32($reg, 32 - $rot))
    };
}

// Process one ChaCha20 block and store the result in `out`.
fn core(key0: &[u32; 4], key1: &[u32; 4], nonce: &[u32; 4], out: &mut [u8; 64]) {
    let [mut z0, mut z1, mut z2, mut z3] = SIGMA;
    let &[mut z4, mut z5, mut z6, mut z7] = key0;
    let &[mut z8, mut z9, mut za, mut zb] = key1;
    let &[mut zc, mut zd, mut ze, mut zf] = nonce;

    let (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, xa, xb, xc, xd, xe, xf) = (
        z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, za, zb, zc, zd, ze, zf,
    );

    macro_rules! quarter {
        ($a:ident, $b:ident, $c:ident, $d:ident) => {
            $a = $a.wrapping_add($b);
            $d = ($d ^ $a).rotate_left(16);
            $c = $c.wrapping_add($d);
            $b = ($b ^ $c).rotate_left(12);
            $a = $a.wrapping_add($b);
            $d = ($d ^ $a).rotate_left(8);
            $c = $c.wrapping_add($d);
            $b = ($b ^ $c).rotate_left(7);
        };
    }

    for _ in 0..10usize {
        quarter!(z0, z4, z8, zc);
        quarter!(z1, z5, z9, zd);
        quarter!(z2, z6, za, ze);
        quarter!(z3, z7, zb, zf);
        quarter!(z0, z5, za, zf);
        quarter!(z1, z6, zb, zc);
        quarter!(z2, z7, z8, zd);
        quarter!(z3, z4, z9, ze);
    }

    let x0 = x0.wrapping_add(z0);
    let x1 = x1.wrapping_add(z1);
    let x2 = x2.wrapping_add(z2);
    let x3 = x3.wrapping_add(z3);
    let x4 = x4.wrapping_add(z4);
    let x5 = x5.wrapping_add(z5);
    let x6 = x6.wrapping_add(z6);
    let x7 = x7.wrapping_add(z7);
    let x8 = x8.wrapping_add(z8);
    let x9 = x9.wrapping_add(z9);
    let xa = xa.wrapping_add(za);
    let xb = xb.wrapping_add(zb);
    let xc = xc.wrapping_add(zc);
    let xd = xd.wrapping_add(zd);
    let xe = xe.wrapping_add(ze);
    let xf = xf.wrapping_add(zf);

    out[0..4].copy_from_slice(&x0.to_le_bytes());
    out[4..8].copy_from_slice(&x1.to_le_bytes());
    out[8..12].copy_from_slice(&x2.to_le_bytes());
    out[12..16].copy_from_slice(&x3.to_le_bytes());
    out[16..20].copy_from_slice(&x4.to_le_bytes());
    out[20..24].copy_from_slice(&x5.to_le_bytes());
    out[24..28].copy_from_slice(&x6.to_le_bytes());
    out[28..32].copy_from_slice(&x7.to_le_bytes());
    out[32..36].copy_from_slice(&x8.to_le_bytes());
    out[36..40].copy_from_slice(&x9.to_le_bytes());
    out[40..44].copy_from_slice(&xa.to_le_bytes());
    out[44..48].copy_from_slice(&xb.to_le_bytes());
    out[48..52].copy_from_slice(&xc.to_le_bytes());
    out[52..56].copy_from_slice(&xd.to_le_bytes());
    out[56..60].copy_from_slice(&xe.to_le_bytes());
    out[60..64].copy_from_slice(&xf.to_le_bytes());
}

// Process four ChaCha20 blocks in an interleaved manner and exclusive-or
// the result onto the contents of `out`.
#[target_feature(enable = "neon")]
fn core_x4(key0: &[u32; 4], key1: &[u32; 4], nonce: &[u32; 4], out: &mut [u8; 256]) {
    // Each block is computed from four inputs, all of which are [u32; 4]
    // a = SIGMA
    // b = key0
    // c = key1
    // d = 32-bit block counter and 96-bit nonce
    //
    // The ChaCha20 computation has two properties that facilitate SIMD parallelization:
    // 1. Within a block, all operations happen on individual elements within each
    //    of those [u32; 4] arrays, with no carry from one element to the next.
    // 2. The computation of a block does not depend on the result of any
    //    previous block. The only input that varies among blocks is d, and it
    //    can be calculated from the nonce and the block's sequence number.
    //
    // This implementation operates on four blocks at a time. Initially, the blocks are:
    //
    // Block 0:
    //  a0_0, a0_1, a0_2, a0_3 = SIGMA
    //  b0_0, b0_1, b0_2, b0_3 = key0
    //  c0_0, c0_1, c0_2, c0_3 = key1
    //  d0_0, d0_1, d0_2, d0_3 = nonce
    //
    // ...
    //
    // Block 3:
    //  a3_0, a3_1, a3_2, a3_3 = SIGMA
    //  b3_0, b3_1, b3_2, b3_3 = key0
    //  c3_0, c3_1, c3_2, c3_3 = key1
    //  d3_0, d3_1, d3_2, d3_3 = block counter and nonce, where d3_0 = d0_0.wrapping_add(3)
    //
    // We group these into 16 vertical columns, each of which fits in a uint32x4_t vector register.
    // col_a_0 = [ a0_0, a1_0, a2_0, a3_0]
    // col_a_1 = [ a0_1, a1_1, a2_1, a3_1]
    // ...
    // col_b_2 = [ b0_2, b1_2, b2_2, b3_2]
    // ...
    let mut col_a_0 = vdupq_n_u32(SIGMA[0]);
    let mut col_a_1 = vdupq_n_u32(SIGMA[1]);
    let mut col_a_2 = vdupq_n_u32(SIGMA[2]);
    let mut col_a_3 = vdupq_n_u32(SIGMA[3]);

    let mut col_b_0 = vdupq_n_u32(key0[0]);
    let mut col_b_1 = vdupq_n_u32(key0[1]);
    let mut col_b_2 = vdupq_n_u32(key0[2]);
    let mut col_b_3 = vdupq_n_u32(key0[3]);

    let mut col_c_0 = vdupq_n_u32(key1[0]);
    let mut col_c_1 = vdupq_n_u32(key1[1]);
    let mut col_c_2 = vdupq_n_u32(key1[2]);
    let mut col_c_3 = vdupq_n_u32(key1[3]);

    let mut col_d_0 = u32_slice_to_uint32x4_t(&[
        nonce[0],
        nonce[0].wrapping_add(1),
        nonce[0].wrapping_add(2),
        nonce[0].wrapping_add(3),
    ]);
    let mut col_d_1 = vdupq_n_u32(nonce[1]);
    let mut col_d_2 = vdupq_n_u32(nonce[2]);
    let mut col_d_3 = vdupq_n_u32(nonce[3]);

    let col_a_0_initial = col_a_0;
    let col_a_1_initial = col_a_1;
    let col_a_2_initial = col_a_2;
    let col_a_3_initial = col_a_3;
    let col_b_0_initial = col_b_0;
    let col_b_1_initial = col_b_1;
    let col_b_2_initial = col_b_2;
    let col_b_3_initial = col_b_3;
    let col_c_0_initial = col_c_0;
    let col_c_1_initial = col_c_1;
    let col_c_2_initial = col_c_2;
    let col_c_3_initial = col_c_3;
    let col_d_0_initial = col_d_0;
    let col_d_1_initial = col_d_1;
    let col_d_2_initial = col_d_2;
    let col_d_3_initial = col_d_3;

    macro_rules! quarter_column {
        ($a:ident, $b:ident, $c:ident, $d:ident) => {
            $a = vaddq_u32($a, $b);
            $d = rotate_left!(veorq_u32($d, $a), 16);
            $c = vaddq_u32($c, $d);
            $b = rotate_left!(veorq_u32($b, $c), 12);
            $a = vaddq_u32($a, $b);
            $d = rotate_left!(veorq_u32($d, $a), 8);
            $c = vaddq_u32($c, $d);
            $b = rotate_left!(veorq_u32($b, $c), 7);
        };
    }

    // Compute 20 rounds of ChaCha20.
    for _ in 0..10usize {
        quarter_column!(col_a_0, col_b_0, col_c_0, col_d_0);
        quarter_column!(col_a_1, col_b_1, col_c_1, col_d_1);
        quarter_column!(col_a_2, col_b_2, col_c_2, col_d_2);
        quarter_column!(col_a_3, col_b_3, col_c_3, col_d_3);

        quarter_column!(col_a_0, col_b_1, col_c_2, col_d_3);
        quarter_column!(col_a_1, col_b_2, col_c_3, col_d_0);
        quarter_column!(col_a_2, col_b_3, col_c_0, col_d_1);
        quarter_column!(col_a_3, col_b_0, col_c_1, col_d_2);
    }

    col_a_0 = vaddq_u32(col_a_0, col_a_0_initial);
    col_a_1 = vaddq_u32(col_a_1, col_a_1_initial);
    col_a_2 = vaddq_u32(col_a_2, col_a_2_initial);
    col_a_3 = vaddq_u32(col_a_3, col_a_3_initial);
    col_b_0 = vaddq_u32(col_b_0, col_b_0_initial);
    col_b_1 = vaddq_u32(col_b_1, col_b_1_initial);
    col_b_2 = vaddq_u32(col_b_2, col_b_2_initial);
    col_b_3 = vaddq_u32(col_b_3, col_b_3_initial);
    col_c_0 = vaddq_u32(col_c_0, col_c_0_initial);
    col_c_1 = vaddq_u32(col_c_1, col_c_1_initial);
    col_c_2 = vaddq_u32(col_c_2, col_c_2_initial);
    col_c_3 = vaddq_u32(col_c_3, col_c_3_initial);
    col_d_0 = vaddq_u32(col_d_0, col_d_0_initial);
    col_d_1 = vaddq_u32(col_d_1, col_d_1_initial);
    col_d_2 = vaddq_u32(col_d_2, col_d_2_initial);
    col_d_3 = vaddq_u32(col_d_3, col_d_3_initial);

    #[expect(clippy::unwrap_used, reason = "every caller passes 16 bytes")]
    fn xor(value: uint32x4_t, dst: &mut [u8]) {
        // SAFETY: the memory layout of `uint32x4_t` is compatible with `u128`.
        let value128: u128 = unsafe { mem::transmute(value) };
        let current = u128::from_le_bytes(dst.try_into().unwrap());
        let result = value128 ^ current;
        dst.copy_from_slice(&result.to_le_bytes());
    }

    // Transpose four adjacent column vectors into row vectors.
    #[target_feature(enable = "neon")]
    fn cols_to_rows(
        c0: uint32x4_t,
        c1: uint32x4_t,
        c2: uint32x4_t,
        c3: uint32x4_t,
    ) -> (uint32x4_t, uint32x4_t, uint32x4_t, uint32x4_t) {
        let zip0 = vzip1q_u32(c0, c1);
        let zip1 = vzip1q_u32(c2, c3);
        let row0 = vreinterpretq_u32_u64(vzip1q_u64(
            vreinterpretq_u64_u32(zip0),
            vreinterpretq_u64_u32(zip1),
        ));
        let row1 = vreinterpretq_u32_u64(vzip2q_u64(
            vreinterpretq_u64_u32(zip0),
            vreinterpretq_u64_u32(zip1),
        ));

        let zip0 = vzip2q_u32(c0, c1);
        let zip1 = vzip2q_u32(c2, c3);
        let row2 = vreinterpretq_u32_u64(vzip1q_u64(
            vreinterpretq_u64_u32(zip0),
            vreinterpretq_u64_u32(zip1),
        ));
        let row3 = vreinterpretq_u32_u64(vzip2q_u64(
            vreinterpretq_u64_u32(zip0),
            vreinterpretq_u64_u32(zip1),
        ));
        (row0, row1, row2, row3)
    }

    // The column vectors now contain the result of the ChaCha20 computation on
    // four successive blocks. We transpose them into rows to XOR the result onto
    // the output buffer.
    let (row0, row1, row2, row3) = cols_to_rows(col_a_0, col_a_1, col_a_2, col_a_3);
    xor(row0, &mut out[0..16]);
    xor(row1, &mut out[64..80]);
    xor(row2, &mut out[128..144]);
    xor(row3, &mut out[192..208]);

    let (row0, row1, row2, row3) = cols_to_rows(col_b_0, col_b_1, col_b_2, col_b_3);
    xor(row0, &mut out[16..32]);
    xor(row1, &mut out[80..96]);
    xor(row2, &mut out[144..160]);
    xor(row3, &mut out[208..224]);

    let (row0, row1, row2, row3) = cols_to_rows(col_c_0, col_c_1, col_c_2, col_c_3);
    xor(row0, &mut out[32..48]);
    xor(row1, &mut out[96..112]);
    xor(row2, &mut out[160..176]);
    xor(row3, &mut out[224..240]);

    let (row0, row1, row2, row3) = cols_to_rows(col_d_0, col_d_1, col_d_2, col_d_3);
    xor(row0, &mut out[48..64]);
    xor(row1, &mut out[112..128]);
    xor(row2, &mut out[176..192]);
    xor(row3, &mut out[240..256]);
}

const fn u32_slice_to_uint32x4_t(value: &[u32; 4]) -> uint32x4_t {
    // SAFETY: the memory layout of [u32; 4] is compatible with uint32x4_t.
    unsafe { mem::transmute(*value) }
}

// b"expand 32-byte k" in little-endian
const SIGMA: [u32; 4] = [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574];

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use chacha20::cipher::{KeyIvInit, StreamCipher, StreamCipherSeek};

    use super::*;
    use crate::low::ct;

    /// RustCrypto's ChaCha20 from `nonce`'s block counter, which shares no
    /// code with `cipher`.
    fn reference(key: &[u8; 32], nonce: &[u8; 16], buffer: &mut [u8]) {
        let (counter, nonce) = nonce.split_at(4);
        let mut c = chacha20::ChaCha20::new_from_slices(key, nonce).unwrap();
        c.seek(u64::from(u32::from_le_bytes(counter.try_into().unwrap())) * 64);
        c.apply_keystream(buffer);
    }

    type Path = fn(&ChaCha20, &mut [u8]);

    /// Each of `cipher`'s paths the CPU can run, by name, on its own.
    fn paths() -> Vec<(&'static str, Path)> {
        let mut paths: Vec<(&'static str, Path)> = vec![
            ("NEON", |c, b| cipher_neon(&c.key, &c.counter_nonce, b)),
            ("VG NEON", |c, b| {
                cipher_vg(None, &c.key, &c.counter_nonce, b)
            }),
        ];
        if HaveSve2::check().is_some() {
            paths.push(("VG SVE2", |c, b| {
                cipher_vg(HaveSve2::check(), &c.key, &c.counter_nonce, b)
            }));
        }
        paths
    }

    // Every length through each routine's wide loops, narrower blocks, and
    // partial block, on `cipher`, then 200 bytes more from the next block,
    // and on each path alone, against RustCrypto's, under a key
    // `admin/ctgrind` keeps secret from rind. Valgrind hides SVE2, so ctgrind
    // checks only the NEON paths, and `ct_qemu_chacha20` VG's SVE2 routine.
    #[test]
    fn paths_match() {
        // The reference's own copy, which ctgrind does not mark.
        let public_key = core::array::from_fn(|i| i as u8);
        let mut key = public_key;
        ct::secret_slice(&mut key);
        let nonce: [u8; 16] = core::array::from_fn(|i| (i * 7) as u8);
        let base = ChaCha20::new(&key, &nonce);
        for len in 0..=1700 {
            let mut want = vec![0x5a; len + 200];
            let (first, second) = want.split_at_mut(len);
            reference(&public_key, &nonce, first);
            let mut next = nonce;
            let counter = u32::from_le_bytes(nonce[..4].try_into().unwrap());
            next[..4].copy_from_slice(&(counter + len.div_ceil(64) as u32).to_le_bytes());
            reference(&public_key, &next, second);

            let mut c = ChaCha20::new(&key, &nonce);
            let mut got = vec![0x5a; len + 200];
            ct::secret_slice(&mut got);
            let (first, second) = got.split_at_mut(len);
            c.cipher(first);
            c.cipher(second);
            ct::public_slice(&mut got);
            assert_eq!(got, want, "{len} bytes, then 200");

            for (name, path) in paths() {
                let mut got = vec![0x5a; len];
                ct::secret_slice(&mut got);
                path(&base, &mut got);
                ct::public_slice(&mut got);
                assert_eq!(got, want[..len], "{name}, {len} bytes");
            }
        }
    }

    /// verified-garbage's routines refuse a keystream past block 2^32 - 1,
    /// which rind's callers never ask for, so the call panics rather than
    /// return the buffer unencrypted; the last block itself is allowed.
    #[test]
    fn vg_counter_limit() {
        let nonce = [u32::MAX, 0, 0, 0];
        for sve2 in [None, HaveSve2::check()] {
            let mut last = [0u8; 64];
            cipher_vg(sve2, &[0; 8], &nonce, &mut last);
            assert_ne!(last, [0; 64]);
            let mut past = [0u8; 65];
            let refused = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
                cipher_vg(sve2, &[0; 8], &nonce, &mut past)
            }));
            assert!(refused.is_err());
            assert_eq!(past, [0; 65]);
        }
    }

    // Valgrind hides SVE2, so `admin/ctgrind` never reaches VG's SVE2
    // routine; `admin/ct-qemu` traces both of VG's routines here instead,
    // under qemu-aarch64's `max` CPU, with a secret key, nonce, and message.
    // The block counter is public, and VG's contract lets the time depend on
    // it. These lengths reach each routine's wide loop, its narrower blocks,
    // and a partial block.
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_chacha20() {
        use crate::low::aarch64::ct_qemu;

        let sve2 = HaveSve2::check().expect("SVE2");
        let seed = ct_qemu::seed().to_le_bytes();
        let bytes = |n| seed.iter().cycle().take(n).copied().collect::<Vec<u8>>();
        let key = words::<32, 8>(&bytes(32).try_into().unwrap());
        let mut nonce = words::<16, 4>(&bytes(16).try_into().unwrap());
        nonce[0] = 1;
        for len in [37, 64, 130, 300, 520, 777, 1024 + 512 + 3 * 64 + 9] {
            let mut msg = bytes(len);
            ct_qemu::traced(|| cipher_vg(Some(sve2), &key, &nonce, &mut msg));
            ct_qemu::traced(|| cipher_vg(None, &key, &nonce, &mut msg));
        }
    }
}
