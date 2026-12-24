// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
// Originally from cifra

//! Standalone ChaCha20 uses cifra's scalar rounds for short inputs and
//! verified-garbage's SVE2 and NEON assembly for whole longer requests.
//! `Rind.Aarch64.VgChaCha20` proves the dispatch and the wrappers through
//! `aapcs64_call.vgchacha20` on Arm's Sail model.
//! `Rind.Aarch64.ChaCha20Scalar` proves the scalar loop against RFC 8439
//! through Aeneas.

use core::mem::MaybeUninit;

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
        // Below three blocks on SVE2 or four on NEON, the scalar loop
        // avoids setting up VG's 768-byte streaming state.
        match (self.sve2, buffer.len()) {
            (Some(_), 192..) | (None, 256..) => {
                cipher_vg(self.sve2, &self.key, &self.counter_nonce, buffer)
            }
            _ => cipher_scalar(&self.key, &self.counter_nonce, buffer),
        }
        self.counter_nonce[0] =
            self.counter_nonce[0].wrapping_add(buffer.len().div_ceil(64) as u32);
    }
}

/// One block at a time in general-purpose registers.
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "key is 8 words, so key[..4] and key[4..] are 4 each; while done < buffer.len(), and n <= min(64, buffer.len() - done), so done + n <= buffer.len() and i < n = block.len() = stream.len()"
)]
fn cipher_scalar(key: &[u32; 8], counter_nonce: &[u32; 4], buffer: &mut [u8]) {
    let (key0, key1) = (key[..4].try_into().unwrap(), key[4..].try_into().unwrap());
    let mut counter_nonce = *counter_nonce;
    let mut done = 0;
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

// b"expand 32-byte k" in little-endian
const SIGMA: [u32; 4] = [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574];

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod test;
