// Written for Graviola by Joe Birr-Pixton, 2024.
// Copyright (c) Individual contributors.
// SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause
//
// References:
// - https://iacr.org/archive/fse2009/56650054/56650054.pdf (or)
// - https://www.intel.com/content/dam/doc/white-paper/advanced-encryption-standard-new-instructions-set-paper.pdf

use core::arch::x86_64::*;
use core::mem::size_of;

use super::aes_nohw::NohwKey;
use super::cpu::{HaveAesHardware, HaveSsse3};
use super::ghash::one_store;
use super::vpaes_x86_64::{VpaesDecKey, VpaesKey};
use crate::low;

// Keep all-zero valid when drop wipes the whole enum.
#[repr(u8)]
#[derive(Clone)]
pub(crate) enum AesKey {
    /// AES-NI's, which the key picks when the CPU has AES-NI and PCLMULQDQ.
    Hw(HwKey),
    /// SSSE3's, without AES-NI.
    Vpaes(VpaesKey),
    /// SSE2's, which the key picks when the CPU also lacks SSSE3.
    Nohw(NohwKey),
}

impl AesKey {
    // Let the fixed-size callers specialize the key-length match.
    #[inline(always)]
    /// Expands `key`, which must be 16, 24, or 32 bytes.
    #[expect(
        clippy::unwrap_used,
        reason = "each arm's match on key.len() fixes the array length"
    )]
    #[expect(clippy::unreachable, reason = "callers check the AES key length")]
    pub(crate) fn new(key: &[u8]) -> Self {
        match (key.len(), HaveAesHardware::check(), HaveSsse3::check()) {
            (16, Some(token), _) => Self::Hw(HwKey::Aes128(AesKey128::new(
                key.try_into().unwrap(),
                token,
            ))),
            (24, Some(token), _) => Self::Hw(HwKey::Aes192(AesKey192::new(
                key.try_into().unwrap(),
                token,
            ))),
            (32, Some(token), _) => Self::Hw(HwKey::Aes256(AesKey256::new(
                key.try_into().unwrap(),
                token,
            ))),
            (16 | 24 | 32, None, Some(token)) => Self::Vpaes(VpaesKey::new(key, token)),
            (16 | 24 | 32, None, None) => Self::Nohw(NohwKey::new(key)),
            _ => unreachable!("callers check the AES key length"),
        }
    }

    /// Encrypts one block.
    #[must_use]
    #[inline]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        // Every key writes this one block. Returning a block from each arm costs a
        // copy, whose reload adds over a tenth to QUIC's header protection.
        let mut out = [0; 16];
        match self {
            // SAFETY: only a `HaveAesHardware` token builds the round keys.
            Self::Hw(HwKey::Aes128(key)) => unsafe {
                aes128_encrypt(&mut out, block, &key.round_keys)
            },
            // SAFETY: as above.
            Self::Hw(HwKey::Aes192(key)) => unsafe {
                aes192_encrypt(&mut out, block, &key.round_keys)
            },
            // SAFETY: as above.
            Self::Hw(HwKey::Aes256(key)) => unsafe {
                aes256_encrypt(&mut out, block, &key.round_keys)
            },
            Self::Vpaes(key) => out = key.encrypt_block(block),
            Self::Nohw(key) => out = key.encrypt_block(block),
        }
        out
    }

    /// As [`Self::encrypt_block`], for a block the caller just put together from
    /// two words, which AES-NI's 16-byte load of it would stall on.
    #[must_use]
    #[inline]
    pub(crate) fn encrypt_words(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut out = [0; 16];
        match self {
            // SAFETY: only a `HaveAesHardware` token builds the round keys.
            Self::Hw(HwKey::Aes128(key)) => unsafe {
                aes128_encrypt_words(&mut out, block, &key.round_keys)
            },
            // SAFETY: as above.
            Self::Hw(HwKey::Aes192(key)) => unsafe {
                aes192_encrypt_words(&mut out, block, &key.round_keys)
            },
            // SAFETY: as above.
            Self::Hw(HwKey::Aes256(key)) => unsafe {
                aes256_encrypt_words(&mut out, block, &key.round_keys)
            },
            Self::Vpaes(key) => out = key.encrypt_block(block),
            Self::Nohw(key) => out = key.encrypt_block(block),
        }
        out
    }
}

impl Drop for AesKey {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

// SAFETY: all-zero is the `Hw` variant, at tag zero, of an all-zero key.
unsafe impl low::generic::zeroise::Zeroable for AesKey {}

/// An AES key that decrypts, on the path [`AesKey`] picks for the CPU.
#[repr(u8)]
pub(crate) enum AesDecKey {
    Hw(HwDecKey),
    Vpaes(VpaesDecKey),
    Nohw(NohwKey),
}

impl AesDecKey {
    /// Expands `key`, which must be 16, 24, or 32 bytes.
    #[expect(
        clippy::unwrap_used,
        reason = "each arm's match on key.len() fixes the array length"
    )]
    #[expect(clippy::unreachable, reason = "callers check the AES key length")]
    pub(crate) fn new(key: &[u8]) -> Self {
        match (key.len(), HaveAesHardware::check(), HaveSsse3::check()) {
            (16, Some(token), _) => Self::Hw(HwDecKey::Aes128(AesKey128::new_inverse(
                key.try_into().unwrap(),
                token,
            ))),
            (24, Some(token), _) => Self::Hw(HwDecKey::Aes192(AesKey192::new_inverse(
                key.try_into().unwrap(),
                token,
            ))),
            (32, Some(token), _) => Self::Hw(HwDecKey::Aes256(AesKey256::new_inverse(
                key.try_into().unwrap(),
                token,
            ))),
            (16 | 24 | 32, None, Some(token)) => Self::Vpaes(VpaesDecKey::new(key, token)),
            (16 | 24 | 32, None, None) => Self::Nohw(NohwKey::new(key)),
            _ => unreachable!("callers check the AES key length"),
        }
    }

    #[inline]
    pub(crate) fn decrypt_block(&self, inout: &mut [u8; 16]) {
        match self {
            // SAFETY: only a `HaveAesHardware` token builds the round keys.
            Self::Hw(HwDecKey::Aes128(key)) => unsafe {
                aes128_decrypt(inout, &{ *inout }, &key.round_keys)
            },
            // SAFETY: as above.
            Self::Hw(HwDecKey::Aes192(key)) => unsafe {
                aes192_decrypt(inout, &{ *inout }, &key.round_keys)
            },
            // SAFETY: as above.
            Self::Hw(HwDecKey::Aes256(key)) => unsafe {
                aes256_decrypt(inout, &{ *inout }, &key.round_keys)
            },
            Self::Vpaes(key) => key.decrypt_block(inout),
            Self::Nohw(key) => key.decrypt_block(inout),
        }
    }
}

impl Drop for AesDecKey {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

// SAFETY: all-zero is the `Hw` variant, at tag zero, of an all-zero key.
unsafe impl low::generic::zeroise::Zeroable for AesDecKey {}

/// AES-NI round keys for the equivalent inverse cipher, FIPS 197 section
/// 5.3.5, which only a `HaveAesHardware` token builds: the encryption round
/// keys reversed, all but the outer two through InvMixColumns, laid out as
/// aws-lc's `aes_hw_set_decrypt_key` writes them.
// Keep all-zero valid when drop wipes the enum that holds this one.
#[repr(u8)]
pub(crate) enum HwDecKey {
    Aes128(AesKey128),
    Aes192(AesKey192),
    Aes256(AesKey256),
}

impl HwDecKey {
    /// This key as BoringSSL's `AES_KEY`, for its CBC decryption.
    pub(crate) fn as_aes_key(&self) -> *const u8 {
        match self {
            Self::Aes128(a128) => (a128 as *const AesKey128).cast(),
            Self::Aes192(a192) => (a192 as *const AesKey192).cast(),
            Self::Aes256(a256) => (a256 as *const AesKey256).cast(),
        }
    }
}

/// A key for AES-NI.
// Keep all-zero valid when drop wipes the enum that holds this one.
#[repr(u8)]
#[derive(Clone)]
pub(crate) enum HwKey {
    Aes128(AesKey128),
    Aes192(AesKey192),
    Aes256(AesKey256),
}

impl HwKey {
    /// The key's length in bytes, 16, 24, or 32.
    pub(crate) fn key_len(&self) -> usize {
        match self {
            Self::Aes128(_) => 16,
            Self::Aes192(_) => 24,
            Self::Aes256(_) => 32,
        }
    }

    #[must_use]
    #[inline]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        match self {
            Self::Aes128(a128) => a128.encrypt_block(block),
            Self::Aes192(a192) => a192.encrypt_block(block),
            Self::Aes256(a256) => a256.encrypt_block(block),
        }
    }

    /// All of the key's round keys: 11, 13, or 15.
    #[inline(always)]
    pub(crate) fn all_round_keys(&self) -> &[[u8; 16]] {
        match self {
            Self::Aes128(a128) => &a128.round_keys,
            Self::Aes192(a192) => &a192.round_keys,
            Self::Aes256(a256) => &a256.round_keys,
        }
    }

    /// This key as pyca/verified-garbage's AES routines take it: the 240
    /// bytes whose first `16 * (rounds + 1)` are the FIPS 197 key schedule,
    /// and the number of rounds, 10, 12, or 14.
    pub(crate) fn vg_schedule(&self) -> (*const [u8; 240], usize) {
        let rounds = match self {
            Self::Aes128(_) => 10,
            Self::Aes192(_) => 12,
            Self::Aes256(_) => 14,
        };
        (self.as_aes_key().cast(), rounds)
    }

    /// This key as BoringSSL's `AES_KEY`, for its AES-GCM kernels.
    pub(crate) fn as_aes_key(&self) -> *const u8 {
        match self {
            Self::Aes128(a128) => (a128 as *const AesKey128).cast(),
            Self::Aes192(a192) => (a192 as *const AesKey192).cast(),
            Self::Aes256(a256) => (a256 as *const AesKey256).cast(),
        }
    }

    #[target_feature(enable = "avx512f")]
    pub(crate) fn round_keys_512(&self) -> RoundKeys512 {
        match self {
            Self::Aes128(AesKey128 {
                round_keys: [a, b, c, d, e, f, g, h, i, j, k],
                ..
            }) => RoundKeys512::Aes128([
                broadcast_block(a),
                broadcast_block(b),
                broadcast_block(c),
                broadcast_block(d),
                broadcast_block(e),
                broadcast_block(f),
                broadcast_block(g),
                broadcast_block(h),
                broadcast_block(i),
                broadcast_block(j),
                broadcast_block(k),
            ]),
            Self::Aes192(a192) => {
                let mut rks = [_mm512_setzero_si512(); 13];
                for (out, rk) in rks.iter_mut().zip(&a192.round_keys) {
                    *out = broadcast_block(rk);
                }
                RoundKeys512::Aes192(rks)
            }
            Self::Aes256(AesKey256 {
                round_keys: [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o],
                ..
            }) => RoundKeys512::Aes256([
                broadcast_block(a),
                broadcast_block(b),
                broadcast_block(c),
                broadcast_block(d),
                broadcast_block(e),
                broadcast_block(f),
                broadcast_block(g),
                broadcast_block(h),
                broadcast_block(i),
                broadcast_block(j),
                broadcast_block(k),
                broadcast_block(l),
                broadcast_block(m),
                broadcast_block(n),
                broadcast_block(o),
            ]),
        }
    }
}

pub(crate) enum RoundKeys512 {
    Aes128([__m512i; 11]),
    Aes192([__m512i; 13]),
    Aes256([__m512i; 15]),
}

impl RoundKeys512 {
    pub(crate) fn split(&self) -> (__m512i, &[__m512i], __m512i) {
        match self {
            Self::Aes128(rks) => (rks[0], &rks[1..10], rks[10]),
            Self::Aes192(rks) => (rks[0], &rks[1..12], rks[12]),
            Self::Aes256(rks) => (rks[0], &rks[1..14], rks[14]),
        }
    }
}

/// Copies the round keys at the indices listed, each by its own 16-byte move.
///
/// LLVM makes `memcpy` of a loop or an array's move, whose wider loads stall
/// until the stores of the schedule just written reach the cache. That took up
/// to twice the time to set up a key.
macro_rules! round_keys {
    ($schedule:ident: $($i:literal)*) => { [$(one_store($schedule[$i])),*] };
}

/// An AES-128 key for AES-NI, which only a `HaveAesHardware` token builds.
///
/// Laid out as BoringSSL's `AES_KEY`: round key `i` at byte `16 * i`, and at
/// byte 240 the number of rounds less one, as AES-NI code counts them.
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct AesKey128 {
    round_keys: [[u8; 16]; 10 + 1],
    /// Opaque padding reserved by the `AES_KEY` assembly ABI.
    unused: [u8; 64],
    rounds: u32,
}

impl AesKey128 {
    // Out of line, so that it writes the key in its place. Inlined, LLVM may
    // build the key aside and copy it, which adds about an eighth to the time.
    #[inline(never)]
    pub(crate) fn new(key: &[u8; 16], _: HaveAesHardware) -> Self {
        let mut schedule = [[0; 16]; 10 + 1];
        // SAFETY: the token proves the CPU has AES-NI and SSSE3.
        unsafe { aes128_expand(&mut schedule, key) };
        Self {
            round_keys: round_keys!(schedule: 0 1 2 3 4 5 6 7 8 9 10),
            unused: [0; 64],
            rounds: 9,
        }
    }

    #[must_use]
    #[inline]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut out = [0; 16];
        // SAFETY: only a `HaveAesHardware` token builds `self`.
        unsafe { aes128_encrypt(&mut out, block, &self.round_keys) };
        out
    }

    /// The inverse cipher's key, as [`HwDecKey`] holds it.
    fn new_inverse(key: &[u8; 16], _: HaveAesHardware) -> Self {
        let mut schedule = [[0; 16]; 10 + 1];
        // SAFETY: the token proves the CPU has AES-NI and SSSE3.
        unsafe { aes128_expand(&mut schedule, key) };
        let mut inverse = [[0; 16]; 10 + 1];
        // SAFETY: as above.
        unsafe { aes128_invert(&mut inverse, &schedule) };
        Self {
            round_keys: round_keys!(inverse: 0 1 2 3 4 5 6 7 8 9 10),
            unused: [0; 64],
            rounds: 9,
        }
    }
}

/// An AES-192 key for AES-NI, which only a `HaveAesHardware` token builds.
///
/// Laid out as BoringSSL's `AES_KEY`, as [`AesKey128`] is.
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct AesKey192 {
    round_keys: [[u8; 16]; 12 + 1],
    /// Opaque padding reserved by the `AES_KEY` assembly ABI.
    unused: [u8; 32],
    rounds: u32,
}

impl AesKey192 {
    // Out of line for the same reason as `AesKey128::new`.
    #[inline(never)]
    pub(crate) fn new(key: &[u8; 24], _: HaveAesHardware) -> Self {
        let mut schedule = [[0; 16]; 12 + 1];
        // SAFETY: the token proves the CPU has AES-NI and SSSE3.
        unsafe { aes192_expand(&mut schedule, key) };
        Self {
            round_keys: round_keys!(schedule: 0 1 2 3 4 5 6 7 8 9 10 11 12),
            unused: [0; 32],
            rounds: 11,
        }
    }

    #[must_use]
    #[inline]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut out = [0; 16];
        // SAFETY: only a `HaveAesHardware` token builds `self`.
        unsafe { aes192_encrypt(&mut out, block, &self.round_keys) };
        out
    }

    /// The inverse cipher's key, as [`HwDecKey`] holds it.
    fn new_inverse(key: &[u8; 24], _: HaveAesHardware) -> Self {
        let mut schedule = [[0; 16]; 12 + 1];
        // SAFETY: the token proves the CPU has AES-NI and SSSE3.
        unsafe { aes192_expand(&mut schedule, key) };
        let mut inverse = [[0; 16]; 12 + 1];
        // SAFETY: as above.
        unsafe { aes192_invert(&mut inverse, &schedule) };
        Self {
            round_keys: round_keys!(inverse: 0 1 2 3 4 5 6 7 8 9 10 11 12),
            unused: [0; 32],
            rounds: 11,
        }
    }
}

#[target_feature(enable = "avx512f")]
fn broadcast_block(block: &[u8; 16]) -> __m512i {
    // SAFETY: the caller's feature token enables AVX-512 and `block` is a
    // complete round key.
    unsafe { _mm512_broadcast_i32x4(_mm_loadu_si128(block.as_ptr().cast())) }
}

/// An AES-256 key for AES-NI, which only a `HaveAesHardware` token builds.
///
/// Laid out as BoringSSL's `AES_KEY`, as [`AesKey128`] is.
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct AesKey256 {
    round_keys: [[u8; 16]; 14 + 1],
    rounds: u32,
}

const _: () = assert!(core::mem::offset_of!(AesKey128, rounds) == 240);
const _: () = assert!(core::mem::offset_of!(AesKey192, rounds) == 240);
const _: () = assert!(core::mem::offset_of!(AesKey256, rounds) == 240);
const _: () = assert!(size_of::<AesKey128>() == 256);
const _: () = assert!(size_of::<AesKey192>() == 256);
const _: () = assert!(size_of::<AesKey256>() == 256);

impl AesKey256 {
    // Out of line for the same reason as `AesKey128::new`.
    #[inline(never)]
    pub(crate) fn new(key: &[u8; 32], _: HaveAesHardware) -> Self {
        let mut schedule = [[0; 16]; 14 + 1];
        // SAFETY: the token proves the CPU has AES-NI and SSSE3.
        unsafe { aes256_expand(&mut schedule, key) };
        Self {
            round_keys: round_keys!(schedule: 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14),
            rounds: 13,
        }
    }

    #[must_use]
    #[inline]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut out = [0; 16];
        // SAFETY: only a `HaveAesHardware` token builds `self`.
        unsafe { aes256_encrypt(&mut out, block, &self.round_keys) };
        out
    }

    /// The inverse cipher's key, as [`HwDecKey`] holds it.
    fn new_inverse(key: &[u8; 32], _: HaveAesHardware) -> Self {
        let mut schedule = [[0; 16]; 14 + 1];
        // SAFETY: the token proves the CPU has AES-NI and SSSE3.
        unsafe { aes256_expand(&mut schedule, key) };
        let mut inverse = [[0; 16]; 14 + 1];
        // SAFETY: as above.
        unsafe { aes256_invert(&mut inverse, &schedule) };
        Self {
            round_keys: round_keys!(inverse: 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14),
            rounds: 13,
        }
    }
}

/// AES-128's 11 round keys.
///
/// The instructions are those of pyca/verified-garbage's
/// `vg_aes_expand_key_scratch_aesni` (commit
/// c692639e134fb199aac147ef6883c4f064390d62), whose proof
/// `proofs/Rind/X86_64/AesNiExpand.lean` reuses. Copyright (c) Individual
/// contributors, licensed Apache-2.0 OR BSD-3-Clause.
#[target_feature(enable = "aes,ssse3")]
#[inline(never)]
fn aes128_expand(out: &mut [[u8; 16]; 11], key: &[u8; 16]) {
    // SAFETY: the target features are enabled. The block reads the 16 bytes of
    // `key` and writes the 176 of `out`.
    unsafe {
        core::arch::asm!(
            // Round constants 1 to 0x80, one in every word of each of xmm5 to xmm12.
            "pcmpeqd xmm5, xmm5",
            "psrld xmm5, 31",
            "movdqa xmm6, xmm5",
            "paddd xmm6, xmm6",
            "movdqa xmm7, xmm6",
            "paddd xmm7, xmm7",
            "movdqa xmm8, xmm7",
            "paddd xmm8, xmm8",
            "movdqa xmm9, xmm8",
            "paddd xmm9, xmm9",
            "movdqa xmm10, xmm9",
            "paddd xmm10, xmm10",
            "movdqa xmm11, xmm10",
            "paddd xmm11, xmm11",
            "movdqa xmm12, xmm11",
            "paddd xmm12, xmm12",
            // 0x1b in every word of xmm13, and 0x36 of xmm14.
            "movdqa xmm13, xmm5",
            "pxor xmm13, xmm6",
            "pxor xmm13, xmm8",
            "pxor xmm13, xmm9",
            "movdqa xmm14, xmm13",
            "paddd xmm14, xmm14",
            // xmm0 spreads word 3, rotated by a byte, to every word.
            "movabs rax, 0x0c0f0e0d0c0f0e0d",
            "movq xmm0, rax",
            "punpcklqdq xmm0, xmm0",
            "movdqu xmm1, [rdi]",
            "movdqu [rdx], xmm1",
            // Round key 1.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm5",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 16], xmm1",
            // Round key 2.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm6",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 32], xmm1",
            // Round key 3.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm7",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 48], xmm1",
            // Round key 4.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm8",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 64], xmm1",
            // Round key 5.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm9",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 80], xmm1",
            // Round key 6.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm10",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 96], xmm1",
            // Round key 7.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm11",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 112], xmm1",
            // Round key 8.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm12",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 128], xmm1",
            // Round key 9.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm13",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 144], xmm1",
            // Round key 10.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm14",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 160], xmm1",
            in("rdi") key.as_ptr(),
            in("rdx") out.as_mut_ptr(),
            out("rax") _,
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            out("xmm9") _,
            out("xmm10") _,
            out("xmm11") _,
            out("xmm12") _,
            out("xmm13") _,
            out("xmm14") _,
            out("xmm15") _,
            options(nostack),
        );
    }
}

/// AES-192's 13 round keys.
///
/// Each is stored whole, so that a 16-byte load of it does not stall.
#[target_feature(enable = "aes,ssse3")]
#[inline(never)]
fn aes192_expand(out: &mut [[u8; 16]; 13], key: &[u8; 24]) {
    // SAFETY: the target features are enabled. The block reads the 24 bytes of
    // `key` and writes the 208 of `out`.
    unsafe {
        core::arch::asm!(
            // Round constants 1 to 0x80, one in every word of each of xmm5 to xmm12.
            "pcmpeqd xmm5, xmm5",
            "psrld xmm5, 31",
            "movdqa xmm6, xmm5",
            "paddd xmm6, xmm6",
            "movdqa xmm7, xmm6",
            "paddd xmm7, xmm7",
            "movdqa xmm8, xmm7",
            "paddd xmm8, xmm8",
            "movdqa xmm9, xmm8",
            "paddd xmm9, xmm9",
            "movdqa xmm10, xmm9",
            "paddd xmm10, xmm10",
            "movdqa xmm11, xmm10",
            "paddd xmm11, xmm11",
            "movdqa xmm12, xmm11",
            "paddd xmm12, xmm12",
            // xmm0 spreads word 1, rotated by a byte, to every word.
            "movabs rax, 0x0407060504070605",
            "movq xmm0, rax",
            "punpcklqdq xmm0, xmm0",
            "movdqu xmm1, [rdi]",
            "mov rax, [rdi + 16]",
            "movq xmm2, rax",
            "movdqu [rdx], xmm1",
            // Words 6 to 11.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm5",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqa xmm13, xmm2",
            "punpcklqdq xmm13, xmm1",
            "movdqu [rdx + 16], xmm13",
            "pshufd xmm3, xmm1, 0xff",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqa xmm13, xmm2",
            "palignr xmm13, xmm1, 8",
            "movdqu [rdx + 32], xmm13",
            // Words 12 to 17.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm6",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 48], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            // Words 18 to 23.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm7",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqa xmm13, xmm2",
            "punpcklqdq xmm13, xmm1",
            "movdqu [rdx + 64], xmm13",
            "pshufd xmm3, xmm1, 0xff",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqa xmm13, xmm2",
            "palignr xmm13, xmm1, 8",
            "movdqu [rdx + 80], xmm13",
            // Words 24 to 29.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm8",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 96], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            // Words 30 to 35.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm9",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqa xmm13, xmm2",
            "punpcklqdq xmm13, xmm1",
            "movdqu [rdx + 112], xmm13",
            "pshufd xmm3, xmm1, 0xff",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqa xmm13, xmm2",
            "palignr xmm13, xmm1, 8",
            "movdqu [rdx + 128], xmm13",
            // Words 36 to 41.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm10",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 144], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            // Words 42 to 47.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm11",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqa xmm13, xmm2",
            "punpcklqdq xmm13, xmm1",
            "movdqu [rdx + 160], xmm13",
            "pshufd xmm3, xmm1, 0xff",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqa xmm13, xmm2",
            "palignr xmm13, xmm1, 8",
            "movdqu [rdx + 176], xmm13",
            // Words 48 to 51.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm12",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 192], xmm1",
            in("rdi") key.as_ptr(),
            in("rdx") out.as_mut_ptr(),
            out("rax") _,
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            out("xmm9") _,
            out("xmm10") _,
            out("xmm11") _,
            out("xmm12") _,
            out("xmm13") _,
            out("xmm14") _,
            out("xmm15") _,
            options(nostack),
        );
    }
}

/// AES-256's 15 round keys.
///
/// The instructions are verified-garbage's, as [`aes128_expand`]'s are.
#[target_feature(enable = "aes,ssse3")]
#[inline(never)]
fn aes256_expand(out: &mut [[u8; 16]; 15], key: &[u8; 32]) {
    // SAFETY: the target features are enabled. The block reads the 32 bytes of
    // `key` and writes the 240 of `out`.
    unsafe {
        core::arch::asm!(
            // Round constants 1 to 0x80, one in every word of each of xmm5 to xmm12.
            "pcmpeqd xmm5, xmm5",
            "psrld xmm5, 31",
            "movdqa xmm6, xmm5",
            "paddd xmm6, xmm6",
            "movdqa xmm7, xmm6",
            "paddd xmm7, xmm7",
            "movdqa xmm8, xmm7",
            "paddd xmm8, xmm8",
            "movdqa xmm9, xmm8",
            "paddd xmm9, xmm9",
            "movdqa xmm10, xmm9",
            "paddd xmm10, xmm10",
            "movdqa xmm11, xmm10",
            "paddd xmm11, xmm11",
            "movdqa xmm12, xmm11",
            "paddd xmm12, xmm12",
            // xmm0 spreads word 3, rotated by a byte, to every word.
            "movabs rax, 0x0c0f0e0d0c0f0e0d",
            "movq xmm0, rax",
            "punpcklqdq xmm0, xmm0",
            "pxor xmm15, xmm15",
            "movdqu xmm1, [rdi]",
            "movdqu xmm2, [rdi + 16]",
            "movdqu [rdx], xmm1",
            "movdqu [rdx + 16], xmm2",
            // Round keys 2 and 3.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm5",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 32], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "aesenclast xmm3, xmm15",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 8",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 48], xmm2",
            // Round keys 4 and 5.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm6",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 64], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "aesenclast xmm3, xmm15",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 8",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 80], xmm2",
            // Round keys 6 and 7.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm7",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 96], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "aesenclast xmm3, xmm15",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 8",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 112], xmm2",
            // Round keys 8 and 9.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm8",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 128], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "aesenclast xmm3, xmm15",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 8",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 144], xmm2",
            // Round keys 10 and 11.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm9",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 160], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "aesenclast xmm3, xmm15",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 8",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 176], xmm2",
            // Round keys 12 and 13.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm10",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 192], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "aesenclast xmm3, xmm15",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 8",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 208], xmm2",
            // Round key 14.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm11",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 224], xmm1",
            in("rdi") key.as_ptr(),
            in("rdx") out.as_mut_ptr(),
            out("rax") _,
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            out("xmm9") _,
            out("xmm10") _,
            out("xmm11") _,
            out("xmm12") _,
            out("xmm13") _,
            out("xmm14") _,
            out("xmm15") _,
            options(nostack),
        );
    }
}

/// The equivalent inverse cipher's AES-128 round keys, from the cipher's.
#[target_feature(enable = "aes")]
#[inline(never)]
fn aes128_invert(inverse: &mut [[u8; 16]; 11], round_keys: &[[u8; 16]; 11]) {
    // SAFETY: the target features are enabled. The block writes the 176
    // bytes of `inverse`, and reads as many of `round_keys`. It leaves some of
    // xmm0 to xmm15 alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            "movdqu xmm0, [rsi + 160]",
            "movdqu [rdi], xmm0",
            "movdqu xmm0, [rsi + 144]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 16], xmm0",
            "movdqu xmm0, [rsi + 128]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 32], xmm0",
            "movdqu xmm0, [rsi + 112]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 48], xmm0",
            "movdqu xmm0, [rsi + 96]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 64], xmm0",
            "movdqu xmm0, [rsi + 80]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 80], xmm0",
            "movdqu xmm0, [rsi + 64]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 96], xmm0",
            "movdqu xmm0, [rsi + 48]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 112], xmm0",
            "movdqu xmm0, [rsi + 32]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 128], xmm0",
            "movdqu xmm0, [rsi + 16]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 144], xmm0",
            "movdqu xmm0, [rsi]",
            "movdqu [rdi + 160], xmm0",
            in("rdi") inverse.as_mut_ptr(),
            in("rsi") round_keys.as_ptr(),
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            out("xmm9") _,
            out("xmm10") _,
            out("xmm11") _,
            out("xmm12") _,
            out("xmm13") _,
            out("xmm14") _,
            out("xmm15") _,
            options(nostack),
        );
    }
}

/// The equivalent inverse cipher's AES-192 round keys, from the cipher's.
#[target_feature(enable = "aes")]
#[inline(never)]
fn aes192_invert(inverse: &mut [[u8; 16]; 13], round_keys: &[[u8; 16]; 13]) {
    // SAFETY: the target features are enabled. The block writes the 208
    // bytes of `inverse`, and reads as many of `round_keys`. It leaves some of
    // xmm0 to xmm15 alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            "movdqu xmm0, [rsi + 192]",
            "movdqu [rdi], xmm0",
            "movdqu xmm0, [rsi + 176]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 16], xmm0",
            "movdqu xmm0, [rsi + 160]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 32], xmm0",
            "movdqu xmm0, [rsi + 144]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 48], xmm0",
            "movdqu xmm0, [rsi + 128]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 64], xmm0",
            "movdqu xmm0, [rsi + 112]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 80], xmm0",
            "movdqu xmm0, [rsi + 96]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 96], xmm0",
            "movdqu xmm0, [rsi + 80]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 112], xmm0",
            "movdqu xmm0, [rsi + 64]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 128], xmm0",
            "movdqu xmm0, [rsi + 48]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 144], xmm0",
            "movdqu xmm0, [rsi + 32]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 160], xmm0",
            "movdqu xmm0, [rsi + 16]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 176], xmm0",
            "movdqu xmm0, [rsi]",
            "movdqu [rdi + 192], xmm0",
            in("rdi") inverse.as_mut_ptr(),
            in("rsi") round_keys.as_ptr(),
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            out("xmm9") _,
            out("xmm10") _,
            out("xmm11") _,
            out("xmm12") _,
            out("xmm13") _,
            out("xmm14") _,
            out("xmm15") _,
            options(nostack),
        );
    }
}

/// The equivalent inverse cipher's AES-256 round keys, from the cipher's.
#[target_feature(enable = "aes")]
#[inline(never)]
fn aes256_invert(inverse: &mut [[u8; 16]; 15], round_keys: &[[u8; 16]; 15]) {
    // SAFETY: the target features are enabled. The block writes the 240
    // bytes of `inverse`, and reads as many of `round_keys`. It leaves some of
    // xmm0 to xmm15 alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            "movdqu xmm0, [rsi + 224]",
            "movdqu [rdi], xmm0",
            "movdqu xmm0, [rsi + 208]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 16], xmm0",
            "movdqu xmm0, [rsi + 192]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 32], xmm0",
            "movdqu xmm0, [rsi + 176]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 48], xmm0",
            "movdqu xmm0, [rsi + 160]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 64], xmm0",
            "movdqu xmm0, [rsi + 144]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 80], xmm0",
            "movdqu xmm0, [rsi + 128]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 96], xmm0",
            "movdqu xmm0, [rsi + 112]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 112], xmm0",
            "movdqu xmm0, [rsi + 96]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 128], xmm0",
            "movdqu xmm0, [rsi + 80]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 144], xmm0",
            "movdqu xmm0, [rsi + 64]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 160], xmm0",
            "movdqu xmm0, [rsi + 48]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 176], xmm0",
            "movdqu xmm0, [rsi + 32]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 192], xmm0",
            "movdqu xmm0, [rsi + 16]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 208], xmm0",
            "movdqu xmm0, [rsi]",
            "movdqu [rdi + 224], xmm0",
            in("rdi") inverse.as_mut_ptr(),
            in("rsi") round_keys.as_ptr(),
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            out("xmm9") _,
            out("xmm10") _,
            out("xmm11") _,
            out("xmm12") _,
            out("xmm13") _,
            out("xmm14") _,
            out("xmm15") _,
            options(nostack),
        );
    }
}

/// Encrypts one block with AES-128.
#[inline(always)]
unsafe fn aes128_encrypt(out: &mut [u8; 16], block: &[u8; 16], round_keys: &[[u8; 16]; 11]) {
    // SAFETY: the caller checked AES-NI. The routine writes the 16 bytes of
    // `out`, and reads the 16 of `block` and the 176 of `round_keys`.
    unsafe { asm_call!(unsafe extern "sysv64" aes128_encrypt_asm(out, block, round_keys)) }
}

/// The code of [`aes128_encrypt`].
#[unsafe(naked)]
unsafe extern "sysv64" fn aes128_encrypt_asm(
    out: *mut [u8; 16],
    block: *const [u8; 16],
    round_keys: *const [[u8; 16]; 11],
) {
    core::arch::naked_asm!(
        "movdqu xmm0, [rsi]",
        "movdqu xmm1, [rdx]",
        "pxor xmm0, xmm1",
        "movdqu xmm1, [rdx + 16]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 32]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 48]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 64]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 80]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 96]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 112]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 128]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 144]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 160]",
        "aesenclast xmm0, xmm1",
        "movdqu [rdi], xmm0",
        "ret",
    )
}

/// Encrypts one block with AES-192.
#[inline(always)]
unsafe fn aes192_encrypt(out: &mut [u8; 16], block: &[u8; 16], round_keys: &[[u8; 16]; 13]) {
    // SAFETY: the caller checked AES-NI. The routine writes the 16 bytes of
    // `out`, and reads the 16 of `block` and the 208 of `round_keys`.
    unsafe { asm_call!(unsafe extern "sysv64" aes192_encrypt_asm(out, block, round_keys)) }
}

/// The code of [`aes192_encrypt`].
#[unsafe(naked)]
unsafe extern "sysv64" fn aes192_encrypt_asm(
    out: *mut [u8; 16],
    block: *const [u8; 16],
    round_keys: *const [[u8; 16]; 13],
) {
    core::arch::naked_asm!(
        "movdqu xmm0, [rsi]",
        "movdqu xmm1, [rdx]",
        "pxor xmm0, xmm1",
        "movdqu xmm1, [rdx + 16]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 32]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 48]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 64]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 80]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 96]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 112]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 128]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 144]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 160]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 176]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 192]",
        "aesenclast xmm0, xmm1",
        "movdqu [rdi], xmm0",
        "ret",
    )
}

/// Encrypts one block with AES-256.
#[inline(always)]
unsafe fn aes256_encrypt(out: &mut [u8; 16], block: &[u8; 16], round_keys: &[[u8; 16]; 15]) {
    // SAFETY: the caller checked AES-NI. The routine writes the 16 bytes of
    // `out`, and reads the 16 of `block` and the 240 of `round_keys`.
    unsafe { asm_call!(unsafe extern "sysv64" aes256_encrypt_asm(out, block, round_keys)) }
}

/// The code of [`aes256_encrypt`].
#[unsafe(naked)]
unsafe extern "sysv64" fn aes256_encrypt_asm(
    out: *mut [u8; 16],
    block: *const [u8; 16],
    round_keys: *const [[u8; 16]; 15],
) {
    core::arch::naked_asm!(
        "movdqu xmm0, [rsi]",
        "movdqu xmm1, [rdx]",
        "pxor xmm0, xmm1",
        "movdqu xmm1, [rdx + 16]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 32]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 48]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 64]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 80]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 96]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 112]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 128]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 144]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 160]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 176]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 192]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 208]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 224]",
        "aesenclast xmm0, xmm1",
        "movdqu [rdi], xmm0",
        "ret",
    )
}

/// As [`aes128_encrypt`], of a block passed in registers.
#[inline(always)]
unsafe fn aes128_encrypt_words(out: &mut [u8; 16], block: &[u8; 16], round_keys: &[[u8; 16]; 11]) {
    let block = u128::from_ne_bytes(*block);
    // SAFETY: the caller checked AES-NI. The routine writes the 16 bytes of
    // `out`, and reads the 176 of `round_keys`.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes128_encrypt_words_asm(out, block as u64, round_keys, (block >> 64) as u64))
    }
}

/// The code of [`aes128_encrypt_words`].
#[unsafe(naked)]
unsafe extern "sysv64" fn aes128_encrypt_words_asm(
    out: *mut [u8; 16],
    low: u64,
    round_keys: *const [[u8; 16]; 11],
    high: u64,
) {
    core::arch::naked_asm!(
        "movq xmm0, rsi",
        "movq xmm1, rcx",
        "punpcklqdq xmm0, xmm1",
        "movdqu xmm1, [rdx]",
        "pxor xmm0, xmm1",
        "movdqu xmm1, [rdx + 16]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 32]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 48]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 64]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 80]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 96]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 112]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 128]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 144]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 160]",
        "aesenclast xmm0, xmm1",
        "movdqu [rdi], xmm0",
        "ret",
    )
}

/// As [`aes192_encrypt`], of a block passed in registers.
#[inline(always)]
unsafe fn aes192_encrypt_words(out: &mut [u8; 16], block: &[u8; 16], round_keys: &[[u8; 16]; 13]) {
    let block = u128::from_ne_bytes(*block);
    // SAFETY: the caller checked AES-NI. The routine writes the 16 bytes of
    // `out`, and reads the 208 of `round_keys`.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes192_encrypt_words_asm(out, block as u64, round_keys, (block >> 64) as u64))
    }
}

/// The code of [`aes192_encrypt_words`].
#[unsafe(naked)]
unsafe extern "sysv64" fn aes192_encrypt_words_asm(
    out: *mut [u8; 16],
    low: u64,
    round_keys: *const [[u8; 16]; 13],
    high: u64,
) {
    core::arch::naked_asm!(
        "movq xmm0, rsi",
        "movq xmm1, rcx",
        "punpcklqdq xmm0, xmm1",
        "movdqu xmm1, [rdx]",
        "pxor xmm0, xmm1",
        "movdqu xmm1, [rdx + 16]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 32]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 48]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 64]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 80]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 96]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 112]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 128]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 144]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 160]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 176]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 192]",
        "aesenclast xmm0, xmm1",
        "movdqu [rdi], xmm0",
        "ret",
    )
}

/// As [`aes256_encrypt`], of a block passed in registers.
#[inline(always)]
unsafe fn aes256_encrypt_words(out: &mut [u8; 16], block: &[u8; 16], round_keys: &[[u8; 16]; 15]) {
    let block = u128::from_ne_bytes(*block);
    // SAFETY: the caller checked AES-NI. The routine writes the 16 bytes of
    // `out`, and reads the 240 of `round_keys`.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes256_encrypt_words_asm(out, block as u64, round_keys, (block >> 64) as u64))
    }
}

/// The code of [`aes256_encrypt_words`].
#[unsafe(naked)]
unsafe extern "sysv64" fn aes256_encrypt_words_asm(
    out: *mut [u8; 16],
    low: u64,
    round_keys: *const [[u8; 16]; 15],
    high: u64,
) {
    core::arch::naked_asm!(
        "movq xmm0, rsi",
        "movq xmm1, rcx",
        "punpcklqdq xmm0, xmm1",
        "movdqu xmm1, [rdx]",
        "pxor xmm0, xmm1",
        "movdqu xmm1, [rdx + 16]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 32]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 48]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 64]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 80]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 96]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 112]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 128]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 144]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 160]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 176]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 192]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 208]",
        "aesenc xmm0, xmm1",
        "movdqu xmm1, [rdx + 224]",
        "aesenclast xmm0, xmm1",
        "movdqu [rdi], xmm0",
        "ret",
    )
}

/// Decrypts one block with AES-128.
#[target_feature(enable = "aes")]
#[inline(never)]
fn aes128_decrypt(out: &mut [u8; 16], block: &[u8; 16], round_keys: &[[u8; 16]; 11]) {
    let block = u128::from_ne_bytes(*block);
    // SAFETY: the target features are enabled. The block writes the 16 bytes
    // of `out`, and reads the 176 of `round_keys`. It leaves some of xmm0 to
    // xmm15 alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            "movq xmm0, rax",
            "movq xmm1, rcx",
            "punpcklqdq xmm0, xmm1",
            "movdqu xmm1, [rdx]",
            "pxor xmm0, xmm1",
            "movdqu xmm1, [rdx + 16]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 32]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 48]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 64]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 80]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 96]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 112]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 128]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 144]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 160]",
            "aesdeclast xmm0, xmm1",
            "movdqu [rdi], xmm0",
            in("rdi") out.as_mut_ptr(),
            in("rdx") round_keys.as_ptr(),
            in("rax") block as u64,
            in("rcx") (block >> 64) as u64,
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            out("xmm9") _,
            out("xmm10") _,
            out("xmm11") _,
            out("xmm12") _,
            out("xmm13") _,
            out("xmm14") _,
            out("xmm15") _,
            options(nostack),
        );
    }
}

/// Decrypts one block with AES-192.
#[target_feature(enable = "aes")]
#[inline(never)]
fn aes192_decrypt(out: &mut [u8; 16], block: &[u8; 16], round_keys: &[[u8; 16]; 13]) {
    let block = u128::from_ne_bytes(*block);
    // SAFETY: the target features are enabled. The block writes the 16 bytes
    // of `out`, and reads the 208 of `round_keys`. It leaves some of xmm0 to
    // xmm15 alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            "movq xmm0, rax",
            "movq xmm1, rcx",
            "punpcklqdq xmm0, xmm1",
            "movdqu xmm1, [rdx]",
            "pxor xmm0, xmm1",
            "movdqu xmm1, [rdx + 16]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 32]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 48]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 64]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 80]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 96]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 112]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 128]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 144]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 160]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 176]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 192]",
            "aesdeclast xmm0, xmm1",
            "movdqu [rdi], xmm0",
            in("rdi") out.as_mut_ptr(),
            in("rdx") round_keys.as_ptr(),
            in("rax") block as u64,
            in("rcx") (block >> 64) as u64,
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            out("xmm9") _,
            out("xmm10") _,
            out("xmm11") _,
            out("xmm12") _,
            out("xmm13") _,
            out("xmm14") _,
            out("xmm15") _,
            options(nostack),
        );
    }
}

/// Decrypts one block with AES-256.
#[target_feature(enable = "aes")]
#[inline(never)]
fn aes256_decrypt(out: &mut [u8; 16], block: &[u8; 16], round_keys: &[[u8; 16]; 15]) {
    let block = u128::from_ne_bytes(*block);
    // SAFETY: the target features are enabled. The block writes the 16 bytes
    // of `out`, and reads the 240 of `round_keys`. It leaves some of xmm0 to
    // xmm15 alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            "movq xmm0, rax",
            "movq xmm1, rcx",
            "punpcklqdq xmm0, xmm1",
            "movdqu xmm1, [rdx]",
            "pxor xmm0, xmm1",
            "movdqu xmm1, [rdx + 16]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 32]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 48]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 64]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 80]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 96]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 112]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 128]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 144]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 160]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 176]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 192]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 208]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 224]",
            "aesdeclast xmm0, xmm1",
            "movdqu [rdi], xmm0",
            in("rdi") out.as_mut_ptr(),
            in("rdx") round_keys.as_ptr(),
            in("rax") block as u64,
            in("rcx") (block >> 64) as u64,
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            out("xmm9") _,
            out("xmm10") _,
            out("xmm11") _,
            out("xmm12") _,
            out("xmm13") _,
            out("xmm14") _,
            out("xmm15") _,
            options(nostack),
        );
    }
}

/// Read one round key without requiring an aligned reference.
#[inline]
pub(super) fn load_stored(block: &[u8; 16]) -> __m128i {
    // SAFETY: SSE2 is baseline and the array contains all 16 readable bytes.
    unsafe { _mm_loadu_si128(block.as_ptr().cast()) }
}

/// `v`'s bytes, the lowest first, as `_mm_storeu_si128` stores them.
#[inline]
pub(super) fn store(v: __m128i) -> [u8; 16] {
    // SAFETY: every x86_64 CPU has SSE2
    let (lo, hi) = unsafe {
        (
            _mm_cvtsi128_si64(v) as u64,
            _mm_cvtsi128_si64(_mm_unpackhi_epi64(v, v)) as u64,
        )
    };
    (u128::from(hi) << 64 | u128::from(lo)).to_le_bytes()
}

#[cfg(all(test, rind_abi_check, rind_std))]
#[test]
fn abi() {
    if HaveAesHardware::check().is_some() {
        // SAFETY: AES-NI and SSSE3 were checked above.
        unsafe {
            crate::low::abi::call!(unsafe aes128_expand, &mut [[0; 16]; 11], &[1; 16]);
            crate::low::abi::call!(unsafe aes128_invert, &mut [[0; 16]; 11], &[[1; 16]; 11]);
            crate::low::abi::call!(unsafe aes128_decrypt, &mut [0; 16], &[1; 16], &[[1; 16]; 11]);
            crate::low::abi::call!(unsafe aes192_expand, &mut [[0; 16]; 13], &[1; 24]);
            crate::low::abi::call!(unsafe aes192_invert, &mut [[0; 16]; 13], &[[1; 16]; 13]);
            crate::low::abi::call!(unsafe aes192_decrypt, &mut [0; 16], &[1; 16], &[[1; 16]; 13]);
            crate::low::abi::call!(unsafe aes256_expand, &mut [[0; 16]; 15], &[1; 32]);
            crate::low::abi::call!(unsafe aes256_invert, &mut [[0; 16]; 15], &[[1; 16]; 15]);
            crate::low::abi::call!(unsafe aes256_decrypt, &mut [0; 16], &[1; 16], &[[1; 16]; 15]);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::low::ct::{into_public, into_secret};

    #[test]
    fn test_block_128() {
        let context = AesKey::new(&[
            0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d,
            0x0e, 0x0f,
        ]);
        let block = [
            0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd,
            0xee, 0xff,
        ];
        assert_eq!(
            context.encrypt_block(&block),
            [
                0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4,
                0xc5, 0x5a
            ]
        );
    }

    #[test]
    fn test_block_256() {
        let context = AesKey::new(&[
            0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d,
            0x0e, 0x0f, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b,
            0x1c, 0x1d, 0x1e, 0x1f,
        ]);
        let block = [
            0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd,
            0xee, 0xff,
        ];
        assert_eq!(
            context.encrypt_block(&block),
            [
                0x8e, 0xa2, 0xb7, 0xca, 0x51, 0x67, 0x45, 0xbf, 0xea, 0xfc, 0x49, 0x90, 0x4b, 0x49,
                0x60, 0x89
            ]
        );
    }

    // Every other test sees only the path the CPU picks, so AES-NI is checked
    // against vpaes here, for each key size, on secrets `admin/ctgrind` checks
    // it handles in constant time; `aes_ctr` and `aes_gcm` compare their modes.
    #[test]
    fn hw_matches_vpaes() {
        let (Some(_), Some(ssse3)) = (HaveAesHardware::check(), HaveSsse3::check()) else {
            return;
        };
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        for (key_len, seed) in [16, 24, 32].into_iter().zip(1..) {
            let mut key = bytes(key_len, seed);
            low::ct::secret_slice(&mut key);
            let hw = AesKey::new(&key);
            assert!(matches!(hw, AesKey::Hw(_)));
            let vpaes = AesKey::Vpaes(VpaesKey::new(&key, ssse3));
            let hw_dec = AesDecKey::new(&key);
            assert!(matches!(hw_dec, AesDecKey::Hw(_)));
            let vpaes_dec = AesDecKey::Vpaes(VpaesDecKey::new(&key, ssse3));
            for block_seed in 0..64 {
                let block: [u8; 16] = into_secret(bytes(16, block_seed).try_into().unwrap());
                assert_eq!(
                    into_public(vpaes.encrypt_block(&block)),
                    into_public(hw.encrypt_block(&block)),
                    "{key_len}-byte key, block {block_seed}"
                );
                let (mut by_vpaes, mut by_hw) = (block, block);
                vpaes_dec.decrypt_block(&mut by_vpaes);
                hw_dec.decrypt_block(&mut by_hw);
                assert_eq!(
                    into_public(by_vpaes),
                    into_public(by_hw),
                    "{key_len}-byte key, inverse of block {block_seed}"
                );
            }
        }
    }

    // Each decryption path the CPU offers must invert encryption, which the
    // tests above hold to AES on every path.
    #[test]
    fn every_path_decrypts() {
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        for (key_len, seed) in [16, 24, 32].into_iter().zip(1..) {
            let key = bytes(key_len, seed);
            let enc = AesKey::new(&key);
            let mut paths = vec![AesDecKey::Nohw(NohwKey::new(&key))];
            if let Some(token) = HaveSsse3::check() {
                paths.push(AesDecKey::Vpaes(VpaesDecKey::new(&key, token)));
            }
            if HaveAesHardware::check().is_some() {
                let hw = AesDecKey::new(&key);
                assert!(matches!(hw, AesDecKey::Hw(_)));
                paths.push(hw);
            }
            for block_seed in 0..4 {
                let block: [u8; 16] = bytes(16, block_seed).try_into().unwrap();
                let ct = enc.encrypt_block(&block);
                for (i, dec) in paths.iter().enumerate() {
                    let mut pt = ct;
                    dec.decrypt_block(&mut pt);
                    assert_eq!(
                        pt, block,
                        "{key_len}-byte key, path {i}, block {block_seed}"
                    );
                }
            }
        }
    }
}
