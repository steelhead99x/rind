// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::num::NonZeroU32;

use crate::low::x86_64;
use crate::low::x86_64::cpu::{HaveAvx, HaveAvx2, HaveSha256, HaveSsse3, is_intel};
use crate::low::{pad, sha256_digest, split_tail};

/// The SHA-256 routine this CPU runs, with the proof it may.
#[derive(Clone, Copy)]
enum Path {
    Shaext(HaveSha256),
    Avx(HaveAvx),
    Avx2(HaveAvx2),
    Ssse3(HaveSsse3),
    Nohw,
}

pub(crate) fn sha256_compress_blocks(state: &mut [u32; 8], blocks: &[u8]) {
    match path() {
        Path::Shaext(token) => x86_64::sha256::sha256_compress_blocks_shaext(state, blocks, token),
        Path::Avx(token) => x86_64::sha256::sha256_compress_blocks_avx(state, blocks, token),
        Path::Avx2(token) => x86_64::sha256::sha256_compress_blocks_avx2(state, blocks, token),
        Path::Ssse3(token) => x86_64::sha256::sha256_compress_blocks_ssse3(state, blocks, token),
        Path::Nohw => x86_64::sha256::sha256_compress_blocks_nohw(state, blocks),
    }
}

/// The digest of `state` followed by `message`, padded and closed by `length`.
// Out of line, so `finish_with` stays small enough to inline.
#[inline(never)]
pub(crate) fn sha256_finish(state: &[u32; 8], message: &[u8], length: [u8; 8]) -> [u8; 32] {
    match path() {
        Path::Shaext(token) => x86_64::sha256::sha256_finish_shaext(state, message, length, token),
        _ => {
            let mut h = *state;
            sha256_compress_padded(&mut h, message, length);
            sha256_digest(&h)
        }
    }
}

/// Compresses the end of `message`, padded and closed by `length`, on the
/// routines that do not finish a hash themselves.
fn sha256_compress_padded(state: &mut [u32; 8], message: &[u8], length: [u8; 8]) {
    let (blocks, rest) = split_tail::<64, 8>(message);
    if !blocks.is_empty() {
        sha256_compress_blocks(state, blocks);
    }
    let mut last = [[0u8; 64]; 2];
    sha256_compress_blocks(state, pad(rest, length, &mut last));
}

/// PBKDF2-HMAC-SHA256's rounds after the first on the SHA extensions, where
/// this CPU has them.
#[derive(Clone, Copy)]
pub(crate) struct Sha256Pbkdf2(HaveSha256);

impl Sha256Pbkdf2 {
    /// The routine, if this CPU runs it.
    pub(crate) fn new() -> Option<Self> {
        HaveSha256::check().map(Self)
    }

    /// `rounds` more HMACs under the keyed states `inner` and `outer`, each
    /// of the one before, starting from `u`, returning `u` XORed with every
    /// one of them. Both states must be one block in, as HMAC keys them.
    pub(crate) fn rounds(
        self,
        inner: &[u32; 8],
        outer: &[u32; 8],
        u: &[u8; 32],
        rounds: NonZeroU32,
    ) -> [u8; 32] {
        x86_64::sha256::sha256_pbkdf2_rounds_shaext(inner, outer, u, rounds, self.0)
    }
}

/// The routine this CPU runs: a few tests of the features `cpu` read once.
#[inline]
fn path() -> Path {
    if let Some(token) = HaveSha256::check() {
        Path::Shaext(token)
    } else if let Some(token) = HaveAvx2::check() {
        Path::Avx2(token)
    } else if let Some(token) = HaveAvx::check().filter(|_| is_intel()) {
        Path::Avx(token)
    } else if let Some(token) = HaveSsse3::check() {
        Path::Ssse3(token)
    } else {
        Path::Nohw
    }
}
