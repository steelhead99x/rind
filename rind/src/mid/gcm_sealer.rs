// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! AES-GCM sealing of one message in pieces, from separate AES-CTR and GHASH
//! passes: the one-shot kernels finish the tag in the same call, and the
//! proven ones cannot stop part way without voiding their proofs.

use super::aes::check_gcm_lengths;
use super::aes_gcm::AesGcm;
use crate::Error;
use crate::low::{self, Entry, Zeroable, ZeroableBorrow};

/// The most message bytes AES-GCM seals: its 32-bit counter runs from 2,
/// after the block that masks the tag.
const MAX_LEN: u64 = (1 << 36) - 32;

/// Whole blocks of counter mode between GHASH passes, so GHASH reads them
/// back from cache: aws-lc's `GHASH_CHUNK` of 3 KiB.
const CHUNK_BLOCKS: usize = 192;

/// An AES-GCM seal under way: the message so far is encrypted, and all but
/// its last partial block hashed.
pub(crate) struct GcmSealer<'a> {
    key: ZeroableBorrow<'a, AesGcm>,
    nonce: [u8; 12],
    /// The counter of the next keystream block, which wraps to 0 only once
    /// the message reaches its limit and takes no more blocks.
    counter: u32,
    /// GHASH's state, in GCM's byte order.
    xi: [u8; 16],
    /// The block the message so far ends in, when it is not whole blocks:
    /// its ciphertext so far, then the keystream that has not been used.
    block: [u8; 16],
    aad_len: u64,
    len: u64,
}

// All zeroes is a valid value: `ZeroableBorrow` is `None`, and every other
// field is bytes or an integer.
impl Zeroable for GcmSealer<'_> {}

impl<'a> GcmSealer<'a> {
    /// Starts sealing a message under `key` and `nonce`, after hashing `aad`.
    ///
    /// Fails with [`Error::WrongLength`] if `aad` is 2^61 bytes or longer.
    #[expect(
        clippy::indexing_slicing,
        reason = "as_chunks leaves a tail under 16 bytes"
    )]
    pub(crate) fn new(key: &'a AesGcm, nonce: &[u8; 12], aad: &[u8]) -> Result<Self, Error> {
        check_gcm_lengths(aad.len(), 0)?;
        let _entry = Entry::new_secret();
        let mut xi = [0u8; 16];
        let (blocks, tail) = aad.as_chunks::<16>();
        key.ghash(&mut xi, blocks);
        if !tail.is_empty() {
            let mut last = [0u8; 16];
            last[..tail.len()].copy_from_slice(tail);
            key.ghash(&mut xi, &[last]);
        }
        Ok(Self {
            key: ZeroableBorrow::new(key),
            nonce: *nonce,
            counter: 2,
            xi,
            block: [0; 16],
            aad_len: aad.len() as u64,
            len: 0,
        })
    }

    /// Encrypts the next piece of the message in place.
    ///
    /// Fails with [`Error::WrongLength`], leaving `inout` unchanged, if the
    /// message would pass 2^36 - 32 bytes.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "len % 16 < 16, so 16 - pos does not wrap"
    )]
    pub(crate) fn update(&mut self, inout: &mut [u8]) -> Result<(), Error> {
        let len = self
            .len
            .checked_add(inout.len() as u64)
            .filter(|&len| len <= MAX_LEN)
            .ok_or(Error::WrongLength)?;
        let _entry = Entry::new_secret();
        let key = self.key.get();

        // First, the rest of a block the last piece ended in.
        let pos = (self.len % 16) as usize;
        let (head, rest) = inout.split_at_mut(((16 - pos) % 16).min(inout.len()));
        for (byte, stream) in head.iter_mut().zip(self.block.iter_mut().skip(pos)) {
            *byte ^= *stream;
            *stream = *byte;
        }
        if pos != 0 && pos + head.len() == 16 {
            key.ghash(&mut self.xi, &[self.block]);
        }

        let (blocks, tail) = rest.as_chunks_mut::<16>();
        for chunk in blocks.chunks_mut(CHUNK_BLOCKS) {
            key.ctr(&self.nonce, self.counter, chunk.as_flattened_mut());
            key.ghash(&mut self.xi, chunk);
            self.counter = self.counter.wrapping_add(chunk.len() as u32);
        }

        // A partial block keeps the rest of its keystream for the next piece.
        if !tail.is_empty() {
            self.block = [0; 16];
            key.ctr(&self.nonce, self.counter, &mut self.block);
            self.counter = self.counter.wrapping_add(1);
            for (byte, stream) in tail.iter_mut().zip(&mut self.block) {
                *byte ^= *stream;
                *stream = *byte;
            }
        }

        self.len = len;
        low::ct::public_slice(inout);
        Ok(())
    }

    /// The key's length in bytes, which names its algorithm.
    pub(crate) fn key_len(&self) -> usize {
        self.key.get().key_len()
    }

    /// Hashes the last partial block, padded, and the lengths, and returns
    /// the tag.
    pub(crate) fn finish(&mut self) -> [u8; 16] {
        let _entry = Entry::new_secret();
        let key = self.key.get();
        let pos = (self.len % 16) as usize;
        if pos != 0 {
            for stream in self.block.iter_mut().skip(pos) {
                *stream = 0;
            }
            key.ghash(&mut self.xi, &[self.block]);
        }
        let lengths = (u128::from(self.aad_len) << 67) | (u128::from(self.len) << 3);
        key.ghash(&mut self.xi, &[lengths.to_be_bytes()]);

        // The first counter block's keystream masks the hash.
        let mut tag = self.xi;
        key.ctr(&self.nonce, 1, &mut tag);
        low::ct::public_slice(&mut tag);
        tag
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod test;
