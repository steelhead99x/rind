// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::chacha20::check_counter;
use crate::Error;
use crate::low::chacha20::ChaCha20;
use crate::low::poly1305::Unbounded as Poly1305;
use crate::low::{self, Entry, ZeroableBorrow, zeroable, zeroise};

/// A ChaCha20Poly1305 key.
///
/// See [RFC7539](https://datatracker.ietf.org/doc/html/rfc7539).
#[derive(Clone)]
pub(crate) struct ChaCha20Poly1305 {
    key: [u8; 32],
}

impl ChaCha20Poly1305 {
    /// Create a new [`ChaCha20Poly1305`] from 32 bytes of key material.
    pub(crate) fn new(mut key: [u8; 32]) -> Self {
        low::ct::secret_slice(&mut key);
        Self { key }
    }

    /// Encrypt the given message.
    ///
    /// On entry, `cipher_inout` contains the plaintext of the message.
    /// `nonce` contains the nonce, which must be unique for a given key.
    /// `aad` is the additionally-authenticated data.  It may be empty.
    ///
    /// On exit, `cipher_inout` contains the ciphertext of the message,
    /// and `tag_out` contains the authentication tag.
    ///
    /// Fails with [`Error::WrongLength`], leaving `cipher_inout` unchanged,
    /// if the message is longer than the 2^38 - 64 bytes its 32-bit block
    /// counter covers.
    pub(crate) fn encrypt(
        &self,
        nonce: &[u8; 12],
        aad: &[u8],
        cipher_inout: &mut [u8],
        tag_out: &mut [u8; 16],
    ) -> Result<(), Error> {
        let _entry = Entry::new_secret();
        // block 0 keys Poly1305
        check_counter(1, cipher_inout.len())?;
        *tag_out = low::chacha20poly1305::seal(&self.key, nonce, aad, cipher_inout);
        low::ct::public_slice(cipher_inout);
        low::ct::public_slice(tag_out);
        Ok(())
    }

    /// Decrypts and verifies the given message.
    ///
    /// On entry, `cipher_inout` contains the ciphertext of the message.
    /// `nonce` contains the nonce, which must match what was supplied
    /// when encrypting this message.
    /// `aad` is the additionally-authenticated data.  It may be empty.
    /// `tag` is the purported authentication tag.
    ///
    /// On success, `cipher_inout` contains the plaintext of the message,
    /// and `Ok(())` is returned.
    /// A message past [`Self::encrypt`]'s limit fails with
    /// `Err(Error::WrongLength)`, leaving `cipher_inout` unchanged.
    /// Otherwise, `Err(Error::DecryptFailed)` is returned and `cipher_inout`
    /// is cleared.
    pub(crate) fn decrypt(
        &self,
        nonce: &[u8; 12],
        aad: &[u8],
        cipher_inout: &mut [u8],
        tag: &[u8; 16],
    ) -> Result<(), Error> {
        let _entry = Entry::new_secret();
        check_counter(1, cipher_inout.len())?;
        let valid = low::chacha20poly1305::open(&self.key, nonce, aad, cipher_inout, tag);

        if low::ct::into_public(valid) {
            low::ct::public_slice(cipher_inout);
            Ok(())
        } else {
            // avoid unauthenticated plaintext leak
            cipher_inout.fill(0x00);
            Err(Error::DecryptFailed)
        }
    }
}

impl Drop for ChaCha20Poly1305 {
    fn drop(&mut self) {
        zeroise(&mut self.key);
    }
}

/// The most message bytes ChaCha20-Poly1305 seals: its 32-bit block counter
/// runs from 1, after the block that keys Poly1305.
const MAX_LEN: u64 = (1 << 38) - 64;

/// The bytes of keystream the backend's vector ChaCha20 computes at once, so
/// that the partial block a piece ends in costs no call of its own.
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
const GROUP: usize = 512;
/// As above: the 32-bit and portable backends gain nothing from groups.
#[cfg(not(any(rind_backend = "x86_64", rind_backend = "aarch64")))]
const GROUP: usize = 64;

/// A ChaCha20-Poly1305 seal under way, from separate ChaCha20 and Poly1305
/// passes: the one-pass kernels finish the tag in the same call. The message
/// so far is encrypted and fed to Poly1305, which holds a partial block.
pub(crate) struct ChaCha20Poly1305Sealer<'a> {
    key: ZeroableBorrow<'a, ChaCha20Poly1305>,
    state: State,
}

// SAFETY: all zeroes is a valid value: `ZeroableBorrow` is `None`, `Poly1305` is
// `Zeroable`, and every other field is bytes or an integer.
zeroable!(unsafe impl Zeroable for ChaCha20Poly1305Sealer<'_>);

impl<'a> ChaCha20Poly1305Sealer<'a> {
    /// Starts sealing a message under `key` and `nonce`, after hashing `aad`.
    pub(crate) fn new(key: &'a ChaCha20Poly1305, nonce: &[u8; 12], aad: &[u8]) -> Self {
        Self {
            key: ZeroableBorrow::new(key),
            state: State::new(key, nonce, aad),
        }
    }

    /// Encrypts the next piece of the message in place.
    ///
    /// Fails with [`Error::WrongLength`], leaving `inout` unchanged, if the
    /// message would pass 2^38 - 64 bytes.
    pub(crate) fn update(&mut self, inout: &mut [u8]) -> Result<(), Error> {
        self.state.update(self.key.get(), inout)
    }

    /// Pads the message, hashes the lengths, and returns the tag.
    pub(crate) fn finish(&mut self) -> [u8; 16] {
        self.state.finish()
    }
}

/// Everything a seal holds but its key, which each step takes by argument:
/// Aeneas translates these steps, but not a borrow held across them.
struct State {
    nonce: [u8; 12],
    /// The counter of the next keystream block, which wraps to 0 only once
    /// the message reaches its limit and takes no more blocks.
    counter: u32,
    poly: Poly1305,
    /// The keystream of the block the message so far ends in, when it is not
    /// whole blocks, after `len % 64` bytes that are not read again.
    block: [u8; 64],
    aad_len: u64,
    len: u64,
}

impl State {
    fn new(key: &ChaCha20Poly1305, nonce: &[u8; 12], aad: &[u8]) -> Self {
        let _entry = Entry::new_secret();
        // Block 0's first half keys Poly1305.
        let mut poly_key = [0u8; 32];
        chacha20(key, nonce, 0).cipher(&mut poly_key);
        let mut poly = Poly1305::new(&poly_key);
        poly.add_bytes(aad);
        add_padding(&mut poly, aad.len() as u64);

        Self {
            nonce: *nonce,
            counter: 1,
            poly,
            block: [0; 64],
            aad_len: aad.len() as u64,
            len: 0,
        }
    }

    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "len % 64 < 64, so 64 - pos does not wrap, and head <= inout.len()"
    )]
    fn update(&mut self, key: &ChaCha20Poly1305, inout: &mut [u8]) -> Result<(), Error> {
        let len = match self.len.checked_add(inout.len() as u64) {
            Some(len) if len <= MAX_LEN => len,
            _ => return Err(Error::WrongLength),
        };
        let _entry = Entry::new_secret();

        // First, the rest of a block the last piece ended in.
        let pos = (self.len % 64) as usize;
        let head = ((64 - pos) % 64).min(inout.len());
        xor_stream(&mut inout[..head], &self.block[pos..]);

        self.counter = cipher_rest(
            key,
            &self.nonce,
            self.counter,
            &mut self.block,
            &mut inout[head..],
        );

        self.poly.add_bytes(inout);
        self.len = len;
        low::ct::public_slice(inout);
        Ok(())
    }

    fn finish(&mut self) -> [u8; 16] {
        let _entry = Entry::new_secret();
        add_padding(&mut self.poly, self.len);
        self.poly.add_bytes(&self.aad_len.to_le_bytes());
        self.poly.add_bytes(&self.len.to_le_bytes());
        // A placeholder takes the state's place, so the sealer can still wipe
        // what it holds.
        let poly = core::mem::replace(&mut self.poly, Poly1305::new(&[0; 32]));
        let mut tag = poly.finish();
        low::ct::public_slice(&mut tag);
        tag
    }
}

/// ChaCha20 under `key` and `nonce` from block `counter`.
fn chacha20(key: &ChaCha20Poly1305, nonce: &[u8; 12], counter: u32) -> ChaCha20 {
    let mut counter_nonce = [0u8; 16];
    counter_nonce[..4].copy_from_slice(&counter.to_le_bytes());
    counter_nonce[4..].copy_from_slice(nonce);
    ChaCha20::new(&key.key, &counter_nonce)
}

/// Encrypts `rest`, which starts at block `counter`, and returns the next
/// block's counter. If `rest` ends in a partial block, `block` keeps that
/// block's keystream, after as many bytes as it holds, for the next piece.
#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "groups <= whole <= rest.len()"
)]
fn cipher_rest(
    key: &ChaCha20Poly1305,
    nonce: &[u8; 12],
    counter: u32,
    block: &mut [u8; 64],
    rest: &mut [u8],
) -> u32 {
    if rest.is_empty() {
        return counter;
    }
    let mut chacha = chacha20(key, nonce, counter);
    let whole = rest.len() / 64 * 64;
    let groups = whole / GROUP * GROUP;
    if whole == rest.len() {
        chacha.cipher(rest);
    } else if groups == whole {
        chacha.cipher(&mut rest[..whole]);
        *block = [0; 64];
        chacha.cipher(block);
        xor_stream(&mut rest[whole..], block);
    } else {
        chacha.cipher(&mut rest[..groups]);
        *block = cipher_last(&mut chacha, &mut rest[groups..]);
    }
    counter.wrapping_add(rest.len().div_ceil(64) as u32)
}

/// XORs the start of `stream` into `bytes`, which is no longer.
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    reason = "i < bytes.len() <= stream.len(), as the caller ensures"
)]
fn xor_stream(bytes: &mut [u8], stream: &[u8]) {
    let stream = &stream[..bytes.len()];
    for i in 0..stream.len() {
        bytes[i] ^= stream[i];
    }
}

/// Encrypts `last`, the blocks of a piece after its last whole group and the
/// partial block that follows them, and returns that partial block, which the
/// keystream it leaves unused follows.
// Out of line, so that `update` keeps its small frame for short pieces.
#[inline(never)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "GROUP is a multiple of 64 and 0 < last.len() < GROUP, so 64 <= end <= GROUP"
)]
fn cipher_last(chacha: &mut ChaCha20, last: &mut [u8]) -> [u8; 64] {
    let end = last.len().div_ceil(64) * 64;
    let mut group = [0u8; GROUP];
    group[..last.len()].copy_from_slice(last);
    chacha.cipher(&mut group[..end]);
    last.copy_from_slice(&group[..last.len()]);
    let mut block = [0; 64];
    block.copy_from_slice(&group[end - 64..end]);
    block
}

/// Hashes the zeroes that pad `len` bytes to a whole Poly1305 block.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "len % 16 < 16, so (16 - len % 16) % 16 is in 0..16, within the 16 zeroes"
)]
fn add_padding(poly: &mut Poly1305, len: u64) {
    poly.add_bytes(&[0u8; 16][..((16 - len % 16) % 16) as usize]);
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod test;
