// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! HKDF (HMAC-based Key Derivation Function).
//!
//! HKDF is standardized in [RFC 5869](https://datatracker.ietf.org/doc/html/rfc5869).

use core::fmt;
use core::marker::PhantomData;

use super::digest::{Digest, MAX_OUTPUT_LEN};
use super::hmac;
use crate::low::Entry;
use crate::{Error, aead};

/// An HKDF algorithm, chosen by one of this module's constants.
#[derive(Debug, PartialEq, Eq)]
pub struct Algorithm(&'static hmac::Algorithm);

impl Algorithm {
    /// The HMAC this HKDF is built on.
    pub(crate) fn hmac(&self) -> &'static hmac::Algorithm {
        self.0
    }

    /// The hash's output length, a pseudorandom key's.
    pub(crate) fn hash_len(&self) -> usize {
        self.0.tag_len()
    }
}

/// HKDF-SHA1, for legacy protocols only.
///
/// Like HMAC, HKDF does not rely on SHA-1's broken collision resistance, but
/// new protocols should pick a SHA-2 hash.
pub static HKDF_SHA1: Algorithm = Algorithm(&hmac::HMAC_SHA1);

/// HKDF-SHA256.
pub static HKDF_SHA256: Algorithm = Algorithm(&hmac::HMAC_SHA256);

/// HKDF-SHA384.
pub static HKDF_SHA384: Algorithm = Algorithm(&hmac::HMAC_SHA384);

/// HKDF-SHA512.
pub static HKDF_SHA512: Algorithm = Algorithm(&hmac::HMAC_SHA512);

/// A salt, keyed once and reused for every secret it extracts from.
pub struct Salt(hmac::Key);

impl Salt {
    /// Keys `algorithm` with `value`; an empty `value` is RFC 5869's absent salt.
    pub fn new(algorithm: &'static Algorithm, value: &[u8]) -> Self {
        Self(hmac::Key::new(algorithm.0, value))
    }

    /// Extracts a pseudorandom key from `secret` (HKDF-Extract).
    #[must_use]
    pub fn extract(&self, secret: &[u8]) -> Prk {
        let _entry = Entry::new_secret();
        let prk = hmac::sign(&self.0, secret);
        Prk(hmac::Key::new(self.0.algorithm(), prk.as_ref()))
    }
}

impl fmt::Debug for Salt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Salt")
            .field("algorithm", &self.0.id())
            .finish_non_exhaustive()
    }
}

/// A pseudorandom key, from which [`Prk::expand`] and [`Prk::fill`] derive any number of keys; wiped on drop.
//
// Held as an HMAC key so each expand block skips the two key compressions.
#[derive(Clone)]
pub struct Prk(hmac::Key);

impl Prk {
    /// Takes `bytes` as a pseudorandom key for `algorithm`, skipping
    /// HKDF-Extract, as when a protocol's key schedule hands one over.
    pub fn new(algorithm: &'static Algorithm, bytes: &[u8]) -> Self {
        Self(hmac::Key::new(algorithm.0, bytes))
    }

    /// Derives a key for the concatenation of `info` (HKDF-Expand).
    #[must_use]
    pub fn expand<L: KeyType>(&self, info: &[&[u8]], key_type: L) -> L::Output {
        let mut buf = [0u8; MAX_OUTPUT_LEN];
        #[expect(
            clippy::indexing_slicing,
            reason = "sealed key types take at most MAX_OUTPUT_LEN bytes, well below 255 hash outputs"
        )]
        let bytes = &mut buf[..L::key_len(&key_type, Internal(()))];
        self.expand_into(info, bytes);
        key_type.from_bytes(Internal(()), bytes)
    }

    /// Fills `out` with HKDF-Expand's output for the concatenation of `info`.
    ///
    /// Fails with [`Error::WrongLength`], leaving `out` unchanged, if `out`
    /// is more than 255 hash outputs.
    pub fn fill(&self, info: &[&[u8]], out: &mut [u8]) -> Result<(), Error> {
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "tag_len is at most 64, so 255 times it fits in usize"
        )]
        if out.len() > 255 * self.0.algorithm().tag_len() {
            return Err(Error::WrongLength);
        }
        self.expand_into(info, out);
        Ok(())
    }

    // Fills `out`, at most 255 hash outputs: `fill` checks, and every key
    // `expand` names is shorter.
    fn expand_into(&self, info: &[&[u8]], out: &mut [u8]) {
        let _entry = Entry::new_secret();
        let mut block = finish_block(&mut self.0.start(), info, 1);
        self.write_blocks(info, out, 0, &mut block, 1);
    }

    /// Fills `out` from `offset` on with `block`, HKDF-Expand's block
    /// `counter`, and those after it.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "offset <= out.len(), len fits both slices, and a block after this one is at most the 255th"
    )]
    fn write_blocks(
        &self,
        info: &[&[u8]],
        out: &mut [u8],
        offset: usize,
        block: &mut Digest,
        counter: u8,
    ) {
        let tag = (*block).as_ref();
        let len = tag.len().min(out.len() - offset);
        let next = offset + len;
        out[offset..next].copy_from_slice(&tag[..len]);
        if next < out.len() {
            self.next_block(info, block, counter + 1);
            self.write_blocks(info, out, next, block, counter + 1);
        }
    }

    /// Replaces `block`, the one before, with HKDF-Expand's block `counter`.
    ///
    /// Out of line, since `write_blocks` compiles to a loop only while no
    /// buffer is in its frame.
    #[inline(never)]
    fn next_block(&self, info: &[&[u8]], block: &mut Digest, counter: u8) {
        let mut ctx = self.0.start();
        ctx.update((*block).as_ref());
        *block = finish_block(&mut ctx, info, counter);
    }
}

// `write_blocks` and `update_parts` recurse, since Aeneas translates no loop
// with a slice of borrows in scope. Each calls itself last, so it compiles to
// a loop.

/// HKDF-Expand's block `counter`, from `ctx`, which holds the block before it.
fn finish_block(ctx: &mut hmac::Streaming, info: &[&[u8]], counter: u8) -> Digest {
    update_parts(ctx, info, 0);
    ctx.update(&[counter]);
    ctx.finish()
}

/// Gives `ctx` each of `parts` from `i` on.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < parts.len()"
)]
fn update_parts(ctx: &mut hmac::Streaming, parts: &[&[u8]], i: usize) {
    if i < parts.len() {
        ctx.update(parts[i]);
        update_parts(ctx, parts, i + 1);
    }
}

mod sealed {
    pub trait Sealed {}
}

/// The algorithm of a key derived by [`Prk::expand`].
pub trait KeyType: sealed::Sealed {
    /// The key this algorithm produces.
    type Output;

    // Only expand can supply the token and guarantee the exact byte count.
    #[doc(hidden)]
    fn key_len(algorithm: &Self, _: Internal) -> usize;
    #[doc(hidden)]
    #[expect(
        clippy::wrong_self_convention,
        reason = "the algorithm selects the key constructor"
    )]
    fn from_bytes(self, _: Internal, bytes: &[u8]) -> Self::Output;
}

/// Only this module can supply the token for constructing an exact-length key.
pub struct Internal(());

impl fmt::Debug for Prk {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Prk")
            .field("algorithm", &self.0.id())
            .finish_non_exhaustive()
    }
}

// Charon can root a translation at a module, but not at an impl on a
// reference. Aeneas calls every reference SharedStaticAlgorithm, and names an
// impl on `PhantomData` for no type it holds, so name colliding impls
// explicitly. The portable proof omits AEAD while retaining header protection.
//
// An AEAD algorithm is a type with no values, which a key and a
// header-protection key both take, so `PhantomData` of the key names what to
// derive.
mod aead_key {
    use super::*;

    #[cfg_attr(rind_kdf, aeneas::rename("AeadSealed"))]
    impl<A: aead::Algorithm> sealed::Sealed for PhantomData<aead::Key<A>> {}
    #[cfg_attr(rind_kdf, aeneas::rename("AeadKeyType"))]
    impl<A: aead::Algorithm> KeyType for PhantomData<aead::Key<A>> {
        type Output = aead::Key<A>;

        fn key_len(_: &Self, _: Internal) -> usize {
            A::KEY_LEN
        }

        fn from_bytes(self, _: Internal, bytes: &[u8]) -> Self::Output {
            aead::Key::expand(bytes)
        }
    }

    #[cfg_attr(rind_kdf, aeneas::rename("RandomizedSealed"))]
    impl sealed::Sealed for PhantomData<aead::RandomizedNonceKey> {}
    #[cfg_attr(rind_kdf, aeneas::rename("RandomizedKeyType"))]
    impl KeyType for PhantomData<aead::RandomizedNonceKey> {
        type Output = aead::RandomizedNonceKey;

        fn key_len(_: &Self, _: Internal) -> usize {
            32
        }

        #[expect(
            clippy::expect_used,
            reason = "HKDF fills the key_len bytes this type asks for"
        )]
        fn from_bytes(self, _: Internal, bytes: &[u8]) -> Self::Output {
            let bytes = bytes.try_into().expect("HKDF output is `key_len` bytes");
            aead::RandomizedNonceKey::new(bytes)
        }
    }
}

mod keys {
    use super::*;

    #[cfg_attr(rind_kdf, aeneas::rename("QuicSealed"))]
    impl<A: aead::quic::QuicAlgorithm> sealed::Sealed
        for PhantomData<aead::quic::HeaderProtectionKey<A>>
    {
    }
    #[cfg_attr(rind_kdf, aeneas::rename("QuicKeyType"))]
    impl<A: aead::quic::QuicAlgorithm> KeyType for PhantomData<aead::quic::HeaderProtectionKey<A>> {
        type Output = aead::quic::HeaderProtectionKey<A>;

        fn key_len(_: &Self, _: Internal) -> usize {
            A::KEY_LEN
        }

        fn from_bytes(self, _: Internal, bytes: &[u8]) -> Self::Output {
            aead::quic::HeaderProtectionKey::expand(bytes)
        }
    }

    #[cfg_attr(rind_kdf, aeneas::rename("HmacSealed"))]
    impl sealed::Sealed for &'static hmac::Algorithm {}
    impl KeyType for &'static hmac::Algorithm {
        type Output = hmac::Key;

        fn key_len(algorithm: &Self, _: Internal) -> usize {
            algorithm.tag_len()
        }

        fn from_bytes(self, _: Internal, bytes: &[u8]) -> Self::Output {
            hmac::Key::new(self, bytes)
        }
    }

    #[cfg_attr(rind_kdf, aeneas::rename("HkdfSealed"))]
    impl sealed::Sealed for &'static Algorithm {}
    impl KeyType for &'static Algorithm {
        type Output = Prk;

        fn key_len(algorithm: &Self, _: Internal) -> usize {
            algorithm.0.tag_len()
        }

        fn from_bytes(self, _: Internal, bytes: &[u8]) -> Self::Output {
            Prk::new(self, bytes)
        }
    }
}

#[cfg(test)]
mod test;
