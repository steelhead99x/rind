// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;
use core::mem::ManuallyDrop;
use core::panic::{RefUnwindSafe, UnwindSafe};

use super::sealed::Cipher;
use super::{Aes128Gcm, Aes192Gcm, Aes256Gcm, Algorithm, Nonce, TAG_LEN, append_tag_room};
use crate::Error;
use crate::low::{zeroable, zeroise_value};
use crate::mid::aes::check_gcm_iv;
use crate::mid::aes_gcm::AesGcm;
use crate::mid::gcm_sealer;

/// An AES-GCM algorithm: [`Aes128Gcm`], [`Aes192Gcm`], or [`Aes256Gcm`].
pub trait AesGcmAlgorithm: Algorithm<Inner = AesGcm> {}

impl AesGcmAlgorithm for Aes128Gcm {}
impl AesGcmAlgorithm for Aes192Gcm {}
impl AesGcmAlgorithm for Aes256Gcm {}

/// How long an AES-GCM tag is: one of NIST SP 800-38D's lengths, named in bits.
///
/// A forger's every try at a `t`-bit tag succeeds with probability 2^-t, and
/// each forgery against a short tag also helps recover the authentication key
/// (Ferguson, "Authentication weaknesses in GCM"). Keep [`TagLength::Full`]
/// unless a protocol fixes a shorter tag; SP 800-38D's Appendix C bounds how
/// much one key may open under 32- and 64-bit tags.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
#[repr(u8)]
pub enum TagLength {
    /// The whole 128-bit tag.
    Full,
    /// The first 120 bits of the tag.
    Truncated120,
    /// The first 112 bits of the tag.
    Truncated112,
    /// The first 104 bits of the tag.
    Truncated104,
    /// The first 96 bits of the tag.
    Truncated96,
    /// The first 64 bits of the tag.
    Truncated64,
    /// The first 32 bits of the tag.
    Truncated32,
}

impl TagLength {
    fn bytes(self) -> usize {
        match self {
            Self::Full => 16,
            Self::Truncated120 => 15,
            Self::Truncated112 => 14,
            Self::Truncated104 => 13,
            Self::Truncated96 => 12,
            Self::Truncated64 => 8,
            Self::Truncated32 => 4,
        }
    }
}

/// An AES-GCM IV of any length but zero, which the caller promises seals
/// only once under a key.
///
/// It is not `Clone`, so one value seals at most one message.
#[must_use = "a GCM IV must be used for one operation"]
pub struct Iv<'a>(&'a [u8]);

impl<'a> Iv<'a> {
    /// Wraps `iv`, which the caller promises is never reused with the same
    /// key, failing with [`Error::WrongLength`] if it is empty or past GCM's
    /// limit of 2^61 - 1 bytes.
    pub fn assume_unique_for_key(iv: &'a [u8]) -> Result<Self, Error> {
        check_gcm_iv(iv)?;
        Ok(Self(iv))
    }
}

impl fmt::Debug for Iv<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Iv").finish_non_exhaustive()
    }
}

/// An AES-GCM key that takes an IV of any length and makes tags of one
/// [`TagLength`], as WebCrypto's AES-GCM does; wiped on drop.
///
/// Prefer [`super::Key`], whose 96-bit nonces and full tags are what
/// protocols use; GCM hashes an IV of any other length into its counter,
/// which weakens its bounds. The caller owns IV uniqueness, as for a
/// [`super::Nonce`]. Each call takes its associated data in parts, as
/// [`super::Key`]'s do.
pub struct Key<A: AesGcmAlgorithm> {
    // An `aead::Key`, so a 96-bit IV takes its path, compiled as when it had
    // no other caller.
    key: ManuallyDrop<super::Key<A>>,
    tag_len: TagLength,
}

// All-zero is an `aead::Key` of zeroes and a full tag, as `Zeroable`
// requires. The key owns no memory beyond itself, so its own
// drop would only wipe what this one does; `ManuallyDrop` skips that second
// pass.
impl<A: AesGcmAlgorithm> Drop for Key<A> {
    fn drop(&mut self) {
        // Wipes the padding too, not only the key.
        zeroise_value(self);
    }
}

// SAFETY: all-zero is an all-zero `aead::Key` and a full tag.
zeroable!(unsafe impl<A: AesGcmAlgorithm> Zeroable for Key<A>);

impl<A: AesGcmAlgorithm> fmt::Debug for Key<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Key")
            .field("algorithm", &format_args!("{}", A::NAME))
            .finish_non_exhaustive()
    }
}

impl<A: AesGcmAlgorithm> Key<A> {
    /// Expands `key`, to make tags of `tag_len`.
    pub fn new(key: &A::KeyBytes, tag_len: TagLength) -> Self {
        Self {
            key: ManuallyDrop::new(super::Key::new(key)),
            tag_len,
        }
    }

    fn aes_gcm(&self) -> &AesGcm {
        &self.key.0
    }

    /// The length of this key's tags, in bytes.
    pub fn tag_len(&self) -> usize {
        self.tag_len.bytes()
    }

    /// Encrypts `in_out` in place under `iv` and returns the tag.
    ///
    /// Fails with [`Error::WrongLength`], leaving `in_out` unchanged, if
    /// `aad` or `in_out` is past GCM's limit: 2^61 - 1 and 2^36 - 32 bytes.
    pub fn seal_in_place_separate_tag(
        &self,
        iv: Iv<'_>,
        aad: &[&[u8]],
        in_out: &mut [u8],
    ) -> Result<Tag, Error> {
        let mut tag = Tag {
            bytes: [0; TAG_LEN],
            len: self.tag_len(),
        };
        #[expect(
            clippy::indexing_slicing,
            reason = "tag.len is a TagLength's byte count, at most 16 = tag.bytes.len()"
        )]
        match iv.0.try_into() {
            Ok(nonce) => {
                let nonce = Nonce::assume_unique_for_key(nonce);
                tag.bytes = self.key.seal_in_place_separate_tag(nonce, aad, in_out)?.0;
                // `Tag` holds none of the bytes it leaves out.
                tag.bytes[tag.len..].fill(0);
            }
            Err(_) => {
                gcm_sealer::seal_any(self.aes_gcm(), iv.0, aad, in_out, &mut tag.bytes[..tag.len])?
            }
        }
        Ok(tag)
    }

    /// Encrypts `in_out` in place under `iv` and appends the tag to it.
    ///
    /// Fails as [`Self::seal_in_place_separate_tag`] does, and with
    /// [`Error::WrongLength`], sealing nothing, if extending `in_out` by a tag
    /// does not make it exactly that much longer.
    pub fn seal_in_place_append_tag<InOut>(
        &self,
        iv: Iv<'_>,
        aad: &[&[u8]],
        in_out: &mut InOut,
    ) -> Result<(), Error>
    where
        InOut: AsMut<[u8]> + for<'a> Extend<&'a u8>,
    {
        // Before `in_out` grows, which cannot be undone.
        let len = in_out.as_mut().len();
        AesGcm::check_lengths(aad, len)?;
        let Some(in_out) = append_tag_room(in_out, len, self.tag_len()) else {
            return Err(Error::WrongLength);
        };
        let (in_out, room) = in_out.split_at_mut(len);
        let tag = self.seal_in_place_separate_tag(iv, aad, in_out)?;
        room.copy_from_slice(tag.as_ref());
        Ok(())
    }

    /// Decrypts and verifies `in_out`, the ciphertext followed by its tag of
    /// [`Self::tag_len`] bytes, and returns the plaintext at its front.
    ///
    /// Fails with [`Error::DecryptFailed`] if `in_out` is shorter than a tag
    /// or does not verify, clearing the ciphertext in the latter case, and
    /// with [`Error::WrongLength`], leaving `in_out` unchanged, past the
    /// sealing limits, or if `iv` is empty or past GCM's limit of 2^61 - 1
    /// bytes.
    ///
    /// A `Vec` given as `in_out` keeps its length, tag included. Use the slice
    /// this returns, or truncate the `Vec` to that slice's length.
    pub fn open_in_place<'a>(
        &self,
        iv: &[u8],
        aad: &[&[u8]],
        in_out: &'a mut [u8],
    ) -> Result<&'a mut [u8], Error> {
        let Some(at) = in_out.len().checked_sub(self.tag_len()) else {
            return Err(Error::DecryptFailed);
        };
        let (in_out, tag) = in_out.split_at_mut(at);
        match self.open(iv, aad, tag, in_out) {
            Ok(()) => Ok(in_out),
            Err(e) => Err(e),
        }
    }

    /// Decrypts and verifies `in_out` against the separate `tag`, and returns
    /// the plaintext.
    ///
    /// Fails with [`Error::WrongLength`], leaving `in_out` unchanged, if
    /// `tag` is not [`Self::tag_len`] bytes, past the sealing limits, or if
    /// `iv` is empty or past GCM's limit of 2^61 - 1 bytes, and with
    /// [`Error::DecryptFailed`], clearing `in_out`, if it does not verify.
    pub fn open_in_place_separate_tag<'a>(
        &self,
        iv: &[u8],
        aad: &[&[u8]],
        tag: &[u8],
        in_out: &'a mut [u8],
    ) -> Result<&'a mut [u8], Error> {
        if tag.len() != self.tag_len() {
            return Err(Error::WrongLength);
        }
        match self.open(iv, aad, tag, in_out) {
            Ok(()) => Ok(in_out),
            Err(e) => Err(e),
        }
    }

    /// Opens `in_out` against `tag`, of this key's length.
    fn open(&self, iv: &[u8], aad: &[&[u8]], tag: &[u8], in_out: &mut [u8]) -> Result<(), Error> {
        let key = self.aes_gcm();
        match (iv.try_into(), tag.try_into()) {
            (Ok(nonce), Ok(tag)) => Cipher::open(key, nonce, aad, in_out, tag),
            // This refuses an `iv` of a length GCM does not take.
            _ => gcm_sealer::open_any(key, iv, aad, in_out, tag),
        }
    }
}

impl<A: AesGcmAlgorithm> UnwindSafe for Key<A> {}
impl<A: AesGcmAlgorithm> RefUnwindSafe for Key<A> {}

/// A tag [`Key`] sealed, of its [`TagLength`].
#[must_use = "a message does not open without its tag"]
#[derive(Clone, Copy)]
pub struct Tag {
    bytes: [u8; TAG_LEN],
    len: usize,
}

impl fmt::Debug for Tag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Tag")
            .field("len", &self.len)
            .finish_non_exhaustive()
    }
}

impl AsRef<[u8]> for Tag {
    #[expect(
        clippy::indexing_slicing,
        reason = "len is a TagLength's byte count, at most 16 = bytes.len()"
    )]
    fn as_ref(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A truncated tag keeps none of the bytes it leaves out, whichever path
    /// its IV's length takes.
    #[test]
    fn truncated_tag_holds_only_its_bytes() {
        let full = Key::<Aes128Gcm>::new(&[1; 16], TagLength::Full);
        let short = Key::<Aes128Gcm>::new(&[1; 16], TagLength::Truncated32);
        for iv in [&[2; 12][..], &[2; 16]] {
            let seal = |key: &Key<_>| {
                let iv = Iv::assume_unique_for_key(iv).unwrap();
                key.seal_in_place_separate_tag(iv, &[], &mut [3; 20])
                    .unwrap()
            };
            let tag = seal(&short);
            assert_eq!(tag.as_ref(), &seal(&full).as_ref()[..4]);
            assert_eq!(tag.bytes[4..], [0; 12]);
        }
    }
}
