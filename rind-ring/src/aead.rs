//! Authenticated encryption with associated data.
//!
//! ring's OpenSSH ChaCha20-Poly1305 (`chacha20_poly1305_openssh`) is not
//! offered: rind refuses it, having no SSH consumer.

use core::fmt;
use core::ops::RangeFrom;

use rind::aead::Algorithm as _;

use crate::{error, hkdf};

pub mod quic;

/// An AEAD algorithm, chosen by one of this module's statics.
pub struct Algorithm {
    id: AlgorithmId,
}

#[expect(non_camel_case_types, reason = "named as ring names its algorithms")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AlgorithmId {
    AES_128_GCM,
    AES_256_GCM,
    CHACHA20_POLY1305,
}

impl AlgorithmId {
    fn key_len(self) -> usize {
        match self {
            Self::AES_128_GCM => rind::aead::Aes128Gcm::KEY_LEN,
            Self::AES_256_GCM => rind::aead::Aes256Gcm::KEY_LEN,
            Self::CHACHA20_POLY1305 => rind::aead::ChaCha20Poly1305::KEY_LEN,
        }
    }
}

impl Algorithm {
    /// The length of a key, in bytes.
    pub fn key_len(&self) -> usize {
        self.id.key_len()
    }

    /// The length of a tag, in bytes.
    pub fn tag_len(&self) -> usize {
        TAG_LEN
    }

    /// The length of a nonce, in bytes.
    pub fn nonce_len(&self) -> usize {
        NONCE_LEN
    }
}

impl fmt::Debug for Algorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.id.fmt(f)
    }
}

impl PartialEq for Algorithm {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for Algorithm {}

/// An AEAD key is [`Algorithm::key_len`] bytes.
impl hkdf::KeyType for &'static Algorithm {
    fn len(&self) -> usize {
        self.key_len()
    }
}

/// AES-128 in GCM mode.
pub static AES_128_GCM: Algorithm = Algorithm {
    id: AlgorithmId::AES_128_GCM,
};

/// AES-256 in GCM mode.
pub static AES_256_GCM: Algorithm = Algorithm {
    id: AlgorithmId::AES_256_GCM,
};

/// ChaCha20-Poly1305, from RFC 8439.
pub static CHACHA20_POLY1305: Algorithm = Algorithm {
    id: AlgorithmId::CHACHA20_POLY1305,
};

/// The length of a nonce, in bytes, for every algorithm.
pub const NONCE_LEN: usize = 12;

/// The longest tag of any algorithm, in bytes.
pub const MAX_TAG_LEN: usize = TAG_LEN;

const TAG_LEN: usize = 16;

/// A nonce, which the caller promises seals only once under a key.
pub struct Nonce([u8; NONCE_LEN]);

impl Nonce {
    /// Wraps `value`, failing unless it is [`NONCE_LEN`] bytes.
    pub fn try_assume_unique_for_key(value: &[u8]) -> Result<Self, error::Unspecified> {
        Ok(Self(value.try_into()?))
    }

    /// Wraps `value`, which the caller promises is never reused with the same key.
    pub fn assume_unique_for_key(value: [u8; NONCE_LEN]) -> Self {
        Self(value)
    }

    fn into_rind(self) -> rind::aead::Nonce {
        rind::aead::Nonce::assume_unique_for_key(self.0)
    }
}

impl AsRef<[u8; NONCE_LEN]> for Nonce {
    fn as_ref(&self) -> &[u8; NONCE_LEN] {
        &self.0
    }
}

/// A source of nonces for a [`SealingKey`] or [`OpeningKey`], each used once.
pub trait NonceSequence {
    /// Returns the next nonce, or fails once the sequence is exhausted.
    fn advance(&mut self) -> Result<Nonce, error::Unspecified>;
}

/// Associated data, authenticated but not encrypted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Aad<A>(A);

impl<A: AsRef<[u8]>> Aad<A> {
    /// Wraps `aad`.
    pub fn from(aad: A) -> Self {
        Self(aad)
    }
}

impl Aad<[u8; 0]> {
    /// No associated data.
    pub fn empty() -> Self {
        Self([])
    }
}

impl<A: AsRef<[u8]>> AsRef<[u8]> for Aad<A> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

/// An authentication tag.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct Tag([u8; TAG_LEN]);

impl AsRef<[u8]> for Tag {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl From<[u8; TAG_LEN]> for Tag {
    fn from(value: [u8; TAG_LEN]) -> Self {
        Self(value)
    }
}

/// Fails unless `value` is a tag's length.
impl TryFrom<&[u8]> for Tag {
    type Error = error::Unspecified;

    fn try_from(value: &[u8]) -> Result<Self, Self::Error> {
        Ok(Self(value.try_into()?))
    }
}

/// An expanded key of the algorithm picked at runtime; each kind wipes itself on
/// drop.
#[derive(Clone)]
enum Key {
    Aes128Gcm(rind::aead::Key<rind::aead::Aes128Gcm>),
    Aes256Gcm(rind::aead::Key<rind::aead::Aes256Gcm>),
    ChaCha20Poly1305(rind::aead::Key<rind::aead::ChaCha20Poly1305>),
}

/// Runs `$body` with `$key` the concrete key inside `$self`.
macro_rules! with_key {
    ($self:expr, $key:ident => $body:expr) => {
        match $self {
            Key::Aes128Gcm($key) => $body,
            Key::Aes256Gcm($key) => $body,
            Key::ChaCha20Poly1305($key) => $body,
        }
    };
}

impl Key {
    /// Expands `key`, failing unless it is `algorithm`'s key length.
    fn new(algorithm: AlgorithmId, key: &[u8]) -> Result<Self, error::Unspecified> {
        Ok(match algorithm {
            AlgorithmId::AES_128_GCM => Self::Aes128Gcm(rind::aead::Key::new(key.try_into()?)),
            AlgorithmId::AES_256_GCM => Self::Aes256Gcm(rind::aead::Key::new(key.try_into()?)),
            AlgorithmId::CHACHA20_POLY1305 => {
                Self::ChaCha20Poly1305(rind::aead::Key::new(key.try_into()?))
            }
        })
    }

    fn seal(
        &self,
        nonce: rind::aead::Nonce,
        aad: &[u8],
        in_out: &mut [u8],
    ) -> Result<rind::aead::Tag, rind::Error> {
        with_key!(self, key => key.seal_in_place_separate_tag(nonce, &[aad], in_out))
    }

    /// Opens `in_out`, or clears it when `tag` does not match.
    fn open(
        &self,
        nonce: &[u8; NONCE_LEN],
        aad: &[u8],
        tag: rind::aead::Tag,
        in_out: &mut [u8],
    ) -> Result<(), rind::Error> {
        with_key!(self, key => {
            key.open_in_place_separate_tag(nonce, &[aad], tag, in_out)
                .map(|_| ())
        })
    }
}

/// A key not yet bound to a nonce sequence, for a [`SealingKey`], [`OpeningKey`], or [`LessSafeKey`].
pub struct UnboundKey(LessSafeKey);

impl UnboundKey {
    /// Expands `key_bytes` for `algorithm`, failing unless it is [`Algorithm::key_len`] bytes.
    pub fn new(
        algorithm: &'static Algorithm,
        key_bytes: &[u8],
    ) -> Result<Self, error::Unspecified> {
        let key = Key::new(algorithm.id, key_bytes)?;
        Ok(Self(LessSafeKey { key, algorithm }))
    }

    /// The algorithm this key was made for.
    pub fn algorithm(&self) -> &'static Algorithm {
        self.0.algorithm
    }
}

impl fmt::Debug for UnboundKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt_debug("UnboundKey", f)
    }
}

impl From<hkdf::Okm<'_, &'static Algorithm>> for UnboundKey {
    #[expect(
        clippy::expect_used,
        reason = "every key_len is at most 32, and that many bytes are a valid key"
    )]
    fn from(okm: hkdf::Okm<'_, &'static Algorithm>) -> Self {
        let algorithm = *okm.len();
        let mut key = [0u8; 32];
        let key = key
            .get_mut(..algorithm.key_len())
            .expect("every key_len is at most 32");
        okm.fill_exact(key);
        Self::new(algorithm, key).expect("key_len bytes are a valid key")
    }
}

/// A key that seals or opens with any nonce the caller gives it.
///
/// A clone copies the expanded key. Each copy is wiped when it drops.
#[derive(Clone)]
pub struct LessSafeKey {
    key: Key,
    algorithm: &'static Algorithm,
}

impl LessSafeKey {
    /// Wraps `key`.
    pub fn new(key: UnboundKey) -> Self {
        key.0
    }

    /// Opens `in_out[ciphertext]` against the separate `tag`, and returns the
    /// plaintext, moved to the front of `in_out`.
    pub fn open_in_place_separate_tag<'in_out, A>(
        &self,
        nonce: Nonce,
        aad: Aad<A>,
        tag: Tag,
        in_out: &'in_out mut [u8],
        ciphertext: RangeFrom<usize>,
    ) -> Result<&'in_out mut [u8], error::Unspecified>
    where
        A: AsRef<[u8]>,
    {
        let len = in_out
            .get(ciphertext.clone())
            .ok_or(error::Unspecified)?
            .len();
        let tag = rind::aead::Tag::try_from(&tag.0[..]).map_err(|_| error::Unspecified)?;
        // Moved before it is opened, so what is left after the plaintext is
        // ciphertext, as ring leaves it.
        in_out.copy_within(ciphertext, 0);
        let plaintext = in_out.get_mut(..len).ok_or(error::Unspecified)?;
        let opened = self
            .key
            .open(&nonce.0, aad.as_ref(), tag, plaintext)
            .is_ok();
        if !opened {
            // As ring does, so a caller never reads unauthenticated bytes.
            plaintext.fill(0);
            return Err(error::Unspecified);
        }
        Ok(plaintext)
    }

    /// Opens `in_out`, the ciphertext followed by its tag, and returns the plaintext.
    pub fn open_in_place<'in_out, A>(
        &self,
        nonce: Nonce,
        aad: Aad<A>,
        in_out: &'in_out mut [u8],
    ) -> Result<&'in_out mut [u8], error::Unspecified>
    where
        A: AsRef<[u8]>,
    {
        self.open_within(nonce, aad, in_out, 0..)
    }

    /// Opens `in_out[ciphertext_and_tag]`, and returns the plaintext, moved to the front of `in_out`.
    pub fn open_within<'in_out, A>(
        &self,
        nonce: Nonce,
        aad: Aad<A>,
        in_out: &'in_out mut [u8],
        ciphertext_and_tag: RangeFrom<usize>,
    ) -> Result<&'in_out mut [u8], error::Unspecified>
    where
        A: AsRef<[u8]>,
    {
        let tag_offset = in_out
            .len()
            .checked_sub(TAG_LEN)
            .ok_or(error::Unspecified)?;
        let (in_out, tag) = in_out.split_at_mut(tag_offset);
        let tag = Tag::try_from(&*tag)?;
        self.open_in_place_separate_tag(nonce, aad, tag, in_out, ciphertext_and_tag)
    }

    /// Seals `in_out` in place and appends the tag to it.
    pub fn seal_in_place_append_tag<A, InOut>(
        &self,
        nonce: Nonce,
        aad: Aad<A>,
        in_out: &mut InOut,
    ) -> Result<(), error::Unspecified>
    where
        A: AsRef<[u8]>,
        InOut: AsMut<[u8]> + for<'in_out> Extend<&'in_out u8>,
    {
        let tag = self.seal_in_place_separate_tag(nonce, aad, in_out.as_mut())?;
        in_out.extend(tag.as_ref());
        Ok(())
    }

    /// Seals `in_out` in place and returns the tag.
    pub fn seal_in_place_separate_tag<A>(
        &self,
        nonce: Nonce,
        aad: Aad<A>,
        in_out: &mut [u8],
    ) -> Result<Tag, error::Unspecified>
    where
        A: AsRef<[u8]>,
    {
        let tag = self
            .key
            .seal(nonce.into_rind(), aad.as_ref(), in_out)
            .map_err(|_| error::Unspecified)?;
        Tag::try_from(tag.as_ref())
    }

    /// The algorithm this key was made for.
    pub fn algorithm(&self) -> &'static Algorithm {
        self.algorithm
    }

    fn fmt_debug(&self, name: &str, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct(name)
            .field("algorithm", self.algorithm)
            .finish()
    }
}

impl fmt::Debug for LessSafeKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.fmt_debug("LessSafeKey", f)
    }
}

/// A key bound to a [`NonceSequence`]: a [`SealingKey`] or [`OpeningKey`].
pub trait BoundKey<N: NonceSequence>: fmt::Debug {
    /// Binds `key` to `nonce_sequence`.
    fn new(key: UnboundKey, nonce_sequence: N) -> Self;

    /// The algorithm this key was made for.
    fn algorithm(&self) -> &'static Algorithm;
}

/// A key that seals with each nonce its sequence gives.
pub struct SealingKey<N: NonceSequence> {
    key: LessSafeKey,
    nonce_sequence: N,
}

impl<N: NonceSequence> BoundKey<N> for SealingKey<N> {
    fn new(key: UnboundKey, nonce_sequence: N) -> Self {
        Self {
            key: key.0,
            nonce_sequence,
        }
    }

    fn algorithm(&self) -> &'static Algorithm {
        self.key.algorithm
    }
}

impl<N: NonceSequence> fmt::Debug for SealingKey<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.key.fmt_debug("SealingKey", f)
    }
}

impl<N: NonceSequence> SealingKey<N> {
    /// Seals `in_out` in place under the next nonce and appends the tag to it.
    pub fn seal_in_place_append_tag<A, InOut>(
        &mut self,
        aad: Aad<A>,
        in_out: &mut InOut,
    ) -> Result<(), error::Unspecified>
    where
        A: AsRef<[u8]>,
        InOut: AsMut<[u8]> + for<'in_out> Extend<&'in_out u8>,
    {
        let nonce = self.nonce_sequence.advance()?;
        self.key.seal_in_place_append_tag(nonce, aad, in_out)
    }

    /// Seals `in_out` in place under the next nonce and returns the tag.
    pub fn seal_in_place_separate_tag<A>(
        &mut self,
        aad: Aad<A>,
        in_out: &mut [u8],
    ) -> Result<Tag, error::Unspecified>
    where
        A: AsRef<[u8]>,
    {
        let nonce = self.nonce_sequence.advance()?;
        self.key.seal_in_place_separate_tag(nonce, aad, in_out)
    }
}

/// A key that opens with each nonce its sequence gives.
pub struct OpeningKey<N: NonceSequence> {
    key: LessSafeKey,
    nonce_sequence: N,
}

impl<N: NonceSequence> BoundKey<N> for OpeningKey<N> {
    fn new(key: UnboundKey, nonce_sequence: N) -> Self {
        Self {
            key: key.0,
            nonce_sequence,
        }
    }

    fn algorithm(&self) -> &'static Algorithm {
        self.key.algorithm
    }
}

impl<N: NonceSequence> fmt::Debug for OpeningKey<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.key.fmt_debug("OpeningKey", f)
    }
}

impl<N: NonceSequence> OpeningKey<N> {
    /// Opens `in_out`, the ciphertext followed by its tag, under the next nonce.
    pub fn open_in_place<'in_out, A>(
        &mut self,
        aad: Aad<A>,
        in_out: &'in_out mut [u8],
    ) -> Result<&'in_out mut [u8], error::Unspecified>
    where
        A: AsRef<[u8]>,
    {
        let nonce = self.nonce_sequence.advance()?;
        self.key.open_in_place(nonce, aad, in_out)
    }

    /// Opens `in_out[ciphertext_and_tag]` under the next nonce, and returns
    /// the plaintext, moved to the front of `in_out`.
    pub fn open_within<'in_out, A>(
        &mut self,
        aad: Aad<A>,
        in_out: &'in_out mut [u8],
        ciphertext_and_tag: RangeFrom<usize>,
    ) -> Result<&'in_out mut [u8], error::Unspecified>
    where
        A: AsRef<[u8]>,
    {
        let nonce = self.nonce_sequence.advance()?;
        self.key.open_within(nonce, aad, in_out, ciphertext_and_tag)
    }
}
