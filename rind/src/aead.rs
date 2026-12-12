// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;
use core::mem::ManuallyDrop;

use crate::Error;
use crate::low::{Entry, Zeroable, ZeroableRef, zeroise_value};
use crate::mid::aes_gcm::AesGcm;
use crate::mid::chacha20poly1305::{ChaCha20Poly1305, ChaCha20Poly1305Sealer};
use crate::mid::gcm_sealer::GcmSealer;
use crate::mid::rng::{RandomSource, SystemRandom};
use crate::mid::xchacha20poly1305::XChaCha20Poly1305;

/// QUIC header protection (RFC 9001 section 5.4): the mask a key derives from
/// a sample of each packet's ciphertext.
///
/// ```
/// use rind::aead::quic::*;
///
/// // RFC 9001 appendix A.2
/// let hp = [
///     0x9f, 0x50, 0x44, 0x9e, 0x04, 0xa0, 0xe8, 0x10, 0x28, 0x3a, 0x1e, 0x99, 0x33, 0xad, 0xed,
///     0xd2,
/// ];
/// let key = HeaderProtectionKey::new(&AES_128, &hp).unwrap();
///
/// let sample = [
///     0xd1, 0xb1, 0xc9, 0x8d, 0xd7, 0x68, 0x9f, 0xb8, 0xec, 0x11, 0xd2, 0x42, 0xb1, 0x23, 0xdc,
///     0x9b,
/// ];
/// assert_eq!(key.mask(&sample), [0x43, 0x7b, 0x9a, 0xec, 0x36]);
/// ```
pub mod quic;

/// AES-GCM with an IV of any length and a tag of any length NIST allows, for
/// APIs such as WebCrypto's that let the caller pick them.
///
/// ```
/// use rind::aead::gcm::*;
/// use rind::cipher::AES_128;
///
/// let key = Key::new(&AES_128, &[0x42; 16], TagLength::Truncated96).unwrap();
///
/// let mut in_out = b"hello".to_vec();
/// let iv = || Iv::assume_unique_for_key(&[7; 16]).unwrap();
/// key.seal_in_place_append_tag(iv(), b"header", &mut in_out)
///     .unwrap();
/// assert_eq!(in_out.len(), 5 + 12);
///
/// let plaintext = key.open_in_place(iv(), b"header", &mut in_out).unwrap();
/// assert_eq!(plaintext, b"hello");
/// ```
pub mod gcm;

const NONCE_LEN: usize = 12;
const TAG_LEN: usize = 16;

/// An AEAD algorithm, which fixes the key length a key must have.
pub struct Algorithm {
    id: AlgorithmId,
    // The only path to the cipher's code, so a binary links only the ciphers
    // whose algorithms it names.
    expand: fn(&[u8]) -> Inner,
}

impl fmt::Debug for Algorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Algorithm").field("id", &self.id).finish()
    }
}

#[derive(Debug)]
enum AlgorithmId {
    Aes128Gcm,
    Aes192Gcm,
    Aes256Gcm,
    ChaCha20Poly1305,
}

impl Algorithm {
    /// The length of a key, in bytes.
    pub fn key_len(&self) -> usize {
        match self.id {
            AlgorithmId::Aes128Gcm => 16,
            AlgorithmId::Aes192Gcm => 24,
            AlgorithmId::Aes256Gcm | AlgorithmId::ChaCha20Poly1305 => 32,
        }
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

/// AES-128 in GCM mode, with a 16-byte key.
pub static AES_128_GCM: Algorithm = Algorithm {
    id: AlgorithmId::Aes128Gcm,
    expand: Expanded::<AesGcm>::expand,
};

/// AES-192 in GCM mode, with a 24-byte key.
pub static AES_192_GCM: Algorithm = Algorithm {
    id: AlgorithmId::Aes192Gcm,
    expand: Expanded::<AesGcm>::expand,
};

/// AES-256 in GCM mode, with a 32-byte key.
pub static AES_256_GCM: Algorithm = Algorithm {
    id: AlgorithmId::Aes256Gcm,
    expand: Expanded::<AesGcm>::expand,
};

/// ChaCha20-Poly1305 from RFC 8439, with a 32-byte key.
pub static CHACHA20_POLY1305: Algorithm = Algorithm {
    id: AlgorithmId::ChaCha20Poly1305,
    expand: Expanded::<ChaCha20Poly1305>::expand,
};

/// An AEAD key that seals with any nonce the caller gives it; wiped on drop.
///
/// The caller owns nonce uniqueness: sealing two messages with one nonce and
/// key loses confidentiality and lets anyone forge messages. Derive nonces
/// from protocol state that never repeats, such as a record sequence number,
/// or use [`RandomizedNonceKey`].
///
/// A clone copies the expanded key, without expanding it again, and wipes its
/// copy on its own drop.
pub struct Key(Inner);

impl Clone for Key {
    fn clone(&self) -> Self {
        // The copy loads the expanded key, so it runs with the CPU's
        // secret-data protections on, as every other use of the key does.
        let _entry = Entry::new_secret();
        Self(self.0.clone())
    }
}

impl Key {
    /// Expands `key` for `algorithm`, failing with [`Error::WrongLength`] if
    /// it is not [`Algorithm::key_len`] bytes.
    pub fn new(algorithm: &'static Algorithm, key: &[u8]) -> Result<Self, Error> {
        if key.len() != algorithm.key_len() {
            return Err(Error::WrongLength);
        }

        Ok(Self((algorithm.expand)(key)))
    }

    /// Encrypts `in_out` in place and returns the tag.
    ///
    /// Fails with [`Error::WrongLength`], leaving `in_out` unchanged, if
    /// `in_out` or `aad` is past the algorithm's limit: 2^36 - 32 and 2^61 - 1
    /// bytes for AES-GCM, and 2^38 - 64 bytes of `in_out` for
    /// ChaCha20-Poly1305.
    pub fn seal_in_place_separate_tag(
        &self,
        nonce: Nonce,
        aad: &[u8],
        in_out: &mut [u8],
    ) -> Result<Tag, Error> {
        let mut tag = [0u8; TAG_LEN];
        match &self.0 {
            Inner::AesGcm(key) => key.seal(&nonce.0, aad, in_out, &mut tag),
            Inner::ChaCha20Poly1305(key) => key.seal(&nonce.0, aad, in_out, &mut tag),
        }?;
        Ok(Tag(tag))
    }

    /// Encrypts `in_out` in place and appends the tag to it.
    ///
    /// Fails as [`Self::seal_in_place_separate_tag`] does.
    pub fn seal_in_place_append_tag<InOut>(
        &self,
        nonce: Nonce,
        aad: &[u8],
        in_out: &mut InOut,
    ) -> Result<(), Error>
    where
        InOut: AsMut<[u8]> + for<'a> Extend<&'a u8>,
    {
        let tag = self.seal_in_place_separate_tag(nonce, aad, in_out.as_mut())?;
        in_out.extend(tag.as_ref());
        Ok(())
    }

    /// Decrypts and verifies `in_out`, the ciphertext followed by its tag, and
    /// returns the plaintext at its front.
    ///
    /// Fails with [`Error::DecryptFailed`] if `in_out` is shorter than a tag or
    /// does not verify, clearing the ciphertext in the latter case, and with
    /// [`Error::WrongLength`] past the sealing limits.
    pub fn open_in_place<'a>(
        &self,
        nonce: Nonce,
        aad: &[u8],
        in_out: &'a mut [u8],
    ) -> Result<&'a mut [u8], Error> {
        let (in_out, tag) = in_out.split_last_chunk_mut().ok_or(Error::DecryptFailed)?;
        self.open_in_place_separate_tag(nonce, aad, Tag(*tag), in_out)
    }

    /// Decrypts and verifies `in_out` against the separate `tag`, and returns
    /// the plaintext.
    ///
    /// Fails with [`Error::DecryptFailed`], clearing `in_out`, if it does not
    /// verify, and with [`Error::WrongLength`] past the sealing limits.
    pub fn open_in_place_separate_tag<'a>(
        &self,
        nonce: Nonce,
        aad: &[u8],
        tag: Tag,
        in_out: &'a mut [u8],
    ) -> Result<&'a mut [u8], Error> {
        match &self.0 {
            Inner::AesGcm(key) => key.open(&nonce.0, aad, in_out, &tag.0),
            Inner::ChaCha20Poly1305(key) => key.open(&nonce.0, aad, in_out, &tag.0),
        }?;
        Ok(in_out)
    }
}

/// Seals one message in pieces as its plaintext arrives, for a message too
/// large to buffer.
///
/// The pieces' ciphertexts in order, then [`Self::finish`]'s tag, are what
/// [`Key::seal_in_place_separate_tag`] makes of the whole message, however it
/// is split. It is not `Clone`, since a copy would encrypt two messages under
/// one nonce, and it wipes its state on drop. Nothing opens in pieces: that
/// would hand out plaintext before its tag is checked. Unlike [`Key`]'s
/// one-shot calls, it links both algorithms' code into a program that uses
/// it, whichever its keys are.
///
/// ```
/// use rind::aead::*;
///
/// let key = Key::new(&AES_256_GCM, &[0x42; 32]).unwrap();
/// let nonce = || Nonce::assume_unique_for_key([7; 12]);
///
/// let mut message = *b"hello, world";
/// let (first, second) = message.split_at_mut(5);
/// let mut sealer = Sealer::new(&key, nonce(), b"header").unwrap();
/// sealer.update(first).unwrap();
/// sealer.update(second).unwrap();
/// let tag = sealer.finish();
///
/// let plaintext = key
///     .open_in_place_separate_tag(nonce(), b"header", tag, &mut message)
///     .unwrap();
/// assert_eq!(plaintext, b"hello, world");
/// ```
pub struct Sealer<'a>(SealerState<'a>);

// All-zero is the `AesGcm` variant of an all-zero `GcmSealer`, which
// `Zeroable` requires to be valid.
#[allow(
    clippy::large_enum_variant,
    reason = "fires only where Poly1305's state is large, and the sealer lives once per message"
)]
#[repr(u8)]
enum SealerState<'a> {
    AesGcm(GcmSealer<'a>),
    ChaCha20Poly1305(ChaCha20Poly1305Sealer<'a>),
}

impl<'a> Sealer<'a> {
    /// Starts sealing a message under `key` and `nonce`, authenticating `aad`.
    ///
    /// Fails with [`Error::WrongLength`] if `aad` is past AES-GCM's limit of
    /// 2^61 - 1 bytes.
    pub fn new(key: &'a Key, nonce: Nonce, aad: &[u8]) -> Result<Self, Error> {
        Ok(Self(match &key.0 {
            Inner::AesGcm(expanded) => {
                SealerState::AesGcm(GcmSealer::new(&expanded.key, &nonce.0, aad)?)
            }
            Inner::ChaCha20Poly1305(expanded) => SealerState::ChaCha20Poly1305(
                ChaCha20Poly1305Sealer::new(&expanded.key, &nonce.0, aad),
            ),
        }))
    }

    /// Encrypts the message's next piece in place, of any length.
    ///
    /// Fails with [`Error::WrongLength`], leaving `in_out` unchanged, if the
    /// message would pass the algorithm's limit: 2^36 - 32 bytes for AES-GCM,
    /// and 2^38 - 64 bytes for ChaCha20-Poly1305.
    pub fn update(&mut self, in_out: &mut [u8]) -> Result<(), Error> {
        match &mut self.0 {
            SealerState::AesGcm(sealer) => sealer.update(in_out),
            SealerState::ChaCha20Poly1305(sealer) => sealer.update(in_out),
        }
    }

    /// Returns the message's tag.
    pub fn finish(mut self) -> Tag {
        Tag(match &mut self.0 {
            SealerState::AesGcm(sealer) => sealer.finish(),
            SealerState::ChaCha20Poly1305(sealer) => sealer.finish(),
        })
    }
}

impl Drop for Sealer<'_> {
    fn drop(&mut self) {
        // Wipes the discriminant and the space a smaller variant leaves
        // unused, not only the variant's own state.
        zeroise_value(self);
    }
}

impl Zeroable for Sealer<'_> {}

impl fmt::Debug for Sealer<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let algorithm = match &self.0 {
            SealerState::AesGcm(sealer) => aes_gcm_id(sealer.key_len()),
            SealerState::ChaCha20Poly1305(_) => AlgorithmId::ChaCha20Poly1305,
        };
        f.debug_struct("Sealer")
            .field("algorithm", &algorithm)
            .finish_non_exhaustive()
    }
}

// All-zero is the `AesGcm` variant with an all-zero key and table and a
// `None` `ZeroableRef`, which `Zeroable` requires to be valid: every other
// field is a plain integer or vector. A cipher's drop does nothing but wipe
// what `Inner`'s drop wipes anyway, once `Cipher::release` has freed what it
// keeps on the heap; `ManuallyDrop` skips that second pass.
//
// Boxing the AES-GCM table would allocate for every key to save space only on
// ChaCha20-Poly1305 keys; the 32-bit arm table is small, so the lint is allowed
// rather than expected.
#[allow(
    clippy::large_enum_variant,
    reason = "fires only where the AES-GCM table is large, and boxing it would allocate per key"
)]
#[derive(Clone)]
#[repr(u8)]
enum Inner {
    AesGcm(Expanded<AesGcm>),
    ChaCha20Poly1305(Expanded<ChaCha20Poly1305>),
}

/// An expanded key with its cipher's code, which it reaches only through
/// `ops`: matching on [`Inner`] then names no cipher's code, but in
/// [`Sealer::new`], which names both ciphers' sealers.
#[derive(Clone)]
struct Expanded<C: Cipher> {
    key: ManuallyDrop<C>,
    ops: ZeroableRef<Ops<C>>,
}

/// Seals in place: `(key, nonce, aad, in_out, tag)`.
type Seal<C> = fn(&C, &[u8; NONCE_LEN], &[u8], &mut [u8], &mut [u8; TAG_LEN]) -> Result<(), Error>;

/// Opens in place: `(key, nonce, aad, in_out, tag)`.
type Open<C> = fn(&C, &[u8; NONCE_LEN], &[u8], &mut [u8], &[u8; TAG_LEN]) -> Result<(), Error>;

struct Ops<C> {
    seal: Seal<C>,
    open: Open<C>,
}

/// A cipher's key, as an [`Inner`] variant holds it.
///
/// A clone copies the expanded key, and makes its own copy of anything the
/// key keeps on the heap, which [`Self::release`] wipes and frees.
trait Cipher: Clone + 'static {
    /// Expands `key`, which the caller has checked is the algorithm's length.
    fn new(key: &[u8]) -> Self;

    fn inner(expanded: Expanded<Self>) -> Inner;

    /// Wipes and frees what the key keeps on the heap, before [`Inner`]'s
    /// whole-value wipe, which skips the key's drop.
    fn release(&mut self) {}

    fn seal(
        &self,
        nonce: &[u8; NONCE_LEN],
        aad: &[u8],
        in_out: &mut [u8],
        tag: &mut [u8; TAG_LEN],
    ) -> Result<(), Error>;

    fn open(
        &self,
        nonce: &[u8; NONCE_LEN],
        aad: &[u8],
        in_out: &mut [u8],
        tag: &[u8; TAG_LEN],
    ) -> Result<(), Error>;
}

impl<C: Cipher> Expanded<C> {
    /// Expands `key` into an [`Inner`].
    ///
    /// Not inlined, so each function wraps a value in one layer, and LLVM
    /// builds it in the caller's slot: two layers in one function, as
    /// `Ok(Key(Inner::AesGcm(..)))`, copied the whole key twice.
    #[inline(never)]
    fn expand(key: &[u8]) -> Inner {
        C::inner(Self {
            key: ManuallyDrop::new(C::new(key)),
            ops: ZeroableRef::new(
                const {
                    &Ops {
                        seal: C::seal,
                        open: C::open,
                    }
                },
            ),
        })
    }

    fn seal(
        &self,
        nonce: &[u8; NONCE_LEN],
        aad: &[u8],
        in_out: &mut [u8],
        tag: &mut [u8; TAG_LEN],
    ) -> Result<(), Error> {
        (self.ops.get().seal)(&self.key, nonce, aad, in_out, tag)
    }

    fn open(
        &self,
        nonce: &[u8; NONCE_LEN],
        aad: &[u8],
        in_out: &mut [u8],
        tag: &[u8; TAG_LEN],
    ) -> Result<(), Error> {
        (self.ops.get().open)(&self.key, nonce, aad, in_out, tag)
    }
}

impl Cipher for AesGcm {
    fn new(key: &[u8]) -> Self {
        Self::new(key)
    }

    fn inner(expanded: Expanded<Self>) -> Inner {
        Inner::AesGcm(expanded)
    }

    #[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
    fn release(&mut self) {
        Self::release(self);
    }

    fn seal(
        &self,
        nonce: &[u8; NONCE_LEN],
        aad: &[u8],
        in_out: &mut [u8],
        tag: &mut [u8; TAG_LEN],
    ) -> Result<(), Error> {
        self.encrypt(nonce, aad, in_out, tag)
    }

    fn open(
        &self,
        nonce: &[u8; NONCE_LEN],
        aad: &[u8],
        in_out: &mut [u8],
        tag: &[u8; TAG_LEN],
    ) -> Result<(), Error> {
        self.decrypt(nonce, aad, in_out, tag)
    }
}

impl Cipher for ChaCha20Poly1305 {
    #[expect(
        clippy::unwrap_used,
        reason = "Key::new checked the key is CHACHA20_POLY1305's 32 bytes"
    )]
    fn new(key: &[u8]) -> Self {
        Self::new(key.try_into().unwrap())
    }

    fn inner(expanded: Expanded<Self>) -> Inner {
        Inner::ChaCha20Poly1305(expanded)
    }

    fn seal(
        &self,
        nonce: &[u8; NONCE_LEN],
        aad: &[u8],
        in_out: &mut [u8],
        tag: &mut [u8; TAG_LEN],
    ) -> Result<(), Error> {
        self.encrypt(nonce, aad, in_out, tag)
    }

    fn open(
        &self,
        nonce: &[u8; NONCE_LEN],
        aad: &[u8],
        in_out: &mut [u8],
        tag: &[u8; TAG_LEN],
    ) -> Result<(), Error> {
        self.decrypt(nonce, aad, in_out, tag)
    }
}

impl fmt::Debug for Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // An id, not the static, so formatting links no other cipher's code.
        let algorithm = match &self.0 {
            Inner::AesGcm(expanded) => aes_gcm_id(expanded.key.key_len()),
            Inner::ChaCha20Poly1305(_) => AlgorithmId::ChaCha20Poly1305,
        };
        f.debug_struct("Key")
            .field("algorithm", &algorithm)
            .finish_non_exhaustive()
    }
}

/// The AES-GCM algorithm of a `key_len`-byte key.
fn aes_gcm_id(key_len: usize) -> AlgorithmId {
    match key_len {
        16 => AlgorithmId::Aes128Gcm,
        24 => AlgorithmId::Aes192Gcm,
        _ => AlgorithmId::Aes256Gcm,
    }
}

impl Key {
    /// Wipes and frees what the key keeps on the heap: a whole-value wipe of
    /// a value holding this key, which runs before or instead of this key's
    /// drop, must call this first.
    pub(crate) fn release(&mut self) {
        self.0.release();
    }
}

impl Inner {
    /// Wipes and frees what the cipher keeps on the heap, as a whole-value
    /// wipe of this, or of a value holding it, must first.
    fn release(&mut self) {
        match self {
            Self::AesGcm(expanded) => Cipher::release(&mut *expanded.key),
            Self::ChaCha20Poly1305(expanded) => Cipher::release(&mut *expanded.key),
        }
    }
}

impl Drop for Inner {
    fn drop(&mut self) {
        self.release();
        // Wipes the discriminant and the space a smaller variant leaves unused,
        // not only the variant's own key.
        zeroise_value(self);
    }
}

impl Zeroable for Inner {}

/// A 96-bit nonce, which the caller promises seals only once under a key.
///
/// It is not `Clone`, so one value seals at most one message.
pub struct Nonce([u8; NONCE_LEN]);

impl Nonce {
    /// Wraps `nonce`, which the caller promises is never reused with the same key.
    pub fn assume_unique_for_key(nonce: [u8; NONCE_LEN]) -> Self {
        Self(nonce)
    }

    /// The nonce for sequence number `seq`: `iv` with `seq`, big-endian,
    /// XORed into its last eight bytes, as TLS 1.3 (RFC 8446 section 5.3),
    /// QUIC (RFC 9001 section 5.3), and HPKE (RFC 9180 section 5.2) build it.
    ///
    /// The caller promises that `seq` is used once under `iv` and the key:
    /// the counter never repeats, wraps, or starts over while the key lives.
    pub fn from_sequence(iv: &[u8; NONCE_LEN], seq: u64) -> Self {
        let mut nonce = *iv;
        for (n, s) in nonce[NONCE_LEN - 8..].iter_mut().zip(seq.to_be_bytes()) {
            *n ^= s;
        }
        Self(nonce)
    }
}

impl fmt::Debug for Nonce {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Nonce").finish_non_exhaustive()
    }
}

/// An authentication tag: returned by sealing, or parsed from received bytes for opening.
#[derive(Clone, Copy, Debug)]
pub struct Tag([u8; TAG_LEN]);

impl AsRef<[u8]> for Tag {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

/// Fails with [`Error::WrongLength`] unless `tag` is [`Algorithm::tag_len`] bytes.
impl TryFrom<&[u8]> for Tag {
    type Error = Error;

    fn try_from(tag: &[u8]) -> Result<Self, Error> {
        tag.try_into().map(Self).map_err(|_| Error::WrongLength)
    }
}

/// An XChaCha20-Poly1305 key that picks a random 192-bit nonce for every seal.
///
/// A 192-bit nonce is long enough that random ones never collide in
/// practice, so the caller tracks no nonce state.
pub struct RandomizedNonceKey(XChaCha20Poly1305);

impl RandomizedNonceKey {
    /// Makes a key from 32 bytes of key material.
    pub fn new(key: &[u8; 32]) -> Self {
        Self(XChaCha20Poly1305::new(*key))
    }

    /// Encrypts `in_out` in place under a fresh random nonce, appends the tag,
    /// and returns the nonce, which the opener needs.
    ///
    /// Fails with [`Error::RngFailed`] if the system random source does, or
    /// with [`Error::WrongLength`], leaving `in_out` unchanged, if it is longer
    /// than 2^38 - 64 bytes.
    pub fn seal_in_place_append_tag<InOut>(
        &self,
        aad: &[u8],
        in_out: &mut InOut,
    ) -> Result<RandomNonce, Error>
    where
        InOut: AsMut<[u8]> + for<'a> Extend<&'a u8>,
    {
        let mut nonce = [0u8; 24];
        SystemRandom.fill(&mut nonce)?;
        let mut tag = [0u8; TAG_LEN];
        self.0.encrypt(&nonce, aad, in_out.as_mut(), &mut tag)?;
        in_out.extend(&tag);
        Ok(RandomNonce(nonce))
    }

    /// Decrypts and verifies `in_out`, the ciphertext followed by its tag,
    /// sealed under `nonce`, and returns the plaintext at its front.
    ///
    /// Fails as [`Key::open_in_place`] does.
    pub fn open_in_place<'a>(
        &self,
        nonce: RandomNonce,
        aad: &[u8],
        in_out: &'a mut [u8],
    ) -> Result<&'a mut [u8], Error> {
        let (in_out, tag) = in_out.split_last_chunk_mut().ok_or(Error::DecryptFailed)?;
        self.0.decrypt(&nonce.0, aad, in_out, tag)?;
        Ok(in_out)
    }
}

impl fmt::Debug for RandomizedNonceKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RandomizedNonceKey").finish_non_exhaustive()
    }
}

/// The 192-bit nonce a [`RandomizedNonceKey`] picked, to send with its ciphertext.
#[derive(Clone, Copy, Debug)]
pub struct RandomNonce([u8; 24]);

impl AsRef<[u8]> for RandomNonce {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl From<[u8; 24]> for RandomNonce {
    fn from(nonce: [u8; 24]) -> Self {
        Self(nonce)
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    const ALGORITHMS: [&Algorithm; 4] =
        [&AES_128_GCM, &AES_192_GCM, &AES_256_GCM, &CHACHA20_POLY1305];

    #[test]
    fn key_length_must_match_algorithm() {
        let key = [0u8; 33];
        for algorithm in ALGORITHMS {
            for len in 0..=key.len() {
                assert_eq!(
                    Key::new(algorithm, &key[..len]).is_ok(),
                    len == algorithm.key_len(),
                    "{algorithm:?} len {len}"
                );
            }
        }
    }

    #[test]
    fn seal_and_open() {
        for algorithm in ALGORITHMS {
            let key = Key::new(algorithm, &[7u8; 32][..algorithm.key_len()]).unwrap();
            assert_eq!(algorithm.nonce_len(), 12);
            let nonce = || Nonce::assume_unique_for_key([9; 12]);

            let mut sealed = b"hello".to_vec();
            key.seal_in_place_append_tag(nonce(), b"aad", &mut sealed)
                .unwrap();
            assert_eq!(sealed.len(), 5 + algorithm.tag_len());

            let mut separate = b"hello".to_vec();
            let tag = key
                .seal_in_place_separate_tag(nonce(), b"aad", &mut separate)
                .unwrap();
            assert_eq!([&separate[..], tag.as_ref()].concat(), sealed);

            // A clone opens what the key sealed.
            let mut opened = sealed.clone();
            assert_eq!(
                key.clone()
                    .open_in_place(nonce(), b"aad", &mut opened)
                    .unwrap(),
                b"hello"
            );
            assert_eq!(
                key.open_in_place_separate_tag(nonce(), b"aad", tag, &mut separate)
                    .unwrap(),
                b"hello"
            );

            // A wrong AAD fails and clears the ciphertext, leaving the tag.
            let mut wrong = sealed.clone();
            assert_eq!(
                key.open_in_place(nonce(), &[], &mut wrong),
                Err(Error::DecryptFailed)
            );
            assert_eq!(wrong[..5], [0; 5]);
            assert_eq!(wrong[5..], sealed[5..]);
        }
    }

    #[test]
    fn open_refuses_input_shorter_than_tag() {
        for algorithm in ALGORITHMS {
            let key = Key::new(algorithm, &[7u8; 32][..algorithm.key_len()]).unwrap();
            let mut short = [0xaau8; TAG_LEN - 1];
            assert_eq!(
                key.open_in_place(Nonce::assume_unique_for_key([0; 12]), &[], &mut short),
                Err(Error::DecryptFailed)
            );
            assert_eq!(short, [0xaa; TAG_LEN - 1]);
        }
    }

    #[test]
    fn from_sequence() {
        // RFC 9180's vectors reach only the counter's two low bytes; this
        // places all eight, and an all-ones IV tells XOR from OR or AND.
        assert_eq!(
            Nonce::from_sequence(&[0xff; NONCE_LEN], 0x0102_0304_0506_0708).0,
            [
                0xff, 0xff, 0xff, 0xff, 0xfe, 0xfd, 0xfc, 0xfb, 0xfa, 0xf9, 0xf8, 0xf7
            ]
        );
    }

    #[test]
    fn from_sequence_rfc9180() {
        #[derive(serde::Deserialize)]
        struct Suite {
            #[serde(with = "hex::serde")]
            base_nonce: Vec<u8>,
            encryptions: Vec<Encryption>,
        }
        #[derive(serde::Deserialize)]
        struct Encryption {
            #[serde(with = "hex::serde")]
            nonce: Vec<u8>,
        }

        let path = format!(
            "{}/../thirdparty/vectors/rfc9180/test-vectors.json",
            env!("CARGO_MANIFEST_DIR")
        );
        let file = std::io::BufReader::new(std::fs::File::open(&path).unwrap());
        let mut count = 0;
        for suite in serde_json::Deserializer::from_reader(file).into_iter::<Suite>() {
            let suite = suite.unwrap();
            // An export-only suite has no nonce.
            let Ok(iv) = <[u8; NONCE_LEN]>::try_from(suite.base_nonce) else {
                assert!(suite.encryptions.is_empty());
                continue;
            };
            // The vectors seal sequence numbers 0 through 256 in order.
            for (seq, e) in (0..).zip(&suite.encryptions) {
                assert_eq!(Nonce::from_sequence(&iv, seq).0[..], e.nonce, "{seq}");
                count += 1;
            }
        }
        // Three KEMs and two KDFs with each of three AEADs, 257 messages each.
        assert_eq!(count, 18 * 257);
    }

    #[test]
    fn tag_must_be_whole() {
        let bytes = [0u8; TAG_LEN + 1];
        for len in 0..=bytes.len() {
            assert_eq!(
                Tag::try_from(&bytes[..len]).is_ok(),
                len == TAG_LEN,
                "len {len}"
            );
        }
    }

    #[test]
    fn randomized_nonce_key() {
        let key = RandomizedNonceKey::new(&[3u8; 32]);

        let mut first = b"ticket".to_vec();
        let nonce = key.seal_in_place_append_tag(b"name", &mut first).unwrap();
        let mut second = b"ticket".to_vec();
        let other = key.seal_in_place_append_tag(b"name", &mut second).unwrap();
        assert_ne!(nonce.as_ref(), other.as_ref());
        assert_ne!(first, second);

        let received = RandomNonce::from(<[u8; 24]>::try_from(nonce.as_ref()).unwrap());
        assert_eq!(
            key.open_in_place(received, b"name", &mut first).unwrap(),
            b"ticket"
        );
        assert_eq!(
            key.open_in_place(nonce, b"name", &mut second),
            Err(Error::DecryptFailed)
        );
        assert_eq!(
            key.open_in_place(nonce, &[], &mut [0u8; TAG_LEN - 1]),
            Err(Error::DecryptFailed)
        );
    }
}
