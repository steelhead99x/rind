// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;
use core::mem::ManuallyDrop;
use core::panic::{RefUnwindSafe, UnwindSafe};

use sealed::{Cipher, Internal, SealState};

use crate::Error;
use crate::low::{Entry, ZeroableBorrow, ZeroableOption, zeroable, zeroise_value};
use crate::mid::aes_gcm::AesGcm;
use crate::mid::rng::{RandomSource, SystemRandom};
use crate::mid::xchacha20poly1305::XChaCha20Poly1305;
use crate::mid::{chacha20poly1305, gcm_sealer};

/// QUIC header protection (RFC 9001 section 5.4): the mask a key derives from
/// a sample of each packet's ciphertext.
///
/// ```
/// use rind::aead::Aes128Gcm;
/// use rind::aead::quic::HeaderProtectionKey;
///
/// // RFC 9001 appendix A.2
/// let hp = [
///     0x9f, 0x50, 0x44, 0x9e, 0x04, 0xa0, 0xe8, 0x10, 0x28, 0x3a, 0x1e, 0x99, 0x33, 0xad, 0xed,
///     0xd2,
/// ];
/// let key = HeaderProtectionKey::<Aes128Gcm>::new(&hp);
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
/// use rind::aead::Aes128Gcm;
/// use rind::aead::gcm::*;
///
/// let key = Key::<Aes128Gcm>::new(&[0x42; 16], TagLength::Truncated96);
/// let iv = [7; 16];
///
/// let mut in_out = b"hello".to_vec();
/// let unique = Iv::assume_unique_for_key(&iv).unwrap();
/// key.seal_in_place_append_tag(unique, &[b"header"], &mut in_out)
///     .unwrap();
/// assert_eq!(in_out.len(), 5 + 12);
///
/// let plaintext = key.open_in_place(&iv, &[b"header"], &mut in_out).unwrap();
/// assert_eq!(plaintext, b"hello");
/// ```
pub mod gcm;

const NONCE_LEN: usize = 12;
const TAG_LEN: usize = 16;

/// AES-128 in GCM mode, with a 16-byte key.
#[derive(Debug)]
pub enum Aes128Gcm {}

/// AES-192 in GCM mode, with a 24-byte key.
#[derive(Debug)]
pub enum Aes192Gcm {}

/// AES-256 in GCM mode, with a 32-byte key.
#[derive(Debug)]
pub enum Aes256Gcm {}

/// ChaCha20-Poly1305 from RFC 8439, with a 32-byte key.
#[derive(Debug)]
pub enum ChaCha20Poly1305 {}

/// An AEAD algorithm: [`Aes128Gcm`], [`Aes192Gcm`], [`Aes256Gcm`], or
/// [`ChaCha20Poly1305`], which fixes the key length a key must have.
///
/// Every algorithm's nonce is 12 bytes and its tag 16. Each key and sealer
/// names its algorithm, so a program links only the ciphers it names.
pub trait Algorithm: sealed::Sealed + Send + Sync + Unpin + Sized + 'static {
    /// The length of a key, in bytes.
    const KEY_LEN: usize;

    /// The bytes a key is made from: `[u8; Self::KEY_LEN]`.
    type KeyBytes: AsRef<[u8]>;

    /// The algorithm's name, as its marker is written.
    #[doc(hidden)]
    const NAME: &'static str;

    /// An expanded key.
    #[doc(hidden)]
    type Inner: Cipher;
}

macro_rules! algorithms {
    ($($algorithm:ident: $key_len:literal, $inner:ty;)*) => {$(
        impl sealed::Sealed for $algorithm {}
        impl Algorithm for $algorithm {
            const KEY_LEN: usize = $key_len;
            type KeyBytes = [u8; $key_len];
            const NAME: &'static str = stringify!($algorithm);
            type Inner = $inner;
        }
    )*};
}

algorithms!(
    Aes128Gcm: 16, AesGcm;
    Aes192Gcm: 24, AesGcm;
    Aes256Gcm: 32, AesGcm;
    ChaCha20Poly1305: 32, chacha20poly1305::ChaCha20Poly1305;
);

/// What an [`Algorithm`] is made of, which no other crate can name.
mod sealed {
    use super::{Error, NONCE_LEN, TAG_LEN};

    pub trait Sealed {}

    /// Proof that rind makes a key: no other crate can make one of these,
    /// though a generic caller can reach [`Cipher`]'s methods.
    pub struct Internal(pub(super) ());

    /// A cipher's expanded key.
    ///
    /// All-zero bytes must be a valid value, as `Zeroable` requires of the
    /// [`Key`](super::Key) that holds it. A key keeps nothing on the heap, so
    /// its holder's whole-value wipe, which skips the key's drop, leaves
    /// nothing behind.
    ///
    /// Its bounds let a generic caller rely on the auto traits every key has.
    /// They leave out `UnwindSafe` and `RefUnwindSafe`, which the public types
    /// implement themselves: Aeneas cannot translate either as a supertrait
    /// (<https://github.com/AeneasVerif/aeneas/issues/1642>).
    ///
    /// Each impl compiles in rind, not in each generic caller.
    pub trait Cipher: Clone + Send + Sync + Unpin + 'static {
        /// Everything a [`Sealer`](super::Sealer) holds but its key.
        type State: SealState<Self>;

        /// Expands `key`, which the caller has checked is the algorithm's
        /// length.
        fn new(_: Internal, key: &[u8]) -> Self;

        /// Fails with [`Error::WrongLength`] if a message of `len` bytes, or
        /// `aad`, is past the limits [`Self::seal`] and [`Self::open`] check.
        fn check_lengths(aad: &[&[u8]], len: usize) -> Result<(), Error>;

        /// Encrypts `in_out` in place and writes its tag.
        fn seal(
            &self,
            nonce: &[u8; NONCE_LEN],
            aad: &[&[u8]],
            in_out: &mut [u8],
            tag: &mut [u8; TAG_LEN],
        ) -> Result<(), Error>;

        /// Decrypts `in_out` in place and verifies its tag.
        fn open(
            &self,
            nonce: &[u8; NONCE_LEN],
            aad: &[&[u8]],
            in_out: &mut [u8],
            tag: &[u8; TAG_LEN],
        ) -> Result<(), Error>;
    }

    /// A seal under way with a key of `C`, which each step takes by argument.
    ///
    /// All-zero bytes must be a valid value, as `Zeroable` requires of the
    /// [`Sealer`](super::Sealer) that holds it.
    pub trait SealState<C>: Send + Sync + Unpin + Sized + 'static {
        fn new(key: &C, nonce: &[u8; NONCE_LEN], aad: &[&[u8]]) -> Result<Self, Error>;
        fn update(&mut self, key: &C, in_out: &mut [u8]) -> Result<(), Error>;
        fn finish(&mut self, key: &C) -> [u8; TAG_LEN];
    }
}

impl Cipher for AesGcm {
    type State = gcm_sealer::State;

    fn new(_: Internal, key: &[u8]) -> Self {
        Self::new(key)
    }

    fn check_lengths(aad: &[&[u8]], len: usize) -> Result<(), Error> {
        gcm_sealer::check_lengths(aad, len)?;
        Ok(())
    }

    fn seal(
        &self,
        nonce: &[u8; NONCE_LEN],
        aad: &[&[u8]],
        in_out: &mut [u8],
        tag: &mut [u8; TAG_LEN],
    ) -> Result<(), Error> {
        gcm_sealer::seal(self, nonce, aad, in_out, tag)
    }

    fn open(
        &self,
        nonce: &[u8; NONCE_LEN],
        aad: &[&[u8]],
        in_out: &mut [u8],
        tag: &[u8; TAG_LEN],
    ) -> Result<(), Error> {
        gcm_sealer::open(self, nonce, aad, in_out, tag)
    }
}

impl SealState<AesGcm> for gcm_sealer::State {
    fn new(key: &AesGcm, nonce: &[u8; NONCE_LEN], aad: &[&[u8]]) -> Result<Self, Error> {
        Self::new(key, nonce, aad)
    }

    fn update(&mut self, key: &AesGcm, in_out: &mut [u8]) -> Result<(), Error> {
        Self::update(self, key, in_out)
    }

    fn finish(&mut self, key: &AesGcm) -> [u8; TAG_LEN] {
        Self::finish(self, key)
    }
}

impl Cipher for chacha20poly1305::ChaCha20Poly1305 {
    type State = chacha20poly1305::State;

    #[expect(
        clippy::unwrap_used,
        reason = "the caller checked the key is ChaCha20Poly1305::KEY_LEN's 32 bytes"
    )]
    fn new(_: Internal, key: &[u8]) -> Self {
        Self::new(key.try_into().unwrap())
    }

    fn check_lengths(aad: &[&[u8]], len: usize) -> Result<(), Error> {
        chacha20poly1305::check_lengths(aad, len)
    }

    fn seal(
        &self,
        nonce: &[u8; NONCE_LEN],
        aad: &[&[u8]],
        in_out: &mut [u8],
        tag: &mut [u8; TAG_LEN],
    ) -> Result<(), Error> {
        Self::seal(self, nonce, aad, in_out, tag)
    }

    fn open(
        &self,
        nonce: &[u8; NONCE_LEN],
        aad: &[&[u8]],
        in_out: &mut [u8],
        tag: &[u8; TAG_LEN],
    ) -> Result<(), Error> {
        Self::open(self, nonce, aad, in_out, tag)
    }
}

impl SealState<chacha20poly1305::ChaCha20Poly1305> for chacha20poly1305::State {
    fn new(
        key: &chacha20poly1305::ChaCha20Poly1305,
        nonce: &[u8; NONCE_LEN],
        aad: &[&[u8]],
    ) -> Result<Self, Error> {
        Self::new(key, nonce, aad)
    }

    fn update(
        &mut self,
        key: &chacha20poly1305::ChaCha20Poly1305,
        in_out: &mut [u8],
    ) -> Result<(), Error> {
        Self::update(self, key, in_out)
    }

    fn finish(&mut self, _: &chacha20poly1305::ChaCha20Poly1305) -> [u8; TAG_LEN] {
        Self::finish(self)
    }
}

/// Splits the ciphertext from the tag that ends it, failing with
/// [`Error::DecryptFailed`] if `in_out` is shorter than a tag.
fn split_tag(in_out: &mut [u8]) -> Result<(&mut [u8], Tag), Error> {
    let Some(len) = in_out.len().checked_sub(TAG_LEN) else {
        return Err(Error::DecryptFailed);
    };
    let (in_out, received) = in_out.split_at_mut(len);
    let mut tag = [0u8; TAG_LEN];
    tag.copy_from_slice(received);
    Ok((in_out, Tag(tag)))
}

/// Appends zeroed room for a tag of `tag_len` bytes, at most [`TAG_LEN`], to a
/// message of `len` bytes, and returns the message and that room.
///
/// `Extend` need not grow `in_out`, so one that is not then exactly `len` and a
/// tag long gives `None`, which callers refuse with [`Error::WrongLength`]
/// before anything is sealed, leaving the plaintext as it was.
#[expect(
    clippy::indexing_slicing,
    reason = "callers pass a tag_len of at most TAG_LEN"
)]
fn append_tag_room<InOut>(in_out: &mut InOut, len: usize, tag_len: usize) -> Option<&mut [u8]>
where
    InOut: AsMut<[u8]> + for<'a> Extend<&'a u8>,
{
    in_out.extend(&[0; TAG_LEN][..tag_len]);
    let in_out = in_out.as_mut();
    if in_out.len().checked_sub(len) != Some(tag_len) {
        return None;
    }
    Some(in_out)
}

/// An AEAD key that seals with any nonce the caller gives it; wiped on drop.
///
/// The caller owns nonce uniqueness: sealing two messages with one nonce and
/// key loses confidentiality and lets anyone forge messages. Derive nonces
/// from protocol state that never repeats, such as a record sequence number,
/// count them with a [`NonceCounter`], or use [`RandomizedNonceKey`].
///
/// Each call takes its associated data in any number of parts, and
/// authenticates their concatenation: `&[]` is none.
///
/// A clone copies the expanded key, without expanding it again, and wipes its
/// copy on its own drop.
//
// A cipher's drop does nothing but wipe what this type's drop wipes anyway;
// `ManuallyDrop` skips that second pass.
pub struct Key<A: Algorithm>(ManuallyDrop<A::Inner>);

impl<A: Algorithm> Clone for Key<A> {
    fn clone(&self) -> Self {
        // The copy loads the expanded key, so it runs with the CPU's
        // secret-data protections on, as every other use of the key does.
        let _entry = Entry::new_secret();
        Self(self.0.clone())
    }
}

impl<A: Algorithm> Key<A> {
    /// Expands `key`.
    pub fn new(key: &A::KeyBytes) -> Self {
        Self::expand(key.as_ref())
    }

    /// Expands `key`, which the caller has checked is [`Algorithm::KEY_LEN`]
    /// bytes.
    pub(crate) fn expand(key: &[u8]) -> Self {
        Self(ManuallyDrop::new(A::Inner::new(Internal(()), key)))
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
        aad: &[&[u8]],
        in_out: &mut [u8],
    ) -> Result<Tag, Error> {
        let mut tag = [0u8; TAG_LEN];
        self.0.seal(&nonce.0, aad, in_out, &mut tag)?;
        Ok(Tag(tag))
    }

    /// Encrypts `in_out` in place and appends the tag to it.
    ///
    /// Fails as [`Self::seal_in_place_separate_tag`] does, and with
    /// [`Error::WrongLength`], sealing nothing, if extending `in_out` by a tag
    /// does not make it exactly that much longer.
    pub fn seal_in_place_append_tag<InOut>(
        &self,
        nonce: Nonce,
        aad: &[&[u8]],
        in_out: &mut InOut,
    ) -> Result<(), Error>
    where
        InOut: AsMut<[u8]> + for<'a> Extend<&'a u8>,
    {
        // Before `in_out` grows, which cannot be undone.
        let len = in_out.as_mut().len();
        A::Inner::check_lengths(aad, len)?;
        let Some(in_out) = append_tag_room(in_out, len, TAG_LEN) else {
            return Err(Error::WrongLength);
        };
        let (in_out, room) = in_out.split_at_mut(len);
        let tag = self.seal_in_place_separate_tag(nonce, aad, in_out)?;
        room.copy_from_slice(tag.as_ref());
        Ok(())
    }

    /// Decrypts and verifies `in_out`, the ciphertext followed by its tag, and
    /// returns the plaintext at its front.
    ///
    /// Fails with [`Error::DecryptFailed`] if `in_out` is shorter than a tag or
    /// does not verify, clearing the ciphertext in the latter case, and with
    /// [`Error::WrongLength`] past the sealing limits.
    ///
    /// A `Vec` given as `in_out` keeps its length, tag included. Use the slice
    /// this returns, or truncate the `Vec` to that slice's length.
    pub fn open_in_place<'a>(
        &self,
        nonce: &[u8; 12],
        aad: &[&[u8]],
        in_out: &'a mut [u8],
    ) -> Result<&'a mut [u8], Error> {
        match split_tag(in_out) {
            Ok((in_out, tag)) => self.open_in_place_separate_tag(nonce, aad, tag, in_out),
            Err(e) => Err(e),
        }
    }

    /// Decrypts and verifies `in_out` against the separate `tag`, and returns
    /// the plaintext.
    ///
    /// Fails with [`Error::DecryptFailed`], clearing `in_out`, if it does not
    /// verify, and with [`Error::WrongLength`] past the sealing limits.
    pub fn open_in_place_separate_tag<'a>(
        &self,
        nonce: &[u8; 12],
        aad: &[&[u8]],
        tag: Tag,
        in_out: &'a mut [u8],
    ) -> Result<&'a mut [u8], Error> {
        match self.0.open(nonce, aad, in_out, &tag.0) {
            Ok(()) => Ok(in_out),
            Err(e) => Err(e),
        }
    }
}

impl<A: Algorithm> Drop for Key<A> {
    fn drop(&mut self) {
        zeroise_value(self);
    }
}

// SAFETY: every `Cipher` is valid at all-zero bytes, as its documentation
// requires.
zeroable!(unsafe impl<A: Algorithm> Zeroable for Key<A>);

impl<A: Algorithm> fmt::Debug for Key<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Key")
            .field("algorithm", &format_args!("{}", A::NAME))
            .finish_non_exhaustive()
    }
}

/// Seals one message in pieces as its plaintext arrives, for a message too
/// large to buffer.
///
/// The pieces' ciphertexts in order, then [`Self::finish`]'s tag, are what
/// [`Key::seal_in_place_separate_tag`] makes of the whole message, however it
/// is split. It is not `Clone`, since a copy would encrypt two messages under
/// one nonce, and it wipes its state on drop. Nothing opens in pieces: that
/// would hand out plaintext before its tag is checked.
///
/// ```
/// use rind::aead::*;
///
/// let key = Key::<Aes256Gcm>::new(&[0x42; 32]);
/// let nonce = [7; 12];
///
/// let mut message = *b"hello, world";
/// let (first, second) = message.split_at_mut(5);
/// let unique = Nonce::assume_unique_for_key(nonce);
/// let mut sealer = Sealer::new(&key, unique, &[b"header"]).unwrap();
/// sealer.update(first).unwrap();
/// sealer.update(second).unwrap();
/// let tag = sealer.finish();
///
/// let plaintext = key
///     .open_in_place_separate_tag(&nonce, &[b"header"], tag, &mut message)
///     .unwrap();
/// assert_eq!(plaintext, b"hello, world");
/// ```
#[must_use = "a message sealed in pieces needs `finish`'s tag to open"]
pub struct Sealer<'a, A: Algorithm> {
    key: ZeroableBorrow<'a, A::Inner>,
    state: <A::Inner as Cipher>::State,
}

impl<'a, A: Algorithm> Sealer<'a, A> {
    /// Starts sealing a message under `key` and `nonce`, authenticating `aad`.
    ///
    /// Fails with [`Error::WrongLength`] if `aad` is past AES-GCM's limit of
    /// 2^61 - 1 bytes.
    pub fn new(key: &'a Key<A>, nonce: Nonce, aad: &[&[u8]]) -> Result<Self, Error> {
        let key: &A::Inner = &key.0;
        Ok(Self {
            key: ZeroableBorrow::new(key),
            state: SealState::new(key, &nonce.0, aad)?,
        })
    }

    /// Encrypts the message's next piece in place, of any length.
    ///
    /// Fails with [`Error::WrongLength`], leaving `in_out` unchanged, if the
    /// message would pass the algorithm's limit: 2^36 - 32 bytes for AES-GCM,
    /// and 2^38 - 64 bytes for ChaCha20-Poly1305.
    pub fn update(&mut self, in_out: &mut [u8]) -> Result<(), Error> {
        self.state.update(self.key.get(), in_out)
    }

    /// Returns the message's tag.
    #[must_use = "the message does not open without its tag"]
    pub fn finish(mut self) -> Tag {
        Tag(self.state.finish(self.key.get()))
    }
}

impl<A: Algorithm> Drop for Sealer<'_, A> {
    fn drop(&mut self) {
        zeroise_value(self);
    }
}

// SAFETY: every `SealState` is valid at all-zero bytes, as its documentation
// requires, and `ZeroableBorrow` is `None`.
zeroable!(unsafe impl<A: Algorithm> Zeroable for Sealer<'_, A>);

impl<A: Algorithm> fmt::Debug for Sealer<'_, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Sealer")
            .field("algorithm", &format_args!("{}", A::NAME))
            .finish_non_exhaustive()
    }
}

// A panic leaves no key or sealer half-changed: a shared key changes only where
// it makes a further form of itself once, and a sealer's caller must still
// `finish` it. `Cipher` and `SealState` cannot say so for a generic caller, as
// `Cipher`'s documentation explains.
impl<A: Algorithm> UnwindSafe for Key<A> {}
impl<A: Algorithm> RefUnwindSafe for Key<A> {}
impl<A: Algorithm> UnwindSafe for Sealer<'_, A> {}
impl<A: Algorithm> RefUnwindSafe for Sealer<'_, A> {}

// What the impls above claim holds of each algorithm's own types, which carry
// no such impl.
const _: () = {
    const fn unwind_safe<T: UnwindSafe + RefUnwindSafe>() {}
    macro_rules! held {
        ($($a:ty),*) => {$(
            unwind_safe::<<$a as Algorithm>::Inner>();
            unwind_safe::<<<$a as Algorithm>::Inner as Cipher>::State>();
        )*};
    }
    held!(Aes128Gcm, Aes192Gcm, Aes256Gcm, ChaCha20Poly1305);
};

/// A 96-bit nonce, which the caller promises seals only once under a key.
///
/// It is not `Clone`, so one value seals at most one message.
#[must_use = "a nonce must be used for one operation"]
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
    /// Any other IV the key seals under differs in its first four bytes, or
    /// two sequence numbers can give the same nonce.
    pub fn from_sequence(iv: &[u8; NONCE_LEN], seq: u64) -> Self {
        let [a, b, c, d, e, f, g, h, i, j, k, l] = *iv;
        let tail = u64::from_be_bytes([e, f, g, h, i, j, k, l]) ^ seq;
        let [e, f, g, h, i, j, k, l] = tail.to_be_bytes();
        Self([a, b, c, d, e, f, g, h, i, j, k, l])
    }
}

/// The nonce's bytes, as [`Key::open_in_place`] takes them: an opener derives
/// the nonce its peer sealed with by [`Self::from_sequence`] too.
impl AsRef<[u8; 12]> for Nonce {
    fn as_ref(&self) -> &[u8; 12] {
        &self.0
    }
}

impl fmt::Debug for Nonce {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Nonce").finish_non_exhaustive()
    }
}

/// Counts a key's nonces, for a caller whose protocol keeps no sequence number
/// of its own; wiped on drop.
///
/// It gives [`Nonce::from_sequence`] each sequence number from 0 once. It is
/// not `Clone`, since a copy would give every nonce again.
///
/// ```
/// use rind::aead::*;
///
/// let key = Key::<ChaCha20Poly1305>::new(&[0x42; 32]);
/// let iv = [7; 12];
/// let mut nonces = NonceCounter::new(&iv);
///
/// let mut first = b"hello".to_vec();
/// let mut second = b"world".to_vec();
/// key.seal_in_place_append_tag(nonces.next()?, &[], &mut first)?;
/// key.seal_in_place_append_tag(nonces.next()?, &[], &mut second)?;
///
/// // The first message's nonce is the IV itself.
/// assert_eq!(key.open_in_place(&iv, &[], &mut first)?, b"hello");
/// # Ok::<(), rind::Error>(())
/// ```
pub struct NonceCounter {
    iv: [u8; NONCE_LEN],
    /// The next nonce's sequence number, or `None` once all are used.
    next: ZeroableOption<u64>,
}

impl NonceCounter {
    /// Counts from sequence number 0 under `iv`.
    ///
    /// The caller promises that this is the only counter ever made for the key
    /// its nonces seal under, even across a restart, or that every other's IV
    /// differs in its first four bytes: two whose IVs differ only later can
    /// give the same nonce.
    pub fn new(iv: &[u8; 12]) -> Self {
        Self {
            iv: *iv,
            next: ZeroableOption::Some(0),
        }
    }

    /// Returns the next nonce.
    ///
    /// Fails with [`Error::MessageLimitReached`] after all 2^64.
    #[expect(
        clippy::should_implement_trait,
        reason = "an iterator would end in `None`, which a caller may take for a message without a nonce"
    )]
    pub fn next(&mut self) -> Result<Nonce, Error> {
        let ZeroableOption::Some(seq) = self.next else {
            return Err(Error::MessageLimitReached);
        };
        self.next = match seq.checked_add(1) {
            Some(next) => ZeroableOption::Some(next),
            None => ZeroableOption::None,
        };
        Ok(Nonce::from_sequence(&self.iv, seq))
    }
}

impl Drop for NonceCounter {
    fn drop(&mut self) {
        zeroise_value(self);
    }
}

// SAFETY: bytes and a `ZeroableOption`.
zeroable!(unsafe impl Zeroable for NonceCounter);

impl fmt::Debug for NonceCounter {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NonceCounter").finish_non_exhaustive()
    }
}

/// An authentication tag: returned by sealing, or parsed from received bytes for opening.
#[must_use = "a message does not open without its tag"]
#[derive(Clone, Copy)]
pub struct Tag([u8; TAG_LEN]);

impl fmt::Debug for Tag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Tag").finish_non_exhaustive()
    }
}

impl AsRef<[u8]> for Tag {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

/// Fails with [`Error::WrongLength`] unless `tag` is 16 bytes.
impl TryFrom<&[u8]> for Tag {
    type Error = Error;

    fn try_from(tag: &[u8]) -> Result<Self, Error> {
        tag.try_into().map(Self).map_err(|_| Error::WrongLength)
    }
}

/// An XChaCha20-Poly1305 key that picks a random 192-bit nonce for every seal;
/// wiped on drop.
///
/// A 192-bit nonce is long enough that random ones never collide in
/// practice, so the caller tracks no nonce state, and may clone the key.
///
/// Each call takes its associated data in any number of parts, as [`Key`]'s do.
///
/// ```
/// use rind::aead::*;
///
/// let key = RandomizedNonceKey::new(&[0x42; 32]);
///
/// let mut in_out = b"hello".to_vec();
/// let nonce = key.seal_in_place_append_tag(&[b"header"], &mut in_out)?;
///
/// // The nonce travels with the message.
/// let received = RandomNonce::try_from(nonce.as_ref())?;
/// let plaintext = key.open_in_place(received.as_bytes(), &[b"header"], &mut in_out)?;
/// assert_eq!(plaintext, b"hello");
/// # Ok::<(), rind::Error>(())
/// ```
pub struct RandomizedNonceKey(XChaCha20Poly1305);

impl Clone for RandomizedNonceKey {
    fn clone(&self) -> Self {
        // As `Key`'s clone.
        let _entry = Entry::new_secret();
        Self(self.0.clone())
    }
}

impl RandomizedNonceKey {
    /// Makes a key from 32 bytes of key material.
    pub fn new(key: &[u8; 32]) -> Self {
        Self(XChaCha20Poly1305::new(*key))
    }

    /// Encrypts `in_out` in place under a fresh random nonce, and returns the
    /// nonce, which the opener needs, and the tag.
    ///
    /// Fails, leaving `in_out` unchanged, with [`Error::WrongLength`] if it is
    /// longer than 2^38 - 64 bytes or `aad`'s total length overflows, and
    /// otherwise with [`Error::RngFailed`] if the system random source does.
    pub fn seal_in_place_separate_tag(
        &self,
        aad: &[&[u8]],
        in_out: &mut [u8],
    ) -> Result<(RandomNonce, Tag), Error> {
        chacha20poly1305::ChaCha20Poly1305::check_lengths(aad, in_out.len())?;
        let mut nonce = [0u8; 24];
        SystemRandom.fill(&mut nonce)?;
        let mut tag = [0u8; TAG_LEN];
        self.0.seal(&nonce, aad, in_out, &mut tag)?;
        Ok((RandomNonce(nonce), Tag(tag)))
    }

    /// Encrypts `in_out` in place under a fresh random nonce, appends the tag,
    /// and returns the nonce, which the opener needs.
    ///
    /// Fails as [`Self::seal_in_place_separate_tag`] does, and with
    /// [`Error::WrongLength`], sealing nothing, if extending `in_out` by a tag
    /// does not make it exactly that much longer.
    pub fn seal_in_place_append_tag<InOut>(
        &self,
        aad: &[&[u8]],
        in_out: &mut InOut,
    ) -> Result<RandomNonce, Error>
    where
        InOut: AsMut<[u8]> + for<'a> Extend<&'a u8>,
    {
        // Before `in_out` grows, which cannot be undone.
        let len = in_out.as_mut().len();
        chacha20poly1305::ChaCha20Poly1305::check_lengths(aad, len)?;
        let mut nonce = [0u8; 24];
        SystemRandom.fill(&mut nonce)?;
        let Some(in_out) = append_tag_room(in_out, len, TAG_LEN) else {
            return Err(Error::WrongLength);
        };
        let (in_out, room) = in_out.split_at_mut(len);
        let mut tag = [0u8; TAG_LEN];
        self.0.seal(&nonce, aad, in_out, &mut tag)?;
        room.copy_from_slice(&tag);
        Ok(RandomNonce(nonce))
    }

    /// Decrypts and verifies `in_out`, the ciphertext followed by its tag,
    /// sealed under `nonce`, and returns the plaintext at its front.
    ///
    /// Fails as [`Key::open_in_place`] does, and leaves a `Vec`'s length as it does.
    pub fn open_in_place<'a>(
        &self,
        nonce: &[u8; 24],
        aad: &[&[u8]],
        in_out: &'a mut [u8],
    ) -> Result<&'a mut [u8], Error> {
        match split_tag(in_out) {
            Ok((in_out, tag)) => self.open_in_place_separate_tag(nonce, aad, tag, in_out),
            Err(e) => Err(e),
        }
    }

    /// Decrypts and verifies `in_out`, sealed under `nonce`, against the
    /// separate `tag`, and returns the plaintext.
    ///
    /// Fails as [`Key::open_in_place_separate_tag`] does.
    pub fn open_in_place_separate_tag<'a>(
        &self,
        nonce: &[u8; 24],
        aad: &[&[u8]],
        tag: Tag,
        in_out: &'a mut [u8],
    ) -> Result<&'a mut [u8], Error> {
        match self.0.open(nonce, aad, in_out, &tag.0) {
            Ok(()) => Ok(in_out),
            Err(e) => Err(e),
        }
    }
}

impl fmt::Debug for RandomizedNonceKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RandomizedNonceKey").finish_non_exhaustive()
    }
}

/// The 192-bit nonce a [`RandomizedNonceKey`] picked, to send with its ciphertext.
#[must_use = "a random nonce must be sent with its ciphertext"]
#[derive(Clone, Copy, Debug)]
pub struct RandomNonce([u8; 24]);

impl RandomNonce {
    /// The nonce's bytes, as [`RandomizedNonceKey::open_in_place`] takes them.
    pub fn as_bytes(&self) -> &[u8; 24] {
        &self.0
    }
}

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

/// Fails with [`Error::WrongLength`] unless `nonce` is 24 bytes.
impl TryFrom<&[u8]> for RandomNonce {
    type Error = Error;

    fn try_from(nonce: &[u8]) -> Result<Self, Error> {
        nonce.try_into().map(Self).map_err(|_| Error::WrongLength)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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

        let file = crate::test::open_zst("vectors/rfc9180/test-vectors.json");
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
        assert_eq!(count, 3 * 2 * 3 * 257);
    }
}

#[cfg(test)]
mod test;
