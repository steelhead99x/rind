// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;
use core::panic::{RefUnwindSafe, UnwindSafe};

use crate::Error;
use crate::error::KeyFormatError;
use crate::low;
use crate::mid::hybrid;
use crate::mid::mlkem::{self, FixedArray, Params};
pub use crate::mid::mlkem::{MlKem512, MlKem768, MlKem1024};
use crate::mid::xwing;

// The marker is defined here rather than in `mid::xwing`, so that its
// `Algorithm` implementation, which names `high` items, stays in `high`, as
// `admin/structure` requires.
/// X-Wing: X25519 and ML-KEM-768, as draft-connolly-cfrg-xwing-kem defines
/// it.
#[derive(Debug)]
pub enum XWing {}

/// MLKEM768-P256: P-256 and ML-KEM-768, as
/// draft-irtf-cfrg-concrete-hybrid-kems defines it.
#[derive(Debug)]
pub enum MlKem768P256 {}

/// MLKEM1024-P384: P-384 and ML-KEM-1024, as
/// draft-irtf-cfrg-concrete-hybrid-kems defines it.
#[derive(Debug)]
pub enum MlKem1024P384 {}

mod sealed {
    pub trait Sealed {}
    impl<P: super::Params> Sealed for P {}
    impl Sealed for super::XWing {}
    impl Sealed for super::MlKem768P256 {}
    impl Sealed for super::MlKem1024P384 {}
}

/// A key encapsulation algorithm: an ML-KEM parameter set, [`MlKem512`],
/// [`MlKem768`], or [`MlKem1024`], or a hybrid, [`XWing`], [`MlKem768P256`],
/// or [`MlKem1024P384`].
///
/// Each key, ciphertext, and secret names its algorithm, so a ciphertext of
/// one fails to compile against a key of another.
pub trait Algorithm: sealed::Sealed + fmt::Debug + Sized + Plain {
    /// A decapsulation key.
    #[doc(hidden)]
    type DecapKey: Plain;
    /// An encapsulation key.
    #[doc(hidden)]
    type EncapKey: Plain + Clone;
    /// A ciphertext.
    #[doc(hidden)]
    type Ciphertext: Plain + Clone + fmt::Debug + AsRef<[u8]>;
    /// A shared secret.
    #[doc(hidden)]
    type SharedSecret: Plain + AsRef<[u8; 32]>;
    /// A decapsulation key's seed.
    #[doc(hidden)]
    type Seed: FixedArray<u8>;

    // The operations, each taking an `Internal`, which only rind can make, so
    // that no other crate calls them. Each algorithm's compile in rind, not in
    // each generic caller, as `Params`'s do.
    #[doc(hidden)]
    fn generate(_: Internal) -> Result<(Self::DecapKey, Self::Seed), Error>;
    #[doc(hidden)]
    fn from_seed(_: Internal, seed: &Self::Seed) -> Result<Self::DecapKey, Error>;
    #[doc(hidden)]
    fn public_key(_: Internal, key: &Self::DecapKey) -> Self::EncapKey;
    #[doc(hidden)]
    fn decapsulate(
        _: Internal,
        key: &Self::DecapKey,
        ciphertext: &Self::Ciphertext,
    ) -> Self::SharedSecret;
    #[doc(hidden)]
    fn parse_encapsulation_key(_: Internal, bytes: &[u8]) -> Result<Self::EncapKey, Error>;
    #[doc(hidden)]
    fn encapsulation_key_bytes(_: Internal, key: &Self::EncapKey) -> &[u8];
    #[doc(hidden)]
    fn encapsulate(
        _: Internal,
        key: &Self::EncapKey,
    ) -> Result<(Self::SharedSecret, Self::Ciphertext), Error>;
    #[doc(hidden)]
    fn parse_ciphertext(_: Internal, bytes: &[u8]) -> Result<Self::Ciphertext, Error>;
    /// Wipes and frees what a key holds only decoded, so that its holder's
    /// drop can wipe the rest of its value.
    #[doc(hidden)]
    fn free_decoded(_: Internal, key: &mut Self::EncapKey);
    /// The same for a decapsulation key.
    #[doc(hidden)]
    fn free_decap_decoded(_: Internal, key: &mut Self::DecapKey);
}

/// An ML-KEM parameter set, [`MlKem512`], [`MlKem768`], or [`MlKem1024`]:
/// the algorithms with FIPS 203's expanded decapsulation key, which X-Wing
/// lacks.
pub trait MlKem:
    Params
    + Algorithm<
        DecapKey = mlkem::DecapKey<Self>,
        EncapKey = mlkem::EncapKey<Self>,
        Ciphertext = mlkem::Ciphertext<Self>,
        SharedSecret = mlkem::SharedSecret,
    >
{
}

impl<P: Params> MlKem for P {}

/// The auto traits every key, ciphertext, and secret has, which a generic
/// caller may rely on.
#[doc(hidden)]
pub trait Plain: Send + Sync + Unpin + UnwindSafe + RefUnwindSafe + 'static {}

impl<T: Send + Sync + Unpin + UnwindSafe + RefUnwindSafe + 'static> Plain for T {}

/// Proof that a call to an [`Algorithm`] method comes from rind: no other
/// crate can make one, though a generic caller can name the methods.
#[doc(hidden)]
#[derive(Clone, Copy)]
pub struct Internal(());

// Each ML-KEM parameter set, whose operations run under `Params`'s MXCSR
// mitigation.
impl<P: Params> Algorithm for P {
    type DecapKey = mlkem::DecapKey<P>;
    type EncapKey = mlkem::EncapKey<P>;
    type Ciphertext = mlkem::Ciphertext<P>;
    type SharedSecret = mlkem::SharedSecret;
    /// FIPS 203's `d || z`.
    type Seed = [u8; 64];

    fn generate(_: Internal) -> Result<(Self::DecapKey, Self::Seed), Error> {
        mlkem::DecapKey::generate()
    }

    fn from_seed(_: Internal, seed: &Self::Seed) -> Result<Self::DecapKey, Error> {
        Ok(mlkem::DecapKey::from_seed(seed))
    }

    fn public_key(_: Internal, key: &Self::DecapKey) -> Self::EncapKey {
        key.encapsulation_key()
    }

    fn decapsulate(
        _: Internal,
        key: &Self::DecapKey,
        ciphertext: &Self::Ciphertext,
    ) -> Self::SharedSecret {
        key.decaps(ciphertext)
    }

    fn parse_encapsulation_key(_: Internal, bytes: &[u8]) -> Result<Self::EncapKey, Error> {
        let bytes = P::EncapKeyBytes::from_slice(bytes).ok_or(KeyFormatError::WrongLength)?;
        mlkem::EncapKey::from_bytes(&bytes)
    }

    fn encapsulation_key_bytes(_: Internal, key: &Self::EncapKey) -> &[u8] {
        key.as_bytes().as_ref()
    }

    fn encapsulate(
        _: Internal,
        key: &Self::EncapKey,
    ) -> Result<(Self::SharedSecret, Self::Ciphertext), Error> {
        key.encaps()
    }

    fn parse_ciphertext(_: Internal, bytes: &[u8]) -> Result<Self::Ciphertext, Error> {
        mlkem::Ciphertext::from_slice(bytes).ok_or(Error::WrongLength)
    }

    fn free_decoded(_: Internal, key: &mut Self::EncapKey) {
        key.free_decoded();
    }

    fn free_decap_decoded(_: Internal, key: &mut Self::DecapKey) {
        key.free_decoded();
    }
}

// X-Wing: the draft's key generation, encapsulation, and decapsulation over
// ML-KEM-768 and X25519, which `mid::xwing` composes.
impl Algorithm for XWing {
    type DecapKey = xwing::DecapKey;
    type EncapKey = xwing::EncapKey;
    type Ciphertext = xwing::Ciphertext;
    type SharedSecret = xwing::SharedSecret;
    type Seed = [u8; xwing::SEED_LEN];

    fn generate(_: Internal) -> Result<(Self::DecapKey, Self::Seed), Error> {
        xwing::DecapKey::generate()
    }

    fn from_seed(_: Internal, seed: &Self::Seed) -> Result<Self::DecapKey, Error> {
        Ok(xwing::DecapKey::from_seed(seed))
    }

    fn public_key(_: Internal, key: &Self::DecapKey) -> Self::EncapKey {
        key.encapsulation_key()
    }

    fn decapsulate(
        _: Internal,
        key: &Self::DecapKey,
        ciphertext: &Self::Ciphertext,
    ) -> Self::SharedSecret {
        key.decaps(ciphertext)
    }

    fn parse_encapsulation_key(_: Internal, bytes: &[u8]) -> Result<Self::EncapKey, Error> {
        xwing::EncapKey::from_bytes(bytes)
    }

    fn encapsulation_key_bytes(_: Internal, key: &Self::EncapKey) -> &[u8] {
        key.as_bytes()
    }

    fn encapsulate(
        _: Internal,
        key: &Self::EncapKey,
    ) -> Result<(Self::SharedSecret, Self::Ciphertext), Error> {
        key.encaps()
    }

    fn parse_ciphertext(_: Internal, bytes: &[u8]) -> Result<Self::Ciphertext, Error> {
        xwing::Ciphertext::from_slice(bytes).ok_or(Error::WrongLength)
    }

    fn free_decoded(_: Internal, key: &mut Self::EncapKey) {
        key.free_decoded();
    }

    fn free_decap_decoded(_: Internal, key: &mut Self::DecapKey) {
        key.free_decoded();
    }
}

macro_rules! nist_hybrid {
    ($marker:ty, $decap:ty, $encap:ty, $ct:ty) => {
        impl Algorithm for $marker {
            type DecapKey = $decap;
            type EncapKey = $encap;
            type Ciphertext = $ct;
            type SharedSecret = hybrid::SharedSecret;
            type Seed = [u8; 32];

            fn generate(_: Internal) -> Result<(Self::DecapKey, Self::Seed), Error> {
                <$decap>::generate()
            }

            fn from_seed(_: Internal, seed: &Self::Seed) -> Result<Self::DecapKey, Error> {
                <$decap>::from_seed(seed)
            }

            fn public_key(_: Internal, key: &Self::DecapKey) -> Self::EncapKey {
                key.encapsulation_key()
            }

            fn decapsulate(
                _: Internal,
                key: &Self::DecapKey,
                ciphertext: &Self::Ciphertext,
            ) -> Self::SharedSecret {
                key.decaps(ciphertext)
            }

            fn parse_encapsulation_key(_: Internal, bytes: &[u8]) -> Result<Self::EncapKey, Error> {
                <$encap>::from_bytes(bytes)
            }

            fn encapsulation_key_bytes(_: Internal, key: &Self::EncapKey) -> &[u8] {
                key.as_bytes()
            }

            fn encapsulate(
                _: Internal,
                key: &Self::EncapKey,
            ) -> Result<(Self::SharedSecret, Self::Ciphertext), Error> {
                key.encaps()
            }

            fn parse_ciphertext(_: Internal, bytes: &[u8]) -> Result<Self::Ciphertext, Error> {
                <$ct>::parse(bytes)
            }

            fn free_decoded(_: Internal, key: &mut Self::EncapKey) {
                key.free_decoded();
            }

            fn free_decap_decoded(_: Internal, key: &mut Self::DecapKey) {
                key.free_decoded();
            }
        }
    };
}

nist_hybrid!(
    MlKem768P256,
    hybrid::DecapP256,
    hybrid::EncapP256,
    hybrid::CiphertextP256
);
nist_hybrid!(
    MlKem1024P384,
    hybrid::DecapP384,
    hybrid::EncapP384,
    hybrid::CiphertextP384
);

/// A decapsulation key, which decapsulates any number of ciphertexts, and
/// its encapsulation key; wiped on drop.
pub struct DecapsulationKey<A: Algorithm> {
    key: A::DecapKey,
    public: EncapsulationKey<A>,
    seed: SeedSlot<A>,
}

/// The seed a key was generated or loaded from, if it was: all zero bytes
/// is none.
struct SeedSlot<A: Algorithm> {
    bytes: A::Seed,
    /// Whether `bytes` holds a seed: a `u64` rather than a `bool` or a
    /// word, so the key has no padding (asserted below), even on 32-bit
    /// targets where a `u64` aligns to eight bytes.
    held: u64,
}

impl<A: Algorithm> DecapsulationKey<A> {
    fn from_parts(key: A::DecapKey, seed: Option<A::Seed>) -> Self {
        Self {
            public: EncapsulationKey {
                key: A::public_key(Internal(()), &key),
            },
            key,
            seed: SeedSlot {
                held: seed.is_some().into(),
                bytes: seed.unwrap_or_else(|| A::Seed::filled(0)),
            },
        }
    }

    /// Generates a decapsulation key from the system random source.
    pub fn generate() -> Result<Self, Error> {
        let (key, seed) = A::generate(Internal(()))?;
        Ok(Self::from_parts(key, Some(seed)))
    }

    /// Expands a seed into its key: 64 bytes for ML-KEM, FIPS 203's
    /// `d || z`, as `ML-KEM.KeyGen_internal` takes it, and 32 for X-Wing,
    /// MLKEM768-P256, and MLKEM1024-P384, the draft's private key.
    ///
    /// Fails with [`Error::KeyRejected`] for any other length, and for a
    /// hybrid seed whose NIST scalar sampling rejects every candidate.
    pub fn from_seed(seed: &[u8]) -> Result<Self, Error> {
        let seed = A::Seed::from_slice(seed).ok_or(KeyFormatError::WrongLength)?;
        Ok(Self::from_parts(
            A::from_seed(Internal(()), &seed)?,
            Some(seed),
        ))
    }

    /// Returns the seed [`Self::from_seed`] loads, unless the key was loaded
    /// from ML-KEM's expanded form, which has none. An X-Wing key always has
    /// one.
    pub fn to_seed(&self) -> Option<Seed<A>> {
        if self.seed.held == 0 {
            return None;
        }
        let _entry = low::Entry::new_secret();
        low::Entry::assert_secret_held();
        Some(Seed(self.seed.bytes.clone()))
    }

    /// Returns the encapsulation key to send to the peer.
    pub fn public_key(&self) -> &EncapsulationKey<A> {
        &self.public
    }

    /// Recovers the secret the peer encapsulated in `ciphertext`.
    ///
    /// A tampered ciphertext yields an unrelated secret (ML-KEM's implicit
    /// rejection, which X-Wing keeps), so the peer learns nothing until the
    /// secret is used.
    pub fn decapsulate(&self, ciphertext: &Ciphertext<A>) -> SharedSecret<A> {
        SharedSecret(A::decapsulate(Internal(()), &self.key, &ciphertext.0))
    }
}

// FIPS 203's expanded form, which only ML-KEM has: X-Wing's draft forbids
// sending its expanded key, so its key loads only from the seed.
impl<A: MlKem> DecapsulationKey<A> {
    /// Parses FIPS 203's expanded encoding of an ML-KEM decapsulation key,
    /// `dkPKE || ek || H(ek) || z`, as [`Self::to_bytes`] writes it.
    ///
    /// Fails with [`Error::KeyRejected`] for the wrong length, a coefficient
    /// not below q, or an `H(ek)` that is not its encapsulation key's
    /// (FIPS 203's decapsulation input check). Prefer [`Self::from_seed`]:
    /// a key loaded so has no seed to give back.
    pub fn new(bytes: &[u8]) -> Result<Self, Error> {
        let bytes = A::DecapKeyBytes::from_slice(bytes).ok_or(KeyFormatError::WrongLength)?;
        mlkem::DecapKey::parse(&bytes).map(|key| Self::from_parts(key, None))
    }

    /// Encodes the key as FIPS 203's expanded form, which [`Self::new`]
    /// parses.
    pub fn to_bytes(&self) -> DecapsulationKeyBytes<A> {
        DecapsulationKeyBytes(self.key.as_bytes())
    }
}

// Wiped whole, padding included: where X25519's `u64` limbs align to 8 bytes
// but a word is 4, as on armv7 and i686 Windows, X-Wing's key ends in 4 bytes
// of padding. The decoded forms go first, since the wipe nulls their pointers.
impl<A: Algorithm> Drop for DecapsulationKey<A> {
    fn drop(&mut self) {
        A::free_decap_decoded(Internal(()), &mut self.key);
        A::free_decoded(Internal(()), &mut self.public.key);
        low::zeroise_value(self);
    }
}

// Each algorithm's keys, whose own drops wipe them whole, and the seed slot,
// words and bytes.
impl<A: Algorithm> low::Zeroable for DecapsulationKey<A> {}

/// A decapsulation key's seed, wiped on drop: 64 bytes for ML-KEM, `d || z`,
/// and 32 for X-Wing.
pub struct Seed<A: Algorithm>(A::Seed);

impl<A: Algorithm> AsRef<[u8]> for Seed<A> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl<A: Algorithm> fmt::Debug for Seed<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Seed").finish_non_exhaustive()
    }
}

impl<A: Algorithm> Drop for Seed<A> {
    fn drop(&mut self) {
        low::zeroise(self.0.as_mut());
    }
}

/// An ML-KEM decapsulation key in FIPS 203's expanded encoding, wiped on
/// drop.
pub struct DecapsulationKeyBytes<A: MlKem>(A::DecapKeyBytes);

impl<A: MlKem> AsRef<[u8]> for DecapsulationKeyBytes<A> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl<A: MlKem> fmt::Debug for DecapsulationKeyBytes<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("DecapsulationKeyBytes")
            .finish_non_exhaustive()
    }
}

impl<A: MlKem> Drop for DecapsulationKeyBytes<A> {
    fn drop(&mut self) {
        low::zeroise(self.0.as_mut());
    }
}

// Bytes, a hash and its flag, and a decoded form that is `None` once freed.
impl<A: Algorithm> low::Zeroable for EncapsulationKey<A> {}

impl<A: Algorithm> fmt::Debug for DecapsulationKey<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DecapsulationKey").finish_non_exhaustive()
    }
}

/// A public encapsulation key, wiped on drop.
pub struct EncapsulationKey<A: Algorithm> {
    key: A::EncapKey,
}

impl<A: Algorithm> EncapsulationKey<A> {
    /// Parses a peer's encapsulation key.
    ///
    /// Fails with [`Error::KeyRejected`] for the wrong length, if its
    /// ML-KEM key fails FIPS-203's modulus check, or, for MLKEM768-P256 and
    /// MLKEM1024-P384, if the traditional half is not an uncompressed point
    /// on the curve.
    pub fn new(bytes: &[u8]) -> Result<Self, Error> {
        A::parse_encapsulation_key(Internal(()), bytes).map(|key| Self { key })
    }

    /// Encapsulates a fresh random secret, returning the ciphertext to send
    /// to the key's holder and the secret.
    pub fn encapsulate(&self) -> Result<(Ciphertext<A>, SharedSecret<A>), Error> {
        let (secret, ciphertext) = A::encapsulate(Internal(()), &self.key)?;
        Ok((Ciphertext(ciphertext), SharedSecret(secret)))
    }
}

#[cfg(test)]
impl EncapsulationKey<XWing> {
    /// Encapsulates with the draft's `eseed`, as its test vectors do.
    pub(crate) fn encapsulate_with(
        &self,
        eseed: &[u8; 64],
    ) -> (Ciphertext<XWing>, SharedSecret<XWing>) {
        let (secret, ciphertext) = self.key.encaps_internal(eseed);
        (Ciphertext(ciphertext), SharedSecret(secret))
    }
}

#[cfg(test)]
impl EncapsulationKey<MlKem768P256> {
    /// `EncapsDerand` with the draft's randomness: ML-KEM's message, then
    /// P-256's 128-byte scalar seed.
    pub(crate) fn encapsulate_with(
        &self,
        randomness: &[u8; hybrid::P256_RANDOM],
    ) -> Result<(Ciphertext<MlKem768P256>, SharedSecret<MlKem768P256>), Error> {
        let (secret, ciphertext) = self.key.encaps_derand(randomness)?;
        Ok((Ciphertext(ciphertext), SharedSecret(secret)))
    }
}

#[cfg(test)]
impl EncapsulationKey<MlKem1024P384> {
    /// `EncapsDerand` with the draft's randomness: ML-KEM's message, then
    /// P-384's 48-byte scalar seed.
    pub(crate) fn encapsulate_with(
        &self,
        randomness: &[u8; hybrid::P384_RANDOM],
    ) -> Result<(Ciphertext<MlKem1024P384>, SharedSecret<MlKem1024P384>), Error> {
        let (secret, ciphertext) = self.key.encaps_derand(randomness)?;
        Ok((Ciphertext(ciphertext), SharedSecret(secret)))
    }
}

impl<A: Algorithm> Clone for EncapsulationKey<A> {
    fn clone(&self) -> Self {
        Self {
            key: self.key.clone(),
        }
    }
}

impl<A: Algorithm> Drop for EncapsulationKey<A> {
    fn drop(&mut self) {
        A::free_decoded(Internal(()), &mut self.key);
        low::zeroise_value(self);
    }
}

impl<A: Algorithm> AsRef<[u8]> for EncapsulationKey<A> {
    fn as_ref(&self) -> &[u8] {
        A::encapsulation_key_bytes(Internal(()), &self.key)
    }
}

impl<A: Algorithm> fmt::Debug for EncapsulationKey<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("EncapsulationKey")
            .field(&self.as_ref())
            .finish()
    }
}

// Moving a key calls `memcpy`, which from 8 KiB is glibc's `rep movsb` on
// AVX2 CPUs without FSRM. Valgrind counts that per byte, which would swamp
// real changes in the ML-KEM benchmarks.
const _: () = {
    macro_rules! small {
        ($($a:ty),*) => {$(
            assert!(size_of::<EncapsulationKey<$a>>() < 8192);
            assert!(size_of::<Result<EncapsulationKey<$a>, Error>>() < 8192);
            assert!(size_of::<DecapsulationKey<$a>>() < 8192);
            assert!(size_of::<Result<DecapsulationKey<$a>, Error>>() < 8192);
        )*};
    }
    small!(
        MlKem512,
        MlKem768,
        MlKem1024,
        XWing,
        MlKem768P256,
        MlKem1024P384
    );
};

// Each field's drop wipes it, so a decapsulation key must hold no padding
// between or after its fields, which no wipe would reach.
const _: () = {
    macro_rules! unpadded {
        ($($a:ty),*) => {$(
            assert!(
                size_of::<DecapsulationKey<$a>>()
                    == size_of::<<$a as Algorithm>::DecapKey>()
                        + size_of::<EncapsulationKey<$a>>()
                        + size_of::<SeedSlot<$a>>()
            );
        )*};
    }
    unpadded!(
        MlKem512,
        MlKem768,
        MlKem1024,
        XWing,
        MlKem768P256,
        MlKem1024P384
    );
};

/// The 32 secret random bytes one encapsulation turns into its shared
/// secret, wiped on drop.
///
/// [`EncapsulationKey::encapsulate`] draws them from the system random
/// source, which is what almost every caller wants. This type is for a caller
/// whose interface hands it the random source, such as an adapter, or that
/// replays known-answer vectors; it is consumed by one [`Message::encapsulate`],
/// so a message is used once.
///
/// # Security
///
/// The bytes must be fresh, uniformly random, and from a cryptographically
/// secure source, and never reused, guessable, or chosen by anyone else.
/// The shared secret is derived from them and the key: a repeated message
/// repeats the secret, and a guessable or attacker-chosen one hands the secret
/// to whoever can guess or choose it. Nothing here can check that.
pub struct Message([u8; 32]);

impl Message {
    /// Takes 32 fresh random bytes, zeroing `bytes` so the caller keeps no
    /// copy to reuse.
    pub fn from_random_bytes(bytes: &mut [u8; 32]) -> Self {
        // Copies and wipes the secret bytes with the CPU's secret-data
        // protections on.
        let _entry = low::Entry::new_secret();
        let message = Self(*bytes);
        low::zeroise(bytes);
        message
    }

    /// Encapsulates the secret this message determines to `key`, returning
    /// the ciphertext to send to the key's holder and the secret, as
    /// [`EncapsulationKey::encapsulate`] does with its own message.
    pub fn encapsulate<A: MlKem>(
        self,
        key: &EncapsulationKey<A>,
    ) -> (Ciphertext<A>, SharedSecret<A>) {
        let _entry = low::Entry::new_secret();
        // The copy is a stack temporary, which stays unwiped as the one
        // `EncapsulationKey::encapsulate` draws does; `self` wipes on drop.
        let (secret, ciphertext) = key.key.encaps_internal(mlkem::Message(self.0));
        (Ciphertext(ciphertext), SharedSecret(secret))
    }
}

impl Drop for Message {
    fn drop(&mut self) {
        low::zeroise(&mut self.0);
    }
}

impl fmt::Debug for Message {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Message").finish_non_exhaustive()
    }
}

/// A ciphertext carrying an encapsulated secret, to send to the key's holder.
pub struct Ciphertext<A: Algorithm>(A::Ciphertext);

impl<A: Algorithm> Ciphertext<A> {
    /// Takes a ciphertext the peer sent.
    ///
    /// Fails with [`Error::WrongLength`] unless it is the algorithm's
    /// length. MLKEM768-P256 and MLKEM1024-P384 also fail with
    /// [`Error::KeyRejected`] when the traditional half is not an
    /// uncompressed point on the curve.
    pub fn new(bytes: &[u8]) -> Result<Self, Error> {
        A::parse_ciphertext(Internal(()), bytes).map(Self)
    }
}

impl<A: Algorithm> Clone for Ciphertext<A> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<A: Algorithm> fmt::Debug for Ciphertext<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl<A: Algorithm> AsRef<[u8]> for Ciphertext<A> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

/// The secret both parties share, wiped on drop.
pub struct SharedSecret<A: Algorithm>(A::SharedSecret);

impl<A: Algorithm> AsRef<[u8]> for SharedSecret<A> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl<A: Algorithm> fmt::Debug for SharedSecret<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("SharedSecret").finish_non_exhaustive()
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use serde::Deserialize;

    use super::*;
    use crate::low;
    use crate::test::{Acvp, Expected, acvp, cctv, cctv_records, cctv_value, wycheproof};

    /// Runs the generic test `f` for every parameter set.
    macro_rules! each_set {
        ($f:ident) => {
            $f::<MlKem512>();
            $f::<MlKem768>();
            $f::<MlKem1024>();
        };
    }

    // The seed and message vectors need crate access, so these live here
    // rather than in `tests/wycheproof.rs`.
    #[derive(Deserialize, Debug)]
    struct KemTest {
        #[serde(rename = "tcId")]
        id: usize,
        #[serde(default, with = "hex::serde")]
        seed: Vec<u8>,
        #[serde(default, with = "hex::serde")]
        ek: Vec<u8>,
        #[serde(default, with = "hex::serde")]
        dk: Vec<u8>,
        #[serde(default, with = "hex::serde")]
        m: Vec<u8>,
        #[serde(default, with = "hex::serde")]
        c: Vec<u8>,
        #[serde(default, rename = "K", with = "hex::serde")]
        k: Vec<u8>,
        result: Expected,
    }

    /// The parameter set's size, as file names spell it: `512`, `768`, or
    /// `1024`.
    fn size<A: Params>() -> &'static str {
        A::NAME.trim_start_matches("ML-KEM-")
    }

    fn secret_bytes<A: Algorithm>(secret: &SharedSecret<A>) -> Vec<u8> {
        let mut bytes = secret.as_ref().to_vec();
        low::ct::public_slice(&mut bytes);
        bytes
    }

    fn keygen<A: Params>(seed: &[u8]) -> mlkem::DecapKey<A> {
        mlkem::DecapKey::keygen_internal(&seed.try_into().unwrap())
    }

    /// The encapsulation of `m` to `key`, through the public [`Message`]:
    /// its secret and ciphertext.
    fn encaps<A: MlKem>(key: &EncapsulationKey<A>, m: &[u8]) -> (Vec<u8>, Ciphertext<A>) {
        let mut m: [u8; 32] = m.try_into().unwrap();
        let (ciphertext, secret) = Message::from_random_bytes(&mut m).encapsulate(key);
        (secret_bytes(&secret), ciphertext)
    }

    /// The expanded decapsulation key `dk`, or `None` if rind refuses it.
    fn expanded<A: Params>(dk: &[u8]) -> Option<DecapsulationKey<A>> {
        DecapsulationKey::new(dk).ok()
    }

    fn decapsulate<A: Algorithm>(key: &DecapsulationKey<A>, c: &[u8]) -> Result<Vec<u8>, Error> {
        Ciphertext::new(c).map(|c| secret_bytes(&key.decapsulate(&c)))
    }

    /// A cloned ciphertext decapsulates to the same secret.
    #[test]
    fn cloned_ciphertext_decapsulates() {
        fn check<A: Algorithm>() {
            let key = DecapsulationKey::<A>::generate().unwrap();
            let (ciphertext, secret) = key.public_key().encapsulate().unwrap();
            let clone = ciphertext.clone();
            assert_eq!(clone.as_ref(), ciphertext.as_ref());
            assert_eq!(
                secret_bytes(&key.decapsulate(&clone)),
                secret_bytes(&secret)
            );
        }
        each_set!(check);
    }

    /// Under `admin/ctgrind`, memcheck checks loading a key from its seed or
    /// its expanded form, and copying its retained seed back out.
    #[test]
    fn keys_load_in_constant_time() {
        fn check<A: Params>() {
            let mut seed = [0x5a; 64];
            low::ct::secret_slice(&mut seed);
            let key = DecapsulationKey::<A>::from_seed(&seed).unwrap();
            assert_eq!(
                low::ct::into_public(key.to_seed().unwrap()).as_ref(),
                &[0x5a; 64]
            );
            let mut expanded = key.to_bytes().as_ref().to_vec();
            low::ct::secret_slice(&mut expanded);
            let loaded = DecapsulationKey::<A>::new(&expanded).unwrap();
            let (ciphertext, secret) = key.public_key().encapsulate().unwrap();
            assert_eq!(
                secret_bytes(&loaded.decapsulate(&ciphertext)),
                secret_bytes(&secret)
            );
        }
        each_set!(check);
    }

    #[test]
    fn wycheproof_keygen() {
        fn check<A: Params>() {
            let file = format!("mlkem_{}_keygen_seed_test.json", size::<A>());
            for test in wycheproof::<KemTest>(&file) {
                assert_eq!(test.result, Expected::Valid, "{}", test.id);
                let key = DecapsulationKey::<A>::from_seed(&test.seed).unwrap();
                assert_eq!(low::ct::into_public(key.to_bytes()).as_ref(), &test.dk);
                assert_eq!(key.public_key().as_ref(), &test.ek);
                assert_eq!(key.to_seed().unwrap().as_ref(), &test.seed);
                // The expanded key loads back to the same key, without its
                // seed.
                let loaded = DecapsulationKey::<A>::new(&test.dk).unwrap();
                assert_eq!(loaded.public_key().as_ref(), &test.ek);
                assert!(loaded.to_seed().is_none());
                assert_eq!(low::ct::into_public(loaded.to_bytes()).as_ref(), &test.dk);
            }
        }
        each_set!(check);
    }

    #[test]
    fn wycheproof_encaps() {
        fn check<A: Params>() {
            let file = format!("mlkem_{}_encaps_test.json", size::<A>());
            for test in wycheproof::<KemTest>(&file) {
                let result = EncapsulationKey::<A>::new(&test.ek).map(|key| encaps(&key, &test.m));
                match (test.result, &result) {
                    (Expected::Valid, Ok((secret, ciphertext))) => {
                        assert_eq!(secret, &test.k, "{}", test.id);
                        assert_eq!(ciphertext.as_ref(), &test.c, "{}", test.id);
                    }
                    (Expected::Invalid, Err(Error::KeyRejected(_))) => {}
                    _ => panic!("{}: expected {:?} got {:?}", test.id, test.result, result),
                }
            }
        }
        each_set!(check);
    }

    // FIPS 203's own encapsulation vectors, through the public message type.
    #[test]
    fn acvp_encapsulation_through_the_public_message() {
        fn check<A: MlKem>(group: &serde_json::Value) {
            for test in group.tests() {
                let key = EncapsulationKey::<A>::new(&test.hex("ek")).unwrap();
                let (secret, ciphertext) = encaps(&key, &test.hex("m"));
                assert_eq!(secret, test.hex("k"));
                assert_eq!(ciphertext.as_ref(), &test.hex("c")[..]);
            }
        }

        let mut sets = Vec::new();
        for group in acvp("ML-KEM-encapDecap-FIPS203-tr1") {
            if group.str("function") != "encapsulation" || group.str("keyFormat") != "none" {
                continue;
            }
            let set = group.str("parameterSet");
            match set {
                "ML-KEM-512" => check::<MlKem512>(&group),
                "ML-KEM-768" => check::<MlKem768>(&group),
                "ML-KEM-1024" => check::<MlKem1024>(&group),
                other => panic!("unexpected parameter set {other}"),
            }
            sets.push(set.to_string());
        }
        sets.sort();
        sets.dedup();
        assert_eq!(sets, ["ML-KEM-1024", "ML-KEM-512", "ML-KEM-768"]);
    }

    // The same message to the same key encapsulates the same secret, and the
    // holder decapsulates it; a different message does not.
    #[test]
    fn a_message_fixes_the_encapsulation() {
        fn check<A: MlKem>() {
            let key = DecapsulationKey::<A>::generate().unwrap();
            let message = |byte: u8| Message::from_random_bytes(&mut [byte; 32]);
            let (c1, k1) = message(0x3c).encapsulate(key.public_key());
            let (c2, k2) = message(0x3c).encapsulate(key.public_key());
            let (c3, k3) = message(0xc3).encapsulate(key.public_key());
            assert_eq!(c1.as_ref(), c2.as_ref());
            assert_ne!(c1.as_ref(), c3.as_ref());
            let (k1, k2, k3) = (secret_bytes(&k1), secret_bytes(&k2), secret_bytes(&k3));
            assert_eq!(k1, k2);
            assert_ne!(k1, k3);
            assert_eq!(secret_bytes(&key.decapsulate(&c1)), k1);
            assert_eq!(secret_bytes(&key.decapsulate(&c3)), k3);
        }
        each_set!(check);
    }

    // Taking the bytes leaves the caller none to reuse. That the message is
    // zero in every byte once dropped is checked in `tests/zeroing.rs`.
    #[test]
    fn a_message_takes_the_callers_bytes() {
        let mut bytes = [0x5a; 32];
        let _message = Message::from_random_bytes(&mut bytes);
        assert_eq!(bytes, [0; 32]);
    }

    // Debug names the type and prints none of the secret.
    #[test]
    fn a_message_does_not_debug_print_its_bytes() {
        let message = Message::from_random_bytes(&mut [0x5a; 32]);
        assert_eq!(format!("{message:?}"), "Message(..)");
    }

    #[test]
    fn wycheproof_decaps() {
        fn check<A: Params>() {
            let file = format!("mlkem_{}_test.json", size::<A>());
            for test in wycheproof::<KemTest>(&file) {
                // Generation never makes a seed of another length.
                if test.seed.len() != 64 {
                    assert_eq!(test.result, Expected::Invalid, "{}", test.id);
                    assert_eq!(
                        DecapsulationKey::<A>::from_seed(&test.seed).err(),
                        Some(KeyFormatError::WrongLength.into()),
                        "{}",
                        test.id
                    );
                    continue;
                }

                let key = DecapsulationKey::<A>::from_seed(&test.seed).unwrap();
                assert_eq!(key.public_key().as_ref(), &test.ek, "{}", test.id);
                let result = decapsulate(&key, &test.c);
                match (test.result, &result) {
                    (Expected::Valid, Ok(secret)) => assert_eq!(secret, &test.k, "{}", test.id),
                    (Expected::Invalid, Err(Error::WrongLength)) => {}
                    _ => panic!("{}: expected {:?} got {:?}", test.id, test.result, result),
                }
            }
        }
        each_set!(check);
    }

    /// An expanded key with a coefficient of q or more in its secret
    /// vector, or in its encapsulation key's, is refused for its modulus.
    #[test]
    fn expanded_key_modulus() {
        fn check<A: Params>() {
            let key = DecapsulationKey::<A>::from_seed(&[7; 64]).unwrap();
            let dk = low::ct::into_public(key.to_bytes()).as_ref().to_vec();
            // `dkPKE` and `ek`'s `t_hat` are each the length of `ek` less
            // its 32-byte `rho`.
            let vector = key.public_key().as_ref().len() - 32;
            for start in [0, vector] {
                let mut bad = dk.clone();
                // The first coefficient becomes 4095.
                bad[start] = 0xff;
                bad[start + 1] |= 0x0f;
                assert_eq!(
                    DecapsulationKey::<A>::new(&bad).err(),
                    Some(KeyFormatError::MlKemModulus.into()),
                    "{} at {start}",
                    A::NAME
                );
            }
        }
        each_set!(check);
    }

    // Decapsulation from the expanded key, which `DecapsulationKey::new`
    // refuses where Wycheproof calls it invalid.
    #[test]
    fn wycheproof_semi_expanded_decaps() {
        fn check<A: Params>() {
            let file = format!("mlkem_{}_semi_expanded_decaps_test.json", size::<A>());
            for test in wycheproof::<KemTest>(&file) {
                let Some(key) = expanded::<A>(&test.dk) else {
                    assert_eq!(test.result, Expected::Invalid, "{}", test.id);
                    continue;
                };
                assert_eq!(key.public_key().as_ref(), &test.ek, "{}", test.id);
                let result = decapsulate(&key, &test.c);
                match (test.result, &result) {
                    (Expected::Valid, Ok(secret)) => assert_eq!(secret, &test.k, "{}", test.id),
                    (Expected::Invalid, Err(Error::WrongLength)) => {}
                    _ => panic!("{}: expected {:?} got {:?}", test.id, test.result, result),
                }
            }
        }
        each_set!(check);
    }

    // CCTV's keys come from FIPS 203's draft, whose key generation lacked
    // `k` in `G(d || k)`, so these check encapsulation and decapsulation,
    // which the final standard kept, from the encoded keys.
    fn cctv_encaps_decaps<A: Params>(record: &[(String, Vec<u8>)]) {
        let ek = EncapsulationKey::<A>::new(cctv_value(record, "ek")).unwrap();
        let (secret, ciphertext) = encaps(&ek, cctv_value(record, "m"));
        assert_eq!(ciphertext.as_ref(), cctv_value(record, "c"));
        assert_eq!(secret, cctv_value(record, "K"));

        let dk = expanded::<A>(cctv_value(record, "dk")).unwrap();
        assert_eq!(dk.public_key().as_ref(), cctv_value(record, "ek"));
        let secret = decapsulate(&dk, cctv_value(record, "c")).unwrap();
        assert_eq!(secret, cctv_value(record, "K"));
    }

    // One key's every intermediate value, of which we check the results.
    #[test]
    fn cctv_intermediate() {
        fn check<A: Params>() {
            for record in cctv_records(&format!("ML-KEM/intermediate/{}.txt", A::NAME)) {
                cctv_encaps_decaps::<A>(&record);
            }
        }
        each_set!(check);
    }

    // Keys whose matrix needs over 575 bytes of SHAKE-128 to sample.
    #[test]
    fn cctv_unlucky_sample() {
        fn check<A: Params>() {
            for record in cctv_records(&format!("ML-KEM/unluckysample/{}.txt", A::NAME)) {
                cctv_encaps_decaps::<A>(&record);
            }
        }
        each_set!(check);
    }

    // A ciphertext that matches the re-encryption up to a zero byte, which a
    // `strcmp` comparison would accept.
    #[test]
    fn cctv_strcmp() {
        fn check<A: Params>() {
            for record in cctv_records(&format!("ML-KEM/strcmp/{}.txt", A::NAME)) {
                let key = expanded::<A>(cctv_value(&record, "dk")).unwrap();
                let secret = decapsulate(&key, cctv_value(&record, "c")).unwrap();
                assert_eq!(secret, cctv_value(&record, "K"));
            }
        }
        each_set!(check);
    }

    // Encapsulation keys with one coefficient from q to 4095, for every value
    // and position.
    #[test]
    fn cctv_modulus() {
        fn check<A: Params>(want: usize) {
            use std::io::{BufRead, BufReader};

            let path = cctv(&format!("ML-KEM/modulus/{}.txt.gz", A::NAME));
            let file = std::fs::File::open(&path).unwrap_or_else(|_| panic!("cannot open {path}"));
            let mut count = 0;
            for line in BufReader::new(flate2::read::GzDecoder::new(file)).lines() {
                let ek = hex::decode(line.unwrap()).unwrap();
                assert_eq!(
                    EncapsulationKey::<A>::new(&ek).err(),
                    Some(KeyFormatError::MlKemModulus.into())
                );
                count += 1;
            }
            assert_eq!(count, want, "{}", A::NAME);
        }
        check::<MlKem512>(775);
        check::<MlKem768>(780);
        check::<MlKem1024>(1040);
    }

    // CCTV's pq-crystals vectors, as Go's `crypto/mlkem` updated them for
    // the final FIPS 203 (`TestAccumulated`, golang/go@73de90f): each test
    // draws its inputs from one SHAKE-128 stream and hashes its outputs into
    // another. 10 000 tests run always, and the million SLOW_TESTS asks for.
    #[test]
    fn cctv_accumulated() {
        use crate::mid::sha3::{Shake128, Shake128Sponge};

        let tier = std::env::var_os("RIND_TEST_MLKEM_CCTV_DIR").map(|dir| {
            #[cfg(rind_backend = "x86_64")]
            let tier = low::mlkem768_vg::cctv_tier();
            #[cfg(rind_backend = "aarch64")]
            let tier = if low::mlkem768_vg::Encaps::check().is_some() {
                "sha3"
            } else {
                "neon"
            };
            #[cfg(not(any(rind_backend = "x86_64", rind_backend = "aarch64")))]
            let tier = "portable";
            (tier, std::path::PathBuf::from(dir).join(tier))
        });
        let slow = std::env::var_os("SLOW_TESTS").is_some()
            && !tier
                .as_ref()
                .is_some_and(|(_, passed)| passed.try_exists().unwrap());
        let tests = if slow { 1_000_000 } else { 10_000 };
        if let Some((tier, _)) = &tier {
            println!("ML-KEM-768 {tier} runs {tests} cases");
        }

        let mut rng = Shake128::new(&Shake128Sponge::new());
        let mut acc = Shake128Sponge::new();
        let hash = |acc: &Shake128Sponge| {
            let mut out = [0u8; 32];
            acc.finish().squeeze(&mut out);
            hex::encode(out)
        };
        for i in 1..=tests {
            let mut seed = [0u8; 64];
            let mut m = [0u8; 32];
            let mut ct = [0u8; 1088];
            rng.read(&mut seed);
            rng.read(&mut m);
            rng.read(&mut ct);

            let key = DecapsulationKey::<MlKem768>::from_seed(&seed).unwrap();
            let (secret, ciphertext) = encaps(key.public_key(), &m);
            assert_eq!(decapsulate(&key, ciphertext.as_ref()).unwrap(), secret);
            let rejected = decapsulate(&key, &ct).unwrap();

            acc.absorb(key.public_key().as_ref());
            acc.absorb(ciphertext.as_ref());
            acc.absorb(&secret);
            acc.absorb(&rejected);

            match i {
                10_000 => assert_eq!(
                    hash(&acc),
                    "8a518cc63da366322a8e7a818c7a0d63483cb3528d34a4cf42f35d5ad73f22fc"
                ),
                1_000_000 => assert_eq!(
                    hash(&acc),
                    "424bf8f0e8ae99b78d788a6e2e8e9cdaf9773fc0c08a6f433507cb559edfd0f0"
                ),
                _ => {}
            }
        }
        if slow && let Some((_, passed)) = tier {
            std::fs::write(passed, []).unwrap();
        }
        if !slow {
            crate::test::skipped(
                "the million-case run, without SLOW_TESTS or after it passed on this tier",
            );
        }
    }

    // BoringSSL's key generation, encapsulation, and decapsulation vectors,
    // NIST's among them, for ML-KEM-768 and ML-KEM-1024.
    #[test]
    fn boringssl() {
        use crate::test::file_test::tests;

        fn check<A: Params>() {
            let file =
                |name: &str| format!("boringssl/crypto/mlkem/mlkem{}_{name}.txt", size::<A>());

            for test in tests(&file("keygen_tests")) {
                let key = keygen::<A>(&test.bytes("seed"));
                let public = key.encapsulation_key().as_bytes().clone();
                assert_eq!(public.as_ref(), test.bytes("public_key"), "{test}");
                let private = low::ct::into_public(key.as_bytes());
                assert_eq!(private.as_ref(), test.bytes("private_key"), "{test}");
            }

            for test in tests(&file("nist_keygen_tests")) {
                let key = keygen::<A>(&[test.bytes("d"), test.bytes("z")].concat());
                let public = key.encapsulation_key().as_bytes().clone();
                assert_eq!(public.as_ref(), test.bytes("ek"), "{test}");
                let private = low::ct::into_public(key.as_bytes());
                assert_eq!(private.as_ref(), test.bytes("dk"), "{test}");
            }

            for test in tests(&file("encap_tests")) {
                let key = EncapsulationKey::<A>::new(&test.bytes("public_key"));
                match test.str("result") {
                    "pass" => {
                        let (secret, ciphertext) = encaps(&key.unwrap(), &test.bytes("entropy"));
                        assert_eq!(ciphertext.as_ref(), test.bytes("ciphertext"), "{test}");
                        assert_eq!(secret, test.bytes("shared_secret"), "{test}");
                    }
                    _ => assert!(matches!(key, Err(Error::KeyRejected(_))), "{test}"),
                }
            }

            // A malformed key is refused as it loads, rather than failing its
            // decapsulation.
            for test in tests(&file("decap_tests")) {
                let Some(key) = expanded::<A>(&test.bytes("private_key")) else {
                    assert_eq!(test.str("result"), "fail", "{test}");
                    continue;
                };
                let result = decapsulate(&key, &test.bytes("ciphertext"));
                match test.str("result") {
                    "pass" => assert_eq!(result, Ok(test.bytes("shared_secret")), "{test}"),
                    _ => assert_eq!(result, Err(Error::WrongLength), "{test}"),
                }
            }

            for test in tests(&file("nist_decap_tests")) {
                let key = expanded::<A>(&test.bytes("dk")).unwrap();
                let secret = decapsulate(&key, &test.bytes("c")).unwrap();
                assert_eq!(secret, test.bytes("k"), "{test}");
            }
        }
        check::<MlKem768>();
        check::<MlKem1024>();
    }

    // BoringSSL's EVP tests: rind has the raw encodings, not the SPKI or
    // PKCS#8 ones, so of the keys it takes the seeds.
    #[test]
    fn boringssl_evp() {
        use crate::test::file_test::tests;

        fn check<A: Params>() {
            let mut keys = std::collections::HashMap::new();
            for test in tests("boringssl/crypto/evp/test/mlkem_tests.txt") {
                if test.get("Algorithm").is_some_and(|alg| alg != A::NAME) {
                    continue;
                }
                if let Some(name) = test.get("Key") {
                    if test.get("Error").is_some() {
                        continue;
                    }
                    let seed = match test.get("PrivateSeed") {
                        Some(_) => test.bytes("PrivateSeed"),
                        // A seed-only PKCS#8 key ends in its 64-byte seed.
                        None => test.bytes("PKCS8")[22..].to_vec(),
                    };
                    let key = DecapsulationKey::<A>::from_seed(&seed).unwrap();
                    if test.get("RawPublic").is_some() {
                        assert_eq!(key.public_key().as_ref(), test.bytes("RawPublic"), "{test}");
                    }
                    keys.insert(name.to_string(), key);
                } else if let Some(name) = test.get("Decapsulate") {
                    // Each key's tests follow its own `Key` line.
                    let Some(key) = keys.get(name.trim_end_matches("/Private")) else {
                        continue;
                    };
                    let result = decapsulate(key, &test.bytes("Input"));
                    match test.get("DecapsulateFail") {
                        Some(_) => assert_eq!(result, Err(Error::WrongLength), "{test}"),
                        None => assert_eq!(result, Ok(test.bytes("Output")), "{test}"),
                    }
                } else if let Some(name) = test.get("Encapsulate") {
                    let Some(key) = keys.get(name) else {
                        continue;
                    };
                    let ek = key.public_key();
                    if test.get("Entropy").is_none() {
                        let (ciphertext, secret) = ek.encapsulate().unwrap();
                        let decapsulated = key.decapsulate(&ciphertext);
                        assert_eq!(secret_bytes(&decapsulated), secret_bytes(&secret), "{test}");
                        continue;
                    }
                    let (secret, ciphertext) = encaps(ek, &test.bytes("Entropy"));
                    assert_eq!(ciphertext.as_ref(), test.bytes("Ciphertext"), "{test}");
                    assert_eq!(secret, test.bytes("Secret"), "{test}");
                } else if let Some(name) = test.get("EncapsulateDecapsulate") {
                    let Some(key) = keys.get(name.trim_end_matches("/Private")) else {
                        continue;
                    };
                    let (ciphertext, secret) = key.public_key().encapsulate().unwrap();
                    let decapsulated = key.decapsulate(&ciphertext);
                    assert_eq!(secret_bytes(&decapsulated), secret_bytes(&secret), "{test}");
                } else {
                    panic!("{test}: unexpected test");
                }
            }
            assert!(!keys.is_empty(), "{}", A::NAME);
        }
        check::<MlKem768>();
        check::<MlKem1024>();
    }

    // draft-connolly-cfrg-xwing-kem's Appendix C, as its repository holds it.
    #[derive(Deserialize)]
    struct XWingVector {
        #[serde(with = "hex::serde")]
        seed: Vec<u8>,
        #[serde(with = "hex::serde")]
        sk: Vec<u8>,
        #[serde(with = "hex::serde")]
        pk: Vec<u8>,
        #[serde(with = "hex::serde")]
        eseed: Vec<u8>,
        #[serde(with = "hex::serde")]
        ct: Vec<u8>,
        #[serde(with = "hex::serde")]
        ss: Vec<u8>,
    }

    // The KEM fields in draft-ietf-hpke-pq's Appendix A.
    // `skRm` is the derived seed and `ikmE` is the encapsulation randomness.
    #[derive(Deserialize)]
    struct HpkePqVector {
        kem_id: u16,
        #[serde(rename = "ikmE", with = "hex::serde")]
        ikm_e: Vec<u8>,
        #[serde(rename = "skRm", with = "hex::serde")]
        sk_rm: Vec<u8>,
        #[serde(rename = "pkRm", with = "hex::serde")]
        pk_rm: Vec<u8>,
        #[serde(with = "hex::serde")]
        enc: Vec<u8>,
        #[serde(with = "hex::serde")]
        shared_secret: Vec<u8>,
    }

    /// The draft's `EncapsulateDerand` of `eseed` to `key`: its secret and
    /// ciphertext.
    fn xwing_encaps(key: &EncapsulationKey<XWing>, eseed: &[u8]) -> (Vec<u8>, Ciphertext<XWing>) {
        // A copy, since encapsulation marks its randomness secret in place.
        let (ciphertext, secret) = key.encapsulate_with(&eseed.try_into().unwrap());
        (secret_bytes(&secret), ciphertext)
    }

    /// The bytes of the seed `key` exports.
    fn seed_bytes<A: Algorithm>(key: &DecapsulationKey<A>) -> Vec<u8> {
        let mut bytes = key.to_seed().unwrap().as_ref().to_vec();
        low::ct::public_slice(&mut bytes);
        bytes
    }

    fn thirdparty(path: &str) -> std::fs::File {
        let path = format!(
            "{}/../thirdparty/vectors/{path}",
            env!("CARGO_MANIFEST_DIR")
        );
        std::fs::File::open(&path).unwrap_or_else(|_| panic!("cannot open {path}"))
    }

    // The draft's three vectors: key generation from the seed, then
    // encapsulation of the `eseed`, then decapsulation of its ciphertext.
    #[test]
    fn xwing_draft_vectors() {
        let vectors: Vec<XWingVector> =
            serde_json::from_reader(thirdparty("xwing/spec/test-vectors.json")).unwrap();
        assert_eq!(vectors.len(), 3);
        for (i, v) in vectors.iter().enumerate() {
            assert_eq!(v.seed, v.sk, "{i}");
            let key = DecapsulationKey::<XWing>::from_seed(&v.sk).unwrap();
            assert_eq!(key.public_key().as_ref(), v.pk, "{i}");
            assert_eq!(seed_bytes(&key), v.seed, "{i}");

            let ek = EncapsulationKey::<XWing>::new(&v.pk).unwrap();
            let (secret, ciphertext) = xwing_encaps(&ek, &v.eseed);
            assert_eq!(ciphertext.as_ref(), v.ct, "{i}");
            assert_eq!(secret, v.ss, "{i}");
            assert_eq!(decapsulate(&key, &v.ct).unwrap(), v.ss, "{i}");
        }
    }

    #[test]
    fn hpke_pq_kem_vectors() {
        fn check<A: Algorithm>(
            v: &HpkePqVector,
            encapsulate: impl FnOnce(&EncapsulationKey<A>, &[u8]) -> (Vec<u8>, Ciphertext<A>),
        ) {
            let key = DecapsulationKey::<A>::from_seed(&v.sk_rm).unwrap();
            assert_eq!(key.public_key().as_ref(), v.pk_rm);
            assert_eq!(seed_bytes(&key), v.sk_rm);

            let ek = EncapsulationKey::<A>::new(&v.pk_rm).unwrap();
            let (secret, ciphertext) = encapsulate(&ek, &v.ikm_e);
            assert_eq!(ciphertext.as_ref(), v.enc);
            assert_eq!(secret, v.shared_secret);
            assert_eq!(decapsulate(&key, &v.enc).unwrap(), v.shared_secret);
        }

        let file = std::io::BufReader::new(thirdparty("hpke-pq/test-vectors.json"));
        let mut ids = Vec::new();
        for vector in serde_json::Deserializer::from_reader(file).into_iter::<HpkePqVector>() {
            let v = vector.unwrap();
            match v.kem_id {
                0x0040 => check::<MlKem512>(&v, encaps),
                0x0041 => check::<MlKem768>(&v, encaps),
                0x0042 => check::<MlKem1024>(&v, encaps),
                0x0050 => check::<MlKem768P256>(&v, |key, randomness| {
                    let randomness = randomness.try_into().unwrap();
                    let (ciphertext, secret) = key.encapsulate_with(&randomness).unwrap();
                    (secret_bytes(&secret), ciphertext)
                }),
                0x0051 => check::<MlKem1024P384>(&v, |key, randomness| {
                    let randomness = randomness.try_into().unwrap();
                    let (ciphertext, secret) = key.encapsulate_with(&randomness).unwrap();
                    (secret_bytes(&secret), ciphertext)
                }),
                0x647a => check::<XWing>(&v, xwing_encaps),
                id => panic!("unexpected KEM {id:#06x}"),
            }
            ids.push(v.kem_id);
        }
        ids.sort_unstable();
        assert_eq!(
            ids,
            [
                0x0040, 0x0041, 0x0042, 0x0042, 0x0050, 0x0050, 0x0051, 0x647a, 0x647a
            ]
        );
    }

    #[derive(Deserialize)]
    struct ConcreteHybridFile {
        mlkem768_p256: Vec<ConcreteHybridVector>,
        mlkem1024_p384: Vec<ConcreteHybridVector>,
    }

    #[derive(Deserialize)]
    struct ConcreteHybridVector {
        #[serde(with = "hex::serde")]
        seed: Vec<u8>,
        #[serde(with = "hex::serde")]
        randomness: Vec<u8>,
        #[serde(with = "hex::serde")]
        encapsulation_key: Vec<u8>,
        #[serde(with = "hex::serde")]
        decapsulation_key: Vec<u8>,
        #[serde(with = "hex::serde")]
        ciphertext: Vec<u8>,
        #[serde(with = "hex::serde")]
        shared_secret: Vec<u8>,
    }

    fn concrete_hybrid<A>(
        vectors: &[ConcreteHybridVector],
        encapsulate: impl Fn(&EncapsulationKey<A>, &[u8]) -> (Ciphertext<A>, SharedSecret<A>),
    ) where
        A: Algorithm,
    {
        assert_eq!(vectors.len(), 10);
        for (i, v) in vectors.iter().enumerate() {
            assert_eq!(v.seed, v.decapsulation_key, "{i}");
            let key = DecapsulationKey::<A>::from_seed(&v.seed).unwrap();
            assert_eq!(key.public_key().as_ref(), v.encapsulation_key, "{i}");
            assert_eq!(seed_bytes(&key), v.seed, "{i}");

            let ek = EncapsulationKey::<A>::new(&v.encapsulation_key).unwrap();
            let (ciphertext, secret) = encapsulate(&ek, &v.randomness);
            assert_eq!(ciphertext.as_ref(), v.ciphertext, "{i}");
            assert_eq!(secret_bytes(&secret), v.shared_secret, "{i}");
            assert_eq!(
                decapsulate(&key, &v.ciphertext).unwrap(),
                v.shared_secret,
                "{i}"
            );
        }
    }

    /// draft-irtf-cfrg-concrete-hybrid-kems's test vectors: key generation
    /// from the seed, encapsulation of `randomness`, and decapsulation.
    #[test]
    fn concrete_hybrid_draft_vectors() {
        let file: ConcreteHybridFile =
            serde_json::from_reader(thirdparty("concrete-hybrid-kems/test-vectors.json")).unwrap();
        concrete_hybrid::<MlKem768P256>(&file.mlkem768_p256, |key, randomness| {
            let randomness = randomness.try_into().unwrap();
            key.encapsulate_with(&randomness).unwrap()
        });
        concrete_hybrid::<MlKem1024P384>(&file.mlkem1024_p384, |key, randomness| {
            let randomness = randomness.try_into().unwrap();
            key.encapsulate_with(&randomness).unwrap()
        });
    }

    /// A point that is the right length but not on the curve is refused, as
    /// is a ciphertext whose traditional half is not.
    #[test]
    fn hybrid_refuses_off_curve_points() {
        fn check<A: Algorithm>(element: usize) {
            let key = DecapsulationKey::<A>::generate().unwrap();
            let mut pk = key.public_key().as_ref().to_vec();
            let point = pk.len() - element;
            pk[point] ^= 0x01;
            assert!(matches!(
                EncapsulationKey::<A>::new(&pk),
                Err(Error::KeyRejected(_))
            ));
            let (ciphertext, _) = key.public_key().encapsulate().unwrap();
            let mut ct = ciphertext.as_ref().to_vec();
            let point = ct.len() - element;
            ct[point] ^= 0x01;
            assert!(matches!(
                Ciphertext::<A>::new(&ct),
                Err(Error::KeyRejected(_))
            ));
        }
        check::<MlKem768P256>(65);
        check::<MlKem1024P384>(97);
    }

    /// Under `admin/ctgrind`, memcheck fails this if key generation,
    /// encapsulation, or decapsulation branches on or indexes by the seed
    /// or a secret derived from it.
    #[test]
    fn hybrid_stays_secret() {
        fn check<A: Algorithm>() {
            let key = DecapsulationKey::<A>::generate().unwrap();
            let (ciphertext, secret) = key.public_key().encapsulate().unwrap();
            let decapsulated = key.decapsulate(&ciphertext);
            let loaded = DecapsulationKey::<A>::from_seed(key.to_seed().unwrap().as_ref()).unwrap();
            let again = loaded.decapsulate(&ciphertext);
            let mut bytes = ciphertext.as_ref().to_vec();
            bytes[0] ^= 1;
            let rejected = key.decapsulate(&Ciphertext::new(&bytes).unwrap());
            assert_eq!(secret_bytes(&decapsulated), secret_bytes(&secret));
            assert_eq!(secret_bytes(&again), secret_bytes(&secret));
            assert_ne!(secret_bytes(&rejected), secret_bytes(&secret));
        }
        check::<MlKem768P256>();
        check::<MlKem1024P384>();
    }

    /// The hybrids against RustCrypto's ML-KEM, P-256, and P-384, composed
    /// as the CFRG draft specifies. aws-lc-rs has neither KEM. Each side is
    /// given the same seed and encapsulation randomness.
    #[cfg(not(any(miri, target_family = "wasm")))]
    #[test]
    fn hybrid_matches_rustcrypto() {
        use ml_kem::kem::{Decapsulate, KeyExport};
        use ml_kem::{B32, MlKem768, MlKem1024};
        use p256::elliptic_curve::sec1::ToSec1Point;
        use sha3::{Digest, Sha3_256};
        use shake::{ExtendableOutput, Update, XofReader};

        fn declassify(bytes: &[u8]) -> Vec<u8> {
            let mut bytes = bytes.to_vec();
            low::ct::public_slice(&mut bytes);
            bytes
        }

        fn shake256(seed: &[u8], out: &mut [u8]) {
            let mut hasher = shake::Shake256::default();
            hasher.update(seed);
            hasher.finalize_xof().read(out);
        }

        fn combiner(ss_pq: &[u8], ss_t: &[u8], ct_t: &[u8], ek_t: &[u8], label: &[u8]) -> [u8; 32] {
            let mut hasher = Sha3_256::new();
            Digest::update(&mut hasher, ss_pq);
            Digest::update(&mut hasher, ss_t);
            Digest::update(&mut hasher, ct_t);
            Digest::update(&mut hasher, ek_t);
            Digest::update(&mut hasher, label);
            hasher.finalize().into()
        }

        fn scalar(seed: &[u8], len: usize) -> Vec<u8> {
            for candidate in seed.chunks_exact(len) {
                let ok = if len == 32 {
                    p256::SecretKey::from_slice(candidate).is_ok()
                } else {
                    p384::SecretKey::from_slice(candidate).is_ok()
                };
                if ok {
                    return candidate.to_vec();
                }
            }
            panic!("RandomScalar rejected every candidate");
        }

        fn public_point(scalar_bytes: &[u8]) -> Vec<u8> {
            if scalar_bytes.len() == 32 {
                p256::SecretKey::from_slice(scalar_bytes)
                    .unwrap()
                    .public_key()
                    .to_sec1_point(false)
                    .as_bytes()
                    .to_vec()
            } else {
                p384::SecretKey::from_slice(scalar_bytes)
                    .unwrap()
                    .public_key()
                    .to_sec1_point(false)
                    .as_bytes()
                    .to_vec()
            }
        }

        fn dh(scalar_bytes: &[u8], peer: &[u8]) -> Vec<u8> {
            if scalar_bytes.len() == 32 {
                let secret = p256::SecretKey::from_slice(scalar_bytes).unwrap();
                let peer = p256::PublicKey::from_sec1_bytes(peer).unwrap();
                p256::ecdh::diffie_hellman(secret.to_nonzero_scalar(), peer.as_affine())
                    .raw_secret_bytes()
                    .as_slice()
                    .to_vec()
            } else {
                let secret = p384::SecretKey::from_slice(scalar_bytes).unwrap();
                let peer = p384::PublicKey::from_sec1_bytes(peer).unwrap();
                p384::ecdh::diffie_hellman(secret.to_nonzero_scalar(), peer.as_affine())
                    .raw_secret_bytes()
                    .as_slice()
                    .to_vec()
            }
        }

        fn p256(seed: &[u8; 32], randomness: &[u8; 160]) {
            let ours = DecapsulationKey::<MlKem768P256>::from_seed(seed).unwrap();
            let mut expanded = [0u8; 192];
            shake256(seed, &mut expanded);
            let dk =
                ml_kem::DecapsulationKey::<MlKem768>::from_seed(expanded[..64].try_into().unwrap());
            let ek_pq = KeyExport::to_bytes(dk.encapsulation_key());
            let sk = scalar(&expanded[64..], 32);
            let ek_t = public_point(&sk);
            let mut ek = ek_pq.as_slice().to_vec();
            ek.extend_from_slice(&ek_t);
            assert_eq!(ours.public_key().as_ref(), ek);

            let message = B32::try_from(&randomness[..32]).unwrap();
            let (ct_pq, ss_pq) = dk.encapsulation_key().encapsulate_deterministic(&message);
            let esk = scalar(&randomness[32..], 32);
            let ct_t = public_point(&esk);
            let ss_t = dh(&esk, &ek_t);
            let mut ct = ct_pq.as_slice().to_vec();
            ct.extend_from_slice(&ct_t);
            let ss = combiner(ss_pq.as_slice(), &ss_t, &ct_t, &ek_t, b"MLKEM768-P256");

            let (ct_ours, ss_ours) = EncapsulationKey::<MlKem768P256>::new(&ek)
                .unwrap()
                .encapsulate_with(randomness)
                .unwrap();
            assert_eq!(ct_ours.as_ref(), ct.as_slice());
            assert_eq!(declassify(ss_ours.as_ref()), ss);

            let ss_dec = declassify(ours.decapsulate(&Ciphertext::new(&ct).unwrap()).as_ref());
            assert_eq!(ss.as_slice(), ss_dec.as_slice());
            let ct_m = ml_kem::Ciphertext::<MlKem768>::try_from(&ct_ours.as_ref()[..1088]).unwrap();
            let ss_pq = Decapsulate::decapsulate(&dk, &ct_m);
            let ss_t = dh(&sk, &ct_ours.as_ref()[1088..]);
            let ss = combiner(
                ss_pq.as_slice(),
                &ss_t,
                &ct_ours.as_ref()[1088..],
                &ek_t,
                b"MLKEM768-P256",
            );
            assert_eq!(ss.as_slice(), ss_dec.as_slice());
        }

        fn p384(seed: &[u8; 32], randomness: &[u8; 80]) {
            let ours = DecapsulationKey::<MlKem1024P384>::from_seed(seed).unwrap();
            let mut expanded = [0u8; 112];
            shake256(seed, &mut expanded);
            let dk = ml_kem::DecapsulationKey::<MlKem1024>::from_seed(
                expanded[..64].try_into().unwrap(),
            );
            let ek_pq = KeyExport::to_bytes(dk.encapsulation_key());
            let sk = scalar(&expanded[64..], 48);
            let ek_t = public_point(&sk);
            let mut ek = ek_pq.as_slice().to_vec();
            ek.extend_from_slice(&ek_t);
            assert_eq!(ours.public_key().as_ref(), ek);

            let message = B32::try_from(&randomness[..32]).unwrap();
            let (ct_pq, ss_pq) = dk.encapsulation_key().encapsulate_deterministic(&message);
            let esk = scalar(&randomness[32..], 48);
            let ct_t = public_point(&esk);
            let ss_t = dh(&esk, &ek_t);
            let mut ct = ct_pq.as_slice().to_vec();
            ct.extend_from_slice(&ct_t);
            let ss = combiner(ss_pq.as_slice(), &ss_t, &ct_t, &ek_t, b"MLKEM1024-P384");

            let (ct_ours, ss_ours) = EncapsulationKey::<MlKem1024P384>::new(&ek)
                .unwrap()
                .encapsulate_with(randomness)
                .unwrap();
            assert_eq!(ct_ours.as_ref(), ct.as_slice());
            assert_eq!(declassify(ss_ours.as_ref()), ss);

            let ss_dec = declassify(ours.decapsulate(&Ciphertext::new(&ct).unwrap()).as_ref());
            assert_eq!(ss.as_slice(), ss_dec.as_slice());
            let ct_m =
                ml_kem::Ciphertext::<MlKem1024>::try_from(&ct_ours.as_ref()[..1568]).unwrap();
            let ss_pq = Decapsulate::decapsulate(&dk, &ct_m);
            let ss_t = dh(&sk, &ct_ours.as_ref()[1568..]);
            let ss = combiner(
                ss_pq.as_slice(),
                &ss_t,
                &ct_ours.as_ref()[1568..],
                &ek_t,
                b"MLKEM1024-P384",
            );
            assert_eq!(ss.as_slice(), ss_dec.as_slice());
        }

        for i in 1..=4u8 {
            let mut seed = [0u8; 32];
            seed[0] = i;
            let mut randomness = [0u8; 160];
            shake256(&[i, 1], &mut randomness);
            p256(&seed, &randomness);
            let mut randomness = [0u8; 80];
            shake256(&[i, 2], &mut randomness);
            p384(&seed, &randomness);
        }
    }

    // What X-Wing refuses: a key, ciphertext, or seed of the wrong length,
    // and an ML-KEM key that fails FIPS 203's modulus check. The X25519 half
    // of a key is any 32 bytes.
    #[test]
    fn xwing_refuses_malformed() {
        let key = DecapsulationKey::<XWing>::from_seed(&[7; 32]).unwrap();
        let pk = key.public_key().as_ref().to_vec();
        let (ciphertext, _) = key.public_key().encapsulate().unwrap();

        for len in [0, 31, 1184, 1215, 1217, 1248] {
            let mut bytes = pk.clone();
            bytes.resize(len, 0);
            assert_eq!(
                EncapsulationKey::<XWing>::new(&bytes).err(),
                Some(KeyFormatError::WrongLength.into()),
                "{len}"
            );
        }
        let mut bytes = pk.clone();
        bytes[..2].copy_from_slice(&[0xff, 0x0f]);
        assert_eq!(
            EncapsulationKey::<XWing>::new(&bytes).err(),
            Some(KeyFormatError::MlKemModulus.into())
        );
        let mut bytes = pk.clone();
        bytes[1184..].fill(0xff);
        assert!(EncapsulationKey::<XWing>::new(&bytes).is_ok());

        for len in [0, 1088, 1119, 1121] {
            let mut bytes = ciphertext.as_ref().to_vec();
            bytes.resize(len, 0);
            assert_eq!(
                Ciphertext::<XWing>::new(&bytes).err(),
                Some(Error::WrongLength)
            );
        }
        for len in [0, 31, 33, 64] {
            assert_eq!(
                DecapsulationKey::<XWing>::from_seed(&vec![7; len]).err(),
                Some(KeyFormatError::WrongLength.into()),
                "{len}"
            );
        }
    }

    // A ciphertext whose X25519 share has a small order gives the zero X25519
    // secret, which the draft's combiner takes as it is: decapsulation cannot
    // fail, and the secret still binds the ciphertext and both public keys.
    #[test]
    fn xwing_decapsulates_small_order_shares() {
        let key = DecapsulationKey::<XWing>::from_seed(&[9; 32]).unwrap();
        let (ciphertext, secret) = key.public_key().encapsulate().unwrap();
        let secret = secret_bytes(&secret);
        let mut tampered = ciphertext.as_ref().to_vec();
        tampered[1088..].fill(0);
        let rejected = decapsulate(&key, &tampered).unwrap();
        assert_ne!(rejected, secret);
        assert_eq!(decapsulate(&key, &tampered).unwrap(), rejected);
        // u = 1, another small-order point, also gives the zero X25519 secret.
        tampered[1088] = 1;
        assert_ne!(decapsulate(&key, &tampered).unwrap(), rejected);

        // Encapsulating to a key with a zero X25519 half works too.
        let mut zero_half = key.public_key().as_ref().to_vec();
        zero_half[1184..].fill(0);
        let ek = EncapsulationKey::<XWing>::new(&zero_half).unwrap();
        let (ciphertext, secret) = ek.encapsulate().unwrap();
        assert_eq!(ciphertext.as_ref().len(), 1120);
        assert_eq!(secret_bytes(&secret).len(), 32);
    }

    // Under `admin/ctgrind`, memcheck fails this if X-Wing's key generation,
    // seed export and load, encapsulation, or decapsulation (with a ciphertext
    // it accepts and one it rejects) branches on or indexes by the seed or a
    // secret derived from it. Nothing secret is compared until the end.
    #[test]
    fn xwing_stays_secret() {
        let key = DecapsulationKey::<XWing>::generate().unwrap();
        let (ciphertext, secret) = key.public_key().encapsulate().unwrap();
        let decapsulated = key.decapsulate(&ciphertext);

        let seed = key.to_seed().unwrap();
        let loaded = DecapsulationKey::<XWing>::from_seed(seed.as_ref()).unwrap();
        let again = loaded.decapsulate(&ciphertext);

        let mut bytes = ciphertext.as_ref().to_vec();
        bytes[0] ^= 1;
        let rejected = key.decapsulate(&Ciphertext::new(&bytes).unwrap());
        let mut bytes = ciphertext.as_ref().to_vec();
        bytes[1100] ^= 1;
        let altered = key.decapsulate(&Ciphertext::new(&bytes).unwrap());

        let secret = secret_bytes(&secret);
        assert_eq!(secret_bytes(&decapsulated), secret);
        assert_eq!(secret_bytes(&again), secret);
        assert_ne!(secret_bytes(&rejected), secret);
        assert_ne!(secret_bytes(&altered), secret);
        assert_eq!(loaded.public_key().as_ref(), key.public_key().as_ref());
        assert_eq!(seed_bytes(&loaded), seed_bytes(&key));
    }

    // X-Wing against the two other Rust implementations of the draft that
    // carry its combiner: libcrux-kem and RustCrypto's x-wing (aws-lc-rs has
    // none). Both are fed our seeds and our `eseed`s, and what each makes of
    // them is compared byte for byte, in both directions.
    #[cfg(not(any(miri, target_family = "wasm")))]
    mod xwing_crosscheck {
        use libcrux_kem::Algorithm as LibcruxAlgorithm;
        use x_wing::{Decapsulate, Decapsulator, KeyExport, TryDecapsulate};

        use super::*;

        const ROUNDS: usize = 24;

        fn random_bytes<const N: usize>() -> [u8; N] {
            let mut bytes = [0; N];
            for chunk in bytes.chunks_mut(32) {
                let seed = DecapsulationKey::<XWing>::generate()
                    .unwrap()
                    .to_seed()
                    .unwrap();
                chunk.copy_from_slice(&seed.as_ref()[..chunk.len()]);
            }
            low::ct::public_slice(&mut bytes);
            bytes
        }

        fn rustcrypto_ciphertext(bytes: &[u8]) -> x_wing::Ciphertext {
            bytes.try_into().unwrap()
        }

        // Keys, ciphertexts, and secrets from our seed and `eseed` equal
        // libcrux-kem's and x-wing's, and each decapsulates the others'.
        #[test]
        fn xwing_matches_libcrux_and_rustcrypto() {
            for _ in 0..ROUNDS {
                let seed = random_bytes::<32>();
                let eseed = random_bytes::<64>();

                let ours = DecapsulationKey::<XWing>::from_seed(&seed).unwrap();
                let (libcrux_sk, libcrux_pk) =
                    libcrux_kem::key_gen_derand(LibcruxAlgorithm::XWingKemDraft06, &seed).unwrap();
                let rustcrypto = x_wing::DecapsulationKey::from(seed);
                let rustcrypto_pk = rustcrypto.encapsulation_key();

                let pk = ours.public_key().as_ref().to_vec();
                assert_eq!(pk, libcrux_pk.encode());
                assert_eq!(pk, rustcrypto_pk.to_bytes().as_slice());
                assert_eq!(libcrux_sk.encode(), seed);
                assert_eq!(rustcrypto.as_bytes(), &seed);

                let (secret, ciphertext) = xwing_encaps(ours.public_key(), &eseed);
                let (libcrux_ss, libcrux_ct) = libcrux_pk.encapsulate_derand(&eseed).unwrap();
                let (rustcrypto_ct, rustcrypto_ss) =
                    rustcrypto_pk.encapsulate_deterministic(&(&eseed[..]).try_into().unwrap());
                assert_eq!(ciphertext.as_ref(), libcrux_ct.encode());
                assert_eq!(ciphertext.as_ref(), rustcrypto_ct.as_slice());
                assert_eq!(secret, libcrux_ss.encode());
                assert_eq!(secret, rustcrypto_ss.as_slice());

                let theirs =
                    libcrux_kem::Ct::decode(LibcruxAlgorithm::XWingKemDraft06, ciphertext.as_ref())
                        .unwrap();
                assert_eq!(theirs.decapsulate(&libcrux_sk).unwrap().encode(), secret);
                assert_eq!(
                    rustcrypto
                        .decapsulate(&rustcrypto_ciphertext(ciphertext.as_ref()))
                        .as_slice(),
                    secret
                );
                assert_eq!(decapsulate(&ours, ciphertext.as_ref()).unwrap(), secret);
            }
        }

        // The public API in both directions: what libcrux-kem and x-wing
        // encapsulate to our key we decapsulate, and what we encapsulate to
        // their keys they decapsulate.
        #[test]
        fn xwing_interoperates() {
            for _ in 0..ROUNDS {
                let ours = DecapsulationKey::<XWing>::generate().unwrap();
                let seed = seed_bytes(&ours);
                let pk = ours.public_key().as_ref().to_vec();

                // Theirs to ours.
                let libcrux_pk =
                    libcrux_kem::PublicKey::decode(LibcruxAlgorithm::XWingKemDraft06, &pk).unwrap();
                let (ss, ct) = libcrux_pk
                    .encapsulate_derand(&random_bytes::<64>())
                    .unwrap();
                assert_eq!(decapsulate(&ours, &ct.encode()).unwrap(), ss.encode());
                let rustcrypto_pk = x_wing::EncapsulationKey::try_from(&pk[..]).unwrap();
                let (ct, ss) =
                    rustcrypto_pk.encapsulate_deterministic(&random_bytes::<64>().into());
                assert_eq!(decapsulate(&ours, ct.as_slice()).unwrap(), ss.as_slice());

                // Ours to theirs.
                let (ciphertext, secret) = ours.public_key().encapsulate().unwrap();
                let secret = secret_bytes(&secret);
                let (libcrux_sk, _) =
                    libcrux_kem::key_gen_derand(LibcruxAlgorithm::XWingKemDraft06, &seed).unwrap();
                let theirs =
                    libcrux_kem::Ct::decode(LibcruxAlgorithm::XWingKemDraft06, ciphertext.as_ref())
                        .unwrap();
                assert_eq!(theirs.decapsulate(&libcrux_sk).unwrap().encode(), secret);
                let rustcrypto =
                    x_wing::DecapsulationKey::from(<[u8; 32]>::try_from(&seed[..]).unwrap());
                assert_eq!(
                    rustcrypto
                        .decapsulate(&rustcrypto_ciphertext(ciphertext.as_ref()))
                        .as_slice(),
                    secret
                );
            }
        }

        // A ciphertext with one byte altered in its ML-KEM or X25519 part
        // decapsulates to the same secret in all three: the implicit
        // rejection of FIPS 203 for the first, the changed X25519 point for
        // the second.
        #[test]
        fn xwing_matches_on_altered_ciphertexts() {
            for i in 0..ROUNDS {
                let ours = DecapsulationKey::<XWing>::generate().unwrap();
                let seed = seed_bytes(&ours);
                let (ciphertext, _) = ours.public_key().encapsulate().unwrap();
                let (libcrux_sk, _) =
                    libcrux_kem::key_gen_derand(LibcruxAlgorithm::XWingKemDraft06, &seed).unwrap();
                let rustcrypto =
                    x_wing::DecapsulationKey::from(<[u8; 32]>::try_from(&seed[..]).unwrap());

                let mut bytes = ciphertext.as_ref().to_vec();
                // Both ends of each part, and the middle of the first.
                let at = [0, 1, 500, 1087, 1088, 1100, 1118, 1119][i % 8];
                bytes[at] ^= 1 << (i % 8);

                let secret = decapsulate(&ours, &bytes).unwrap();
                let theirs =
                    libcrux_kem::Ct::decode(LibcruxAlgorithm::XWingKemDraft06, &bytes).unwrap();
                assert_eq!(
                    theirs.decapsulate(&libcrux_sk).unwrap().encode(),
                    secret,
                    "{at}"
                );
                assert_eq!(
                    rustcrypto
                        .decapsulate(&rustcrypto_ciphertext(&bytes))
                        .as_slice(),
                    secret,
                    "{at}"
                );
            }
        }

        // A key whose ML-KEM half fails the modulus check is refused by all
        // three; one with any X25519 half (here, zero) is taken by all three,
        // and encapsulating to it agrees with x-wing's.
        #[test]
        fn xwing_matches_on_malformed_keys() {
            let key = DecapsulationKey::<XWing>::generate().unwrap();
            let pk = key.public_key().as_ref().to_vec();

            let mut bad = pk.clone();
            bad[..2].copy_from_slice(&[0xff, 0x0f]);
            assert!(EncapsulationKey::<XWing>::new(&bad).is_err());
            assert!(
                libcrux_kem::PublicKey::decode(LibcruxAlgorithm::XWingKemDraft06, &bad).is_err()
            );
            assert!(x_wing::EncapsulationKey::try_from(&bad[..]).is_err());

            let mut zero = pk.clone();
            zero[1184..].fill(0);
            assert!(EncapsulationKey::<XWing>::new(&zero).is_ok());
            assert!(
                libcrux_kem::PublicKey::decode(LibcruxAlgorithm::XWingKemDraft06, &zero).is_ok()
            );
            assert!(x_wing::EncapsulationKey::try_from(&zero[..]).is_ok());
            // Encapsulating to it gives x-wing's ciphertext and secret, the
            // latter from the zero X25519 secret.
            let eseed = random_bytes::<64>();
            let (secret, ciphertext) =
                xwing_encaps(&EncapsulationKey::<XWing>::new(&zero).unwrap(), &eseed);
            let (theirs_ct, theirs_ss) = x_wing::EncapsulationKey::try_from(&zero[..])
                .unwrap()
                .encapsulate_deterministic(&eseed.into());
            assert_eq!(ciphertext.as_ref(), theirs_ct.as_slice());
            assert_eq!(secret, theirs_ss.as_slice());

            for len in [0, 1215, 1217] {
                let mut wrong = pk.clone();
                wrong.resize(len, 0);
                assert!(EncapsulationKey::<XWing>::new(&wrong).is_err());
                assert!(
                    libcrux_kem::PublicKey::decode(LibcruxAlgorithm::XWingKemDraft06, &wrong)
                        .is_err()
                );
                assert!(x_wing::EncapsulationKey::try_from(&wrong[..]).is_err());
            }
        }

        // The draft leaves a ciphertext whose X25519 share gives the zero
        // secret open. We follow its text as x-wing's plain key does: the
        // secret is derived with the zero. libcrux-kem and x-wing's
        // `RejectNonContrib` key refuse it instead.
        #[test]
        fn xwing_non_contributory_shares() {
            let ours = DecapsulationKey::<XWing>::generate().unwrap();
            let seed = seed_bytes(&ours);
            let (ciphertext, _) = ours.public_key().encapsulate().unwrap();
            let mut bytes = ciphertext.as_ref().to_vec();
            bytes[1088..].fill(0);

            let plain = x_wing::DecapsulationKey::from(<[u8; 32]>::try_from(&seed[..]).unwrap());
            assert_eq!(
                decapsulate(&ours, &bytes).unwrap(),
                plain.decapsulate(&rustcrypto_ciphertext(&bytes)).as_slice()
            );

            let strict = x_wing::DecapsulationKeyRejectNonContrib::from(
                <[u8; 32]>::try_from(&seed[..]).unwrap(),
            );
            assert!(
                strict
                    .try_decapsulate(&rustcrypto_ciphertext(&bytes))
                    .is_err()
            );
            let (libcrux_sk, _) =
                libcrux_kem::key_gen_derand(LibcruxAlgorithm::XWingKemDraft06, &seed).unwrap();
            let theirs =
                libcrux_kem::Ct::decode(LibcruxAlgorithm::XWingKemDraft06, &bytes).unwrap();
            assert!(theirs.decapsulate(&libcrux_sk).is_err());
        }
    }

    // Exporting our decapsulation key needs crate access, so this
    // differential test lives here rather than in `tests/crosschecks_pq.rs`.
    #[cfg(not(any(miri, target_family = "wasm")))]
    mod crosscheck {
        use aws_lc_rs::kem::{self, AlgorithmId, ML_KEM_512, ML_KEM_768, ML_KEM_1024};
        use proptest::prelude::*;
        use proptest::sample::Index;

        use super::*;

        fn algorithm<A: Params>() -> &'static kem::Algorithm<AlgorithmId> {
            match A::K {
                2 => &ML_KEM_512,
                3 => &ML_KEM_768,
                4 => &ML_KEM_1024,
                _ => unreachable!(),
            }
        }

        // We decapsulate what aws-lc-rs encapsulates to our key, and so
        // does aws-lc-rs holding our serialized key. With one byte of the
        // ciphertext altered, both give the same implicit-rejection secret.
        fn encapsulated_by_theirs<A: Params>(
            alter: Option<(Index, u8)>,
        ) -> Result<(), TestCaseError> {
            let ours = DecapsulationKey::<A>::generate().unwrap();
            let theirs = kem::DecapsulationKey::new(
                algorithm::<A>(),
                low::ct::into_public(ours.to_bytes()).as_ref(),
            )
            .unwrap();
            let (ciphertext, secret) =
                kem::EncapsulationKey::new(algorithm::<A>(), ours.public_key().as_ref())
                    .unwrap()
                    .encapsulate()
                    .unwrap();

            let mut ciphertext = ciphertext.as_ref().to_vec();
            if let Some((index, xor)) = alter {
                let index = index.index(ciphertext.len());
                ciphertext[index] ^= xor;
            }
            let theirs_secret = theirs
                .decapsulate(kem::Ciphertext::from(&ciphertext[..]))
                .unwrap();
            let ours_secret = decapsulate(&ours, &ciphertext).unwrap();
            prop_assert_eq!(&ours_secret[..], theirs_secret.as_ref());
            prop_assert_eq!(&ours_secret[..] == secret.as_ref(), alter.is_none());
            Ok(())
        }

        // aws-lc-rs's key, generated there and loaded here from its expanded
        // encoding, decapsulates what aws-lc-rs encapsulates to it as
        // aws-lc-rs does, and encodes back to the same bytes.
        fn loaded_from_theirs<A: Params>() -> Result<(), TestCaseError> {
            let theirs = kem::DecapsulationKey::generate(algorithm::<A>()).unwrap();
            let bytes = theirs.key_bytes().unwrap();
            let ours = DecapsulationKey::<A>::new(bytes.as_ref()).unwrap();
            prop_assert!(ours.to_seed().is_none());
            let encoded = low::ct::into_public(ours.to_bytes());
            prop_assert_eq!(encoded.as_ref(), bytes.as_ref());
            let public = theirs.encapsulation_key().unwrap();
            let public_bytes = public.key_bytes().unwrap();
            prop_assert_eq!(ours.public_key().as_ref(), public_bytes.as_ref());
            let (ciphertext, secret) = public.encapsulate().unwrap();
            prop_assert_eq!(
                &decapsulate(&ours, ciphertext.as_ref()).unwrap()[..],
                secret.as_ref()
            );
            Ok(())
        }

        /// RustCrypto's ML-KEM, which shares no code with any tier rind
        /// runs, from the same seed and message: the same keys, ciphertext,
        /// and secret, and the same implicit-rejection secret for a
        /// ciphertext with one byte altered.
        macro_rules! matches_rustcrypto {
            ($ours:ty, $theirs:ty, $seed:expr, $m:expr, $alter:expr) => {{
                use ml_kem::{Decapsulate, KeyExport};

                let (seed, m, (index, xor)): ([u8; 64], [u8; 32], (Index, u8)) =
                    ($seed, $m, $alter);
                let ours = DecapsulationKey::<$ours>::from_seed(&seed).unwrap();
                let ours_seed = ours.to_seed().unwrap();
                prop_assert_eq!(ours_seed.as_ref(), &seed[..]);
                let theirs = ml_kem::DecapsulationKey::<$theirs>::from_seed(seed.into());
                let theirs_public = theirs.encapsulation_key();
                prop_assert_eq!(ours.public_key().as_ref(), &theirs_public.to_bytes()[..]);

                let (secret, ciphertext) = encaps(ours.public_key(), &m);
                let (theirs_ciphertext, theirs_secret) =
                    theirs_public.encapsulate_deterministic(&m.into());
                prop_assert_eq!(ciphertext.as_ref(), &theirs_ciphertext[..]);
                prop_assert_eq!(&secret[..], &theirs_secret[..]);

                // Each decapsulates it to that secret, and an altered one to
                // the same implicit rejection.
                let ours_decapsulated = decapsulate(&ours, ciphertext.as_ref()).unwrap();
                prop_assert_eq!(&ours_decapsulated[..], &secret[..]);
                let theirs_decapsulated =
                    theirs.decapsulate(ciphertext.as_ref().try_into().unwrap());
                prop_assert_eq!(&theirs_decapsulated[..], &secret[..]);

                let mut altered = ciphertext.as_ref().to_vec();
                let index = index.index(altered.len());
                altered[index] ^= xor;
                let ours_rejected = decapsulate(&ours, &altered).unwrap();
                let theirs_rejected = theirs.decapsulate(altered.as_slice().try_into().unwrap());
                prop_assert_eq!(&ours_rejected[..], &theirs_rejected[..]);
                prop_assert_ne!(ours_rejected, secret);

                // The key reloaded from its expanded form does the same.
                let expanded =
                    DecapsulationKey::<$ours>::new(low::ct::into_public(ours.to_bytes()).as_ref())
                        .unwrap();
                prop_assert_eq!(
                    &decapsulate(&expanded, ciphertext.as_ref()).unwrap()[..],
                    &theirs_decapsulated[..]
                );
                prop_assert_eq!(
                    &decapsulate(&expanded, &altered).unwrap()[..],
                    &theirs_rejected[..]
                );
            }};
        }

        // Each case generates a key, which is slow under emulation.
        proptest! {
            #![proptest_config(ProptestConfig::with_cases(32))]

            #[test]
            fn matches_rustcrypto_512(seed in any::<[u8; 64]>(), m in any::<[u8; 32]>(), alter in (any::<Index>(), 1..=255u8)) {
                matches_rustcrypto!(MlKem512, ml_kem::MlKem512, seed, m, alter);
            }

            #[test]
            fn matches_rustcrypto_768(seed in any::<[u8; 64]>(), m in any::<[u8; 32]>(), alter in (any::<Index>(), 1..=255u8)) {
                matches_rustcrypto!(MlKem768, ml_kem::MlKem768, seed, m, alter);
            }

            #[test]
            fn matches_rustcrypto_1024(seed in any::<[u8; 64]>(), m in any::<[u8; 32]>(), alter in (any::<Index>(), 1..=255u8)) {
                matches_rustcrypto!(MlKem1024, ml_kem::MlKem1024, seed, m, alter);
            }

            #[test]
            fn loaded_from_theirs_512(_case in any::<u8>()) {
                loaded_from_theirs::<MlKem512>()?;
            }

            #[test]
            fn loaded_from_theirs_768(_case in any::<u8>()) {
                loaded_from_theirs::<MlKem768>()?;
            }

            #[test]
            fn loaded_from_theirs_1024(_case in any::<u8>()) {
                loaded_from_theirs::<MlKem1024>()?;
            }

            #[test]
            fn encapsulated_by_theirs_512(alter in prop::option::of((any::<Index>(), 1..=255u8))) {
                encapsulated_by_theirs::<MlKem512>(alter)?;
            }

            #[test]
            fn encapsulated_by_theirs_768(alter in prop::option::of((any::<Index>(), 1..=255u8))) {
                encapsulated_by_theirs::<MlKem768>(alter)?;
            }

            #[test]
            fn encapsulated_by_theirs_1024(alter in prop::option::of((any::<Index>(), 1..=255u8))) {
                encapsulated_by_theirs::<MlKem1024>(alter)?;
            }
        }
    }
}
