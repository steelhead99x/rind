// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;
use core::panic::{RefUnwindSafe, UnwindSafe};

use crate::Error;
use crate::error::KeyFormatError;
use crate::low;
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

mod sealed {
    pub trait Sealed {}
    impl<P: super::Params> Sealed for P {}
    impl Sealed for super::XWing {}
}

/// A key encapsulation algorithm: an ML-KEM parameter set, [`MlKem512`],
/// [`MlKem768`], or [`MlKem1024`], or [`XWing`], the hybrid of X25519 and
/// ML-KEM-768.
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
    fn from_seed(_: Internal, seed: &Self::Seed) -> Self::DecapKey;
    /// The key's encapsulation key, which may take what the key holds
    /// decoded, so that a key pair holds it once: `decapsulate` takes it
    /// back with the key.
    #[doc(hidden)]
    fn public_key(_: Internal, key: &mut Self::DecapKey) -> Self::EncapKey;
    #[doc(hidden)]
    fn decapsulate(
        _: Internal,
        key: &Self::DecapKey,
        public: &Self::EncapKey,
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
    fn parse_ciphertext(_: Internal, bytes: &[u8]) -> Option<Self::Ciphertext>;
    /// Wipes and frees what a key holds only decoded, so that its holder's
    /// drop can wipe the rest of its value.
    #[doc(hidden)]
    fn free_decoded(_: Internal, key: &mut Self::EncapKey);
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

    fn from_seed(_: Internal, seed: &Self::Seed) -> Self::DecapKey {
        mlkem::DecapKey::from_seed(seed)
    }

    fn public_key(_: Internal, key: &mut Self::DecapKey) -> Self::EncapKey {
        key.split_encapsulation_key()
    }

    fn decapsulate(
        _: Internal,
        key: &Self::DecapKey,
        public: &Self::EncapKey,
        ciphertext: &Self::Ciphertext,
    ) -> Self::SharedSecret {
        key.decaps_with(public, ciphertext)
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

    fn parse_ciphertext(_: Internal, bytes: &[u8]) -> Option<Self::Ciphertext> {
        mlkem::Ciphertext::from_slice(bytes)
    }

    fn free_decoded(_: Internal, key: &mut Self::EncapKey) {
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

    fn from_seed(_: Internal, seed: &Self::Seed) -> Self::DecapKey {
        xwing::DecapKey::from_seed(seed)
    }

    fn public_key(_: Internal, key: &mut Self::DecapKey) -> Self::EncapKey {
        key.encapsulation_key()
    }

    fn decapsulate(
        _: Internal,
        key: &Self::DecapKey,
        _: &Self::EncapKey,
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

    fn parse_ciphertext(_: Internal, bytes: &[u8]) -> Option<Self::Ciphertext> {
        xwing::Ciphertext::from_slice(bytes)
    }

    fn free_decoded(_: Internal, key: &mut Self::EncapKey) {
        key.free_decoded();
    }
}

/// A decapsulation key, which decapsulates any number of ciphertexts, and
/// its encapsulation key; wiped on drop.
pub struct DecapsulationKey<A: Algorithm> {
    key: A::DecapKey,
    public: EncapsulationKey<A>,
    seed: SeedSlot<A>,
}

/// The seed a key was generated or loaded from, if it was: `held` says
/// whether it was, so all zero bytes are still a seed.
struct SeedSlot<A: Algorithm> {
    bytes: A::Seed,
    /// Whether `bytes` holds a seed: a `u64` rather than a `bool` or a
    /// word, so the key has no padding (asserted below), even on 32-bit
    /// targets where a `u64` aligns to eight bytes.
    held: u64,
}

// SAFETY: every `Algorithm`'s `Seed` is a byte array, and `held` an integer.
low::zeroable!(unsafe impl<A: Algorithm> Zeroable for SeedSlot<A>);

impl<A: Algorithm> DecapsulationKey<A> {
    fn from_parts(mut key: A::DecapKey, seed: Option<A::Seed>) -> Self {
        Self {
            public: EncapsulationKey {
                key: A::public_key(Internal(()), &mut key),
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
    /// the draft's private key, as `GenerateKeyPairDerand` takes it.
    ///
    /// Fails with [`Error::KeyRejected`] for any other length.
    pub fn from_seed(seed: &[u8]) -> Result<Self, Error> {
        let seed = A::Seed::from_slice(seed).ok_or(KeyFormatError::WrongLength)?;
        Ok(Self::from_parts(
            A::from_seed(Internal(()), &seed),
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
        SharedSecret(A::decapsulate(
            Internal(()),
            &self.key,
            &self.public.key,
            &ciphertext.0,
        ))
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

impl<A: Algorithm> Drop for DecapsulationKey<A> {
    fn drop(&mut self) {
        low::zeroise_value(&mut self.seed);
    }
}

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

// SAFETY: bytes, a hash and its flag, and a decoded form that is `None` once freed.
low::zeroable!(unsafe impl<A: Algorithm> Zeroable for EncapsulationKey<A>);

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
    /// Fails with [`Error::KeyRejected`] for the wrong length, or if its
    /// ML-KEM key fails FIPS-203's modulus check.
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
    small!(MlKem512, MlKem768, MlKem1024, XWing);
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
    unpadded!(MlKem512, MlKem768, MlKem1024, XWing);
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
    /// length.
    pub fn new(bytes: &[u8]) -> Result<Self, Error> {
        A::parse_ciphertext(Internal(()), bytes)
            .map(Self)
            .ok_or(Error::WrongLength)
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
    use crate::test::{Expected, cctv, wycheproof};

    /// Runs the generic test `f` for every parameter set.
    macro_rules! each_set {
        ($f:ident) => {
            $f::<MlKem512>();
            $f::<MlKem768>();
            $f::<MlKem1024>();
        };
    }

    #[derive(Deserialize, Debug)]
    struct KemTest {
        #[serde(rename = "tcId")]
        id: usize,
        #[serde(default, with = "hex::serde")]
        seed: Vec<u8>,
        #[serde(default, with = "hex::serde")]
        ek: Vec<u8>,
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
            let tier = if low::mlkem_keygen_interleaves() {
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

    fn thirdparty(path: &str) -> impl std::io::BufRead {
        let path = format!(
            "{}/../thirdparty/vectors/{path}.zst",
            env!("CARGO_MANIFEST_DIR")
        );
        crate::test::open_zst(&path)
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

        let file = thirdparty("hpke-pq/test-vectors.json");
        let mut ids = Vec::new();
        for vector in serde_json::Deserializer::from_reader(file).into_iter::<HpkePqVector>() {
            let v = vector.unwrap();
            match v.kem_id {
                0x0040 => check::<MlKem512>(&v, encaps),
                0x0041 => check::<MlKem768>(&v, encaps),
                0x0042 => check::<MlKem1024>(&v, encaps),
                0x647a => check::<XWing>(&v, xwing_encaps),
                id => panic!("unexpected KEM {id:#06x}"),
            }
            ids.push(v.kem_id);
        }
        ids.sort_unstable();
        assert_eq!(ids, [0x0040, 0x0041, 0x0042, 0x0042, 0x647a, 0x647a]);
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
}
