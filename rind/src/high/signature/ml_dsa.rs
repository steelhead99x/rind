// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! ML-DSA's public API: key pairs and public keys whose parameter set is a
//! type.

use core::fmt;
use core::panic::{RefUnwindSafe, UnwindSafe};

use super::{Pkcs8, Spki};
use crate::error::{Error, KeyFormatError};
use crate::high::asn1::{self, Tag, der};
use crate::high::{pkcs8, spki};
use crate::low;
use crate::mid::mldsa::{self, MlDsa44, MlDsa65, MlDsa87, Operations};

/// An ML-DSA parameter set, as FIPS 204 standardises them: [`MlDsa44`],
/// [`MlDsa65`], or [`MlDsa87`], which fixes the sizes of its keys and
/// signatures.
///
/// [`PublicKey`], [`KeyPair`], [`Signer`], [`Verifier`] and [`Signature`]
/// implement [`UnwindSafe`] and [`RefUnwindSafe`] for any `P: ParameterSet`.
/// The trait itself imposes neither bound on `P`.
pub trait ParameterSet: Operations {
    #[doc(hidden)]
    const ALGORITHM: Algorithm;
}

impl ParameterSet for MlDsa44 {
    const ALGORITHM: Algorithm = Algorithm {
        name: "ML-DSA-44",
        oid: &asn1::oid::id_ml_dsa_44,
    };
}

impl ParameterSet for MlDsa65 {
    const ALGORITHM: Algorithm = Algorithm {
        name: "ML-DSA-65",
        oid: &asn1::oid::id_ml_dsa_65,
    };
}

impl ParameterSet for MlDsa87 {
    const ALGORITHM: Algorithm = Algorithm {
        name: "ML-DSA-87",
        oid: &asn1::oid::id_ml_dsa_87,
    };
}

/// An ML-DSA context string, whose length FIPS 204 limits to 255 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Context<'a>(&'a [u8]);

impl<'a> Context<'a> {
    /// The empty context used by TLS and X.509.
    pub const EMPTY: Self = Self(&[]);

    /// Makes a context string, refusing one longer than FIPS 204 permits.
    pub const fn new(bytes: &'a [u8]) -> Result<Self, Error> {
        if bytes.len() > 255 {
            Err(Error::WrongLength)
        } else {
            Ok(Self(bytes))
        }
    }

    /// Returns the context string's bytes.
    pub const fn as_bytes(&self) -> &'a [u8] {
        self.0
    }
}

impl AsRef<[u8]> for Context<'_> {
    fn as_ref(&self) -> &[u8] {
        self.0
    }
}

/// An ML-DSA parameter set's name and its OID (RFC 9881).
#[doc(hidden)]
#[derive(Clone, Copy)]
pub struct Algorithm {
    name: &'static str,
    oid: &'static asn1::ObjectId,
}

/// An ML-DSA public key of parameter set `P`: FIPS 204's encoding, and its
/// hash `tr`, which every signature it verifies binds in.
///
/// It keeps its encoding's expansion on the heap from its second
/// verification on, so a key used once never holds it: 20 KiB for
/// ML-DSA-44, 36 KiB for ML-DSA-65, and 64 KiB for ML-DSA-87. A clone keeps
/// its own. On a target without compare-and-swap, such as
/// `thumbv6m-none-eabi`, it keeps none and expands for each verification
/// (docs/platforms.md).
pub struct PublicKey<P: ParameterSet>(mldsa::PublicKey<P>);

impl<P: ParameterSet> PublicKey<P> {
    /// Parses FIPS 204's encoding of a public key: any bytes of the
    /// parameter set's length are one.
    pub fn new(bytes: &[u8]) -> Result<Self, Error> {
        // Not `.map(Self)`: see UPSTREAM.md, "Aeneas names a function item's
        // impl after a type parameter".
        Ok(Self(mldsa::PublicKey::from_bytes(bytes)?))
    }

    /// Parses a public key from its `SubjectPublicKeyInfo` DER, which names
    /// the parameter set's OID (RFC 9881).
    pub fn from_spki(der: &[u8]) -> Result<Self, Error> {
        Self::new(decode_spki(der, P::ALGORITHM.oid)?)
    }

    /// Encodes the public key as a `SubjectPublicKeyInfo` naming its
    /// parameter set.
    pub fn to_spki(&self) -> Spki {
        Spki::encoded(spki::encode(
            self.as_ref(),
            P::ALGORITHM.oid,
            None,
            &mut [0; MAX_SPKI_LEN],
        ))
    }

    /// Verifies `signature` over `message` and `context`: pure ML-DSA (FIPS
    /// 204's `ML-DSA.Verify`). TLS and X.509 sign with the empty context.
    pub fn verify(
        &self,
        context: Context<'_>,
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), Error> {
        self.0.verify(context.as_bytes(), message, signature)
    }

    /// Begins verifying a message under `context` that arrives in pieces,
    /// as [`Self::verify`] verifies one whole.
    pub fn verifier(&self, context: Context<'_>) -> Verifier<'_, P> {
        Verifier {
            key: self,
            hasher: self.0.hasher_validated(context.as_bytes()),
        }
    }
}

impl<P: ParameterSet> Clone for PublicKey<P> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<P: ParameterSet> AsRef<[u8]> for PublicKey<P> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl<P: ParameterSet> fmt::Debug for PublicKey<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PublicKey")
            .field("algorithm", &format_args!("{}", P::ALGORITHM.name))
            .field("bytes", &self.as_ref())
            .finish()
    }
}

/// The longest ML-DSA private key, ML-DSA-87's expanded form in its
/// `OCTET STRING`.
const MAX_PRIVATE_KEY_LEN: usize = mldsa::secret_key_len::<MlDsa87>() + 4;

/// The longest `SubjectPublicKeyInfo`: ML-DSA-87's public key after its
/// algorithm identifier.
const MAX_SPKI_LEN: usize = mldsa::public_key_len::<MlDsa87>() + 32;

/// An ML-DSA private key and its public key, of parameter set `P`.
///
/// It signs pure ML-DSA (FIPS 204) under a context, hedged with fresh
/// randomness, as [`PublicKey::verify`] verifies.
///
/// Loading it expands its encodings once, so that no signature repeats that
/// work, and keeps the expansion on the heap: 28 KiB for ML-DSA-44, 47 KiB
/// for ML-DSA-65, and 79 KiB for ML-DSA-87.
///
/// It wipes its whole value on drop.
pub struct KeyPair<P: ParameterSet> {
    pair: mldsa::KeyPair<P>,
    public: PublicKey<P>,
}

// A key pair's drop wipes each field whole, so it must hold no padding between
// or after them, which no wipe would reach.
const _: () = {
    macro_rules! unpadded {
        ($($p:ty),*) => {$(
            assert!(
                size_of::<KeyPair<$p>>()
                    == size_of::<mldsa::KeyPair<$p>>() + size_of::<PublicKey<$p>>()
            );
        )*};
    }
    unpadded!(MlDsa44, MlDsa65, MlDsa87);
};

/// The FIPS 204 public key in a `SubjectPublicKeyInfo` naming `oid` with
/// absent parameters (RFC 9881).
fn decode_spki<'a>(der: &'a [u8], oid: &asn1::ObjectId) -> Result<&'a [u8], Error> {
    spki::decode(der, &[oid], None)
}

/// The `[0] IMPLICIT` tag of RFC 9881's seed form.
const SEED: u8 = Tag::CONTEXT_SPECIFIC;

/// RFC 9881's private key: its seed, its expanded key, or both.
enum PrivateKey<'a> {
    /// `seed [0] IMPLICIT OCTET STRING`, the form rind writes.
    Seed(&'a [u8]),
    /// `expandedKey OCTET STRING`.
    Expanded(&'a [u8]),
    /// `both SEQUENCE { seed, expandedKey }`.
    Both { seed: &'a [u8], expanded: &'a [u8] },
}

/// The RFC 9881 private key and optional RFC 5958 public key.
fn decode_pkcs8<'a>(
    der: &'a [u8],
    oid: &asn1::ObjectId,
) -> Result<(PrivateKey<'a>, Option<&'a [u8]>), Error> {
    let (private, public) = pkcs8::Key::decode(der, &[oid], None)?.into_parts();
    match read_private_key(private) {
        Ok(key) => Ok((key, public)),
        Err(e) => Err(KeyFormatError::Asn1(e).into()),
    }
}

fn read_private_key(input: &[u8]) -> Result<PrivateKey<'_>, asn1::Error> {
    let (&tag, _) = input.split_first().ok_or(asn1::Error::UnexpectedEof)?;
    match tag {
        SEED => {
            let (seed, rest) = der::read_tlv(SEED, input)?;
            der::end(rest)?;
            Ok(PrivateKey::Seed(seed))
        }
        Tag::OCTET_STRING => {
            let (expanded, rest) = der::read_octet_string(input)?;
            der::end(rest)?;
            Ok(PrivateKey::Expanded(expanded))
        }
        Tag::SEQUENCE => {
            let (body, after) = der::read_seq(input)?;
            let (seed, rest) = der::read_octet_string(body)?;
            let (expanded, rest) = der::read_octet_string(rest)?;
            der::end(rest)?;
            der::end(after)?;
            Ok(PrivateKey::Both { seed, expanded })
        }
        _ => Err(asn1::Error::UnexpectedTag),
    }
}

impl<P: ParameterSet> KeyPair<P> {
    fn from_parts((pair, public): (mldsa::KeyPair<P>, mldsa::PublicKey<P>)) -> Self {
        Self {
            pair,
            public: PublicKey(public),
        }
    }

    /// Generates a key pair from the system random source.
    pub fn generate() -> Result<Self, Error> {
        // Not `.map(Self::from_parts)`: see UPSTREAM.md, "Aeneas names a
        // function item's impl after a type parameter".
        let parts = mldsa::KeyPair::generate()?;
        Ok(Self::from_parts(parts))
    }

    /// Expands a 32-byte seed, FIPS 204's `xi`, into its key pair.
    pub fn from_seed(seed: &[u8; 32]) -> Self {
        Self::from_parts(mldsa::KeyPair::from_seed(seed))
    }

    fn from_pkcs8_seed(bytes: &[u8]) -> Result<Self, Error> {
        let seed = bytes.try_into().map_err(|_| KeyFormatError::WrongLength)?;
        Ok(Self::from_seed(seed))
    }

    /// Returns the private key's 32-byte seed, which [`Self::from_seed`]
    /// loads, unless the key was loaded from its expanded form, which has
    /// none.
    pub fn to_seed(&self) -> Option<Seed> {
        let seed = self.pair.seed()?;
        let _entry = low::Entry::new_secret();
        low::Entry::assert_secret_held();
        Some(Seed(*seed))
    }

    /// Whether the key pair has its seed, which it lacks when loaded from its
    /// expanded form.
    pub fn has_seed(&self) -> bool {
        self.pair.seed().is_some()
    }

    /// Loads a PKCS#8 ML-DSA key (RFC 9881), refused if it carries a public
    /// key (v2, RFC 5958) that does not match.
    ///
    /// Its private key may be any of RFC 9881's forms: the seed, the expanded
    /// key, which must be consistent as FIPS 204's key generation writes it,
    /// or both, which must agree.
    pub fn from_pkcs8(der: &[u8]) -> Result<Self, Error> {
        let _entry = low::Entry::new_secret();
        let (private_key, public_key) = decode_pkcs8(der, P::ALGORITHM.oid)?;
        let key = match private_key {
            PrivateKey::Seed(seed) => Self::from_pkcs8_seed(seed)?,
            PrivateKey::Expanded(key) => Self::from_parts(mldsa::KeyPair::from_secret_key(key)?),
            PrivateKey::Both { seed, expanded } => {
                let key = Self::from_pkcs8_seed(seed)?;
                if !low::ct::into_public(low::ct_equal(key.pair.secret_key().as_ref(), expanded)) {
                    return Err(KeyFormatError::MismatchedMlDsaSeed.into());
                }
                key
            }
        };
        match public_key {
            Some(public_key) if public_key != key.public.as_ref() => {
                Err(KeyFormatError::MismatchedPkcs8PublicKey.into())
            }
            _ => Ok(key),
        }
    }

    /// Encodes the private key as PKCS#8 v1 (RFC 9881): its seed, as aws-lc
    /// writes it, or its expanded form if it was loaded from that and has no
    /// seed.
    #[expect(
        clippy::expect_used,
        reason = "the buffers are sized for the largest key"
    )]
    pub fn to_pkcs8(&self) -> Pkcs8 {
        let _entry = low::Entry::new_secret();
        let (tag, private_key) = match self.pair.seed() {
            Some(seed) => (SEED, &seed[..]),
            None => (Tag::OCTET_STRING, self.pair.secret_key().as_ref()),
        };
        let mut private_key_buf = [0u8; MAX_PRIVATE_KEY_LEN];
        let len = der::write_tlv(&mut private_key_buf, 0, tag, private_key)
            .expect("sized for the largest key");
        #[expect(
            clippy::indexing_slicing,
            reason = "encode returns the bytes it wrote into private_key_buf"
        )]
        let private_key = &private_key_buf[..len];
        let mut output = [0; MAX_PRIVATE_KEY_LEN + 64];
        let encoding =
            match pkcs8::Key::construct(private_key, None, P::ALGORITHM.oid.clone(), None)
                .encode(&mut output)
            {
                Ok(bytes) => {
                    low::ct::public_slice(bytes);
                    Ok(&*bytes)
                }
                Err(error) => Err(error),
            };
        Pkcs8::encoded(encoding)
    }

    /// Returns the public key, which verifies what this key pair signs.
    pub fn public_key(&self) -> &PublicKey<P> {
        &self.public
    }

    /// Signs `message` under `context`, with fresh randomness from the
    /// system random source. TLS and X.509 sign with the empty context.
    pub fn sign(&self, context: Context<'_>, message: &[u8]) -> Result<Signature<P>, Error> {
        Ok(Signature(self.pair.sign(context.as_bytes(), message)?))
    }

    /// Begins signing a message under `context` that arrives in pieces, as
    /// [`Self::sign`] signs one whole.
    pub fn signer(&self, context: Context<'_>) -> Signer<'_, P> {
        Signer {
            key: self,
            hasher: self.public.0.hasher_validated(context.as_bytes()),
        }
    }
}

impl<P: ParameterSet> KeyPair<P> {
    /// The parameter set's OID.
    pub(crate) const fn oid() -> &'static asn1::ObjectId {
        P::ALGORITHM.oid
    }
}

#[cfg(test)]
impl<P: ParameterSet> KeyPair<P> {
    /// The key pair the mid layer holds.
    pub(crate) fn inner(&self) -> &mldsa::KeyPair<P> {
        &self.pair
    }
}

impl<P: ParameterSet> fmt::Debug for KeyPair<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeyPair")
            .field("algorithm", &format_args!("{}", P::ALGORITHM.name))
            .finish_non_exhaustive()
    }
}

// SAFETY: as the mid layer's public key is.
low::zeroable!(unsafe impl<P: ParameterSet> Zeroable for PublicKey<P>);

impl<P: ParameterSet> Drop for KeyPair<P> {
    // The private key's own drop wipes its expansion and its value, which a
    // wipe of this whole value would forget the expansion's place in, so
    // this wipes the public key alone, once it frees its kept expansion.
    fn drop(&mut self) {
        self.public.0.free_expansion();
        low::zeroise_value(&mut self.public);
    }
}

/// A signature under way by one ML-DSA key pair and context, over a message
/// hashed as it arrives, so that one of any length costs constant memory.
#[must_use = "an ML-DSA signer must be used to produce a signature"]
pub struct Signer<'a, P: ParameterSet> {
    key: &'a KeyPair<P>,
    hasher: mldsa::MuHasher,
}

impl<P: ParameterSet> Signer<'_, P> {
    /// Hashes the message's next bytes.
    pub fn update(&mut self, message: &[u8]) {
        self.hasher.update(message);
    }

    /// Signs the message given, with fresh randomness from the system random
    /// source.
    pub fn sign(self) -> Result<Signature<P>, Error> {
        Ok(Signature(self.key.pair.sign_hashed(&self.hasher)?))
    }
}

impl<P: ParameterSet> Clone for Signer<'_, P> {
    fn clone(&self) -> Self {
        Self {
            key: self.key,
            hasher: self.hasher.clone(),
        }
    }
}

impl<P: ParameterSet> fmt::Debug for Signer<'_, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Signer")
            .field("algorithm", &format_args!("{}", P::ALGORITHM.name))
            .finish_non_exhaustive()
    }
}

/// A verification under way by one ML-DSA public key and context, over a
/// message hashed as it arrives, so that one of any length costs constant
/// memory.
#[must_use = "an ML-DSA verifier must be used to verify a signature"]
pub struct Verifier<'a, P: ParameterSet> {
    key: &'a PublicKey<P>,
    hasher: mldsa::MuHasher,
}

impl<P: ParameterSet> Verifier<'_, P> {
    /// Hashes the message's next bytes.
    pub fn update(&mut self, message: &[u8]) {
        self.hasher.update(message);
    }

    /// Verifies `signature` over the message given.
    pub fn verify(self, signature: &[u8]) -> Result<(), Error> {
        self.key.0.verify_hashed(&self.hasher, signature)
    }
}

impl<P: ParameterSet> Clone for Verifier<'_, P> {
    fn clone(&self) -> Self {
        Self {
            key: self.key,
            hasher: self.hasher.clone(),
        }
    }
}

impl<P: ParameterSet> fmt::Debug for Verifier<'_, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Verifier")
            .field("algorithm", &format_args!("{}", P::ALGORITHM.name))
            .finish_non_exhaustive()
    }
}

/// An ML-DSA signature of parameter set `P`, FIPS 204's encoding.
#[must_use]
pub struct Signature<P: ParameterSet>(P::Signature);

impl<P: ParameterSet> Clone for Signature<P> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<P: ParameterSet> AsRef<[u8]> for Signature<P> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl<P: ParameterSet> fmt::Debug for Signature<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Signature").field(&self.as_ref()).finish()
    }
}

// Every set's keys and signatures hold only owned data, whose one interior
// mutability, a public key's kept expansion, is set whole or not at all, so a
// panic leaves none half-changed behind a shared borrow. `Params` cannot say so
// for a generic caller, since Aeneas translates no supertrait that is one of
// these two. `Signer` and `Verifier` hold the keys below, so they have both.
macro_rules! unwind_safe {
    ($($type:ident),*) => {$(
        impl<P: ParameterSet> UnwindSafe for $type<P> {}
        impl<P: ParameterSet> RefUnwindSafe for $type<P> {}
    )*};
}
unwind_safe!(PublicKey, KeyPair, Signature);

// What the impls above claim holds of each set's own types, which carry no such
// impl.
const _: () = {
    const fn unwind_safe<T: UnwindSafe + RefUnwindSafe>() {}
    macro_rules! held {
        ($($set:ty),*) => {$(
            unwind_safe::<mldsa::PublicKey<$set>>();
            unwind_safe::<mldsa::KeyPair<$set>>();
            unwind_safe::<<$set as mldsa::Params>::Signature>();
        )*};
    }
    held!(MlDsa44, MlDsa65, MlDsa87);
};

/// An ML-DSA private key's 32-byte seed, wiped on drop.
pub struct Seed([u8; mldsa::SEED_LEN]);

impl AsRef<[u8]> for Seed {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl Seed {
    /// Returns the seed's fixed-size bytes.
    pub fn as_bytes(&self) -> &[u8; mldsa::SEED_LEN] {
        &self.0
    }
}

impl fmt::Debug for Seed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Seed").finish_non_exhaustive()
    }
}

impl Drop for Seed {
    fn drop(&mut self) {
        low::zeroise(&mut self.0);
    }
}

#[cfg(test)]
mod test;
