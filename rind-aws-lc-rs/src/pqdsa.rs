//! ML-DSA (FIPS 204), which aws-lc-rs names PQDSA, backed by rind's
//! `ml_dsa::KeyPair`, whose parameter set is a type where aws-lc-rs's is a
//! value.

use alloc::sync::Arc;
use alloc::vec::Vec;
#[cfg(feature = "unstable")]
use core::any::Any;
use core::fmt;

use rind::ml_dsa::{self, MlDsa44, MlDsa65, MlDsa87};

use crate::digest::Digest;
use crate::encoding::{AsDer, Pkcs8V1Der, PqdsaSeedRaw, PublicKeyX509Der};
use crate::error::{KeyRejected, Unspecified, unspecified};
use crate::refused::{self, Wanted};
#[cfg(feature = "unstable")]
use crate::signature::ParsedPublicKey;
use crate::signature::{KeyPair, ParsedKey, private, verification_algorithm};
use crate::wipe::Wiped;
use crate::{Hex, pkcs8};

/// An ML-DSA parameter set.
#[expect(
    non_camel_case_types,
    reason = "named as aws-lc-rs names its algorithms"
)]
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum AlgorithmID {
    ML_DSA_44,
    ML_DSA_65,
    ML_DSA_87,
}

/// Every parameter set.
const ALL_IDS: [AlgorithmID; 3] = [
    AlgorithmID::ML_DSA_44,
    AlgorithmID::ML_DSA_65,
    AlgorithmID::ML_DSA_87,
];

impl AlgorithmID {
    const fn public_key_len(&self) -> usize {
        match self {
            Self::ML_DSA_44 => 1312,
            Self::ML_DSA_65 => 1952,
            Self::ML_DSA_87 => 2592,
        }
    }

    const fn private_key_len(&self) -> usize {
        match self {
            Self::ML_DSA_44 => 2560,
            Self::ML_DSA_65 => 4032,
            Self::ML_DSA_87 => 4896,
        }
    }

    const fn signature_len(&self) -> usize {
        match self {
            Self::ML_DSA_44 => 2420,
            Self::ML_DSA_65 => 3309,
            Self::ML_DSA_87 => 4627,
        }
    }

    /// The last byte of the parameter set's OID, `2.16.840.1.101.3.4.3.n`
    /// (RFC 9881).
    const fn oid_last(&self) -> u8 {
        match self {
            Self::ML_DSA_44 => 17,
            Self::ML_DSA_65 => 18,
            Self::ML_DSA_87 => 19,
        }
    }

    /// Parses FIPS 204's encoding of a public key of this parameter set.
    fn parse_raw(&self, bytes: &[u8]) -> Result<ParsedKey, rind::Error> {
        Ok(match self {
            Self::ML_DSA_44 => ParsedKey::MlDsa44(ml_dsa::PublicKey::new(bytes)?),
            Self::ML_DSA_65 => ParsedKey::MlDsa65(ml_dsa::PublicKey::new(bytes)?),
            Self::ML_DSA_87 => ParsedKey::MlDsa87(ml_dsa::PublicKey::new(bytes)?),
        })
    }

    /// Parses a `SubjectPublicKeyInfo` naming this parameter set.
    fn parse_spki(&self, der: &[u8]) -> Result<ParsedKey, rind::Error> {
        Ok(match self {
            Self::ML_DSA_44 => ParsedKey::MlDsa44(ml_dsa::PublicKey::from_spki(der)?),
            Self::ML_DSA_65 => ParsedKey::MlDsa65(ml_dsa::PublicKey::from_spki(der)?),
            Self::ML_DSA_87 => ParsedKey::MlDsa87(ml_dsa::PublicKey::from_spki(der)?),
        })
    }
}

/// ML-DSA verification of one parameter set.
///
/// It takes a public key as FIPS 204's encoding or as a
/// `SubjectPublicKeyInfo`, as aws-lc-rs does.
#[derive(Debug, Eq, PartialEq)]
pub struct PqdsaVerificationAlgorithm {
    pub(crate) id: &'static AlgorithmID,
}

impl PqdsaVerificationAlgorithm {
    /// Verifies `signature` over `msg` and `context`, which rind refuses over
    /// 255 bytes.
    fn verify_context(
        &self,
        key: &ParsedKey,
        msg: &[u8],
        context: &[u8],
        signature: &[u8],
    ) -> Result<(), Unspecified> {
        let context = ml_dsa::Context::new(context).map_err(unspecified)?;
        // A key of another parameter set, or another algorithm, verifies
        // nothing here.
        match (self.id, key) {
            (AlgorithmID::ML_DSA_44, ParsedKey::MlDsa44(key)) => {
                key.verify(context, msg, signature)
            }
            (AlgorithmID::ML_DSA_65, ParsedKey::MlDsa65(key)) => {
                key.verify(context, msg, signature)
            }
            (AlgorithmID::ML_DSA_87, ParsedKey::MlDsa87(key)) => {
                key.verify(context, msg, signature)
            }
            _ => return Err(Unspecified),
        }
        .map_err(unspecified)
    }
}

impl private::Verify for PqdsaVerificationAlgorithm {
    fn parse(&self, public_key: &[u8]) -> Result<ParsedKey, KeyRejected> {
        match public_key.len() == self.id.public_key_len() {
            true => self.id.parse_raw(public_key),
            false => self.id.parse_spki(public_key),
        }
        .map_err(|error| KeyRejected::unspecified().because(error))
    }

    fn verify_parsed(
        &self,
        key: &ParsedKey,
        msg: &[u8],
        signature: &[u8],
    ) -> Result<(), Unspecified> {
        self.verify_context(key, msg, &[], signature)
    }

    fn verify_parsed_digest(&self, _: &ParsedKey, _: &Digest, _: &[u8]) -> Result<(), Unspecified> {
        Err(Unspecified)
    }
}

verification_algorithm!(PqdsaVerificationAlgorithm);

/// ML-DSA signing of one parameter set.
#[derive(Debug, Eq, PartialEq)]
pub struct PqdsaSigningAlgorithm(pub(crate) &'static PqdsaVerificationAlgorithm);

impl PqdsaSigningAlgorithm {
    /// The length of a signature, in bytes.
    #[must_use]
    pub fn signature_len(&self) -> usize {
        self.0.id.signature_len()
    }

    /// The length of a public key, in bytes.
    #[must_use]
    pub fn public_key_len(&self) -> usize {
        self.0.id.public_key_len()
    }

    /// The length of a seed, in bytes.
    #[must_use]
    pub fn seed_len(&self) -> usize {
        32
    }

    /// The algorithm that verifies what this one signs.
    #[must_use]
    #[inline]
    pub const fn verification_algorithm(&self) -> &'static PqdsaVerificationAlgorithm {
        self.0
    }
}

/// rind's key pair, of whichever parameter set.
// Each set's key has its own allocation: one shared `Arc<Key>` would carry a
// smaller set's key in the largest's space, whose slack a move fills with
// stale stack bytes, a seed among them, that the key's wipe never reaches.
#[derive(Clone)]
enum Key {
    MlDsa44(Arc<ml_dsa::KeyPair<MlDsa44>>),
    MlDsa65(Arc<ml_dsa::KeyPair<MlDsa65>>),
    MlDsa87(Arc<ml_dsa::KeyPair<MlDsa87>>),
}

/// Runs `$body` with `$k` bound to the [`Key`]'s rind key pair.
macro_rules! with_key {
    ($key:expr, $k:ident => $body:expr) => {
        match $key {
            Key::MlDsa44($k) => $body,
            Key::MlDsa65($k) => $body,
            Key::MlDsa87($k) => $body,
        }
    };
}

/// Calls rind's `ml_dsa::KeyPair::$method($args)` for `$id`'s parameter set,
/// returning a [`Key`].
macro_rules! new_key {
    ($id:expr, $method:ident($($arg:expr),*)) => {
        match $id {
            AlgorithmID::ML_DSA_44 => ml_dsa::KeyPair::$method($($arg),*).map(|k| Key::MlDsa44(Arc::new(k))),
            AlgorithmID::ML_DSA_65 => ml_dsa::KeyPair::$method($($arg),*).map(|k| Key::MlDsa65(Arc::new(k))),
            AlgorithmID::ML_DSA_87 => ml_dsa::KeyPair::$method($($arg),*).map(|k| Key::MlDsa87(Arc::new(k))),
        }
    };
}

/// AWS-LC checks the key, including agreement of a seed and expanded
/// key, before reporting that its parameter set differs from the request.
pub(crate) fn valid_pkcs8(set: u8, pkcs8: &[u8]) -> bool {
    ALL_IDS
        .iter()
        .find(|id| id.oid_last() == set)
        .is_some_and(|id| new_key!(id, from_pkcs8(pkcs8)).is_ok())
}

/// An ML-DSA private key and its public key.
#[derive(Clone)]
pub struct PqdsaKeyPair {
    algorithm: &'static PqdsaSigningAlgorithm,
    key: Key,
    public_key: PqdsaPublicKey,
}

impl PqdsaKeyPair {
    fn new(algorithm: &'static PqdsaSigningAlgorithm, key: Key) -> Self {
        let public_key = with_key!(&key, k => k.public_key().as_ref().to_vec());
        Self {
            algorithm,
            key,
            public_key: PqdsaPublicKey {
                id: algorithm.0.id,
                bytes: Arc::new(Wiped::new(public_key)),
            },
        }
    }

    /// Generates a key pair from the system random source.
    pub fn generate(algorithm: &'static PqdsaSigningAlgorithm) -> Result<Self, Unspecified> {
        let key = new_key!(algorithm.0.id, generate()).map_err(unspecified)?;
        Ok(Self::new(algorithm, key))
    }

    /// Loads a PKCS#8 key: its seed, its expanded key, or both, which must
    /// agree.
    pub fn from_pkcs8(
        algorithm: &'static PqdsaSigningAlgorithm,
        pkcs8: &[u8],
    ) -> Result<Self, KeyRejected> {
        let id = algorithm.0.id;
        let key = new_key!(id, from_pkcs8(pkcs8))
            .map_err(|error| refused::pkcs8(Wanted::MlDsa(id.oid_last()), pkcs8).because(error))?;
        Ok(Self::new(algorithm, key))
    }

    /// Loads FIPS 204's expanded private key. The key pair then has no seed,
    /// so [`Self::to_pkcs8v1`] fails.
    pub fn from_raw_private_key(
        algorithm: &'static PqdsaSigningAlgorithm,
        raw_private_key: &[u8],
    ) -> Result<Self, KeyRejected> {
        // Wrap the key for its actual parameter set. The same PKCS#8
        // loader then distinguishes a malformed key from a set mismatch.
        let id = ALL_IDS
            .iter()
            .find(|id| id.private_key_len() == raw_private_key.len())
            .ok_or_else(KeyRejected::invalid_encoding)?;
        let pkcs8 = expanded_pkcs8(id, raw_private_key);
        Self::from_pkcs8(algorithm, &pkcs8)
    }

    /// Expands a 32-byte seed into its key pair, as FIPS 204's key
    /// generation does.
    pub fn from_seed(
        algorithm: &'static PqdsaSigningAlgorithm,
        seed: &[u8],
    ) -> Result<Self, KeyRejected> {
        let seed = seed.try_into().map_err(|_| {
            if seed.len() < algorithm.seed_len() {
                KeyRejected::too_small()
            } else {
                KeyRejected::too_large()
            }
        })?;
        let key = match algorithm.0.id {
            AlgorithmID::ML_DSA_44 => Key::MlDsa44(Arc::new(ml_dsa::KeyPair::from_seed(seed))),
            AlgorithmID::ML_DSA_65 => Key::MlDsa65(Arc::new(ml_dsa::KeyPair::from_seed(seed))),
            AlgorithmID::ML_DSA_87 => Key::MlDsa87(Arc::new(ml_dsa::KeyPair::from_seed(seed))),
        };
        Ok(Self::new(algorithm, key))
    }

    /// Encodes the private key's seed as PKCS#8 v1, failing for a key loaded
    /// from its expanded form, which has none.
    pub fn to_pkcs8v1(&self) -> Result<pkcs8::Document, Unspecified> {
        with_key!(&self.key, k => match k.has_seed() {
            true => Ok(pkcs8::Document::new(k.to_pkcs8().as_ref())),
            false => Err(Unspecified),
        })
    }

    /// Encodes the private key as [`Self::to_pkcs8v1`] does.
    #[cfg(feature = "unstable")]
    #[deprecated(since = "1.18.0", note = "use `PqdsaKeyPair::to_pkcs8v1`")]
    pub fn to_pkcs8(&self) -> Result<pkcs8::Document, Unspecified> {
        self.to_pkcs8v1()
    }

    /// The private key's seed, failing for a key loaded from its expanded
    /// form, which has none.
    pub fn seed(&self) -> Result<PqdsaSeedRaw<'static>, Unspecified> {
        with_key!(&self.key, k => {
            let seed = k.to_seed().ok_or(Unspecified)?;
            Ok(PqdsaSeedRaw::new(seed.as_ref().to_vec()))
        })
    }

    /// Signs `msg` into `signature`, which must hold at least
    /// [`PqdsaSigningAlgorithm::signature_len`] bytes, and returns the
    /// signature's length.
    pub fn sign(&self, msg: &[u8], signature: &mut [u8]) -> Result<usize, Unspecified> {
        self.sign_context(msg, &[], signature)
    }

    /// Signs as [`Self::sign`] does, over `msg` and `context`, FIPS 204's
    /// context string of at most
    /// [`MAX_SIGNATURE_CONTEXT_LEN`](crate::signature::MAX_SIGNATURE_CONTEXT_LEN)
    /// bytes. Only [`PqdsaVerifier::verify_with_context`] with the same
    /// `context` verifies the signature.
    #[cfg(feature = "unstable")]
    pub fn sign_with_context(
        &self,
        msg: &[u8],
        context: &[u8],
        signature: &mut [u8],
    ) -> Result<usize, Unspecified> {
        self.sign_context(msg, context, signature)
    }

    /// Signs `msg` and `context`, which rind refuses over 255 bytes.
    fn sign_context(
        &self,
        msg: &[u8],
        context: &[u8],
        signature: &mut [u8],
    ) -> Result<usize, Unspecified> {
        let context = ml_dsa::Context::new(context).map_err(unspecified)?;
        let len = self.algorithm.signature_len();
        let out = signature.get_mut(..len).ok_or(Unspecified)?;
        with_key!(&self.key, k => {
            out.copy_from_slice(k.sign(context, msg).map_err(unspecified)?.as_ref());
        });
        Ok(len)
    }

    /// The key pair's algorithm.
    #[must_use]
    pub fn algorithm(&self) -> &'static PqdsaSigningAlgorithm {
        self.algorithm
    }

    /// The private key.
    #[must_use]
    pub fn private_key(&self) -> PqdsaPrivateKey<'_> {
        PqdsaPrivateKey(self)
    }
}

impl KeyPair for PqdsaKeyPair {
    type PublicKey = PqdsaPublicKey;

    fn public_key(&self) -> &PqdsaPublicKey {
        &self.public_key
    }
}

impl fmt::Debug for PqdsaKeyPair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PqdsaKeyPair")
            .field("algorithm", &self.algorithm)
            .finish()
    }
}

/// Wraps an expanded private key in PKCS#8 v1, as RFC 9881's `expandedKey`.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "ML-DSA's expanded keys are under 5 KiB, so the DER lengths stay far below usize::MAX"
)]
fn expanded_pkcs8(id: &AlgorithmID, key: &[u8]) -> Wiped<Vec<u8>> {
    /// A DER header with a two-byte length, which every ML-DSA key needs.
    #[expect(clippy::expect_used, reason = "ML-DSA keys are under 64 KiB")]
    fn header(out: &mut Vec<u8>, tag: u8, len: usize) {
        let len = u16::try_from(len).expect("ML-DSA keys are under 64 KiB");
        out.push(tag);
        out.push(0x82);
        out.extend_from_slice(&len.to_be_bytes());
    }
    // `version` 0, then the `AlgorithmIdentifier` with the parameter set's OID.
    let prefix = [
        0x02,
        0x01,
        0x00,
        0x30,
        0x0b,
        0x06,
        0x09,
        0x60,
        0x86,
        0x48,
        0x01,
        0x65,
        0x03,
        0x04,
        0x03,
        id.oid_last(),
    ];
    // Reserved whole, since growing would free an unwiped copy.
    let mut der = Wiped::new(Vec::with_capacity(prefix.len() + key.len() + 12));
    header(&mut der, 0x30, prefix.len() + key.len() + 8);
    der.extend_from_slice(&prefix);
    header(&mut der, 0x04, key.len() + 4);
    header(&mut der, 0x04, key.len());
    der.extend_from_slice(key);
    der
}

/// An ML-DSA key pair's private key.
pub struct PqdsaPrivateKey<'a>(&'a PqdsaKeyPair);

impl AsDer<Pkcs8V1Der<'static>> for PqdsaPrivateKey<'_> {
    /// Encodes the private key as [`PqdsaKeyPair::to_pkcs8v1`] does.
    fn as_der(&self) -> Result<Pkcs8V1Der<'static>, Unspecified> {
        Ok(Pkcs8V1Der::new(self.0.to_pkcs8v1()?.as_ref().to_vec()))
    }
}

impl fmt::Debug for PqdsaPrivateKey<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "PqdsaPrivateKey({:?})", self.0.algorithm.0.id)
    }
}

/// An ML-DSA key pair's public key, FIPS 204's encoding; wiped on drop, as
/// the key pair is.
#[derive(Clone)]
pub struct PqdsaPublicKey {
    id: &'static AlgorithmID,
    bytes: Arc<Wiped<Vec<u8>>>,
}

impl AsRef<[u8]> for PqdsaPublicKey {
    fn as_ref(&self) -> &[u8] {
        &self.bytes
    }
}

impl AsDer<PublicKeyX509Der<'static>> for PqdsaPublicKey {
    fn as_der(&self) -> Result<PublicKeyX509Der<'static>, Unspecified> {
        let key = self.id.parse_raw(&self.bytes).map_err(unspecified)?;
        Ok(PublicKeyX509Der::new(key.to_spki()?))
    }
}

impl fmt::Debug for PqdsaPublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("PqdsaPublicKey(")?;
        fmt::Debug::fmt(&Hex(self.as_ref()), f)?;
        f.write_str(")")
    }
}

/// An ML-DSA public key that verifies signatures over a context string.
#[cfg(feature = "unstable")]
#[derive(Clone)]
pub struct PqdsaVerifier {
    algorithm: &'static PqdsaVerificationAlgorithm,
    key: Arc<ParsedKey>,
}

#[cfg(feature = "unstable")]
impl PqdsaVerifier {
    /// Shares `public_key`'s parsed key, refusing one of another algorithm.
    pub fn new(public_key: &ParsedPublicKey) -> Result<Self, KeyRejected> {
        let algorithm: &'static dyn Any = public_key.algorithm();
        Ok(Self {
            algorithm: algorithm
                .downcast_ref()
                .ok_or_else(KeyRejected::wrong_algorithm)?,
            key: Arc::clone(public_key.key()),
        })
    }

    /// Verifies `signature` over `msg`, with an empty context string.
    pub fn verify(&self, msg: &[u8], signature: &[u8]) -> Result<(), Unspecified> {
        self.verify_with_context(msg, &[], signature)
    }

    /// Verifies `signature` over `msg` and `context`, FIPS 204's context
    /// string of at most
    /// [`MAX_SIGNATURE_CONTEXT_LEN`](crate::signature::MAX_SIGNATURE_CONTEXT_LEN)
    /// bytes.
    pub fn verify_with_context(
        &self,
        msg: &[u8],
        context: &[u8],
        signature: &[u8],
    ) -> Result<(), Unspecified> {
        self.algorithm
            .verify_context(&self.key, msg, context, signature)
    }

    /// The key's algorithm.
    #[must_use]
    pub fn algorithm(&self) -> &'static PqdsaVerificationAlgorithm {
        self.algorithm
    }
}

#[cfg(feature = "unstable")]
impl TryFrom<&ParsedPublicKey> for PqdsaVerifier {
    type Error = KeyRejected;

    /// As [`PqdsaVerifier::new`].
    fn try_from(public_key: &ParsedPublicKey) -> Result<Self, KeyRejected> {
        Self::new(public_key)
    }
}

#[cfg(feature = "unstable")]
impl From<&PqdsaKeyPair> for PqdsaVerifier {
    /// Copies the key pair's public key, already parsed.
    fn from(key_pair: &PqdsaKeyPair) -> Self {
        Self {
            algorithm: key_pair.algorithm.0,
            key: Arc::new(match &key_pair.key {
                Key::MlDsa44(key) => ParsedKey::MlDsa44(key.public_key().clone()),
                Key::MlDsa65(key) => ParsedKey::MlDsa65(key.public_key().clone()),
                Key::MlDsa87(key) => ParsedKey::MlDsa87(key.public_key().clone()),
            }),
        }
    }
}

#[cfg(feature = "unstable")]
impl fmt::Debug for PqdsaVerifier {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PqdsaVerifier")
            .field("algorithm", &self.algorithm)
            .finish_non_exhaustive()
    }
}
