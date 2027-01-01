module
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.Buffer

-- quote: rind/src/high/signature.rs|macro_rules! with_hash {
-- quote: rind/src/high/signature.rs|type Verify<K> =
-- quote: rind/src/high/signature.rs|type Sign<K> =
-- quote: rind/src/high/signature.rs|type Write<K> =
-- quote: rind/src/high/signature/ecdsa.rs|struct Ecdsa {
-- quote: rind/src/high/signature/ecdsa.rs|macro_rules! with_ecdsa {
-- quote: rind/src/high/signature/ecdsa.rs|macro_rules! with_curve {
-- quote: rind/src/high/signature/ecdsa.rs|trait Encoding {
-- quote: rind/src/high/signature/ecdsa.rs|impl Encoding for Asn1 {
-- quote: rind/src/high/signature/ecdsa.rs|impl Encoding for Fixed {
-- quote: rind/src/high/signature/ecdsa.rs|trait EcdsaCurve:
-- quote: rind/src/high/signature/ecdsa.rs|macro_rules! ecdsa_curve {
-- quote: rind/src/high/signature/ecdsa.rs|ecdsa_curve!(P256);
-- quote: rind/src/high/signature/ecdsa.rs|ecdsa_curve!(P384);
-- quote: rind/src/high/signature/ecdsa.rs|ecdsa_curve!(P521);
-- quote: rind/src/high/signature/ecdsa.rs|enum Key {
-- quote: rind/src/high/signature/ecdsa.rs|impl Clone for Key {
-- quote: rind/src/high/signature/ecdsa.rs|struct EcdsaVerifier<
-- quote: rind/src/high/signature/ecdsa.rs|impl<C: EcdsaCurve> Clone for EcdsaVerifier<C> {
-- quote: rind/src/high/signature/ecdsa.rs|struct VerifyOps<
-- quote: rind/src/high/signature/ecdsa.rs|impl<C: EcdsaCurve> EcdsaVerifier<C> {
-- quote: rind/src/high/signature/ecdsa.rs|macro_rules! on_key {
-- quote: rind/src/high/signature/ecdsa.rs|fn parse_ecdsa<
-- quote: rind/src/high/signature/ecdsa.rs|pub struct VerificationAlgorithm {
-- quote: rind/src/high/signature/ecdsa.rs|const fn ecdsa_verification(
-- quote: rind/src/high/signature/ecdsa.rs|pub struct PublicKey {
-- quote: rind/src/high/signature/ecdsa.rs|impl PublicKey {
-- quote: rind/src/high/signature/ecdsa.rs|impl AsRef<[u8]> for PublicKey {
-- quote: rind/src/high/signature/ecdsa.rs|pub struct Signature(
-- quote: rind/src/high/signature/ecdsa.rs|const SIGNATURE_MAX_LEN:
-- quote: rind/src/high/signature/ecdsa.rs|const fn ecdsa_signing(
-- quote: rind/src/high/signature/ecdsa.rs|pub struct SigningAlgorithm {
-- quote: rind/src/high/signature/ecdsa.rs|enum EcdsaSource<
-- quote: rind/src/high/signature/ecdsa.rs|pub struct KeyPair {
-- quote: rind/src/high/signature/ecdsa.rs|enum EcdsaKey {
-- quote: rind/src/high/signature/ecdsa.rs|struct EcdsaPair<
-- quote: rind/src/high/signature/ecdsa.rs|struct EcdsaOps<
-- quote: rind/src/high/signature/ecdsa.rs|macro_rules! on_ecdsa {
-- quote: rind/src/high/signature/ecdsa.rs|impl KeyPair {
-- quote: rind/src/high/signature/ecdsa.rs|pub(crate) mod sign {
-- quote: rind/src/high/signature/ecdsa.rs|fn curve_oid(
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P256_SHA256_ASN1: VerificationAlgorithm
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P384_SHA384_ASN1: VerificationAlgorithm
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P521_SHA512_ASN1: VerificationAlgorithm
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P256_SHA256_FIXED: VerificationAlgorithm
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P384_SHA384_FIXED: VerificationAlgorithm
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P521_SHA512_FIXED: VerificationAlgorithm
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P256_SHA384_ASN1: VerificationAlgorithm
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P256_SHA512_ASN1: VerificationAlgorithm
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P384_SHA256_ASN1: VerificationAlgorithm
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P384_SHA512_ASN1: VerificationAlgorithm
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P521_SHA256_ASN1: VerificationAlgorithm
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P521_SHA384_ASN1: VerificationAlgorithm
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P256_SHA384_FIXED: VerificationAlgorithm
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P256_SHA512_FIXED: VerificationAlgorithm
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P384_SHA256_FIXED: VerificationAlgorithm
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P384_SHA512_FIXED: VerificationAlgorithm
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P521_SHA256_FIXED: VerificationAlgorithm
-- quote: rind/src/high/signature/ecdsa.rs|    pub static P521_SHA384_FIXED: VerificationAlgorithm
-- quote: rind/src/high/sec1.rs|pub(crate) type Decompress =
-- quote: rind/src/high/sec1.rs|pub(crate) fn uncompressed<

-- quote-all: rind/src/high/signature/ecdsa.rs|\bKey::
-- quote-all: rind/src/high/signature/ecdsa.rs|EcdsaKey::
-- quote-all: rind/src/high/signature/ecdsa.rs|Self::P(256|384|521)\(
-- quote-all: rind/src/high/signature/ecdsa.rs|(VerifyOps|EcdsaOps|EcdsaPair) \{
-- quote-all: rind/src/high/signature/ecdsa.rs|\.ops\b

@[expose] public section
open Aeneas Aeneas.Std Result rind.x86_64.nist

/-!
# The signature API's P-256, P-384, and P-521 ECDSA dispatch, modelled by hand

`ecdsa::KeyPair` reaches each algorithm's code, and `ecdsa::PublicKey` each
key's parser and verifier, through function pointers, which Aeneas cannot
translate, so the translation stops below them and this file models the Rust
above them for ECDSA on P-256 with SHA-256, on P-384 with SHA-384, and
on P-521 with SHA-512, each with fixed-length signatures, and loading and verification on
each curve with SHA-256, SHA-384, or SHA-512 and either encoding.
`admin/prove` fails unless these quotes are still that Rust, so a change to
it is a change to this model:

```rust
macro_rules! with_hash {
    ($hash:expr, |$H:ident| $body:expr) => {
        match $hash {
            HashId::Sha256 => {
                type $H = crate::high::hash::Sha256;
                $body
            }
            HashId::Sha384 => {
                type $H = crate::high::hash::Sha384;
                $body
            }
            HashId::Sha512 => {
                type $H = crate::high::hash::Sha512;
                $body
            }
        }
    };
}

type Verify<K> = fn(&K, &[u8], &[u8]) -> Result<(), Error>;

type Sign<K> = for<'a> fn(&K, &'a mut [u8], &[u8]) -> Result<&'a [u8], Error>;

type Write<K> = for<'a> fn(&K, &'a mut [u8]) -> Result<&'a [u8], Error>;

struct Ecdsa {
    curve: CurveId,
    hash: HashId,
    encoding: EcdsaEncoding,
}

macro_rules! with_ecdsa {
    ($ecdsa:expr, |$C:ident, $H:ident, $E:ident| $body:expr) => {{
        let ecdsa: Ecdsa = $ecdsa;
        with_hash!(ecdsa.hash, |$H| match ecdsa.encoding {
            EcdsaEncoding::Asn1 => {
                type $E = Asn1;
                with_curve!(ecdsa.curve, |$C| $body)
            }
            EcdsaEncoding::Fixed => {
                type $E = Fixed;
                with_curve!(ecdsa.curve, |$C| $body)
            }
        })
    }};
}

macro_rules! with_curve {
    ($curve:expr, |$C:ident| $body:expr) => {
        match $curve {
            CurveId::P256 => {
                type $C = P256;
                $body
            }
            CurveId::P384 => {
                type $C = P384;
                $body
            }
            CurveId::P521 => {
                type $C = P521;
                $body
            }
        }
    };
}

trait Encoding {
    fn verify<C: Curve, H: SignatureHash>(
        key: &ecdsa::VerifyingKey<C>,
        signature: &[u8],
        message: &[u8],
    ) -> Result<(), Error>;

    fn sign<'a, C: Curve, H: SignatureHash>(
        key: &ecdsa::SigningKey<C>,
        output: &'a mut [u8],
        message: &[u8],
    ) -> Result<&'a [u8], Error>;

    fn verify_digest<C: Curve>(
        key: &ecdsa::VerifyingKey<C>,
        signature: &[u8],
        digest: &[u8],
    ) -> Result<(), Error>;

    /// Signs `digest`, drawing the nonce through `H`.
    fn sign_digest<'a, C: Curve, H: SignatureHash>(
        key: &ecdsa::SigningKey<C>,
        output: &'a mut [u8],
        digest: &[u8],
    ) -> Result<&'a [u8], Error>;
}

impl Encoding for Asn1 {
    fn verify<C: Curve, H: SignatureHash>(
        key: &ecdsa::VerifyingKey<C>,
        signature: &[u8],
        message: &[u8],
    ) -> Result<(), Error> {
        key.verify_asn1::<H>(message, signature)
    }

    fn sign<'a, C: Curve, H: SignatureHash>(
        key: &ecdsa::SigningKey<C>,
        output: &'a mut [u8],
        message: &[u8],
    ) -> Result<&'a [u8], Error> {
        key.sign_asn1::<H>(message, output)
    }

    fn verify_digest<C: Curve>(
        key: &ecdsa::VerifyingKey<C>,
        signature: &[u8],
        digest: &[u8],
    ) -> Result<(), Error> {
        key.verify_asn1_digest(digest, signature)
    }

    fn sign_digest<'a, C: Curve, H: SignatureHash>(
        key: &ecdsa::SigningKey<C>,
        output: &'a mut [u8],
        digest: &[u8],
    ) -> Result<&'a [u8], Error> {
        key.sign_asn1_digest::<H>(digest, output)
    }
}

impl Encoding for Fixed {
    fn verify<C: Curve, H: SignatureHash>(
        key: &ecdsa::VerifyingKey<C>,
        signature: &[u8],
        message: &[u8],
    ) -> Result<(), Error> {
        key.verify::<H>(message, signature)
    }

    fn sign<'a, C: Curve, H: SignatureHash>(
        key: &ecdsa::SigningKey<C>,
        output: &'a mut [u8],
        message: &[u8],
    ) -> Result<&'a [u8], Error> {
        key.sign::<H>(message, output)
    }

    fn verify_digest<C: Curve>(
        key: &ecdsa::VerifyingKey<C>,
        signature: &[u8],
        digest: &[u8],
    ) -> Result<(), Error> {
        key.verify_digest(digest, signature)
    }

    fn sign_digest<'a, C: Curve, H: SignatureHash>(
        key: &ecdsa::SigningKey<C>,
        output: &'a mut [u8],
        digest: &[u8],
    ) -> Result<&'a [u8], Error> {
        key.sign_digest::<H>(digest, output)
    }
}

trait EcdsaCurve: Curve<PublicKey: Clone> + Sized + 'static {
    fn key(key: EcdsaVerifier<Self>) -> Key;

    fn pair(pair: EcdsaPair<Self>) -> EcdsaKey;
}

macro_rules! ecdsa_curve {
    ($curve:ident) => {
        impl EcdsaCurve for $curve {
            fn key(key: EcdsaVerifier<Self>) -> Key {
                Key::$curve(key)
            }

            fn pair(pair: EcdsaPair<Self>) -> EcdsaKey {
                EcdsaKey::$curve(pair)
            }
        }
    };
}

ecdsa_curve!(P256);

ecdsa_curve!(P384);

ecdsa_curve!(P521);

enum Key {
    P256(EcdsaVerifier<P256>),
    P384(EcdsaVerifier<P384>),
    P521(EcdsaVerifier<P521>),
}

impl Clone for Key {
    fn clone(&self) -> Self {
        match self {
            Self::P256(key) => Self::P256(key.clone()),
            Self::P384(key) => Self::P384(key.clone()),
            Self::P521(key) => Self::P521(key.clone()),
        }
    }
}

struct EcdsaVerifier<C: EcdsaCurve> {
    key: ecdsa::VerifyingKey<C>,
    ops: low::ZeroableRef<VerifyOps<C>>,
}

impl<C: EcdsaCurve> Clone for EcdsaVerifier<C> {
    fn clone(&self) -> Self {
        Self {
            key: self.key.clone(),
            ops: self.ops,
        }
    }
}

struct VerifyOps<C: EcdsaCurve> {
    verify: Verify<ecdsa::VerifyingKey<C>>,
    verify_digest: Verify<ecdsa::VerifyingKey<C>>,
}

impl<C: EcdsaCurve> EcdsaVerifier<C> {
    /// Parses `point` for the encoding and hash `E` and `H`.
    fn parse<H: SignatureHash, E: Encoding>(point: &[u8]) -> Result<Self, Error> {
        Ok(Self {
            key: ecdsa::VerifyingKey::from_x962_uncompressed(point)?,
            ops: low::ZeroableRef::new(
                const {
                    &VerifyOps {
                        verify: E::verify::<C, H>,
                        verify_digest: E::verify_digest::<C>,
                    }
                },
            ),
        })
    }

    fn verify(&self, message: &[u8], signature: &[u8]) -> Result<(), Error> {
        (self.ops.get().verify)(&self.key, signature, message)
    }

    fn verify_digest(&self, digest: &[u8], signature: &[u8]) -> Result<(), Error> {
        (self.ops.get().verify_digest)(&self.key, signature, digest)
    }
}

macro_rules! on_key {
    ($key_enum:expr, |$key:ident| $body:expr) => {
        match $key_enum {
            Key::P256($key) => $body,
            Key::P384($key) => $body,
            Key::P521($key) => $body,
        }
    };
}

fn parse_ecdsa<C: EcdsaCurve, H: SignatureHash, E: Encoding>(point: &[u8]) -> Result<Key, Error> {
    Ok(C::key(EcdsaVerifier::<C>::parse::<H, E>(point)?))
}

pub struct VerificationAlgorithm {
    ecdsa: Ecdsa,
    // The only path to the algorithm's code: a binary links only the
    // algorithms it names.
    parse: fn(&[u8]) -> Result<Key, Error>,
    decompress: sec1::Decompress,
}

const fn ecdsa_verification(
    curve: CurveId,
    hash: HashId,
    encoding: EcdsaEncoding,
) -> VerificationAlgorithm {
    let ecdsa = Ecdsa {
        curve,
        hash,
        encoding,
    };
    let parse = with_ecdsa!(ecdsa, |C, H, E| parse_ecdsa::<C, H, E> as _);
    let decompress: sec1::Decompress = match curve {
        CurveId::P256 => p256::PublicKey::decompress,
        CurveId::P384 => p384::PublicKey::decompress,
        CurveId::P521 => p521::PublicKey::decompress,
    };
    VerificationAlgorithm {
        ecdsa,
        parse,
        decompress,
    }
}

pub struct PublicKey {
    key: Key,
    algorithm: low::ZeroableRef<VerificationAlgorithm>,
    point: EncodedPoint,
}

impl PublicKey {
    /// Parses an X9.62 point for `algorithm`, uncompressed, compressed, or
    /// hybrid, refusing a malformed key before any signature arrives.
    ///
    /// A compressed or hybrid point is decompressed: the key's bytes are
    /// always the uncompressed point. A hybrid point whose prefix disagrees
    /// with the parity of its y is refused.
    pub fn new(algorithm: &'static VerificationAlgorithm, point: &[u8]) -> Result<Self, Error> {
        let mut decompressed = [0; MAX_UNCOMPRESSED_PUBLIC_KEY_LEN];
        let point = sec1::uncompressed(point, algorithm.decompress, &mut decompressed)?;
        Ok(Self {
            key: (algorithm.parse)(point)?,
            algorithm: low::ZeroableRef::new(algorithm),
            point: EncodedPoint::copy_from(point)?,
        })
    }

    /// Parses a public key for `algorithm` from its `SubjectPublicKeyInfo`
    /// DER, refusing one that names another algorithm or curve.
    ///
    /// It names `id-ecPublicKey` and the algorithm's curve, and its point
    /// is read as [`Self::new`] reads one: it may be compressed (RFC 5480)
    /// or hybrid.
    pub fn from_spki(algorithm: &'static VerificationAlgorithm, der: &[u8]) -> Result<Self, Error> {
        let curve = Some(asn1::Any::ObjectId(curve_oid(algorithm.ecdsa.curve)));
        Self::new(
            algorithm,
            spki::decode(der, &[&asn1::oid::id_ecPublicKey], curve)?,
        )
    }

    /// Encodes the public key as a `SubjectPublicKeyInfo`: `id-ecPublicKey`
    /// on its curve, with its uncompressed point.
    #[cfg(feature = "alloc")]
    pub fn to_spki(&self) -> Spki {
        let curve = Some(asn1::Any::ObjectId(curve_oid(
            self.algorithm.get().ecdsa.curve,
        )));
        Spki::encoded(spki::encode(
            self.as_ref(),
            &asn1::oid::id_ecPublicKey,
            curve,
            &mut [0; MAX_CURVE_SPKI_LEN],
        ))
    }

    /// The algorithm this key verifies with.
    pub fn algorithm(&self) -> &'static VerificationAlgorithm {
        self.algorithm.get()
    }

    /// Verifies `signature` over `message`, refusing a malformed signature.
    ///
    /// ECDSA signatures are malleable: `(r, s)` and `(r, n - s)` both verify,
    /// so don't identify a message by its signature's bytes.
    pub fn verify(&self, message: &[u8], signature: &[u8]) -> Result<(), Error> {
        on_key!(&self.key, |key| key.verify(message, signature))
    }

    /// Verifies `signature` over the message `digest` hashes.
    ///
    /// Returns [`Error::Unsupported`] if the digest's hash differs from the key's.
    pub fn verify_digest(&self, digest: &Digest, signature: &[u8]) -> Result<(), Error> {
        let digest = self.check_digest(digest)?;
        on_key!(&self.key, |key| key.verify_digest(digest, signature))
    }

    fn check_digest<'a>(&self, digest: &'a Digest) -> Result<&'a [u8], Error> {
        match (self.algorithm.get().ecdsa.hash, digest.id()) {
            (HashId::Sha256, Id::Sha256)
            | (HashId::Sha384, Id::Sha384)
            | (HashId::Sha512, Id::Sha512) => Ok(digest.as_ref()),
            _ => Err(Error::Unsupported),
        }
    }
}

impl AsRef<[u8]> for PublicKey {
    fn as_ref(&self) -> &[u8] {
        self.point.as_ref()
    }
}

pub struct Signature(Buffer<SIGNATURE_MAX_LEN>);

const SIGNATURE_MAX_LEN: usize = 3 + 2 * (2 + MAX_SCALAR_LEN + 1);

const fn ecdsa_signing(verification: &'static VerificationAlgorithm) -> SigningAlgorithm {
    let ecdsa = verification.ecdsa;
    SigningAlgorithm {
        verification,
        load: with_ecdsa!(ecdsa, |C, H, E| KeyPair::load::<C, H, E> as _),
    }
}

pub struct SigningAlgorithm {
    verification: &'static VerificationAlgorithm,
    // The only path to the algorithm's code, as `VerificationAlgorithm`'s.
    load: fn(&'static Self, EcdsaSource<'_>) -> Result<KeyPair, Error>,
}

enum EcdsaSource<'a> {
    Generate,
    Pkcs8(&'a [u8]),
    Sec1(&'a [u8]),
    Scalar {
        scalar: &'a [u8],
        public_key: &'a [u8],
    },
}

pub struct KeyPair {
    key: EcdsaKey,
    algorithm: low::ZeroableRef<SigningAlgorithm>,
    public: PublicKey,
}

enum EcdsaKey {
    P256(EcdsaPair<P256>),
    P384(EcdsaPair<P384>),
    P521(EcdsaPair<P521>),
}

struct EcdsaPair<C: EcdsaCurve> {
    signing: ecdsa::SigningKey<C>,
    ops: low::ZeroableRef<EcdsaOps<C>>,
}

struct EcdsaOps<C: EcdsaCurve> {
    sign: Sign<ecdsa::SigningKey<C>>,
    sign_digest: Sign<ecdsa::SigningKey<C>>,
    to_pkcs8: Write<ecdsa::SigningKey<C>>,
    to_scalar: Write<ecdsa::SigningKey<C>>,
}

macro_rules! on_ecdsa {
    ($key_pair:expr, |$pair:ident| $body:expr) => {
        match &$key_pair.key {
            EcdsaKey::P256($pair) => $body,
            EcdsaKey::P384($pair) => $body,
            EcdsaKey::P521($pair) => $body,
        }
    };
}

impl KeyPair {
    /// Generates a key pair for `algorithm` from the system random source.
    pub fn generate(algorithm: &'static SigningAlgorithm) -> Result<Self, Error> {
        (algorithm.load)(algorithm, EcdsaSource::Generate)
    }

    /// Loads a PKCS#8 v1 `ECPrivateKey` on `algorithm`'s curve.
    pub fn from_pkcs8(algorithm: &'static SigningAlgorithm, der: &[u8]) -> Result<Self, Error> {
        (algorithm.load)(algorithm, EcdsaSource::Pkcs8(der))
    }

    /// Loads a SEC1 (RFC 5915) `ECPrivateKey` on `algorithm`'s curve.
    ///
    /// This refuses PKCS#8, which [`Self::from_pkcs8`] takes: a caller always
    /// knows which of the two it holds.
    pub fn from_sec1(algorithm: &'static SigningAlgorithm, der: &[u8]) -> Result<Self, Error> {
        (algorithm.load)(algorithm, EcdsaSource::Sec1(der))
    }

    /// Loads a fixed-length big-endian private scalar, refused unless
    /// `public_key`, an X9.62 uncompressed, compressed, or hybrid point, is
    /// its public key.
    ///
    /// This suits a JWK's `d` and `x`/`y`; prefer [`Self::from_pkcs8`] for
    /// stored keys.
    pub fn from_scalar_and_public_key(
        algorithm: &'static SigningAlgorithm,
        scalar: &[u8],
        public_key: &[u8],
    ) -> Result<Self, Error> {
        let source = EcdsaSource::Scalar { scalar, public_key };
        (algorithm.load)(algorithm, source)
    }

    /// Loads a key pair for `algorithm`, whose curve, hash, and encoding are `C`,
    /// `H`, and `E`, and derives its public key.
    #[expect(clippy::expect_used, reason = "the point is the one just encoded")]
    fn load<C: EcdsaCurve, H: SignatureHash, E: Encoding>(
        algorithm: &'static SigningAlgorithm,
        source: EcdsaSource<'_>,
    ) -> Result<Self, Error> {
        let signing = match source {
            EcdsaSource::Generate => ecdsa::SigningKey::<C>::generate(),
            EcdsaSource::Pkcs8(der) => ecdsa::SigningKey::from_pkcs8_der(der),
            EcdsaSource::Sec1(der) => ecdsa::SigningKey::from_sec1_der(der),
            EcdsaSource::Scalar { scalar, public_key } => {
                ecdsa::SigningKey::from_private_key_and_public_key(scalar, public_key)
            }
        }?;
        // A loader that checked a given public key kept it, so only a key
        // without one costs a scalar multiplication here.
        let point = signing.public_key_uncompressed();
        let public = PublicKey {
            key: C::key(EcdsaVerifier::parse::<H, E>(point.as_ref()).expect("its own point")),
            algorithm: low::ZeroableRef::new(algorithm.verification),
            point,
        };
        let ops = const {
            &EcdsaOps {
                sign: E::sign::<C, H>,
                sign_digest: E::sign_digest::<C, H>,
                to_pkcs8: ecdsa::SigningKey::to_pkcs8_der,
                to_scalar: ecdsa::SigningKey::to_scalar,
            }
        };
        Ok(Self {
            key: C::pair(EcdsaPair {
                signing,
                ops: low::ZeroableRef::new(ops),
            }),
            algorithm: low::ZeroableRef::new(algorithm),
            public,
        })
    }

    /// The algorithm this key pair signs with.
    pub fn algorithm(&self) -> &'static SigningAlgorithm {
        self.algorithm.get()
    }

    /// Returns the public key, which verifies what this key pair signs.
    pub fn public_key(&self) -> &PublicKey {
        &self.public
    }

    /// Signs `message` with a fresh nonce.
    ///
    /// The nonce is RFC 6979's, with 16 random bytes mixed in, so signing one
    /// message twice gives two signatures, and signing fails if the random
    /// source does.
    pub fn sign(&self, message: &[u8]) -> Result<Signature, Error> {
        let mut output = [0; SIGNATURE_MAX_LEN];
        let signature = on_ecdsa!(self, |pair| (pair.ops.get().sign)(
            &pair.signing,
            &mut output,
            message
        ))?;
        Ok(Signature(Buffer::from_slice(signature)))
    }

    /// Signs the message `digest` hashes, with a fresh nonce.
    ///
    /// Returns [`Error::Unsupported`] if the digest's hash differs from the key's.
    pub fn sign_digest(&self, digest: &Digest) -> Result<Signature, Error> {
        let digest = self.public.check_digest(digest)?;
        let mut output = [0; SIGNATURE_MAX_LEN];
        let signature = on_ecdsa!(self, |pair| (pair.ops.get().sign_digest)(
            &pair.signing,
            &mut output,
            digest
        ))?;
        Ok(Signature(Buffer::from_slice(signature)))
    }

    /// Encodes the private key as PKCS#8.
    #[cfg(feature = "alloc")]
    pub fn to_pkcs8(&self) -> Pkcs8 {
        let mut output = [0; MAX_CURVE_PKCS8_LEN];
        Pkcs8::encoded(on_ecdsa!(self, |pair| (pair.ops.get().to_pkcs8)(
            &pair.signing,
            &mut output
        )))
    }

    /// Encodes the private key as a big-endian scalar exactly the curve's
    /// length, as a JWK's `d` and SEC1's `privateKey` hold it.
    ///
    /// This is what [`Self::from_scalar_and_public_key`] loads; prefer
    /// [`Self::to_pkcs8`] for stored keys.
    pub fn to_scalar(&self) -> Scalar {
        let _entry = low::Entry::new_secret();
        let mut output = [0; MAX_SCALAR_LEN];
        Scalar(Buffer::encoded(on_ecdsa!(self, |pair| (pair
            .ops
            .get()
            .to_scalar)(
            &pair.signing,
            &mut output
        ))))
    }

    /// Encodes the private key as a SEC1 (RFC 5915) `ECPrivateKey` naming
    /// its curve and holding its public key, as OpenSSL writes it.
    ///
    /// This is what [`Self::from_sec1`] loads; [`Self::to_pkcs8`] holds the
    /// same `ECPrivateKey` without its curve, which PKCS#8 names instead.
    #[expect(
        clippy::expect_used,
        reason = "the buffers are sized for the largest key"
    )]
    pub fn to_sec1(&self) -> Sec1 {
        let _entry = low::Entry::new_secret();
        let mut output = [0; MAX_SCALAR_LEN];
        let scalar = on_ecdsa!(self, |pair| (pair.ops.get().to_scalar)(
            &pair.signing,
            &mut output
        ))
        .expect("sized for the largest key");
        let curve = curve_oid(self.public.algorithm.get().ecdsa.curve);
        Sec1(Buffer::encoded(sec1::encode(
            scalar,
            self.public.as_ref(),
            Some(curve),
            &mut [0; sec1::MAX_LEN],
        )))
    }
}

pub(crate) mod sign {
    use super::*;

    /// ECDSA on P-256 with SHA-256, ASN.1 signatures.
    pub static P256_SHA256_ASN1: SigningAlgorithm = ecdsa_signing(&verify::P256_SHA256_ASN1);

    /// ECDSA on P-256 with SHA-384, ASN.1 signatures.
    pub static P256_SHA384_ASN1: SigningAlgorithm = ecdsa_signing(&verify::P256_SHA384_ASN1);

    /// ECDSA on P-256 with SHA-512, ASN.1 signatures.
    pub static P256_SHA512_ASN1: SigningAlgorithm = ecdsa_signing(&verify::P256_SHA512_ASN1);

    /// ECDSA on P-384 with SHA-256, ASN.1 signatures.
    pub static P384_SHA256_ASN1: SigningAlgorithm = ecdsa_signing(&verify::P384_SHA256_ASN1);

    /// ECDSA on P-384 with SHA-384, ASN.1 signatures.
    pub static P384_SHA384_ASN1: SigningAlgorithm = ecdsa_signing(&verify::P384_SHA384_ASN1);

    /// ECDSA on P-384 with SHA-512, ASN.1 signatures.
    pub static P384_SHA512_ASN1: SigningAlgorithm = ecdsa_signing(&verify::P384_SHA512_ASN1);

    /// ECDSA on P-521 with SHA-256, ASN.1 signatures.
    pub static P521_SHA256_ASN1: SigningAlgorithm = ecdsa_signing(&verify::P521_SHA256_ASN1);

    /// ECDSA on P-521 with SHA-384, ASN.1 signatures.
    pub static P521_SHA384_ASN1: SigningAlgorithm = ecdsa_signing(&verify::P521_SHA384_ASN1);

    /// ECDSA on P-521 with SHA-512, ASN.1 signatures.
    pub static P521_SHA512_ASN1: SigningAlgorithm = ecdsa_signing(&verify::P521_SHA512_ASN1);

    /// ECDSA on P-256 with SHA-256, fixed-length `r || s` signatures (JWS's ES256).
    pub static P256_SHA256_FIXED: SigningAlgorithm = ecdsa_signing(&verify::P256_SHA256_FIXED);

    /// ECDSA on P-256 with SHA-384, fixed-length `r || s` signatures.
    pub static P256_SHA384_FIXED: SigningAlgorithm = ecdsa_signing(&verify::P256_SHA384_FIXED);

    /// ECDSA on P-256 with SHA-512, fixed-length `r || s` signatures.
    pub static P256_SHA512_FIXED: SigningAlgorithm = ecdsa_signing(&verify::P256_SHA512_FIXED);

    /// ECDSA on P-384 with SHA-256, fixed-length `r || s` signatures.
    pub static P384_SHA256_FIXED: SigningAlgorithm = ecdsa_signing(&verify::P384_SHA256_FIXED);

    /// ECDSA on P-384 with SHA-384, fixed-length `r || s` signatures (JWS's ES384).
    pub static P384_SHA384_FIXED: SigningAlgorithm = ecdsa_signing(&verify::P384_SHA384_FIXED);

    /// ECDSA on P-384 with SHA-512, fixed-length `r || s` signatures.
    pub static P384_SHA512_FIXED: SigningAlgorithm = ecdsa_signing(&verify::P384_SHA512_FIXED);

    /// ECDSA on P-521 with SHA-256, fixed-length `r || s` signatures.
    pub static P521_SHA256_FIXED: SigningAlgorithm = ecdsa_signing(&verify::P521_SHA256_FIXED);

    /// ECDSA on P-521 with SHA-384, fixed-length `r || s` signatures.
    pub static P521_SHA384_FIXED: SigningAlgorithm = ecdsa_signing(&verify::P521_SHA384_FIXED);

    /// ECDSA on P-521 with SHA-512, fixed-length `r || s` signatures (JWS's ES512).
    pub static P521_SHA512_FIXED: SigningAlgorithm = ecdsa_signing(&verify::P521_SHA512_FIXED);
}

fn curve_oid(curve: CurveId) -> asn1::ObjectId {
    match curve {
        CurveId::P256 => P256::oid(),
        CurveId::P384 => P384::oid(),
        CurveId::P521 => P521::oid(),
    }
}

    pub static P256_SHA256_ASN1: VerificationAlgorithm =
        ecdsa_verification(CurveId::P256, HashId::Sha256, EcdsaEncoding::Asn1);

    pub static P384_SHA384_ASN1: VerificationAlgorithm =
        ecdsa_verification(CurveId::P384, HashId::Sha384, EcdsaEncoding::Asn1);

    pub static P521_SHA512_ASN1: VerificationAlgorithm =
        ecdsa_verification(CurveId::P521, HashId::Sha512, EcdsaEncoding::Asn1);

    pub static P256_SHA256_FIXED: VerificationAlgorithm =
        ecdsa_verification(CurveId::P256, HashId::Sha256, EcdsaEncoding::Fixed);

    pub static P384_SHA384_FIXED: VerificationAlgorithm =
        ecdsa_verification(CurveId::P384, HashId::Sha384, EcdsaEncoding::Fixed);

    pub static P521_SHA512_FIXED: VerificationAlgorithm =
        ecdsa_verification(CurveId::P521, HashId::Sha512, EcdsaEncoding::Fixed);

    pub static P256_SHA384_ASN1: VerificationAlgorithm =
        ecdsa_verification(CurveId::P256, HashId::Sha384, EcdsaEncoding::Asn1);

    pub static P256_SHA512_ASN1: VerificationAlgorithm =
        ecdsa_verification(CurveId::P256, HashId::Sha512, EcdsaEncoding::Asn1);

    pub static P384_SHA256_ASN1: VerificationAlgorithm =
        ecdsa_verification(CurveId::P384, HashId::Sha256, EcdsaEncoding::Asn1);

    pub static P384_SHA512_ASN1: VerificationAlgorithm =
        ecdsa_verification(CurveId::P384, HashId::Sha512, EcdsaEncoding::Asn1);

    pub static P521_SHA256_ASN1: VerificationAlgorithm =
        ecdsa_verification(CurveId::P521, HashId::Sha256, EcdsaEncoding::Asn1);

    pub static P521_SHA384_ASN1: VerificationAlgorithm =
        ecdsa_verification(CurveId::P521, HashId::Sha384, EcdsaEncoding::Asn1);

    pub static P256_SHA384_FIXED: VerificationAlgorithm =
        ecdsa_verification(CurveId::P256, HashId::Sha384, EcdsaEncoding::Fixed);

    pub static P256_SHA512_FIXED: VerificationAlgorithm =
        ecdsa_verification(CurveId::P256, HashId::Sha512, EcdsaEncoding::Fixed);

    pub static P384_SHA256_FIXED: VerificationAlgorithm =
        ecdsa_verification(CurveId::P384, HashId::Sha256, EcdsaEncoding::Fixed);

    pub static P384_SHA512_FIXED: VerificationAlgorithm =
        ecdsa_verification(CurveId::P384, HashId::Sha512, EcdsaEncoding::Fixed);

    pub static P521_SHA256_FIXED: VerificationAlgorithm =
        ecdsa_verification(CurveId::P521, HashId::Sha256, EcdsaEncoding::Fixed);

    pub static P521_SHA384_FIXED: VerificationAlgorithm =
        ecdsa_verification(CurveId::P521, HashId::Sha384, EcdsaEncoding::Fixed);

pub(crate) type Decompress = for<'a> fn(&[u8], &'a mut [u8]) -> Result<&'a [u8], Error>;

pub(crate) fn uncompressed<'a>(
    encoded: &'a [u8],
    decompress: Decompress,
    output: &'a mut [u8],
) -> Result<&'a [u8], Error> {
    match encoded.first() {
        Some(0x04) => Ok(encoded),
        Some(0x02 | 0x03) => decompress(encoded, output),
        Some(0x06 | 0x07) => hybrid(encoded, output),
        Some(_) => Err(KeyFormatError::PointEncoding.into()),
        None => Err(KeyFormatError::WrongLength.into()),
    }
}

```

The model departs from the Rust in these ways, and adds no axiom:

- `P256C`, `P384C`, and `P521C` are the translated `Curve` impls for `P256`,
  `P384`, and `P521`.
- A `VerificationAlgorithm` is its `parse` and its `decompress`;
  `with_ecdsa!` gives `verify::P256_SHA256_FIXED`
  `parse_ecdsa::<P256, Sha256, Fixed>`, `verify::P384_SHA384_FIXED`
  `parse_ecdsa::<P384, Sha384, Fixed>`, `verify::P521_SHA512_FIXED`
  `parse_ecdsa::<P521, Sha512, Fixed>`, `verify::P256_SHA256_ASN1`
  `parse_ecdsa::<P256, Sha256, Asn1>`, `verify::P384_SHA384_ASN1`
  `parse_ecdsa::<P384, Sha384, Asn1>`, and `verify::P521_SHA512_ASN1`
  `parse_ecdsa::<P521, Sha512, Asn1>`, and `ecdsa_verification` the P-256
  ones `p256::PublicKey::decompress`, the P-384 ones
  `p384::PublicKey::decompress`, and the P-521 ones
  `p521::PublicKey::decompress`. Its `ecdsa` metadata is left out. The
  statics that pair a curve with another curve's hash share one model of
  `parse_ecdsa`, given the curve and its ops' `verify`.
- `sec1::uncompressed` calls the `decompress` it is given directly, and
  `PublicKey::new`'s steps after it are `PublicKey.from_uncompressed`, so
  that theorems can state them apart.
- A `Key::P256` whose `EcdsaVerifier`'s ops `parse::<Sha256, Fixed>` built is
  `Key.P256Sha256Fixed`, holding its `VerifyingKey`, and `PublicKey::verify`
  calls those ops' `verify`, `Fixed::verify::<P256, Sha256>`, which is
  `VerifyingKey::verify::<Sha256>`, directly; likewise a `Key::P384` whose
  ops `parse::<Sha384, Fixed>` built is `Key.P384Sha384Fixed`, verified by
  `VerifyingKey::verify::<Sha384>`, and a `Key::P521` whose ops
  `parse::<Sha512, Fixed>` built is `Key.P521Sha512Fixed`, verified by
  `VerifyingKey::verify::<Sha512>`. A key whose ops `parse::<Sha256, Asn1>`,
  `parse::<Sha384, Asn1>`, or `parse::<Sha512, Asn1>` built is
  `Key.P256Sha256Asn1`, `Key.P384Sha384Asn1`, or `Key.P521Sha512Asn1`,
  verified by `Asn1::verify`, which is
  `VerifyingKey::verify_asn1`: `parse` builds every
  `VerifyOps`, a clone keeps its ops, and they are read only through
  `ops.get()`. Every other key is `Other`, holding what `verify` does for it:
  for another hash, its ops' `verify` of the key `parse` read.
  `ZeroableRef`, which holds the ops, is left out.
- A `PublicKey`'s `algorithm` points to the verification descriptor passed
  to `new` or the verification descriptor of the algorithm passed to `load`.
  The signing descriptor on `KeyPair` is also omitted. Only the unmodelled
  accessors, digest checks, formatting and
  encoders read it, so it is left out.
- `KeyPair::load` factors the shared curve loader over signing and verifying
  wrappers. The three canonical fixed-width descriptors use their dedicated
  `EcdsaKey` and `Key` constructors. The six cross-digest fixed-width
  descriptors use `EcdsaKey.Other` with
  `SigningKey::sign`, and `Key.Other` around the matching verifier.
- The nine ASN.1 signing descriptors use `EcdsaKey.Other` with the private
  opaque `unmodelledAsn1Sign`, while their verification wrappers use the
  dedicated ASN.1 keys or `Key.Other` for cross-digest hashes. The opaque
  signing operation is intentionally unmodelled and always fails.
- `admin/prove` checks that the quotes hold every mention of `Key::` and
  `EcdsaKey::`, every `VerifyOps`, `EcdsaOps`, and `EcdsaPair` built, every
  `Key` a clone builds, and every read of an `ops`.
- `EcdsaPublicKey` models `from_spki` with each descriptor’s curve OID.
- `verify_digest`, `sign_digest`, `to_spki`, and the `to_*`
  encoders, which no theorem here is about, are quoted only because they
  share their `impl`, and are not modelled, nor are the ops they read. So
  are the clones, which compute no result here.
- `.map(Signature)` is the identity: the translation's `Signature` is its
  `Buffer`.
- `?` is a `match`, since each error it passes on is already an `Error`.

Drops are not modelled, as everywhere in the translation.
`SIGNATURE_MAX_LEN` is 3 + 2 · (2 + 66 + 1) = 141, from P-521's 66-byte
`MAX_SCALAR_LEN`.
-/

/- P-521's `Curve` impl reaches its comb table, one 27 by 288 literal which
Lean's compiler leaves uncompiled, so the impl, and with it the dispatch that
names it, is noncomputable. Nothing here is run. -/
noncomputable section

namespace rind.x86_64

/-- P-256's `Curve` impl. -/
abbrev P256C : high.curve.Curve high.curve.P256 mid.p256.StaticPrivateKey mid.p256.VerifyingKey
    mid.p256.Scalar :=
  high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar

/-- SHA-256's `SignatureHash` impl. -/
abbrev Sha256Sig := high.hash.Sha256.Insts.RindHighHashSignatureHashSha256ContextSha256State

/-- P-384's `Curve` impl. -/
abbrev P384C : high.curve.Curve high.curve.P384 mid.p384.StaticPrivateKey mid.p384.VerifyingKey
    mid.p384.Scalar :=
  high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar

/-- SHA-384's `SignatureHash` impl. -/
abbrev Sha384Sig := high.hash.Sha384.Insts.RindHighHashSignatureHashSha384ContextSha384State

/-- P-521's `Curve` impl. -/
abbrev P521C : high.curve.Curve high.curve.P521 mid.p521.StaticPrivateKey mid.p521.VerifyingKey
    mid.p521.Scalar :=
  high.curve.P521.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar

/-- SHA-512's `SignatureHash` impl. -/
abbrev Sha512Sig := high.hash.Sha512.Insts.RindHighHashSignatureHashSha512ContextSha512State

/-- An ECDSA signing key on P-256. -/
abbrev P256SigningKey :=
  high.ecdsa.SigningKey high.curve.P256 mid.p256.StaticPrivateKey mid.p256.VerifyingKey mid.p256.Scalar

/-- An ECDSA verifying key on P-256. -/
abbrev P256VerifyingKey :=
  high.ecdsa.VerifyingKey high.curve.P256 mid.p256.StaticPrivateKey mid.p256.VerifyingKey mid.p256.Scalar

/-- An ECDSA signing key on P-384. -/
abbrev P384SigningKey :=
  high.ecdsa.SigningKey high.curve.P384 mid.p384.StaticPrivateKey mid.p384.VerifyingKey mid.p384.Scalar

/-- An ECDSA verifying key on P-384. -/
abbrev P384VerifyingKey :=
  high.ecdsa.VerifyingKey high.curve.P384 mid.p384.StaticPrivateKey mid.p384.VerifyingKey mid.p384.Scalar

/-- An ECDSA signing key on P-521. -/
abbrev P521SigningKey :=
  high.ecdsa.SigningKey high.curve.P521 mid.p521.StaticPrivateKey mid.p521.VerifyingKey mid.p521.Scalar

/-- An ECDSA verifying key on P-521. -/
abbrev P521VerifyingKey :=
  high.ecdsa.VerifyingKey high.curve.P521 mid.p521.StaticPrivateKey mid.p521.VerifyingKey mid.p521.Scalar

/-- `Key`, whose P-256 verifier `parse::<Sha256, Fixed>` built is
`P256Sha256Fixed`, and whose P-384 verifier `parse::<Sha384, Fixed>` built is
`P384Sha384Fixed`, and whose P-521 verifier `parse::<Sha512, Fixed>` built is
`P521Sha512Fixed`, and likewise for `Asn1`'s. -/
inductive high.signature.ecdsa.Key where
  | P256Sha256Fixed (key : P256VerifyingKey)
  | P384Sha384Fixed (key : P384VerifyingKey)
  | P521Sha512Fixed (key : P521VerifyingKey)
  | P256Sha256Asn1 (key : P256VerifyingKey)
  | P384Sha384Asn1 (key : P384VerifyingKey)
  | P521Sha512Asn1 (key : P521VerifyingKey)
  | Other (verify : Slice Std.U8 → Slice Std.U8 → Result (core.result.Result Unit error.Error))

/-- `PublicKey`. -/
structure high.signature.ecdsa.PublicKey where
  key : high.signature.ecdsa.Key
  point : high.ecdsa.EncodedPoint

/-- `VerificationAlgorithm`: its `parse`. -/
structure high.signature.ecdsa.VerificationAlgorithm where
  parse : Slice Std.U8 → Result (core.result.Result high.signature.ecdsa.Key error.Error)
  decompress : Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × Slice Std.U8)

/-- `EcdsaVerifier::<P256>::parse::<Sha256, Fixed>`, whose ops' `verify` is
`VerifyingKey::verify::<Sha256>`, as the `VerifyingKey` it holds. -/
def high.signature.ecdsa.EcdsaVerifier.parse_p256_sha256_fixed (point : Slice Std.U8) :
    Result (core.result.Result P256VerifyingKey error.Error) := do
  let r ← high.ecdsa.VerifyingKey.from_x962_uncompressed P256C point
  match r with
  | .Ok key => ok (.Ok key)
  | .Err e => ok (.Err e)

/-- `parse_ecdsa::<P256, Sha256, Fixed>`. -/
def high.signature.ecdsa.parse_ecdsa_p256_sha256_fixed (point : Slice Std.U8) :
    Result (core.result.Result high.signature.ecdsa.Key error.Error) := do
  let r ← high.signature.ecdsa.EcdsaVerifier.parse_p256_sha256_fixed point
  match r with
  | .Ok key => ok (.Ok (.P256Sha256Fixed key))
  | .Err e => ok (.Err e)

/-- The `verify::P256_SHA256_FIXED` static, whose parser is
`parse_ecdsa::<P256, Sha256, Fixed>`. -/
def high.signature.ecdsa.verify.P256_SHA256_FIXED : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa_p256_sha256_fixed, mid.p256.PublicKey.decompress⟩

/-- `EcdsaVerifier::<P384>::parse::<Sha384, Fixed>`, whose ops' `verify` is
`VerifyingKey::verify::<Sha384>`, as the `VerifyingKey` it holds. -/
def high.signature.ecdsa.EcdsaVerifier.parse_p384_sha384_fixed (point : Slice Std.U8) :
    Result (core.result.Result P384VerifyingKey error.Error) := do
  let r ← high.ecdsa.VerifyingKey.from_x962_uncompressed P384C point
  match r with
  | .Ok key => ok (.Ok key)
  | .Err e => ok (.Err e)

/-- `parse_ecdsa::<P384, Sha384, Fixed>`. -/
def high.signature.ecdsa.parse_ecdsa_p384_sha384_fixed (point : Slice Std.U8) :
    Result (core.result.Result high.signature.ecdsa.Key error.Error) := do
  let r ← high.signature.ecdsa.EcdsaVerifier.parse_p384_sha384_fixed point
  match r with
  | .Ok key => ok (.Ok (.P384Sha384Fixed key))
  | .Err e => ok (.Err e)

/-- The `verify::P384_SHA384_FIXED` static, whose parser is
`parse_ecdsa::<P384, Sha384, Fixed>`. -/
def high.signature.ecdsa.verify.P384_SHA384_FIXED : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa_p384_sha384_fixed, mid.p384.PublicKey.decompress⟩

/-- `EcdsaVerifier::<P256>::parse::<Sha256, Asn1>`, whose ops' `verify` is
`VerifyingKey::verify_asn1::<Sha256>`, as the `VerifyingKey` it holds. -/
def high.signature.ecdsa.EcdsaVerifier.parse_p256_sha256_asn1 (point : Slice Std.U8) :
    Result (core.result.Result P256VerifyingKey error.Error) := do
  let r ← high.ecdsa.VerifyingKey.from_x962_uncompressed P256C point
  match r with
  | .Ok key => ok (.Ok key)
  | .Err e => ok (.Err e)

/-- `parse_ecdsa::<P256, Sha256, Asn1>`. -/
def high.signature.ecdsa.parse_ecdsa_p256_sha256_asn1 (point : Slice Std.U8) :
    Result (core.result.Result high.signature.ecdsa.Key error.Error) := do
  let r ← high.signature.ecdsa.EcdsaVerifier.parse_p256_sha256_asn1 point
  match r with
  | .Ok key => ok (.Ok (.P256Sha256Asn1 key))
  | .Err e => ok (.Err e)

/-- The `verify::P256_SHA256_ASN1` static, whose parser is
`parse_ecdsa::<P256, Sha256, Asn1>`. -/
def high.signature.ecdsa.verify.P256_SHA256_ASN1 : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa_p256_sha256_asn1, mid.p256.PublicKey.decompress⟩

/-- `EcdsaVerifier::<P384>::parse::<Sha384, Asn1>`, whose ops' `verify` is
`VerifyingKey::verify_asn1::<Sha384>`, as the `VerifyingKey` it holds. -/
def high.signature.ecdsa.EcdsaVerifier.parse_p384_sha384_asn1 (point : Slice Std.U8) :
    Result (core.result.Result P384VerifyingKey error.Error) := do
  let r ← high.ecdsa.VerifyingKey.from_x962_uncompressed P384C point
  match r with
  | .Ok key => ok (.Ok key)
  | .Err e => ok (.Err e)

/-- `parse_ecdsa::<P384, Sha384, Asn1>`. -/
def high.signature.ecdsa.parse_ecdsa_p384_sha384_asn1 (point : Slice Std.U8) :
    Result (core.result.Result high.signature.ecdsa.Key error.Error) := do
  let r ← high.signature.ecdsa.EcdsaVerifier.parse_p384_sha384_asn1 point
  match r with
  | .Ok key => ok (.Ok (.P384Sha384Asn1 key))
  | .Err e => ok (.Err e)

/-- The `verify::P384_SHA384_ASN1` static, whose parser is
`parse_ecdsa::<P384, Sha384, Asn1>`. -/
def high.signature.ecdsa.verify.P384_SHA384_ASN1 : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa_p384_sha384_asn1, mid.p384.PublicKey.decompress⟩

/-- `EcdsaVerifier::<P521>::parse::<Sha512, Fixed>`, whose ops' `verify` is
`VerifyingKey::verify::<Sha512>`, as the `VerifyingKey` it holds. -/
def high.signature.ecdsa.EcdsaVerifier.parse_p521_sha512_fixed (point : Slice Std.U8) :
    Result (core.result.Result P521VerifyingKey error.Error) := do
  let r ← high.ecdsa.VerifyingKey.from_x962_uncompressed P521C point
  match r with
  | .Ok key => ok (.Ok key)
  | .Err e => ok (.Err e)

/-- `parse_ecdsa::<P521, Sha512, Fixed>`. -/
def high.signature.ecdsa.parse_ecdsa_p521_sha512_fixed (point : Slice Std.U8) :
    Result (core.result.Result high.signature.ecdsa.Key error.Error) := do
  let r ← high.signature.ecdsa.EcdsaVerifier.parse_p521_sha512_fixed point
  match r with
  | .Ok key => ok (.Ok (.P521Sha512Fixed key))
  | .Err e => ok (.Err e)

/-- The `verify::P521_SHA512_FIXED` static, whose parser is
`parse_ecdsa::<P521, Sha512, Fixed>`. -/
def high.signature.ecdsa.verify.P521_SHA512_FIXED : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa_p521_sha512_fixed, mid.p521.PublicKey.decompress⟩

/-- `EcdsaVerifier::<P521>::parse::<Sha512, Asn1>`, whose ops' `verify` is
`VerifyingKey::verify_asn1::<Sha512>`, as the `VerifyingKey` it holds. -/
def high.signature.ecdsa.EcdsaVerifier.parse_p521_sha512_asn1 (point : Slice Std.U8) :
    Result (core.result.Result P521VerifyingKey error.Error) := do
  let r ← high.ecdsa.VerifyingKey.from_x962_uncompressed P521C point
  match r with
  | .Ok key => ok (.Ok key)
  | .Err e => ok (.Err e)

/-- `parse_ecdsa::<P521, Sha512, Asn1>`. -/
def high.signature.ecdsa.parse_ecdsa_p521_sha512_asn1 (point : Slice Std.U8) :
    Result (core.result.Result high.signature.ecdsa.Key error.Error) := do
  let r ← high.signature.ecdsa.EcdsaVerifier.parse_p521_sha512_asn1 point
  match r with
  | .Ok key => ok (.Ok (.P521Sha512Asn1 key))
  | .Err e => ok (.Err e)

/-- The `verify::P521_SHA512_ASN1` static, whose parser is
`parse_ecdsa::<P521, Sha512, Asn1>`. -/
def high.signature.ecdsa.verify.P521_SHA512_ASN1 : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa_p521_sha512_asn1, mid.p521.PublicKey.decompress⟩

/-- `parse_ecdsa::<C, H, E>` for a pairing `Key` has no constructor for, whose
ops' `verify` is `verify`. -/
def high.signature.ecdsa.parse_ecdsa {C Priv Pub S : Type} (curve : high.curve.Curve C Priv Pub S)
    (verify : high.ecdsa.VerifyingKey C Priv Pub S → Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result Unit error.Error))
    (point : Slice Std.U8) : Result (core.result.Result high.signature.ecdsa.Key error.Error) := do
  let r ← high.ecdsa.VerifyingKey.from_x962_uncompressed curve point
  match r with
  | .Ok key => ok (.Ok (.Other (verify key)))
  | .Err e => ok (.Err e)

/-- The `verify::P256_SHA384_ASN1` static. -/
def high.signature.ecdsa.verify.P256_SHA384_ASN1 : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa P256C (high.ecdsa.VerifyingKey.verify_asn1 P256C Sha384Sig),
    mid.p256.PublicKey.decompress⟩

/-- The `verify::P256_SHA512_ASN1` static. -/
def high.signature.ecdsa.verify.P256_SHA512_ASN1 : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa P256C (high.ecdsa.VerifyingKey.verify_asn1 P256C Sha512Sig),
    mid.p256.PublicKey.decompress⟩

/-- The `verify::P384_SHA256_ASN1` static. -/
def high.signature.ecdsa.verify.P384_SHA256_ASN1 : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa P384C (high.ecdsa.VerifyingKey.verify_asn1 P384C Sha256Sig),
    mid.p384.PublicKey.decompress⟩

/-- The `verify::P384_SHA512_ASN1` static. -/
def high.signature.ecdsa.verify.P384_SHA512_ASN1 : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa P384C (high.ecdsa.VerifyingKey.verify_asn1 P384C Sha512Sig),
    mid.p384.PublicKey.decompress⟩

/-- The `verify::P521_SHA256_ASN1` static. -/
def high.signature.ecdsa.verify.P521_SHA256_ASN1 : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa P521C (high.ecdsa.VerifyingKey.verify_asn1 P521C Sha256Sig),
    mid.p521.PublicKey.decompress⟩

/-- The `verify::P521_SHA384_ASN1` static. -/
def high.signature.ecdsa.verify.P521_SHA384_ASN1 : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa P521C (high.ecdsa.VerifyingKey.verify_asn1 P521C Sha384Sig),
    mid.p521.PublicKey.decompress⟩

/-- The `verify::P256_SHA384_FIXED` static. -/
def high.signature.ecdsa.verify.P256_SHA384_FIXED : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa P256C (high.ecdsa.VerifyingKey.verify P256C Sha384Sig),
    mid.p256.PublicKey.decompress⟩

/-- The `verify::P256_SHA512_FIXED` static. -/
def high.signature.ecdsa.verify.P256_SHA512_FIXED : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa P256C (high.ecdsa.VerifyingKey.verify P256C Sha512Sig),
    mid.p256.PublicKey.decompress⟩

/-- The `verify::P384_SHA256_FIXED` static. -/
def high.signature.ecdsa.verify.P384_SHA256_FIXED : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa P384C (high.ecdsa.VerifyingKey.verify P384C Sha256Sig),
    mid.p384.PublicKey.decompress⟩

/-- The `verify::P384_SHA512_FIXED` static. -/
def high.signature.ecdsa.verify.P384_SHA512_FIXED : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa P384C (high.ecdsa.VerifyingKey.verify P384C Sha512Sig),
    mid.p384.PublicKey.decompress⟩

/-- The `verify::P521_SHA256_FIXED` static. -/
def high.signature.ecdsa.verify.P521_SHA256_FIXED : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa P521C (high.ecdsa.VerifyingKey.verify P521C Sha256Sig),
    mid.p521.PublicKey.decompress⟩

/-- The `verify::P521_SHA384_FIXED` static. -/
def high.signature.ecdsa.verify.P521_SHA384_FIXED : high.signature.ecdsa.VerificationAlgorithm :=
  ⟨high.signature.ecdsa.parse_ecdsa P521C (high.ecdsa.VerifyingKey.verify P521C Sha384Sig),
    mid.p521.PublicKey.decompress⟩

/-- `sec1::uncompressed`, calling `decompress` directly. -/
def high.sec1.uncompressed (encoded : Slice Std.U8)
    (decompress : Slice Std.U8 → Slice Std.U8 →
      Result ((core.result.Result (Slice Std.U8) error.Error) × Slice Std.U8))
    (output : Slice Std.U8) :
    Result ((core.result.Result (Slice Std.U8) error.Error) × Slice Std.U8) :=
  match encoded.val with
  | [] => ok (.Err (.KeyRejected .WrongLength), output)
  | tag :: _ =>
    if tag = 4#u8 then ok (.Ok encoded, output)
    else if tag = 2#u8 ∨ tag = 3#u8 then decompress encoded output
    else if tag = 6#u8 ∨ tag = 7#u8 then high.sec1.hybrid encoded output
    else ok (.Err (.KeyRejected .PointEncoding), output)

/-- `PublicKey::new` once `sec1::uncompressed` gave `point`. -/
def high.signature.ecdsa.PublicKey.from_uncompressed
    (algorithm : high.signature.ecdsa.VerificationAlgorithm) (point : Slice Std.U8) :
    Result (core.result.Result high.signature.ecdsa.PublicKey error.Error) := do
  let r ← algorithm.parse point
  match r with
  | .Err e => ok (.Err e)
  | .Ok key =>
    let p ← high.ecdsa.EncodedPoint.copy_from point
    match p with
    | .Ok point => ok (.Ok { key, point })
    | .Err e => ok (.Err e)

/-- `PublicKey::new`: its point as `sec1::uncompressed` reads it into a
buffer of `MAX_UNCOMPRESSED_PUBLIC_KEY_LEN`, 133, zero bytes, then
`from_uncompressed`. -/
def high.signature.ecdsa.PublicKey.new (algorithm : high.signature.ecdsa.VerificationAlgorithm)
    (point : Slice Std.U8) :
    Result (core.result.Result high.signature.ecdsa.PublicKey error.Error) := do
  let (u, _) ← high.sec1.uncompressed point algorithm.decompress
    (Array.to_slice (Array.repeat 133#usize 0#u8))
  match u with
  | .Err e => ok (.Err e)
  | .Ok point => high.signature.ecdsa.PublicKey.from_uncompressed algorithm point

/-- `PublicKey::verify`, whose P-256 verifier's `verify` is
`VerifyingKey::verify::<Sha256>`, P-384 verifier's
`VerifyingKey::verify::<Sha384>`, and P-521 verifier's
`VerifyingKey::verify::<Sha512>`, or for `Asn1`, `verify_asn1`. Those pairs
are the dedicated constructors; another curve and hash combination calls the
stored verifier callback through `Key.Other`. -/
def high.signature.ecdsa.PublicKey.verify (self : high.signature.ecdsa.PublicKey)
    (message signature : Slice Std.U8) : Result (core.result.Result Unit error.Error) :=
  match self.key with
  | .P256Sha256Fixed key => high.ecdsa.VerifyingKey.verify P256C Sha256Sig key message signature
  | .P384Sha384Fixed key => high.ecdsa.VerifyingKey.verify P384C Sha384Sig key message signature
  | .P521Sha512Fixed key => high.ecdsa.VerifyingKey.verify P521C Sha512Sig key message signature
  | .P256Sha256Asn1 key => high.ecdsa.VerifyingKey.verify_asn1 P256C Sha256Sig key message signature
  | .P384Sha384Asn1 key => high.ecdsa.VerifyingKey.verify_asn1 P384C Sha384Sig key message signature
  | .P521Sha512Asn1 key => high.ecdsa.VerifyingKey.verify_asn1 P521C Sha512Sig key message signature
  | .Other verify => verify message signature

/-- `PublicKey`'s `AsRef<[u8]>`. -/
def high.signature.ecdsa.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
    (self : high.signature.ecdsa.PublicKey) : Result (Slice Std.U8) :=
  high.ecdsa.EncodedPoint.Insts.CoreConvertAsRefSliceU8.as_ref self.point

/-- `EcdsaKey`, whose P-256 pair `load::<P256, Sha256, Fixed>` built is
`P256Sha256Fixed`, and whose P-384 pair `load::<P384, Sha384, Fixed>` built
is `P384Sha384Fixed`, and whose P-521 pair `load::<P521, Sha512, Fixed>`
built is `P521Sha512Fixed`. -/
inductive high.signature.ecdsa.EcdsaKey where
  | P256Sha256Fixed (signing : P256SigningKey)
  | P384Sha384Fixed (signing : P384SigningKey)
  | P521Sha512Fixed (signing : P521SigningKey)
  | Other (sign : Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result (Slice Std.U8) error.Error × Slice Std.U8))

/-- `KeyPair`. -/
structure high.signature.ecdsa.KeyPair where
  key : high.signature.ecdsa.EcdsaKey
  «public» : high.signature.ecdsa.PublicKey

/-- `EcdsaSource`. -/
inductive high.signature.ecdsa.EcdsaSource where
  | Generate
  | Pkcs8 (der : Slice Std.U8)
  | Sec1 (der : Slice Std.U8)
  | Scalar (scalar public_key : Slice Std.U8)

namespace high.signature.ecdsa

/-- `SigningAlgorithm` loads an ECDSA key pair from hostile input. -/
structure SigningAlgorithm where
  load : EcdsaSource → Result (core.result.Result KeyPair error.Error)

/-- `KeyPair::load` attaches signing and verification keys to loaded material. -/
def KeyPair.load {C Priv Pub S : Type} (curve : high.curve.Curve C Priv Pub S)
    (wrapSigning : high.ecdsa.SigningKey C Priv Pub S → EcdsaKey)
    (wrapVerifying : high.ecdsa.VerifyingKey C Priv Pub S → Key)
    (source : EcdsaSource) : Result (core.result.Result KeyPair error.Error) := do
  let signing ← match source with
    | .Generate => high.ecdsa.SigningKey.generate curve
    | .Pkcs8 der => high.ecdsa.SigningKey.from_pkcs8_der curve der
    | .Sec1 der => high.ecdsa.SigningKey.from_sec1_der curve der
    | .Scalar scalar public_key =>
      high.ecdsa.SigningKey.from_private_key_and_public_key curve scalar public_key
  match signing with
  | .Err e => ok (.Err e)
  | .Ok signing =>
    let point ← high.ecdsa.SigningKey.public_key_uncompressed curve signing
    let s ← high.ecdsa.EncodedPoint.Insts.CoreConvertAsRefSliceU8.as_ref point
    let r ← high.ecdsa.VerifyingKey.from_x962_uncompressed curve s
    let key ← core.result.Result.expect error.Error.Insts.CoreFmtDebug r (toStr "its own point")
    ok (.Ok { key := wrapSigning signing, «public» := { key := wrapVerifying key, point } })

namespace sign

opaque unmodelledAsn1Sign :
    Slice Std.U8 → Slice Std.U8 → Result (core.result.Result (Slice Std.U8) error.Error × Slice Std.U8) :=
  fun _ _ => fail .panic

def P256_SHA256_ASN1 : SigningAlgorithm :=
  ⟨KeyPair.load P256C (fun signing => .Other unmodelledAsn1Sign)
    (fun key => .P256Sha256Asn1 key)⟩
def P256_SHA384_ASN1 : SigningAlgorithm :=
  ⟨KeyPair.load P256C (fun signing => .Other unmodelledAsn1Sign)
    (fun key => .Other (high.ecdsa.VerifyingKey.verify_asn1 P256C Sha384Sig key))⟩
def P256_SHA512_ASN1 : SigningAlgorithm :=
  ⟨KeyPair.load P256C (fun signing => .Other unmodelledAsn1Sign)
    (fun key => .Other (high.ecdsa.VerifyingKey.verify_asn1 P256C Sha512Sig key))⟩
def P384_SHA256_ASN1 : SigningAlgorithm :=
  ⟨KeyPair.load P384C (fun signing => .Other unmodelledAsn1Sign)
    (fun key => .Other (high.ecdsa.VerifyingKey.verify_asn1 P384C Sha256Sig key))⟩
def P384_SHA384_ASN1 : SigningAlgorithm :=
  ⟨KeyPair.load P384C (fun signing => .Other unmodelledAsn1Sign)
    (fun key => .P384Sha384Asn1 key)⟩
def P384_SHA512_ASN1 : SigningAlgorithm :=
  ⟨KeyPair.load P384C (fun signing => .Other unmodelledAsn1Sign)
    (fun key => .Other (high.ecdsa.VerifyingKey.verify_asn1 P384C Sha512Sig key))⟩
def P521_SHA256_ASN1 : SigningAlgorithm :=
  ⟨KeyPair.load P521C (fun signing => .Other unmodelledAsn1Sign)
    (fun key => .Other (high.ecdsa.VerifyingKey.verify_asn1 P521C Sha256Sig key))⟩
def P521_SHA384_ASN1 : SigningAlgorithm :=
  ⟨KeyPair.load P521C (fun signing => .Other unmodelledAsn1Sign)
    (fun key => .Other (high.ecdsa.VerifyingKey.verify_asn1 P521C Sha384Sig key))⟩
def P521_SHA512_ASN1 : SigningAlgorithm :=
  ⟨KeyPair.load P521C (fun signing => .Other unmodelledAsn1Sign)
    (fun key => .P521Sha512Asn1 key)⟩

def P256_SHA256_FIXED : SigningAlgorithm :=
  ⟨KeyPair.load P256C (fun signing => .P256Sha256Fixed signing)
    (fun key => .P256Sha256Fixed key)⟩
def P256_SHA384_FIXED : SigningAlgorithm :=
  ⟨KeyPair.load P256C (fun signing => .Other (high.ecdsa.SigningKey.sign P256C Sha384Sig signing))
    (fun key => .Other (high.ecdsa.VerifyingKey.verify P256C Sha384Sig key))⟩
def P256_SHA512_FIXED : SigningAlgorithm :=
  ⟨KeyPair.load P256C (fun signing => .Other (high.ecdsa.SigningKey.sign P256C Sha512Sig signing))
    (fun key => .Other (high.ecdsa.VerifyingKey.verify P256C Sha512Sig key))⟩
def P384_SHA256_FIXED : SigningAlgorithm :=
  ⟨KeyPair.load P384C (fun signing => .Other (high.ecdsa.SigningKey.sign P384C Sha256Sig signing))
    (fun key => .Other (high.ecdsa.VerifyingKey.verify P384C Sha256Sig key))⟩
def P384_SHA384_FIXED : SigningAlgorithm :=
  ⟨KeyPair.load P384C (fun signing => .P384Sha384Fixed signing)
    (fun key => .P384Sha384Fixed key)⟩
def P384_SHA512_FIXED : SigningAlgorithm :=
  ⟨KeyPair.load P384C (fun signing => .Other (high.ecdsa.SigningKey.sign P384C Sha512Sig signing))
    (fun key => .Other (high.ecdsa.VerifyingKey.verify P384C Sha512Sig key))⟩
def P521_SHA256_FIXED : SigningAlgorithm :=
  ⟨KeyPair.load P521C (fun signing => .Other (high.ecdsa.SigningKey.sign P521C Sha256Sig signing))
    (fun key => .Other (high.ecdsa.VerifyingKey.verify P521C Sha256Sig key))⟩
def P521_SHA384_FIXED : SigningAlgorithm :=
  ⟨KeyPair.load P521C (fun signing => .Other (high.ecdsa.SigningKey.sign P521C Sha384Sig signing))
    (fun key => .Other (high.ecdsa.VerifyingKey.verify P521C Sha384Sig key))⟩
def P521_SHA512_FIXED : SigningAlgorithm :=
  ⟨KeyPair.load P521C (fun signing => .P521Sha512Fixed signing)
    (fun key => .P521Sha512Fixed key)⟩


end sign
end high.signature.ecdsa

/-- `KeyPair::generate`. -/
def high.signature.ecdsa.KeyPair.generate (algorithm : high.signature.ecdsa.SigningAlgorithm) :
    Result (core.result.Result high.signature.ecdsa.KeyPair error.Error) :=
  algorithm.load .Generate

/-- `KeyPair::from_pkcs8`. -/
def high.signature.ecdsa.KeyPair.from_pkcs8 (algorithm : high.signature.ecdsa.SigningAlgorithm)
    (der : Slice Std.U8) : Result (core.result.Result high.signature.ecdsa.KeyPair error.Error) :=
  algorithm.load (.Pkcs8 der)

/-- `KeyPair::from_sec1`. -/
def high.signature.ecdsa.KeyPair.from_sec1 (algorithm : high.signature.ecdsa.SigningAlgorithm)
    (der : Slice Std.U8) : Result (core.result.Result high.signature.ecdsa.KeyPair error.Error) :=
  algorithm.load (.Sec1 der)

/-- `KeyPair::from_scalar_and_public_key`. -/
def high.signature.ecdsa.KeyPair.from_scalar_and_public_key
    (algorithm : high.signature.ecdsa.SigningAlgorithm) (scalar public_key : Slice Std.U8) :
    Result (core.result.Result high.signature.ecdsa.KeyPair error.Error) :=
  algorithm.load (.Scalar scalar public_key)

/-- `KeyPair::public_key`. -/
def high.signature.ecdsa.KeyPair.public_key (self : high.signature.ecdsa.KeyPair) :
    Result high.signature.ecdsa.PublicKey :=
  ok self.«public»

/-- `KeyPair::sign`, whose P-256 ops' `sign` is `SigningKey::sign::<Sha256>`,
P-384 ops' `SigningKey::sign::<Sha384>`, and P-521 ops'
`SigningKey::sign::<Sha512>`. -/
def high.signature.ecdsa.KeyPair.sign (self : high.signature.ecdsa.KeyPair) (message : Slice Std.U8) :
    Result (core.result.Result high.signature.ecdsa.Signature error.Error) := do
  let sign : Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result (Slice Std.U8) error.Error × Slice Std.U8) := match self.key with
    | .P256Sha256Fixed signing => high.ecdsa.SigningKey.sign P256C Sha256Sig signing
    | .P384Sha384Fixed signing => high.ecdsa.SigningKey.sign P384C Sha384Sig signing
    | .P521Sha512Fixed signing => high.ecdsa.SigningKey.sign P521C Sha512Sig signing
    | .Other sign => sign
  let (r, _) ← sign message (Array.repeat 141#usize 0#u8).to_slice
  match r with
  | .Err e => ok (.Err e)
  | .Ok signature =>
    let buffer ← high.signature.Buffer.from_slice 141#usize signature
    ok (.Ok buffer)

end rind.x86_64

end
