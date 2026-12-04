#![no_main]

//! Every public key loader against aws-lc-rs's, aws-lc's own for X25519
//! PKCS#8, which aws-lc-rs does not expose, or RustCrypto's for all twelve
//! SLH-DSA sets, which aws-lc lacks: the first byte picks the loader and the rest is its
//! input. Both must accept and refuse alike, except where an [`Expect`] names
//! a difference by design, and every key rind loads must re-encode to input
//! both load again as the same key. `rind::KeyPair::from_pkcs8`, which no
//! other library has, is checked against each type's own loader instead.
//!
//! RustCrypto, which shares no code with rind, reads each key rind loads, or
//! its re-encoding, as the same key: its `pkcs8` and NIST curves the EC,
//! Ed25519, and X25519 keys, its `rsa` the RSA keys, its `ml-kem` the
//! encapsulation keys, and its `ml-dsa` the ML-DSA keys, each verifying what
//! the other signs. The curves' and Ed25519's oracles for this tier derive
//! each public key from its private key.

use std::marker::PhantomData;
use std::sync::Mutex;

use aws_lc_rs::agreement::ParsedPublicKeyFormat as Format;
use aws_lc_rs::encoding::{AsBigEndian, AsDer};
use aws_lc_rs::signature::KeyPair as _;
use aws_lc_rs::{
    agreement as theirs_ecdh, kem as their_kem, rsa as their_rsa, signature as theirs,
};
use der::{element, elements, sequence, spki, spki_parameters, trailing};
use libfuzzer_sys::fuzz_target;
use rind::agreement as ours_ecdh;
use rind::kem as our_kem;
use rind::ml_dsa::{MlDsa44, MlDsa65, MlDsa87, ParameterSet};
use rind::slh_dsa::{
    self as our_slh_dsa, SlhDsaSha2_128f, SlhDsaSha2_128s, SlhDsaSha2_192f, SlhDsaSha2_192s,
    SlhDsaSha2_256f, SlhDsaSha2_256s, SlhDsaShake128f, SlhDsaShake128s, SlhDsaShake192f,
    SlhDsaShake192s, SlhDsaShake256f, SlhDsaShake256s,
};
use rind::{ecdsa, ed25519, ml_dsa, rsa as our_rsa};

mod der;
mod oracle;

fuzz_target!(|data: &[u8]| {
    let Some((&loader, input)) = data.split_first() else {
        return;
    };
    match loader {
        0 => ecdsa_pkcs8(&P256, input),
        1 => ecdsa_pkcs8(&P384, input),
        2 => ecdsa_pkcs8(&P521, input),
        3 => ecdsa_sec1(&P256, input),
        4 => ecdsa_sec1(&P384, input),
        5 => ecdsa_sec1(&P521, input),
        6 => ecdsa_scalar(&P256, input),
        7 => ecdsa_scalar(&P384, input),
        8 => ecdsa_scalar(&P521, input),
        9 => ecdsa_public(&P256, input),
        10 => ecdsa_public(&P384, input),
        11 => ecdsa_public(&P521, input),
        12 => rsa_private(
            input,
            our_rsa::KeyPair::from_pkcs8,
            their_rsa::KeyPair::from_pkcs8,
            trailing(input).into(),
        ),
        13 => rsa_private(
            input,
            our_rsa::KeyPair::from_pkcs1,
            their_rsa::KeyPair::from_der,
            trailing(input).into(),
        ),
        14 => rsa_public(&RSA_1024, input),
        15 => rsa_public(&RSA_2048, input),
        16 => rsa_public(&RSA_3072, input),
        17 => rsa_components(&RSA_1024, input),
        18 => rsa_components(&RSA_2048, input),
        19 => rsa_components(&RSA_3072, input),
        20 => ed25519_pkcs8(input),
        21 => ed25519_seed(input),
        22 => ed25519_public(input),
        23 => mlkem_public(input),
        24 => ecdh_scalar(&X25519, input),
        25 => ecdh_scalar(&P256.ecdh, input),
        26 => ecdh_scalar(&P384.ecdh, input),
        27 => ecdh_scalar(&P521.ecdh, input),
        28 => x25519_pkcs8(input),
        29 => ecdsa_spki(&P256, input),
        30 => ecdsa_spki(&P384, input),
        31 => ecdsa_spki(&P521, input),
        32 => ed25519_spki(input),
        33 => rsa_spki(&RSA_2048, input),
        34 => ecdh_public(&X25519, input),
        35 => ecdh_public(&P256.ecdh, input),
        36 => ecdh_public(&P384.ecdh, input),
        37 => ecdh_public(&P521.ecdh, input),
        38 => ecdh_spki(&X25519, input),
        39 => ecdh_spki(&P256.ecdh, input),
        40 => ecdh_spki(&P384.ecdh, input),
        41 => ecdh_spki(&P521.ecdh, input),
        42 => agree_ed25519(
            ed25519::KeyPair::from_seed(input),
            theirs::Ed25519KeyPair::from_seed_unchecked(input),
            Expect::Agree,
        ),
        43 => ml_dsa_pkcs8::<MlDsa44>(&MLDSA_44, input),
        44 => ml_dsa_pkcs8::<MlDsa65>(&MLDSA_65, input),
        45 => ml_dsa_pkcs8::<MlDsa87>(&MLDSA_87, input),
        46 => ml_dsa_seed::<MlDsa44>(&MLDSA_44, input),
        47 => ml_dsa_seed::<MlDsa65>(&MLDSA_65, input),
        48 => ml_dsa_seed::<MlDsa87>(&MLDSA_87, input),
        49 => ml_dsa_public::<MlDsa44>(&MLDSA_44, input),
        50 => ml_dsa_public::<MlDsa65>(&MLDSA_65, input),
        51 => ml_dsa_public::<MlDsa87>(&MLDSA_87, input),
        52 => ml_dsa_spki::<MlDsa44>(&MLDSA_44, input),
        53 => ml_dsa_spki::<MlDsa65>(&MLDSA_65, input),
        54 => ml_dsa_spki::<MlDsa87>(&MLDSA_87, input),
        55 => slh_dsa_pkcs8::<SlhDsaSha2_128s, slh_dsa::Sha2_128s>(input),
        56 => slh_dsa_pkcs8::<SlhDsaShake128f, slh_dsa::Shake128f>(input),
        57 => slh_dsa_public::<SlhDsaSha2_128s, slh_dsa::Sha2_128s>(input),
        58 => slh_dsa_public::<SlhDsaShake128f, slh_dsa::Shake128f>(input),
        59 => slh_dsa_spki::<SlhDsaSha2_128s, slh_dsa::Sha2_128s>(input),
        60 => slh_dsa_spki::<SlhDsaShake128f, slh_dsa::Shake128f>(input),
        61 => any_pkcs8(input),
        // The other ten SLH-DSA sets, after the loaders above, so the
        // corpus keeps their numbers.
        62..=91 => slh_dsa_rest(loader - 62, input),
        // Signing under a fuzzer-chosen message and, for ML-DSA, context,
        // after the loaders above so that the corpus keeps their numbers.
        92 => ml_dsa_sign::<MlDsa44>(&MLDSA_44, input),
        93 => ml_dsa_sign::<MlDsa65>(&MLDSA_65, input),
        94 => ml_dsa_sign::<MlDsa87>(&MLDSA_87, input),
        // Only the fast `f` sets: a signature in one of the `s` sets takes
        // seconds.
        95 => slh_dsa_sign::<SlhDsaSha2_128f, slh_dsa::Sha2_128f, 16>(input),
        96 => slh_dsa_sign::<SlhDsaSha2_192f, slh_dsa::Sha2_192f, 24>(input),
        97 => slh_dsa_sign::<SlhDsaSha2_256f, slh_dsa::Sha2_256f, 32>(input),
        98 => slh_dsa_sign::<SlhDsaShake128f, slh_dsa::Shake128f, 16>(input),
        99 => slh_dsa_sign::<SlhDsaShake192f, slh_dsa::Shake192f, 24>(input),
        100 => slh_dsa_sign::<SlhDsaShake256f, slh_dsa::Shake256f, 32>(input),
        _ => {}
    }
});

/// The `index`th loader of the SLH-DSA sets 55 to 60 leave out, three per
/// set: PKCS#8, the bare public key, and `SubjectPublicKeyInfo`.
fn slh_dsa_rest(index: u8, input: &[u8]) {
    macro_rules! sets {
        ($(($ours:ident, $theirs:ident)),*) => {{
            let loaders: &[[fn(&[u8]); 3]] = &[$([
                slh_dsa_pkcs8::<$ours, slh_dsa::$theirs>,
                slh_dsa_public::<$ours, slh_dsa::$theirs>,
                slh_dsa_spki::<$ours, slh_dsa::$theirs>,
            ]),*];
            loaders[usize::from(index / 3)][usize::from(index % 3)](input)
        }};
    }
    sets!(
        (SlhDsaSha2_128f, Sha2_128f),
        (SlhDsaSha2_192s, Sha2_192s),
        (SlhDsaSha2_192f, Sha2_192f),
        (SlhDsaSha2_256s, Sha2_256s),
        (SlhDsaSha2_256f, Sha2_256f),
        (SlhDsaShake128s, Shake128s),
        (SlhDsaShake192s, Shake192s),
        (SlhDsaShake192f, Shake192f),
        (SlhDsaShake256s, Shake256s),
        (SlhDsaShake256f, Shake256f)
    )
}

/// One curve's algorithms on each side, and its scalar's length.
struct Curve {
    ours: &'static ecdsa::SigningAlgorithm,
    ecdh: Ecdh,
    ours_verify: &'static ecdsa::VerificationAlgorithm,
    theirs: &'static theirs::EcdsaSigningAlgorithm,
    theirs_verify: &'static theirs::EcdsaVerificationAlgorithm,
    scalar_len: usize,
    /// RustCrypto's scalar of a SEC1 `ECPrivateKey`.
    sec1: fn(&[u8]) -> Option<Vec<u8>>,
}

const P256: Curve = Curve {
    ecdh: Ecdh {
        ours: &ours_ecdh::ECDH_P256,
        theirs: &theirs_ecdh::ECDH_P256,
        scalar_len: 32,
        public_key: |scalar| oracle::Nist::public_key(&oracle::p256(), scalar),
        pkcs8: rustcrypto_p256::pkcs8,
        point: rustcrypto_p256::point,
        spki: rustcrypto_p256::spki,
    },
    ours: &ecdsa::sign::P256_SHA256_ASN1,
    ours_verify: &ecdsa::verify::P256_SHA256_ASN1,
    theirs: &theirs::ECDSA_P256_SHA256_ASN1_SIGNING,
    theirs_verify: &theirs::ECDSA_P256_SHA256_ASN1,
    scalar_len: 32,
    sec1: rustcrypto_p256::sec1,
};

const P384: Curve = Curve {
    ecdh: Ecdh {
        ours: &ours_ecdh::ECDH_P384,
        theirs: &theirs_ecdh::ECDH_P384,
        scalar_len: 48,
        public_key: |scalar| oracle::Nist::public_key(&oracle::p384(), scalar),
        pkcs8: rustcrypto_p384::pkcs8,
        point: rustcrypto_p384::point,
        spki: rustcrypto_p384::spki,
    },
    ours: &ecdsa::sign::P384_SHA384_ASN1,
    ours_verify: &ecdsa::verify::P384_SHA384_ASN1,
    theirs: &theirs::ECDSA_P384_SHA384_ASN1_SIGNING,
    theirs_verify: &theirs::ECDSA_P384_SHA384_ASN1,
    scalar_len: 48,
    sec1: rustcrypto_p384::sec1,
};

const P521: Curve = Curve {
    ecdh: Ecdh {
        ours: &ours_ecdh::ECDH_P521,
        theirs: &theirs_ecdh::ECDH_P521,
        scalar_len: 66,
        public_key: |scalar| oracle::Nist::public_key(&oracle::p521(), scalar),
        pkcs8: rustcrypto_p521::pkcs8,
        point: rustcrypto_p521::point,
        spki: rustcrypto_p521::spki,
    },
    ours: &ecdsa::sign::P521_SHA512_ASN1,
    ours_verify: &ecdsa::verify::P521_SHA512_ASN1,
    theirs: &theirs::ECDSA_P521_SHA512_ASN1_SIGNING,
    theirs_verify: &theirs::ECDSA_P521_SHA512_ASN1,
    scalar_len: 66,
    sec1: rustcrypto_p521::sec1,
};

/// An agreement algorithm on each side, its scalar's length, and its
/// independent oracles.
struct Ecdh {
    ours: &'static ours_ecdh::Algorithm,
    theirs: &'static theirs_ecdh::Algorithm,
    scalar_len: usize,
    /// The oracle's public key of a scalar.
    public_key: fn(&[u8]) -> Vec<u8>,
    /// RustCrypto's scalar of a PKCS#8 document.
    pkcs8: fn(&[u8]) -> Option<Vec<u8>>,
    /// RustCrypto's uncompressed point of a bare one in any form it takes.
    point: fn(&[u8]) -> Option<Vec<u8>>,
    /// RustCrypto's uncompressed point of a `SubjectPublicKeyInfo`.
    spki: fn(&[u8]) -> Option<Vec<u8>>,
}

impl Ecdh {
    /// Whether this is a NIST curve's, whose points have X9.62's forms.
    fn nist(&self) -> bool {
        self.theirs != &theirs_ecdh::X25519
    }
}

const X25519: Ecdh = Ecdh {
    ours: &ours_ecdh::X25519,
    theirs: &theirs_ecdh::X25519,
    scalar_len: 32,
    public_key: |scalar| {
        let mut public = [0; 32];
        libcrux_curve25519::secret_to_public(&mut public, scalar.try_into().unwrap());
        public.to_vec()
    },
    // RFC 8410's `CurvePrivateKey`, an octet string of the scalar.
    pkcs8: |der| {
        let (oid, key) = rustcrypto_pkcs8(der)?;
        (oid == "1.3.101.110").then_some(key.strip_prefix(&[0x04, 0x20])?.to_vec())
    },
    // Any 32 bytes are a u-coordinate.
    point: |point| Some(point.to_vec()),
    spki: |der| {
        let (oid, key) = rustcrypto_spki(der)?;
        (oid == "1.3.101.110").then_some(key)
    },
};

/// RustCrypto's `pkcs8` reading of a PKCS#8 document: its algorithm's
/// object identifier and its private key's bytes.
fn rustcrypto_pkcs8(der: &[u8]) -> Option<(String, Vec<u8>)> {
    let info = pkcs8::PrivateKeyInfoRef::try_from(der).ok()?;
    let oid = info.algorithm.oid.to_string();
    Some((oid, info.private_key.as_bytes().to_vec()))
}

/// RustCrypto's `spki` reading of a `SubjectPublicKeyInfo`: its algorithm's
/// object identifier and its public key's bytes.
fn rustcrypto_spki(der: &[u8]) -> Option<(String, Vec<u8>)> {
    let info = pkcs8::SubjectPublicKeyInfoRef::try_from(der).ok()?;
    let key = info.subject_public_key.as_bytes()?.to_vec();
    Some((info.algorithm.oid.to_string(), key))
}

/// RustCrypto's reading of one NIST curve's encodings.
macro_rules! rustcrypto_curve {
    ($module:ident, $curve:ident) => {
        mod $module {
            use ::$curve::elliptic_curve::sec1::ToSec1Point;
            use ::$curve::pkcs8::{DecodePrivateKey, DecodePublicKey};

            pub fn pkcs8(der: &[u8]) -> Option<Vec<u8>> {
                let key = ::$curve::SecretKey::from_pkcs8_der(der).ok()?;
                Some(key.to_bytes().to_vec())
            }

            pub fn sec1(der: &[u8]) -> Option<Vec<u8>> {
                let key = ::$curve::SecretKey::from_sec1_der(der).ok()?;
                Some(key.to_bytes().to_vec())
            }

            pub fn point(point: &[u8]) -> Option<Vec<u8>> {
                let key = ::$curve::PublicKey::from_sec1_bytes(point).ok()?;
                Some(key.to_sec1_point(false).as_bytes().to_vec())
            }

            pub fn spki(der: &[u8]) -> Option<Vec<u8>> {
                let key = ::$curve::PublicKey::from_public_key_der(der).ok()?;
                Some(key.to_sec1_point(false).as_bytes().to_vec())
            }
        }
    };
}

rustcrypto_curve!(rustcrypto_p256, p256);
rustcrypto_curve!(rustcrypto_p384, p384);
rustcrypto_curve!(rustcrypto_p521, p521);

/// An RSA verification algorithm on each side, and its smallest modulus,
/// which rind checks as it verifies, as aws-lc-rs does.
struct Rsa {
    ours: &'static our_rsa::VerificationAlgorithm,
    theirs: &'static theirs::RsaParameters,
    min_bits: usize,
}

const RSA_1024: Rsa = Rsa {
    ours: &our_rsa::verify::legacy::PKCS1_1024_SHA256,
    theirs: &theirs::RSA_PKCS1_1024_8192_SHA256_FOR_LEGACY_USE_ONLY,
    min_bits: 1024,
};

const RSA_2048: Rsa = Rsa {
    ours: &our_rsa::verify::PKCS1_SHA256,
    theirs: &theirs::RSA_PKCS1_2048_8192_SHA256,
    min_bits: 2048,
};

const RSA_3072: Rsa = Rsa {
    ours: &our_rsa::verify::legacy::PKCS1_3072_SHA384,
    theirs: &theirs::RSA_PKCS1_3072_8192_SHA384,
    min_bits: 3072,
};

/// An ML-DSA parameter set's aws-lc-rs algorithms, RustCrypto's, and its
/// public key's length; rind's is a type.
struct MlDsa {
    theirs: &'static theirs::PqdsaSigningAlgorithm,
    theirs_verify: &'static theirs::PqdsaVerificationAlgorithm,
    independent: &'static dyn RustCryptoMlDsa,
    public_key_len: usize,
}

/// RustCrypto's ML-DSA in one parameter set.
trait RustCryptoMlDsa: Sync {
    /// The public key of a seed, and its deterministic signature over a
    /// message and context, or `None` for a context over 255 bytes.
    fn sign_with_seed(
        &self,
        seed: &[u8; 32],
        context: &[u8],
        message: &[u8],
    ) -> Option<(Vec<u8>, Vec<u8>)>;
    /// Whether a signature verifies over a message and context.
    fn verify(&self, public_key: &[u8], context: &[u8], message: &[u8], signature: &[u8]) -> bool;
}

impl<P: ::ml_dsa::MlDsaParams> RustCryptoMlDsa for PhantomData<fn() -> P> {
    fn sign_with_seed(
        &self,
        seed: &[u8; 32],
        context: &[u8],
        message: &[u8],
    ) -> Option<(Vec<u8>, Vec<u8>)> {
        let key = ::ml_dsa::ExpandedSigningKey::<P>::from_seed(&(*seed).into());
        let public = key.verifying_key().encode().to_vec();
        let signature = key.sign_deterministic(message, context).ok()?;
        Some((public, signature.encode().to_vec()))
    }

    fn verify(&self, public_key: &[u8], context: &[u8], message: &[u8], signature: &[u8]) -> bool {
        let (Ok(key), Ok(signature)) = (
            public_key.try_into(),
            ::ml_dsa::Signature::<P>::try_from(signature),
        ) else {
            return false;
        };
        ::ml_dsa::VerifyingKey::<P>::decode(key).verify_with_context(message, context, &signature)
    }
}

const MLDSA_44: MlDsa = MlDsa {
    theirs: &theirs::ML_DSA_44_SIGNING,
    theirs_verify: &theirs::ML_DSA_44,
    independent: &PhantomData::<fn() -> ::ml_dsa::MlDsa44>,
    public_key_len: 1312,
};

const MLDSA_65: MlDsa = MlDsa {
    theirs: &theirs::ML_DSA_65_SIGNING,
    theirs_verify: &theirs::ML_DSA_65,
    independent: &PhantomData::<fn() -> ::ml_dsa::MlDsa65>,
    public_key_len: 1952,
};

const MLDSA_87: MlDsa = MlDsa {
    theirs: &theirs::ML_DSA_87_SIGNING,
    theirs_verify: &theirs::ML_DSA_87,
    independent: &PhantomData::<fn() -> ::ml_dsa::MlDsa87>,
    public_key_len: 2592,
};

/// How rind's answer to an input may differ from aws-lc-rs's.
#[derive(Clone, Copy, PartialEq)]
enum Expect {
    /// Both take it or both refuse it.
    Agree,
    /// rind refuses it by design, though aws-lc-rs may take it.
    Refused,
    /// rind may refuse it where aws-lc-rs takes it, never the reverse.
    Stricter,
}

impl From<bool> for Expect {
    /// [`Expect::Refused`] if a difference by design applies, else
    /// [`Expect::Agree`].
    fn from(refused: bool) -> Self {
        match refused {
            true => Self::Refused,
            false => Self::Agree,
        }
    }
}

fn agree<A, B, E: std::fmt::Debug>(
    ours: &Result<A, rind::Error>,
    theirs: &Result<B, E>,
    expect: Expect,
) {
    let (ours, theirs) = (ours.as_ref().err(), theirs.as_ref().err());
    match expect {
        Expect::Agree => assert_eq!(
            ours.is_none(),
            theirs.is_none(),
            "rind: {ours:?}, aws-lc-rs: {theirs:?}"
        ),
        Expect::Refused => assert!(ours.is_some(), "rind took an input it refuses by design"),
        Expect::Stricter => assert!(
            ours.is_some() || theirs.is_none(),
            "rind took an input aws-lc-rs refused: {theirs:?}"
        ),
    }
}

/// The `privateKey` of the PKCS#8 document `input`.
fn pkcs8_private_key(input: &[u8]) -> Option<&[u8]> {
    let (tag, private_key) = elements(sequence(input)?).nth(2)?;
    (tag == 0x04).then_some(private_key)
}

/// Whether the PKCS#8 document `input` is version 2 with no `publicKey`.
fn pkcs8_v2_without_public_key(input: &[u8]) -> bool {
    let Some(contents) = sequence(input) else {
        return false;
    };
    let mut fields = elements(contents);
    fields.next() == Some((0x02, &[1][..])) && !fields.any(|(tag, _)| tag == 0x81)
}

/// The public key of the SEC1 `ECPrivateKey` `input`.
fn sec1_public_key(input: &[u8]) -> Option<&[u8]> {
    let (_, field) = elements(sequence(input)?).find(|(tag, _)| *tag == 0xa1)?;
    let (tag, bits, _) = element(field)?;
    (tag == 0x03).then_some(bits)?.strip_prefix(&[0])
}

/// Whether `point` is in X9.62's hybrid form, which aws-lc-rs takes
/// everywhere and rind takes only as a peer's key: its key-pair loaders and
/// ECDSA's `PublicKey::new` refuse it.
fn hybrid(point: &[u8]) -> bool {
    matches!(point.first(), Some(6 | 7))
}

/// `point` with a hybrid prefix made uncompressed, for RustCrypto's SEC1
/// parser, which has no hybrid form; rind and aws-lc-rs check the parity
/// bit this drops.
fn rustcrypto_point(point: &[u8]) -> Vec<u8> {
    let mut point = point.to_vec();
    if hybrid(&point) {
        point[0] = 4;
    }
    point
}

/// Splits `input` after a leading big-endian 16-bit length, for loaders
/// taking two values.
fn split(input: &[u8]) -> Option<(&[u8], &[u8])> {
    let (len, rest) = input.split_first_chunk::<2>()?;
    rest.split_at_checked(usize::from(u16::from_be_bytes(*len)))
}

fn ecdsa_pkcs8(curve: &Curve, input: &[u8]) {
    let ours = ecdsa::KeyPair::from_pkcs8(curve.ours, input);
    let theirs = theirs::EcdsaKeyPair::from_pkcs8(curve.theirs, input);
    let point = pkcs8_private_key(input).and_then(sec1_public_key);
    let refused = trailing(input) || point.is_some_and(hybrid);
    let ecdh = ours_ecdh::PrivateKey::from_pkcs8(curve.ecdh.ours, input);
    same_key(&ours, &ecdh);
    agree_ecdsa(curve, ours, theirs, refused.into());
}

/// An agreement key loads exactly the encodings an ECDSA key pair does, as
/// the same key.
fn same_key(
    ecdsa: &Result<ecdsa::KeyPair, rind::Error>,
    ecdh: &Result<ours_ecdh::PrivateKey, rind::Error>,
) {
    match (ecdsa, ecdh) {
        (Ok(ecdsa), Ok(ecdh)) => {
            assert_eq!(ecdsa.public_key().as_ref(), ecdh.public_key().as_ref());
        }
        (Err(ecdsa), Err(ecdh)) => assert_eq!(ecdsa, ecdh),
        (ecdsa, ecdh) => panic!(
            "ECDSA: {:?}, ECDH: {:?}",
            ecdsa.as_ref().err(),
            ecdh.as_ref().err()
        ),
    }
}

fn ecdsa_sec1(curve: &Curve, input: &[u8]) {
    let ours = ecdsa::KeyPair::from_sec1(curve.ours, input);
    let theirs = theirs::EcdsaKeyPair::from_private_key_der(curve.theirs, input);
    // aws-lc-rs's loader also takes PKCS#8; rind's caller always knows which
    // of the two it holds.
    let pkcs8 = theirs::EcdsaKeyPair::from_pkcs8(curve.theirs, input).is_ok();
    let refused = pkcs8 || trailing(input) || sec1_public_key(input).is_some_and(hybrid);
    let ecdh = ours_ecdh::PrivateKey::from_sec1(curve.ecdh.ours, input);
    same_key(&ours, &ecdh);
    agree_ecdsa(curve, ours, theirs, refused.into());
}

fn ecdh_scalar(ecdh: &Ecdh, input: &[u8]) {
    let (ours_algorithm, theirs_algorithm) = (ecdh.ours, ecdh.theirs);
    let ours = ours_ecdh::PrivateKey::from_scalar(ours_algorithm, input);
    let theirs = theirs_ecdh::PrivateKey::from_private_key(theirs_algorithm, input);
    agree(&ours, &theirs, Expect::Agree);
    let (Ok(ours), Ok(theirs)) = (ours, theirs) else {
        return;
    };
    let theirs_public = theirs.compute_public_key().unwrap();
    assert_eq!(ours.public_key().as_ref(), theirs_public.as_ref());
    assert_eq!(ours.public_key().as_ref(), (ecdh.public_key)(input));
    assert_eq!(ours.to_scalar().as_ref(), input);

    // PKCS#8 loads again as the same key, on both sides for a NIST curve,
    // whose PKCS#8 aws-lc-rs takes.
    let pkcs8 = ours.to_pkcs8();
    let again = ours_ecdh::PrivateKey::from_pkcs8(ours_algorithm, pkcs8.as_ref()).unwrap();
    assert_eq!(again.public_key().as_ref(), theirs_public.as_ref());
    assert_eq!((ecdh.pkcs8)(pkcs8.as_ref()).as_deref(), Some(input));
    if theirs_algorithm != &theirs_ecdh::X25519 {
        let theirs =
            theirs_ecdh::PrivateKey::from_private_key_der(theirs_algorithm, pkcs8.as_ref())
                .unwrap();
        assert_eq!(
            theirs.compute_public_key().unwrap().as_ref(),
            theirs_public.as_ref()
        );
    }
}

/// aws-lc-rs's agreement API takes no X25519 PKCS#8, so this checks rind
/// against aws-lc's own PKCS#8 parser: both take and refuse alike, but for
/// bytes after the document, which aws-lc leaves to its caller, and both
/// read the same scalar. A key rind loads re-encodes to input it loads
/// again as the same key, and to the input itself for a v1 document of only
/// its three required fields, with nothing after it: attributes, which the
/// loader skips, are not written back.
fn x25519_pkcs8(input: &[u8]) {
    let ours = ours_ecdh::PrivateKey::from_pkcs8(&ours_ecdh::X25519, input);
    let theirs = aws_lc_x25519_pkcs8(input);
    agree(&ours, &theirs, trailing(input).into());
    let Ok(ours) = ours else {
        return;
    };
    assert_eq!(
        Ok(ours.to_scalar().as_ref()),
        theirs.as_ref().map(|s| &s[..])
    );
    let pkcs8 = ours.to_pkcs8();
    let again = ours_ecdh::PrivateKey::from_pkcs8(&ours_ecdh::X25519, pkcs8.as_ref()).unwrap();
    assert_eq!(again.public_key().as_ref(), ours.public_key().as_ref());
    let scalar = ours.to_scalar();
    assert_eq!(
        (X25519.pkcs8)(pkcs8.as_ref()).as_deref(),
        Some(scalar.as_ref())
    );
    assert_eq!(
        ours.public_key().as_ref(),
        (X25519.public_key)(scalar.as_ref())
    );
    let fields: Vec<_> = elements(sequence(input).unwrap()).collect();
    if fields.len() == 3 && fields[0] == (0x02, &[0][..]) && !trailing(input) {
        assert_eq!(pkcs8.as_ref(), input);
    }
}

/// The scalar of the X25519 PKCS#8 document starting `der`, as aws-lc's
/// `EVP_parse_private_key` reads it.
fn aws_lc_x25519_pkcs8(der: &[u8]) -> Result<[u8; 32], &'static str> {
    // SAFETY: `cbs` borrows `der` only for the parse, and the key it
    // returns is freed once read.
    unsafe {
        let mut cbs = std::mem::MaybeUninit::<aws_lc_sys::CBS>::uninit();
        aws_lc_sys::CBS_init(cbs.as_mut_ptr(), der.as_ptr(), der.len());
        let key = aws_lc_sys::EVP_parse_private_key(cbs.as_mut_ptr());
        if key.is_null() {
            return Err("refused");
        }
        let mut scalar = [0u8; 32];
        let mut len = scalar.len();
        let read = aws_lc_sys::EVP_PKEY_id(key) == aws_lc_sys::NID_X25519
            && aws_lc_sys::EVP_PKEY_get_raw_private_key(key, scalar.as_mut_ptr(), &mut len) == 1
            && len == scalar.len();
        aws_lc_sys::EVP_PKEY_free(key);
        read.then_some(scalar).ok_or("not an X25519 key")
    }
}

fn ecdsa_scalar(curve: &Curve, input: &[u8]) {
    let Some((scalar, point)) = split(input) else {
        return;
    };
    let ours = ecdsa::KeyPair::from_scalar_and_public_key(curve.ours, scalar, point);
    let theirs = theirs::EcdsaKeyPair::from_private_key_and_public_key(curve.theirs, scalar, point);
    // aws-lc-rs takes leading zeros added or stripped, though its docs
    // require the curve's length.
    let refused = scalar.len() != curve.scalar_len || hybrid(point);
    agree_ecdsa(curve, ours, theirs, refused.into());
}

fn agree_ecdsa(
    curve: &Curve,
    ours: Result<ecdsa::KeyPair, rind::Error>,
    theirs: Result<theirs::EcdsaKeyPair, aws_lc_rs::error::KeyRejected>,
    expect: Expect,
) {
    agree(&ours, &theirs, expect);
    let Ok(ours) = ours else {
        return;
    };
    if let Ok(theirs) = &theirs {
        assert_eq!(ours.public_key().as_ref(), theirs.public_key().as_ref());
        let scalar = theirs.private_key().as_be_bytes().unwrap();
        assert_eq!(ours.to_scalar().as_ref(), scalar.as_ref());
    }

    // Each encoding loads again, on both sides, as the same key.
    let public = ours.public_key();
    let point = public.as_ref();
    let pkcs8 = ours.to_pkcs8();
    let again = ecdsa::KeyPair::from_pkcs8(curve.ours, pkcs8.as_ref()).unwrap();
    assert_eq!(again.public_key().as_ref(), point);
    let theirs = theirs::EcdsaKeyPair::from_pkcs8(curve.theirs, pkcs8.as_ref()).unwrap();
    assert_eq!(theirs.public_key().as_ref(), point);
    assert_eq!(
        ours.public_key().to_spki().as_ref(),
        theirs.public_key().as_der().unwrap().as_ref()
    );
    let sec1 = ours.to_sec1();
    let again = ecdsa::KeyPair::from_sec1(curve.ours, sec1.as_ref()).unwrap();
    assert_eq!(again.public_key().as_ref(), point);
    assert_eq!(
        sec1.as_ref(),
        theirs.private_key().as_der().unwrap().as_ref()
    );

    // The oracle derives the same point from the scalar, and RustCrypto
    // reads each encoding as the same key.
    let scalar = ours.to_scalar();
    assert_eq!((curve.ecdh.public_key)(scalar.as_ref()), point);
    assert_eq!(
        (curve.ecdh.pkcs8)(pkcs8.as_ref()).as_deref(),
        Some(scalar.as_ref())
    );
    assert_eq!(
        (curve.sec1)(sec1.as_ref()).as_deref(),
        Some(scalar.as_ref())
    );
    let spki = ours.public_key().to_spki();
    assert_eq!((curve.ecdh.spki)(spki.as_ref()).as_deref(), Some(point));

    // The scalar loads with the point uncompressed or compressed.
    let (x, y) = point[1..].split_at(point.len() / 2);
    let compressed = [&[0x02 | (y[y.len() - 1] & 1)][..], x].concat();
    for point in [point, &compressed] {
        ecdsa::KeyPair::from_scalar_and_public_key(curve.ours, scalar.as_ref(), point).unwrap();
        theirs::EcdsaKeyPair::from_private_key_and_public_key(curve.theirs, scalar.as_ref(), point)
            .unwrap();
    }
    ecdsa_public(curve, point);
    ecdsa_spki(curve, ours.public_key().to_spki().as_ref());
}

fn ecdsa_public(curve: &Curve, input: &[u8]) {
    let ours = ecdsa::PublicKey::new(curve.ours_verify, input);
    let theirs = theirs::ParsedPublicKey::new(curve.theirs_verify, input);
    // rind takes only the uncompressed point here: no consumer sends another
    // form, and a compressed one would cost a square root.
    let compressed = matches!(input.first(), Some(2 | 3));
    let refused = compressed || hybrid(input) || spki(input);
    agree(&ours, &theirs, refused.into());
    let Ok(ours) = ours else {
        return;
    };
    assert_eq!(ours.as_ref(), input);
    let again = ecdsa::PublicKey::new(curve.ours_verify, ours.as_ref()).unwrap();
    assert_eq!(again.as_ref(), input);
    assert_eq!((curve.ecdh.point)(input).as_deref(), Some(input));
}

fn rsa_private(
    input: &[u8],
    ours: fn(&[u8]) -> Result<our_rsa::KeyPair, rind::Error>,
    theirs: fn(&[u8]) -> Result<their_rsa::KeyPair, aws_lc_rs::error::KeyRejected>,
    expect: Expect,
) {
    use rsa::pkcs1::EncodeRsaPublicKey;
    use rsa::pkcs8::DecodePrivateKey;
    let (ours, theirs) = (ours(input), theirs(input));
    // rind loads a 2047-bit modulus, as ring does, which aws-lc refuses.
    let two_047 = ours.as_ref().is_ok_and(|key| {
        their_rsa::PublicKey::from_der(key.public_key().as_ref())
            .is_ok_and(|public| modulus_bits(&public) == 2047)
    });
    if two_047 {
        assert!(expect != Expect::Refused, "rind took an input it refuses");
        assert!(theirs.is_err(), "aws-lc-rs took a 2047-bit key");
    } else {
        agree(&ours, &theirs, expect);
    }
    let Ok(ours) = ours else {
        return;
    };
    let public = ours.public_key();
    if let Ok(theirs) = &theirs {
        assert_eq!(public.as_ref(), theirs.public_key().as_ref());
    }

    let pkcs8 = ours.to_pkcs8();
    let again = our_rsa::KeyPair::from_pkcs8(pkcs8.as_ref()).unwrap();
    assert_eq!(again.public_key().as_ref(), public.as_ref());
    if !two_047 {
        let theirs = their_rsa::KeyPair::from_pkcs8(pkcs8.as_ref()).unwrap();
        assert_eq!(theirs.public_key().as_ref(), public.as_ref());
        assert_eq!(
            ours.public_key().to_spki().as_ref(),
            theirs.public_key().as_der().unwrap().as_ref()
        );
    }

    // RustCrypto reads the same key, unless its primes are of such unequal
    // size as it refuses, and signs as rind does.
    if let Ok(independent) = rsa::PrivateKey::from_pkcs8_der(pkcs8.as_ref()) {
        let independent_public = independent.to_public_key().to_pkcs1_der().unwrap();
        assert_eq!(independent_public.as_bytes(), public.as_ref());
        let message = b"rind";
        let signature = ours.sign(&our_rsa::sign::PKCS1_SHA256, message).unwrap();
        let wanted = independent.pkcs1v15_sign::<sha2::Sha256>(message).unwrap();
        assert_eq!(signature.as_ref(), wanted);
    }
    rsa_public(&RSA_2048, public.as_ref());
    rsa_spki(&RSA_2048, public.to_spki().as_ref());
}

/// aws-lc-rs's key, if it takes `der` and its modulus is in rind's range,
/// 1017 to 8192 bits.
fn their_rsa_public(der: &[u8]) -> Result<their_rsa::PublicKey, &'static str> {
    let key = their_rsa::PublicKey::from_der(der).map_err(|_| "refused")?;
    match (1017..=8192).contains(&modulus_bits(&key)) {
        true => Ok(key),
        false => Err("modulus out of range"),
    }
}

fn modulus_bits(key: &their_rsa::PublicKey) -> usize {
    let modulus = key.modulus();
    let modulus = modulus.big_endian_without_leading_zero();
    modulus.len() * 8 - modulus.first().map_or(8, |b| b.leading_zeros() as usize)
}

/// rind refuses the key as it verifies with `rsa` exactly when its modulus
/// is below `rsa`'s floor, as aws-lc-rs refuses to verify with it.
fn rsa_floor(rsa: &Rsa, ours: &our_rsa::PublicKey, theirs: &their_rsa::PublicKey) {
    let refused = matches!(
        ours.verify(rsa.ours, b"", &[]),
        Err(rind::Error::KeyRejected(_))
    );
    assert_eq!(refused, modulus_bits(theirs) < rsa.min_bits);
}

fn rsa_public(rsa: &Rsa, input: &[u8]) {
    let ours = our_rsa::PublicKey::new(input);
    let theirs = their_rsa_public(input);
    // aws-lc-rs takes a `SubjectPublicKeyInfo` here too.
    let refused = spki(input) || trailing(input);
    agree(&ours, &theirs, refused.into());
    let Ok(ours) = ours else {
        return;
    };
    if let Ok(theirs) = &theirs {
        assert_eq!(ours.as_ref(), theirs.as_ref());
        rsa_floor(rsa, &ours, theirs);
    }
    rsa_reencode(rsa, &ours);
}

fn rsa_components(rsa: &Rsa, input: &[u8]) {
    let Some((n, e)) = split(input) else {
        return;
    };
    let ours = our_rsa::PublicKey::from_components(&our_rsa::PublicKeyComponents { n, e });
    // aws-lc-rs checks components only when it verifies, so their key is the
    // same components as DER. Both refuse an empty component or a leading
    // zero, which DER cannot carry.
    let theirs = match [n, e].iter().all(|x| x.first().is_some_and(|&b| b != 0)) {
        true => their_rsa_public(&rsa_public_key_der(n, e)),
        false => Err("leading zero"),
    };
    agree(&ours, &theirs, Expect::Agree);
    let Ok(ours) = ours else {
        return;
    };
    assert_eq!(ours.as_ref(), rsa_public_key_der(n, e));
    rsa_reencode(rsa, &ours);
}

/// `key`'s DER loads again on both sides, and as components on rind's.
fn rsa_reencode(rsa: &Rsa, key: &our_rsa::PublicKey) {
    use rsa::pkcs1::{DecodeRsaPublicKey, EncodeRsaPublicKey};
    use rsa::pkcs8::DecodePublicKey;
    let again = our_rsa::PublicKey::new(key.as_ref()).unwrap();
    assert_eq!(again.as_ref(), key.as_ref());
    // RustCrypto's decoders refuse a modulus under 1024 bits, so it reads
    // one of 1017 to 1023 bits, which rind loads, from its components.
    if key.modulus_bits() >= 1024 {
        let independent = rsa::PublicKey::from_pkcs1_der(key.as_ref()).unwrap();
        assert_eq!(independent.to_pkcs1_der().unwrap().as_bytes(), key.as_ref());
        let independent = rsa::PublicKey::from_public_key_der(key.to_spki().as_ref()).unwrap();
        assert_eq!(independent.to_pkcs1_der().unwrap().as_bytes(), key.as_ref());
    } else {
        let components = their_rsa::PublicKey::from_der(key.as_ref()).unwrap();
        let int = |x: &[u8]| rsa::BoxedUint::from_be_slice_vartime(x);
        let independent = rsa::PublicKey::new_with_size_limits(
            int(components.modulus().big_endian_without_leading_zero()),
            int(components.exponent().big_endian_without_leading_zero()),
            1017..=8192,
        )
        .unwrap();
        assert_eq!(independent.to_pkcs1_der().unwrap().as_bytes(), key.as_ref());
    }
    theirs::ParsedPublicKey::new(rsa.theirs, key.as_ref()).unwrap();

    let theirs = their_rsa::PublicKey::from_der(key.as_ref()).unwrap();
    rsa_floor(rsa, key, &theirs);
    let (n, e) = (theirs.modulus(), theirs.exponent());
    let components = our_rsa::PublicKeyComponents {
        n: n.big_endian_without_leading_zero(),
        e: e.big_endian_without_leading_zero(),
    };
    let again = our_rsa::PublicKey::from_components(&components).unwrap();
    assert_eq!(again.as_ref(), key.as_ref());
}

/// The PKCS#1 `RSAPublicKey` for `n` and `e`, each without leading zeros.
fn rsa_public_key_der(n: &[u8], e: &[u8]) -> Vec<u8> {
    fn element(tag: u8, body: &[u8]) -> Vec<u8> {
        let mut out = vec![tag];
        match body.len() {
            len @ 0..=0x7f => out.push(len as u8),
            len => {
                let len = len.to_be_bytes();
                let len = &len[len.iter().position(|&b| b != 0).unwrap()..];
                out.push(0x80 | len.len() as u8);
                out.extend_from_slice(len);
            }
        }
        out.extend_from_slice(body);
        out
    }
    let integer = |x: &[u8]| match x[0] & 0x80 {
        0 => element(0x02, x),
        _ => element(0x02, &[&[0], x].concat()),
    };
    element(0x30, &[integer(n), integer(e)].concat())
}

fn ed25519_pkcs8(input: &[u8]) {
    let ours = ed25519::KeyPair::from_pkcs8(input);
    let theirs = theirs::Ed25519KeyPair::from_pkcs8(input);
    let refused = trailing(input);
    agree_ed25519(ours, theirs, refused.into());
}

fn ed25519_seed(input: &[u8]) {
    let Some((seed, public)) = split(input) else {
        return;
    };
    let ours = ed25519::KeyPair::from_seed_and_public_key(seed, public);
    let theirs = theirs::Ed25519KeyPair::from_seed_and_public_key(seed, public);
    agree_ed25519(ours, theirs, Expect::Agree);
}

fn agree_ed25519(
    ours: Result<ed25519::KeyPair, rind::Error>,
    theirs: Result<theirs::Ed25519KeyPair, aws_lc_rs::error::KeyRejected>,
    expect: Expect,
) {
    agree(&ours, &theirs, expect);
    let Ok(ours) = ours else {
        return;
    };
    let public = ours.public_key();
    if let Ok(theirs) = &theirs {
        assert_eq!(public.as_ref(), theirs.public_key().as_ref());
        let seed = theirs.seed().unwrap();
        assert_eq!(
            ours.to_seed().as_ref(),
            seed.as_be_bytes().unwrap().as_ref()
        );
    }

    let pkcs8 = ours.to_pkcs8();
    let again = ed25519::KeyPair::from_pkcs8(pkcs8.as_ref()).unwrap();
    assert_eq!(again.public_key().as_ref(), public.as_ref());
    let theirs = theirs::Ed25519KeyPair::from_pkcs8(pkcs8.as_ref()).unwrap();
    assert_eq!(theirs.public_key().as_ref(), public.as_ref());
    assert_eq!(
        ours.public_key().to_spki().as_ref(),
        theirs.public_key().as_der().unwrap().as_ref()
    );
    let pkcs8v1 = ours.to_pkcs8v1();
    assert_eq!(pkcs8v1.as_ref(), theirs.to_pkcs8v1().unwrap().as_ref());

    // The oracle derives the same public key from the seed, and RustCrypto
    // reads each encoding as the same key.
    let seed = ours.to_seed();
    let seed: &[u8; 32] = seed.as_ref().try_into().unwrap();
    assert_eq!(public.as_ref(), oracle::ed25519::public_key(seed));
    let wrapped = [&[0x04, 0x20][..], seed].concat();
    for pkcs8 in [pkcs8.as_ref(), pkcs8v1.as_ref()] {
        let (oid, key) = rustcrypto_pkcs8(pkcs8).unwrap();
        assert_eq!((oid.as_str(), key), ("1.3.101.112", wrapped.clone()));
    }
    let (oid, key) = rustcrypto_spki(ours.public_key().to_spki().as_ref()).unwrap();
    assert_eq!((oid.as_str(), &key[..]), ("1.3.101.112", public.as_ref()));
    let again = ed25519::KeyPair::from_pkcs8(pkcs8v1.as_ref()).unwrap();
    assert_eq!(again.public_key().as_ref(), public.as_ref());
    let seed = ours.to_seed();
    ed25519::KeyPair::from_seed_and_public_key(seed.as_ref(), public.as_ref()).unwrap();
    let again = ed25519::KeyPair::from_seed(seed.as_ref()).unwrap();
    assert_eq!(again.public_key().as_ref(), public.as_ref());
    ed25519_public(public.as_ref());
    ed25519_spki(ours.public_key().to_spki().as_ref());
}

fn ed25519_public(input: &[u8]) {
    let ours = ed25519::PublicKey::new(input);
    let theirs = theirs::ParsedPublicKey::new(&theirs::ED25519, input);
    // aws-lc-rs takes a `SubjectPublicKeyInfo` for any length but 32, and
    // any 32 bytes, checking the point only when it verifies.
    let expect = match input.len() {
        32 => Expect::Stricter,
        _ => Expect::Refused,
    };
    agree(&ours, &theirs, expect);
    let Ok(ours) = ours else {
        return;
    };
    assert_eq!(ours.as_ref(), input);
    ed25519::PublicKey::new(ours.as_ref()).unwrap();
}

fn ed25519_spki(input: &[u8]) {
    let ours = ed25519::PublicKey::from_spki(input);
    let theirs = theirs::ParsedPublicKey::new(&theirs::ED25519, input);
    // aws-lc-rs takes any 32 bytes as a bare key, and checks the point only
    // when it verifies.
    let expect = match input.len() {
        32 => Expect::Refused,
        _ => Expect::Stricter,
    };
    agree(&ours, &theirs, expect);
    let Ok(ours) = ours else {
        return;
    };
    let spki = ours.to_spki();
    assert_eq!(spki.as_ref(), theirs.unwrap().as_der().unwrap().as_ref());
    let again = ed25519::PublicKey::from_spki(spki.as_ref()).unwrap();
    assert_eq!(again.as_ref(), ours.as_ref());
    ed25519_public(ours.as_ref());
}

fn ecdsa_spki(curve: &Curve, input: &[u8]) {
    let ours = ecdsa::PublicKey::from_spki(curve.ours_verify, input);
    let theirs = theirs::ParsedPublicKey::new(curve.theirs_verify, input);
    // aws-lc-rs takes a bare point here too, and a curve's explicit
    // parameters in place of its name.
    let refused = !spki(input) || trailing(input) || explicit_curve(input);
    agree(&ours, &theirs, refused.into());
    let Ok(ours) = ours else {
        return;
    };

    // The point is aws-lc-rs's and RustCrypto's, uncompressed, and each
    // encoding of it loads again on both sides as the same key.
    same_peer(&curve.ecdh, ours.as_ref(), input);
    let point = spki_point(input).unwrap();
    let rustcrypto = match hybrid(point) {
        true => (curve.ecdh.point)(&rustcrypto_point(point)),
        false => (curve.ecdh.spki)(input),
    };
    assert_eq!(rustcrypto.as_deref(), Some(ours.as_ref()));
    let again = ecdsa::PublicKey::new(curve.ours_verify, ours.as_ref()).unwrap();
    assert_eq!(again.as_ref(), ours.as_ref());
    let spki = ours.to_spki();
    let again = ecdsa::PublicKey::from_spki(curve.ours_verify, spki.as_ref()).unwrap();
    assert_eq!(again.as_ref(), ours.as_ref());
    let theirs = theirs::ParsedPublicKey::new(curve.theirs_verify, spki.as_ref()).unwrap();
    assert_eq!(theirs.as_der().unwrap().as_ref(), spki.as_ref());
}

fn rsa_spki(rsa: &Rsa, input: &[u8]) {
    let ours = our_rsa::PublicKey::from_spki(input);
    let theirs = their_rsa_public(input);
    // aws-lc-rs takes PKCS#1's `RSAPublicKey` here too.
    let refused = !spki(input) || spki_parameters(input) || trailing(input);
    agree(&ours, &theirs, refused.into());
    let Ok(ours) = ours else {
        return;
    };
    assert_eq!(ours.as_ref(), theirs.unwrap().as_ref());
    let spki = ours.to_spki();
    let again = our_rsa::PublicKey::from_spki(spki.as_ref()).unwrap();
    assert_eq!(again.as_ref(), ours.as_ref());
    rsa_reencode(rsa, &ours);
}

fn ecdh_public(ecdh: &Ecdh, input: &[u8]) {
    let ours = ours_ecdh::PublicKey::new(ecdh.ours, input);
    let theirs = their_ecdh_public(ecdh, input);
    // aws-lc-rs takes a `SubjectPublicKeyInfo` here too.
    let refused = theirs
        .as_ref()
        .is_ok_and(|key| key.format() == Format::X509);
    agree(&ours, &theirs, refused.into());
    let Ok(ours) = ours else {
        return;
    };
    if input.first() == Some(&4) || !ecdh.nist() {
        assert_eq!(ours.as_ref(), input);
    }
    ecdh_reencode(ecdh, &ours, input);
}

fn ecdh_spki(ecdh: &Ecdh, input: &[u8]) {
    let ours = ours_ecdh::PublicKey::from_spki(ecdh.ours, input);
    let theirs = their_ecdh_public(ecdh, input);
    // aws-lc-rs takes a bare point here too, and a curve's explicit
    // parameters in place of its name. rind takes WebCrypto's id-ecDH,
    // whatever aws-lc-rs makes of it.
    let refused = theirs
        .as_ref()
        .is_ok_and(|key| key.format() != Format::X509)
        || trailing(input)
        || explicit_curve(input);
    if !id_ecdh(input) {
        agree(&ours, &theirs, refused.into());
    }
    let Ok(ours) = ours else {
        return;
    };
    ecdh_reencode(ecdh, &ours, spki_point(input).unwrap());
}

/// aws-lc-rs's agreement key from `input`, which it takes as a
/// `SubjectPublicKeyInfo` or a bare point.
fn their_ecdh_public(
    ecdh: &Ecdh,
    input: &[u8],
) -> Result<theirs_ecdh::ParsedPublicKey, aws_lc_rs::error::KeyRejected> {
    theirs_ecdh::UnparsedPublicKey::new(ecdh.theirs, input).try_into()
}

/// `key`, which rind loaded from the bare point `point`, is aws-lc-rs's key
/// for the point, and each of its encodings loads again on both sides as
/// itself.
fn ecdh_reencode(ecdh: &Ecdh, key: &ours_ecdh::PublicKey, point: &[u8]) {
    same_peer(ecdh, key.as_ref(), point);
    // An X25519 key may start with any byte.
    let rustcrypto = match ecdh.nist() {
        true => rustcrypto_point(point),
        false => point.to_vec(),
    };
    assert_eq!((ecdh.point)(&rustcrypto).as_deref(), Some(key.as_ref()));
    let again = ours_ecdh::PublicKey::new(ecdh.ours, key.as_ref()).unwrap();
    assert_eq!(again.as_ref(), key.as_ref());
    let spki = key.to_spki();
    let again = ours_ecdh::PublicKey::from_spki(ecdh.ours, spki.as_ref()).unwrap();
    assert_eq!(again.as_ref(), key.as_ref());
    let theirs = their_ecdh_public(ecdh, spki.as_ref()).unwrap();
    assert!(theirs.format() == Format::X509);
    assert_eq!((ecdh.spki)(spki.as_ref()).as_deref(), Some(key.as_ref()));
}

/// Whether rind's key `ours` and aws-lc-rs's key from `theirs`, in any form
/// it takes, are the same key: each agrees on the same secret with a private
/// key of all 0x01 bytes, or both refuse.
fn same_peer(ecdh: &Ecdh, ours: &[u8], theirs: &[u8]) {
    let scalar = vec![1; ecdh.scalar_len];
    let ours = ours_ecdh::PrivateKey::from_scalar(ecdh.ours, &scalar)
        .unwrap()
        .agree(ours);
    let private = theirs_ecdh::PrivateKey::from_private_key(ecdh.theirs, &scalar).unwrap();
    let peer = theirs_ecdh::UnparsedPublicKey::new(ecdh.theirs, theirs);
    let theirs = theirs_ecdh::agree(&private, peer, "refused", |secret| Ok(secret.to_vec()));
    agree(&ours, &theirs, Expect::Agree);
    if let (Ok(ours), Ok(theirs)) = (ours, theirs) {
        assert_eq!(ours.as_ref(), theirs);
    }
}

/// The point in the `SubjectPublicKeyInfo` `input`.
fn spki_point(input: &[u8]) -> Option<&[u8]> {
    let (tag, bits) = elements(sequence(input)?).nth(1)?;
    (tag == 0x03).then_some(bits)?.strip_prefix(&[0])
}

/// The object identifier and parameters of the `SubjectPublicKeyInfo`
/// `input`'s algorithm.
fn spki_algorithm(input: &[u8]) -> Option<(&[u8], &[u8])> {
    let (tag, oid, parameters) = element(sequence(sequence(input)?)?)?;
    (tag == 0x06).then_some((oid, parameters))
}

/// Whether the `SubjectPublicKeyInfo` `input` gives its curve's parameters
/// in place of its name, which aws-lc-rs takes for a curve it knows.
fn explicit_curve(input: &[u8]) -> bool {
    spki_algorithm(input).is_some_and(|(_, parameters)| parameters.first() == Some(&0x30))
}

/// Whether the `SubjectPublicKeyInfo` `input` names id-ecDH, which WebCrypto
/// takes for an ECDH key.
fn id_ecdh(input: &[u8]) -> bool {
    spki_algorithm(input).is_some_and(|(oid, _)| oid == [0x2b, 0x81, 0x04, 0x01, 0x0c])
}

/// The input as an encapsulation key of each parameter set, of which its
/// length picks at most one.
fn mlkem_public(input: &[u8]) {
    use ml_kem::KeyExport;
    mlkem_public_of::<our_kem::MlKem512>(&their_kem::ML_KEM_512, input, |key| {
        let key = ml_kem::EncapsulationKey::<ml_kem::MlKem512>::new(key.try_into().ok()?);
        Some(key.ok()?.to_bytes().to_vec())
    });
    mlkem_public_of::<our_kem::MlKem768>(&their_kem::ML_KEM_768, input, |key| {
        let key = ml_kem::EncapsulationKey::<ml_kem::MlKem768>::new(key.try_into().ok()?);
        Some(key.ok()?.to_bytes().to_vec())
    });
    mlkem_public_of::<our_kem::MlKem1024>(&their_kem::ML_KEM_1024, input, |key| {
        let key = ml_kem::EncapsulationKey::<ml_kem::MlKem1024>::new(key.try_into().ok()?);
        Some(key.ok()?.to_bytes().to_vec())
    });
}

/// Both load `input` as an encapsulation key alike, and so does RustCrypto,
/// whose `independent` re-encodes it, or refuses it as `None`.
fn mlkem_public_of<A: our_kem::Algorithm>(
    algorithm: &'static their_kem::Algorithm<their_kem::AlgorithmId>,
    input: &[u8],
    independent: fn(&[u8]) -> Option<Vec<u8>>,
) {
    let ours = our_kem::EncapsulationKey::<A>::new(input);
    // aws-lc-rs checks the modulus only when it encapsulates.
    let theirs = their_kem::EncapsulationKey::new(algorithm, input)
        .map_err(|_| "refused")
        .and_then(|key| key.encapsulate().map(|_| key).map_err(|_| "modulus"));
    agree(&ours, &theirs, Expect::Agree);
    let independent = independent(input);
    assert_eq!(ours.is_ok(), independent.is_some());
    let Ok(ours) = ours else {
        return;
    };
    assert_eq!(ours.as_ref(), input);
    assert_eq!(independent.as_deref(), Some(input));
    let theirs = theirs.unwrap();
    assert_eq!(theirs.key_bytes().unwrap().as_ref(), input);
}

fn ml_dsa_pkcs8<P: ParameterSet>(set: &MlDsa, input: &[u8]) {
    let ours = ml_dsa::KeyPair::<P>::from_pkcs8(input);
    let theirs = theirs::PqdsaKeyPair::from_pkcs8(set.theirs, input);
    // aws-lc ignores what rind refuses: bytes after the document or after
    // its private key's CHOICE, a version 2 document's public key, and a
    // `both` key whose expanded form differs from its seed's in `K`, which
    // the public keys aws-lc compares leave out.
    agree(&ours, &theirs, Expect::Stricter);
    agree_ml_dsa(set, ours, theirs.ok());
}

fn ml_dsa_seed<P: ParameterSet>(set: &MlDsa, input: &[u8]) {
    let ours = ml_dsa::KeyPair::<P>::from_seed(input);
    let theirs = theirs::PqdsaKeyPair::from_seed(set.theirs, input);
    agree(&ours, &theirs, Expect::Agree);
    agree_ml_dsa(set, ours, theirs.ok());
}

/// A key pair rind loaded matches aws-lc-rs's, re-encodes to a document both
/// load as the same key, and signs as aws-lc-rs verifies, and the reverse.
fn agree_ml_dsa<P: ParameterSet>(
    set: &MlDsa,
    ours: Result<ml_dsa::KeyPair<P>, rind::Error>,
    theirs: Option<theirs::PqdsaKeyPair>,
) {
    let Ok(ours) = ours else {
        return;
    };
    let public = ours.public_key();
    if let Some(theirs) = &theirs {
        assert_eq!(public.as_ref(), theirs.public_key().as_ref());
    }

    let pkcs8 = ours.to_pkcs8();
    let again = ml_dsa::KeyPair::<P>::from_pkcs8(pkcs8.as_ref()).unwrap();
    assert_eq!(again.public_key().as_ref(), public.as_ref());
    let theirs = theirs::PqdsaKeyPair::from_pkcs8(set.theirs, pkcs8.as_ref()).unwrap();
    assert_eq!(theirs.public_key().as_ref(), public.as_ref());
    if let Some(seed) = ours.to_seed() {
        let again = ml_dsa::KeyPair::<P>::from_seed(seed.as_ref()).unwrap();
        assert_eq!(again.public_key().as_ref(), public.as_ref());
    }

    let message = b"rind";
    let signature = ours.sign(&[], message).unwrap();
    theirs::UnparsedPublicKey::new(set.theirs_verify, public.as_ref())
        .verify(message, signature.as_ref())
        .unwrap();
    let independent = set.independent;
    assert!(independent.verify(public.as_ref(), &[], message, signature.as_ref()));
    let mut signature = [0; 4627];
    let len = theirs.sign(message, &mut signature).unwrap();
    public.verify(&[], message, &signature[..len]).unwrap();

    // RustCrypto derives the same key from the seed, if rind holds it, and
    // rind verifies what it signs.
    if let Some(seed) = ours.to_seed() {
        let seed = seed.as_ref().try_into().unwrap();
        let (independent_public, signature) =
            independent.sign_with_seed(seed, &[], message).unwrap();
        assert_eq!(public.as_ref(), independent_public);
        public.verify(&[], message, &signature).unwrap();
    }

    ml_dsa_public::<P>(set, public.as_ref());
    ml_dsa_spki::<P>(set, public.to_spki().as_ref());
}

/// `seed || context length || context || message`, the length two bytes
/// little endian and clamped to what remains: a key from the seed signs the
/// message under the context, as RustCrypto and aws-lc-rs verify, and
/// verifies what they sign. FIPS 204 limits a context to 255 bytes, which
/// rind and RustCrypto both enforce; aws-lc-rs signs only the empty one.
fn ml_dsa_sign<P: ParameterSet>(set: &MlDsa, input: &[u8]) {
    let Some((seed, rest)) = input.split_first_chunk::<32>() else {
        return;
    };
    let Some((len, rest)) = rest.split_first_chunk::<2>() else {
        return;
    };
    let (context, message) = rest.split_at(usize::from(u16::from_le_bytes(*len)).min(rest.len()));
    let independent = set.independent;

    let ours = ml_dsa::KeyPair::<P>::from_seed(seed).unwrap();
    let public = ours.public_key();
    let signature = ours.sign(context, message);
    let theirs = independent.sign_with_seed(seed, context, message);
    if context.len() > 255 {
        assert_eq!(signature.err(), Some(rind::Error::WrongLength));
        assert!(theirs.is_none());
        // A valid signature under a short context is still refused under the
        // over-long one.
        let short = ours.sign(&context[..255], message).unwrap();
        assert!(public.verify(context, message, short.as_ref()).is_err());
        return;
    }
    let signature = signature.unwrap();
    let (theirs_public, theirs_signature) = theirs.unwrap();
    assert_eq!(public.as_ref(), theirs_public);

    // Each verifies what the other signs, under the context.
    public.verify(context, message, signature.as_ref()).unwrap();
    assert!(independent.verify(public.as_ref(), context, message, signature.as_ref()));
    public.verify(context, message, &theirs_signature).unwrap();
    if context.is_empty() {
        theirs::UnparsedPublicKey::new(set.theirs_verify, public.as_ref())
            .verify(message, signature.as_ref())
            .unwrap();
        let aws = theirs::PqdsaKeyPair::from_seed(set.theirs, seed).unwrap();
        let mut aws_signature = [0; 4627];
        let len = aws.sign(message, &mut aws_signature).unwrap();
        public.verify(&[], message, &aws_signature[..len]).unwrap();
    }

    // A signature binds its message, its context, and every byte of itself.
    let mut flipped = signature.as_ref().to_vec();
    let at = (message.len() + 31 * context.len()) % flipped.len();
    flipped[at] ^= 1 << (message.len() % 8);
    let longer = [message, &[0]].concat();
    let other_context = [context, &[0]].concat();
    for (context, message, signature) in [
        (context, message, &flipped[..]),
        (context, &longer[..], signature.as_ref()),
        (&other_context[..], message, signature.as_ref()),
    ] {
        assert!(public.verify(context, message, signature).is_err());
        assert!(!independent.verify(public.as_ref(), context, message, signature));
    }
}

/// `SK.seed || SK.prf || PK.seed || message`, each seed the parameter set's
/// `N` bytes: RustCrypto derives a key from them, which rind loads as the
/// same key, and each verifies what the other signs, as in
/// [`slh_dsa_pkcs8`]. rind's API signs only the empty context, so only the
/// message varies.
fn slh_dsa_sign<P: our_slh_dsa::ParameterSet, R: slh_dsa::ParameterSet, const N: usize>(
    input: &[u8],
) {
    use pkcs8::EncodePrivateKey;
    use slh_dsa::signature::Verifier;
    let Some((seeds, message)) = input.split_at_checked(3 * N) else {
        return;
    };
    // After the length check, so a short input does not spend the set's one
    // signature in a replay.
    if !sign_once::<P>("message") {
        return;
    }
    let (sk_seed, rest) = seeds.split_at(N);
    let (sk_prf, pk_seed) = rest.split_at(N);
    let theirs = slh_dsa::SigningKey::<R>::slh_keygen_internal(sk_seed, sk_prf, pk_seed);
    let ours =
        our_slh_dsa::KeyPair::<P>::from_pkcs8(theirs.to_pkcs8_der().unwrap().as_bytes()).unwrap();
    let public = ours.public_key();
    assert_eq!(public.as_ref(), theirs.as_ref().to_bytes().as_slice());

    let signature = ours.sign(message).unwrap();
    let their_view = slh_dsa::Signature::<R>::try_from(signature.as_ref()).unwrap();
    theirs.as_ref().verify(message, &their_view).unwrap();
    let signature = theirs.try_sign_with_context(message, b"", None).unwrap();
    public.verify(message, &signature.to_bytes()).unwrap();

    // A signature binds its message and every byte of itself.
    let mut flipped = signature.to_bytes().to_vec();
    let at = message.len() % flipped.len();
    flipped[at] ^= 1;
    assert!(public.verify(message, &flipped).is_err());
    assert!(
        public
            .verify(&[message, &[0]].concat(), &signature.to_bytes())
            .is_err()
    );
}

fn ml_dsa_public<P: ParameterSet>(set: &MlDsa, input: &[u8]) {
    let ours = ml_dsa::PublicKey::<P>::new(input);
    let theirs = theirs::ParsedPublicKey::new(set.theirs_verify, input);
    // aws-lc-rs also takes a `SubjectPublicKeyInfo`; any bytes of the raw
    // key's length are one.
    let expect = match input.len() == set.public_key_len {
        true => Expect::Agree,
        false => Expect::Refused,
    };
    agree(&ours, &theirs, expect);
    let Ok(ours) = ours else {
        return;
    };
    assert_eq!(ours.as_ref(), input);
    let spki = ours.to_spki();
    assert_eq!(spki.as_ref(), theirs.unwrap().as_der().unwrap().as_ref());
}

fn ml_dsa_spki<P: ParameterSet>(set: &MlDsa, input: &[u8]) {
    let ours = ml_dsa::PublicKey::<P>::from_spki(input);
    let theirs = theirs::ParsedPublicKey::new(set.theirs_verify, input);
    // aws-lc-rs also takes the raw key.
    let expect = match input.len() == set.public_key_len {
        true => Expect::Refused,
        false => Expect::Stricter,
    };
    agree(&ours, &theirs, expect);
    let Ok(ours) = ours else {
        return;
    };
    let spki = ours.to_spki();
    assert_eq!(spki.as_ref(), theirs.unwrap().as_der().unwrap().as_ref());
    let again = ml_dsa::PublicKey::<P>::from_spki(spki.as_ref()).unwrap();
    assert_eq!(again.as_ref(), ours.as_ref());
    ml_dsa_public::<P>(set, ours.as_ref());
}

fn slh_dsa_pkcs8<P: our_slh_dsa::ParameterSet, R: slh_dsa::ParameterSet>(input: &[u8]) {
    use pkcs8::{DecodePrivateKey, EncodePrivateKey};
    use slh_dsa::signature::Verifier;
    let ours = our_slh_dsa::KeyPair::<P>::from_pkcs8(input);
    // RustCrypto refuses a version 2 document without its public key, which
    // RFC 5958 allows and rind takes, so it reads rind's version 1 export of
    // that key instead.
    let theirs = match &ours {
        Ok(ours) if pkcs8_v2_without_public_key(input) => {
            slh_dsa::SigningKey::<R>::from_pkcs8_der(ours.to_pkcs8().as_ref())
        }
        _ => slh_dsa::SigningKey::<R>::from_pkcs8_der(input),
    };
    // RustCrypto takes what rind refuses: a `PK.root` that the seeds do not
    // make, a version 2 document's public key, and attributes.
    agree(&ours, &theirs, Expect::Stricter);
    let Ok(ours) = ours else {
        return;
    };
    let theirs = theirs.unwrap();
    let public = ours.public_key();
    assert_eq!(public.as_ref(), theirs.as_ref().to_bytes().as_slice());

    // Both write the same version 1 document, which loads again as the same
    // key.
    let pkcs8 = ours.to_pkcs8();
    assert_eq!(pkcs8.as_ref(), theirs.to_pkcs8_der().unwrap().as_bytes());
    let again = our_slh_dsa::KeyPair::<P>::from_pkcs8(pkcs8.as_ref()).unwrap();
    assert_eq!(again.public_key().as_ref(), public.as_ref());

    // Each verifies what the other signs. A signature costs seconds natively
    // and most of a minute under SDE, and the corpus keeps dozens of keys of
    // one set, so each tier of fuzz.yml's SDE replay spent its hour signing.
    // sh/fuzz-replay.sh asks every replay to sign only the first key of each
    // set; the fuzzing runs sign every key.
    if sign::<P>() {
        let message = b"rind";
        let signature = ours.sign(message).unwrap();
        let signature = slh_dsa::Signature::<R>::try_from(signature.as_ref()).unwrap();
        theirs.as_ref().verify(message, &signature).unwrap();
        let signature = theirs.try_sign_with_context(message, b"", None).unwrap();
        public.verify(message, &signature.to_bytes()).unwrap();
    }

    slh_dsa_public::<P, R>(public.as_ref());
    slh_dsa_spki::<P, R>(public.to_spki().as_ref());
}

/// Whether to sign with this key: always, unless `RIND_FUZZ_SIGN_ONCE` limits
/// the process to the first key of each parameter set `P`.
fn sign<P>() -> bool {
    sign_once::<P>("pkcs8")
}

/// [`sign`] for one `kind` of arm, so that an arm that signs a fuzzer-chosen
/// message does not spend the once the PKCS#8 arm of the same set took.
fn sign_once<P>(kind: &'static str) -> bool {
    static SEEN: Mutex<Vec<(&str, &str)>> = Mutex::new(Vec::new());
    if std::env::var_os("RIND_FUZZ_SIGN_ONCE").is_none() {
        return true;
    }
    let name = (kind, std::any::type_name::<P>());
    let mut seen = SEEN.lock().unwrap();
    let first = !seen.contains(&name);
    if first {
        seen.push(name);
    }
    first
}

fn slh_dsa_public<P: our_slh_dsa::ParameterSet, R: slh_dsa::ParameterSet>(input: &[u8]) {
    use pkcs8::EncodePublicKey;
    let ours = our_slh_dsa::PublicKey::<P>::new(input);
    let theirs = slh_dsa::VerifyingKey::<R>::try_from(input);
    agree(&ours, &theirs, Expect::Agree);
    let Ok(ours) = ours else {
        return;
    };
    assert_eq!(ours.as_ref(), input);
    let spki = theirs.unwrap().to_public_key_der().unwrap();
    assert_eq!(ours.to_spki().as_ref(), spki.as_bytes());
}

fn slh_dsa_spki<P: our_slh_dsa::ParameterSet, R: slh_dsa::ParameterSet>(input: &[u8]) {
    use pkcs8::DecodePublicKey;
    let ours = our_slh_dsa::PublicKey::<P>::from_spki(input);
    let theirs = slh_dsa::VerifyingKey::<R>::from_public_key_der(input);
    // RustCrypto checks only the OID, so it takes algorithm parameters RFC
    // 9909 says are absent.
    agree(&ours, &theirs, Expect::Stricter);
    let Ok(ours) = ours else {
        return;
    };
    let spki = ours.to_spki();
    assert_eq!(spki.as_ref(), input);
    let again = our_slh_dsa::PublicKey::<P>::from_spki(spki.as_ref()).unwrap();
    assert_eq!(again.as_ref(), ours.as_ref());
    slh_dsa_public::<P, R>(ours.as_ref());
}

/// `rind::KeyPair::from_pkcs8` takes a key exactly when one type's own loader
/// does, as that type, so it adds no acceptance of its own.
fn any_pkcs8(input: &[u8]) {
    fn public(key: &rind::KeyPair) -> (&'static str, Vec<u8>) {
        use rind::KeyPair::*;
        match key {
            EcdsaP256(key) => ("P-256", key.public_key().as_ref().to_vec()),
            EcdsaP384(key) => ("P-384", key.public_key().as_ref().to_vec()),
            EcdsaP521(key) => ("P-521", key.public_key().as_ref().to_vec()),
            Ed25519(key) => ("Ed25519", key.public_key().as_ref().to_vec()),
            Rsa(key) => ("RSA", key.public_key().as_ref().to_vec()),
            MlDsa44(key) => ("ML-DSA-44", key.public_key().as_ref().to_vec()),
            MlDsa65(key) => ("ML-DSA-65", key.public_key().as_ref().to_vec()),
            MlDsa87(key) => ("ML-DSA-87", key.public_key().as_ref().to_vec()),
            other => slh_dsa_public(other).unwrap_or(("other", format!("{other:?}").into_bytes())),
        }
    }
    // A set's own loader refuses another set's OID before it rebuilds a key,
    // so checking all twelve costs no more than checking one.
    macro_rules! slh_dsa {
        ($($set:ident),*) => {
            fn slh_dsa_public(key: &rind::KeyPair) -> Option<(&'static str, Vec<u8>)> {
                match key {
                    $(rind::KeyPair::$set(key) => {
                        Some((stringify!($set), key.public_key().as_ref().to_vec()))
                    })*
                    _ => None,
                }
            }
            fn slh_dsa_own(input: &[u8]) -> [(&'static str, Result<Vec<u8>, rind::Error>); 12] {
                [$((
                    stringify!($set),
                    our_slh_dsa::KeyPair::<our_slh_dsa::$set>::from_pkcs8(input)
                        .map(|k| k.public_key().as_ref().to_vec()),
                )),*]
            }
        };
    }
    slh_dsa!(
        SlhDsaSha2_128s,
        SlhDsaSha2_128f,
        SlhDsaSha2_192s,
        SlhDsaSha2_192f,
        SlhDsaSha2_256s,
        SlhDsaSha2_256f,
        SlhDsaShake128s,
        SlhDsaShake128f,
        SlhDsaShake192s,
        SlhDsaShake192f,
        SlhDsaShake256s,
        SlhDsaShake256f
    );
    let ecdsa =
        |alg| ecdsa::KeyPair::from_pkcs8(alg, input).map(|k| k.public_key().as_ref().to_vec());
    let own = [
        ("P-256", ecdsa(&ecdsa::sign::P256_SHA256_ASN1)),
        ("P-384", ecdsa(&ecdsa::sign::P384_SHA384_ASN1)),
        ("P-521", ecdsa(&ecdsa::sign::P521_SHA512_ASN1)),
        (
            "Ed25519",
            ed25519::KeyPair::from_pkcs8(input).map(|k| k.public_key().as_ref().to_vec()),
        ),
        (
            "RSA",
            our_rsa::KeyPair::from_pkcs8(input).map(|k| k.public_key().as_ref().to_vec()),
        ),
        (
            "ML-DSA-44",
            ml_dsa::KeyPair::<MlDsa44>::from_pkcs8(input).map(|k| k.public_key().as_ref().to_vec()),
        ),
        (
            "ML-DSA-65",
            ml_dsa::KeyPair::<MlDsa65>::from_pkcs8(input).map(|k| k.public_key().as_ref().to_vec()),
        ),
        (
            "ML-DSA-87",
            ml_dsa::KeyPair::<MlDsa87>::from_pkcs8(input).map(|k| k.public_key().as_ref().to_vec()),
        ),
    ];
    let accepted: Vec<_> = own
        .into_iter()
        .chain(slh_dsa_own(input))
        .filter_map(|(name, key)| Some((name, key.ok()?)))
        .collect();
    match rind::KeyPair::from_pkcs8(input) {
        Ok(key) if public(&key).0 == "other" => {
            assert!(accepted.is_empty(), "{key:?} {accepted:?}")
        }
        Ok(key) => assert_eq!(accepted, [public(&key)]),
        Err(err) => assert!(accepted.is_empty(), "{err} {accepted:?}"),
    }
}
