//! An EC public key in each form aws-lc-rs reads it, which rind-aws-lc-rs
//! reads alike: raw uncompressed, compressed, or X9.62 hybrid, and in a
//! `SubjectPublicKeyInfo` with `id-ecPublicKey` or `id-ecDH`, bytes after it,
//! or its curve written out as domain parameters.
//!
//! Each form gets the same verdict, `format()`, and ECDH secret from
//! rind-aws-lc-rs as from aws-lc-rs, and the secret RustCrypto's ECDH
//! computes; Wycheproof's ECDH suites get the same verdicts.

use aws_lc_rs as theirs;
use rind_aws_lc_rs as ours;

/// A curve: how its `SubjectPublicKeyInfo` names it, and its algorithms in
/// both crates.
struct Curve {
    name: &'static str,
    /// The curve's OID, in hex.
    oid: &'static str,
    /// The curve's domain parameters, written out as OpenSSL writes them.
    explicit: Explicit,
    /// The length of a field element, in bytes.
    field: usize,
    ecdh: (
        &'static ours::agreement::Algorithm,
        &'static theirs::agreement::Algorithm,
    ),
    ecdsa: (
        &'static ours::signature::EcdsaVerificationAlgorithm,
        &'static theirs::signature::EcdsaVerificationAlgorithm,
    ),
    signing: (
        &'static ours::signature::EcdsaSigningAlgorithm,
        &'static theirs::signature::EcdsaSigningAlgorithm,
    ),
}

/// `id-ecDH`, 1.3.132.1.12, in hex.
const ID_ECDH: &str = "2b8104010c";
/// `id-ecPublicKey`, 1.2.840.10045.2.1, in hex.
const ID_EC_PUBLIC_KEY: &str = "2a8648ce3d0201";

fn curves() -> [Curve; 3] {
    [
        Curve {
            name: "P-256",
            oid: "2a8648ce3d030107",
            explicit: Explicit::new(
                true,
                [
                    "ffffffff00000001000000000000000000000000ffffffffffffffffffffffff",
                    "ffffffff00000001000000000000000000000000fffffffffffffffffffffffc",
                    "5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b",
                    "6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296",
                    "4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5",
                    "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
                ],
            ),
            field: 32,
            ecdh: (&ours::agreement::ECDH_P256, &theirs::agreement::ECDH_P256),
            ecdsa: (
                &ours::signature::ECDSA_P256_SHA256_ASN1,
                &theirs::signature::ECDSA_P256_SHA256_ASN1,
            ),
            signing: (
                &ours::signature::ECDSA_P256_SHA256_ASN1_SIGNING,
                &theirs::signature::ECDSA_P256_SHA256_ASN1_SIGNING,
            ),
        },
        Curve {
            name: "P-384",
            oid: "2b81040022",
            explicit: Explicit::new(
                true,
                [
                    "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff",
                    "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000fffffffc",
                    "b3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef",
                    "aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7",
                    "3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f",
                    "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
                ],
            ),
            field: 48,
            ecdh: (&ours::agreement::ECDH_P384, &theirs::agreement::ECDH_P384),
            ecdsa: (
                &ours::signature::ECDSA_P384_SHA384_ASN1,
                &theirs::signature::ECDSA_P384_SHA384_ASN1,
            ),
            signing: (
                &ours::signature::ECDSA_P384_SHA384_ASN1_SIGNING,
                &theirs::signature::ECDSA_P384_SHA384_ASN1_SIGNING,
            ),
        },
        Curve {
            name: "P-521",
            oid: "2b81040023",
            // p and n are 521 bits, whose top byte is 1: DER writes each
            // with no zero byte before it, unlike the other curves'.
            explicit: Explicit::new(
                false,
                [
                    "01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
                    "01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc",
                    "0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00",
                    "00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66",
                    "011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650",
                    "01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409",
                ],
            ),
            field: 66,
            ecdh: (&ours::agreement::ECDH_P521, &theirs::agreement::ECDH_P521),
            ecdsa: (
                &ours::signature::ECDSA_P521_SHA512_ASN1,
                &theirs::signature::ECDSA_P521_SHA512_ASN1,
            ),
            signing: (
                &ours::signature::ECDSA_P521_SHA512_ASN1_SIGNING,
                &theirs::signature::ECDSA_P521_SHA512_ASN1_SIGNING,
            ),
        },
    ]
}

/// A DER element: `tag`, then `body`'s length and `body`.
fn tlv(tag: u8, body: &[u8]) -> Vec<u8> {
    let len = match body.len() {
        len @ 0..=0x7f => vec![len as u8],
        len @ 0x80..=0xff => vec![0x81, len as u8],
        len => [&[0x82][..], &u16::try_from(len).unwrap().to_be_bytes()].concat(),
    };
    [&[tag][..], &len, body].concat()
}

fn unhex(hex: &str) -> Vec<u8> {
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

/// `point`, an uncompressed point, compressed.
fn compress(point: &[u8]) -> Vec<u8> {
    let (x, y) = point[1..].split_at(point.len() / 2);
    [&[2 | (y[y.len() - 1] & 1)][..], x].concat()
}

/// `point`, an uncompressed point, in X9.62 hybrid form: prefix `0x06` or
/// `0x07` by `y`'s parity, then both coordinates.
fn hybrid(point: &[u8]) -> Vec<u8> {
    let mut hybrid = point.to_vec();
    hybrid[0] = 6 | (point[point.len() - 1] & 1);
    hybrid
}

/// `key` in a `SubjectPublicKeyInfo` with `parameters` after `algorithm`.
fn spki(algorithm: &str, parameters: &[u8], key: &[u8]) -> Vec<u8> {
    let algorithm = tlv(
        0x30,
        &[tlv(0x06, &unhex(algorithm)), parameters.to_vec()].concat(),
    );
    tlv(
        0x30,
        &[algorithm, tlv(0x03, &[&[0][..], key].concat())].concat(),
    )
}

/// A `SpecifiedECDomain` (RFC 3279 section 2.3.5), field by field.
#[derive(Clone)]
struct Explicit {
    version: Vec<u8>,
    field_type: Vec<u8>,
    prime: Vec<u8>,
    a: Vec<u8>,
    b: Vec<u8>,
    seed: Option<Vec<u8>>,
    base: Vec<u8>,
    order: Vec<u8>,
    cofactor: Option<Vec<u8>>,
    after: Vec<u8>,
}

impl Explicit {
    /// A curve's SEC 2 parameters, in hex, as OpenSSL writes them: `p` and
    /// `n` behind a zero byte if `padded`, that is, if their top bit is set.
    fn new(padded: bool, [p, a, b, gx, gy, n]: [&str; 6]) -> Self {
        let zero = if padded { vec![0] } else { vec![] };
        Self {
            version: vec![1],
            field_type: unhex("2a8648ce3d0101"),
            prime: [zero.clone(), unhex(p)].concat(),
            a: unhex(a),
            b: unhex(b),
            seed: None,
            base: [vec![4], unhex(gx), unhex(gy)].concat(),
            order: [zero, unhex(n)].concat(),
            cofactor: None,
            after: vec![],
        }
    }

    /// The parameters' DER.
    fn der(&self) -> Vec<u8> {
        let mut curve = [tlv(0x04, &self.a), tlv(0x04, &self.b)].concat();
        curve.extend(self.seed.iter().flat_map(|seed| tlv(0x03, seed)));
        let mut domain = [
            tlv(0x02, &self.version),
            tlv(
                0x30,
                &[tlv(0x06, &self.field_type), tlv(0x02, &self.prime)].concat(),
            ),
            tlv(0x30, &curve),
            tlv(0x04, &self.base),
            tlv(0x02, &self.order),
        ]
        .concat();
        domain.extend(
            self.cofactor
                .iter()
                .flat_map(|cofactor| tlv(0x02, cofactor)),
        );
        domain.extend_from_slice(&self.after);
        tlv(0x30, &domain)
    }

    /// A `SubjectPublicKeyInfo` for `point` with these parameters.
    fn spki(&self, point: &[u8]) -> Vec<u8> {
        spki(ID_EC_PUBLIC_KEY, &self.der(), point)
    }
}

impl Curve {
    /// Every form of `point`, an uncompressed point of this curve, that the
    /// two crates might treat alike or differently, each named.
    fn forms(&self, point: &[u8]) -> Vec<(String, Vec<u8>)> {
        let named = tlv(0x06, &unhex(self.oid));
        let other_y = {
            let mut other = hybrid(point);
            other[0] ^= 1;
            other
        };
        let mut forms = vec![
            ("uncompressed".to_owned(), point.to_vec()),
            ("compressed".to_owned(), compress(point)),
            ("hybrid".to_owned(), hybrid(point)),
            ("hybrid, other y".to_owned(), other_y.clone()),
            (
                "hybrid, short".to_owned(),
                hybrid(point)[..point.len() - 1].to_vec(),
            ),
            ("empty".to_owned(), vec![]),
        ];
        for (what, key) in [
            ("uncompressed", point.to_vec()),
            ("compressed", compress(point)),
            ("hybrid", hybrid(point)),
            ("hybrid, other y", other_y),
        ] {
            let wrapped = spki(ID_EC_PUBLIC_KEY, &named, &key);
            forms.push((format!("spki {what}"), wrapped.clone()));
            forms.push((
                format!("spki {what}, trailing"),
                [&wrapped[..], &[0x30, 0x00, 0xff]].concat(),
            ));
            forms.push((format!("spki {what}, id-ecDH"), spki(ID_ECDH, &named, &key)));
            forms.push((
                format!("explicit spki {what}"),
                spki(ID_EC_PUBLIC_KEY, &self.explicit.der(), &key),
            ));
        }
        let wrapped = spki(ID_EC_PUBLIC_KEY, &named, point);
        forms.push((
            "spki, truncated".to_owned(),
            wrapped[..wrapped.len() - 1].to_vec(),
        ));
        // Another curve's name, whose key is this curve's point.
        for other in curves().iter().filter(|other| other.oid != self.oid) {
            forms.push((
                format!("spki naming {}", other.name),
                spki(ID_EC_PUBLIC_KEY, &tlv(0x06, &unhex(other.oid)), point),
            ));
        }
        forms
    }
}

/// A NIST curve's private scalar of `byte` repeated, with a leading zero
/// that keeps P-521's below its order.
fn scalar(field: usize, byte: u8) -> Vec<u8> {
    let mut scalar = vec![byte; field];
    scalar[0] = 0;
    scalar
}

/// What a crate makes of a peer's key: the secret it agrees on, and the
/// `format()` it parses the key as, `None` where it refuses the key.
type Outcome = (Option<Vec<u8>>, Option<String>);

/// What ours and theirs make of `peer`, a key for `curve`, with the private
/// key `scalar`.
fn agree(curve: &Curve, scalar: &[u8], peer: &[u8]) -> (Outcome, Outcome) {
    let ours_key = ours::agreement::PrivateKey::from_private_key(curve.ecdh.0, scalar).unwrap();
    let theirs_key = theirs::agreement::PrivateKey::from_private_key(curve.ecdh.1, scalar).unwrap();
    let ours_secret = ours::agreement::agree(
        &ours_key,
        ours::agreement::UnparsedPublicKey::new(curve.ecdh.0, peer),
        (),
        |secret| Ok(secret.to_vec()),
    )
    .ok();
    let theirs_secret = theirs::agreement::agree(
        &theirs_key,
        theirs::agreement::UnparsedPublicKey::new(curve.ecdh.1, peer),
        (),
        |secret| Ok(secret.to_vec()),
    )
    .ok();
    let ours_format = ours::agreement::ParsedPublicKey::try_from(
        ours::agreement::UnparsedPublicKey::new(curve.ecdh.0, peer),
    )
    .ok()
    .map(|key| format!("{:?}", key.format()));
    let theirs_format = theirs::agreement::ParsedPublicKey::try_from(
        theirs::agreement::UnparsedPublicKey::new(curve.ecdh.1, peer),
    )
    .ok()
    .map(|key| format!("{:?}", key.format()));
    ((ours_secret, ours_format), (theirs_secret, theirs_format))
}

/// A RustCrypto peer's uncompressed point, `SubjectPublicKeyInfo`, and the
/// secret its ECDH computes with `scalars.0`'s key.
macro_rules! rustcrypto_peer {
    ($c:ident, $scalars:expr) => {{
        use $c::pkcs8::EncodePublicKey;
        let ours = $c::SecretKey::from_slice(&$scalars.0).unwrap();
        let peer = $c::SecretKey::from_slice(&$scalars.1).unwrap();
        let peer_public = peer.public_key();
        let secret = $c::ecdh::diffie_hellman(ours.to_nonzero_scalar(), peer_public.as_affine());
        (
            peer_public.to_sec1_bytes().to_vec(),
            peer_public.to_public_key_der().unwrap().into_vec(),
            secret.raw_secret_bytes().to_vec(),
        )
    }};
}

/// Each form of a peer's key: ours and theirs reach the same verdict,
/// `format()`, and secret, and a form theirs takes agrees on the secret
/// RustCrypto computes.
#[test]
fn ecdh_forms_match_aws_lc_and_rustcrypto() {
    for curve in curves() {
        let scalars = (scalar(curve.field, 7), scalar(curve.field, 9));
        let (point, der, wanted) = match curve.field {
            32 => rustcrypto_peer!(p256, scalars),
            48 => rustcrypto_peer!(p384, scalars),
            _ => rustcrypto_peer!(p521, scalars),
        };
        assert_eq!(point[0], 4);
        assert_eq!(
            der,
            spki(ID_EC_PUBLIC_KEY, &tlv(0x06, &unhex(curve.oid)), &point)
        );

        let mut taken = 0;
        for (what, form) in curve.forms(&point) {
            let (ours, theirs) = agree(&curve, &scalars.0, &form);
            let label = format!("{} {what}: {form:02x?}", curve.name);
            assert_eq!(ours, theirs, "{label}");
            if let Some(secret) = ours.0 {
                assert_eq!(secret, wanted, "{label}");
                taken += 1;
            }
        }
        // The three raw forms, and each in a `SubjectPublicKeyInfo` that may
        // have bytes after it or explicit parameters, but not `id-ecDH`.
        assert_eq!(taken, 3 + 3 * 3, "{}", curve.name);
    }
}

/// Each form of a public key verifies a signature alike with both crates, and
/// a key pair loads from its scalar and each form of its public key alike but
/// the hybrid one, which rind-aws-lc-rs refuses.
#[test]
fn ecdsa_forms_match_aws_lc() {
    let message = b"message";
    for curve in curves() {
        let rng = theirs::rand::SystemRandom::new();
        let key = theirs::signature::EcdsaKeyPair::generate(curve.signing.1).unwrap();
        let signature = key.sign(&rng, message).unwrap();
        let point = theirs::signature::KeyPair::public_key(&key)
            .as_ref()
            .to_vec();
        let scalar: theirs::encoding::EcPrivateKeyBin<'_> =
            theirs::encoding::AsBigEndian::as_be_bytes(&key.private_key()).unwrap();

        for (what, form) in curve.forms(&point) {
            let label = format!("{} {what}: {form:02x?}", curve.name);
            let ours_verdict = ours::signature::UnparsedPublicKey::new(curve.ecdsa.0, &form)
                .verify(message, signature.as_ref())
                .is_ok();
            let theirs_verdict = theirs::signature::UnparsedPublicKey::new(curve.ecdsa.1, &form)
                .verify(message, signature.as_ref())
                .is_ok();
            assert_eq!(ours_verdict, theirs_verdict, "{label}");

            let ours_parsed = ours::signature::ParsedPublicKey::new(curve.ecdsa.0, &form);
            let theirs_parsed = theirs::signature::ParsedPublicKey::new(curve.ecdsa.1, &form);
            assert_eq!(ours_parsed.is_ok(), theirs_parsed.is_ok(), "{label}");

            // A key pair's loader takes only a point.
            let ours_pair = ours::signature::EcdsaKeyPair::from_private_key_and_public_key(
                curve.signing.0,
                scalar.as_ref(),
                &form,
            );
            let theirs_pair = theirs::signature::EcdsaKeyPair::from_private_key_and_public_key(
                curve.signing.1,
                scalar.as_ref(),
                &form,
            );
            // rind's key pair loaders refuse a hybrid public key, which
            // aws-lc-rs takes, as the README says.
            if what == "hybrid" {
                assert!(theirs_pair.is_ok() && ours_pair.is_err(), "{label}");
            } else {
                assert_eq!(ours_pair.is_ok(), theirs_pair.is_ok(), "{label}");
            }
        }
    }
}

/// A `SubjectPublicKeyInfo` whose curve is written out as domain parameters,
/// which aws-lc takes when they are exactly the named curve's, and each
/// variant around it, get the same verdict from both crates.
#[test]
fn explicit_parameters_match_aws_lc() {
    let message = b"message";
    for curve in curves() {
        let rng = theirs::rand::SystemRandom::new();
        let key = theirs::signature::EcdsaKeyPair::generate(curve.signing.1).unwrap();
        let signature = key.sign(&rng, message).unwrap();
        let point = theirs::signature::KeyPair::public_key(&key)
            .as_ref()
            .to_vec();

        let ours = &curve.explicit;
        let edit = |change: &dyn Fn(&mut Explicit)| {
            let mut explicit = ours.clone();
            change(&mut explicit);
            explicit
        };
        let field = curve.field;
        let variants = [
            (ours.clone(), true),
            (edit(&|e| e.seed = Some(vec![0, 0xc4, 0x9d])), true),
            (edit(&|e| e.cofactor = Some(vec![1])), true),
            (edit(&|e| e.a.insert(0, 0)), true),
            (edit(&|e| e.b = [&[0, 0][..], &e.b].concat()), true),
            (
                edit(&|e| {
                    let (x, y) = e.base[1..].split_at(field);
                    e.base = [&[4, 0][..], x, &[0], y].concat();
                }),
                true,
            ),
            (edit(&|e| e.base.insert(1, 0)), false),
            (
                edit(&|e| e.base[0] = 2 | (point[point.len() - 1] & 1)),
                false,
            ),
            (edit(&|e| e.base.truncate(field + 1)), false),
            (edit(&|e| e.cofactor = Some(vec![2])), false),
            (edit(&|e| e.cofactor = Some(vec![0, 1])), false),
            (edit(&|e| e.seed = Some(vec![])), true),
            (edit(&|e| e.after = tlv(0x05, &[])), false),
            (edit(&|e| e.version = vec![2]), false),
            (edit(&|e| e.version = vec![0, 1]), false),
            (edit(&|e| e.field_type = unhex("2a8648ce3d0102")), false),
            (
                edit(&|e| {
                    e.prime.remove(0);
                }),
                false,
            ),
            (edit(&|e| e.prime.insert(0, 0)), false),
            (
                edit(&|e| {
                    e.order.remove(0);
                }),
                false,
            ),
            (edit(&|e| e.order.insert(0, 0)), false),
            (edit(&|e| *e.b.last_mut().unwrap() ^= 1), false),
            (edit(&|e| *e.base.last_mut().unwrap() ^= 1), false),
            (edit(&|e| e.a = vec![]), false),
        ];
        for (explicit, accepted) in variants {
            let spki = explicit.spki(&point);
            let ours = ours::signature::UnparsedPublicKey::new(curve.ecdsa.0, &spki)
                .verify(message, signature.as_ref())
                .is_ok();
            let theirs = theirs::signature::UnparsedPublicKey::new(curve.ecdsa.1, &spki)
                .verify(message, signature.as_ref())
                .is_ok();
            assert_eq!(theirs, accepted, "{} {spki:02x?}", curve.name);
            assert_eq!(ours, accepted, "{} {spki:02x?}", curve.name);
        }
        // Each other curve's parameters name another curve.
        for other in curves().iter().filter(|other| other.oid != curve.oid) {
            let spki = other.explicit.spki(&point);
            assert!(
                ours::signature::UnparsedPublicKey::new(curve.ecdsa.0, &spki)
                    .verify(message, signature.as_ref())
                    .is_err()
            );
            assert!(
                theirs::signature::UnparsedPublicKey::new(curve.ecdsa.1, &spki)
                    .verify(message, signature.as_ref())
                    .is_err()
            );
        }
    }
}

/// OpenSSL's own explicit-parameters encoding of a P-521 key, which writes
/// `b` and the base point's `x` with a leading zero and a seed, is read as
/// aws-lc reads it, for ECDH and ECDSA alike.
#[test]
fn openssl_explicit_p521() {
    let der = include_bytes!("data/p521-explicit-spki.der");
    let curve = &curves()[2];
    // The key is the SPKI's BIT STRING: its last 133 bytes.
    let point = &der[der.len() - 133..];
    assert_eq!(point[0], 4);
    let (ours, theirs) = agree(curve, &scalar(curve.field, 7), der);
    assert!(theirs.0.is_some());
    assert_eq!(ours, theirs);
    assert_eq!(ours.1.as_deref(), Some("X509"));
    assert_eq!(
        ours::signature::ParsedPublicKey::new(curve.ecdsa.0, der).is_ok(),
        theirs::signature::ParsedPublicKey::new(curve.ecdsa.1, der).is_ok()
    );
    assert!(ours::signature::ParsedPublicKey::new(curve.ecdsa.0, der).is_ok());
}

/// X25519 in a `SubjectPublicKeyInfo`, or raw, as aws-lc-rs reads it: bytes
/// after the structure are ignored, and a structure whose key is not 32
/// bytes is taken as a raw key if it is 32 bytes itself.
#[test]
fn x25519_forms_match_aws_lc() {
    let key = [0x42; 32];
    let wrapped = spki("2b656e", &[], &key);
    let mut forms = vec![
        key.to_vec(),
        wrapped.clone(),
        [&wrapped[..], &[0xff; 3]].concat(),
        spki("2b656e", &tlv(0x05, &[]), &key),
        spki("2b656f", &[], &key),
        spki("2b656e", &[], &key[..31]),
        spki("2b656e", &[], &[0x42; 20]),
        // 32 bytes of a structure whose key is shorter: a raw key.
        wrapped[..32].to_vec(),
        wrapped[..31].to_vec(),
        vec![],
    ];
    forms.push(tlv(0x30, &[0x42; 30]));
    let scalar = [7; 32];
    for form in forms {
        let ours_key =
            ours::agreement::PrivateKey::from_private_key(&ours::agreement::X25519, &scalar)
                .unwrap();
        let theirs_key =
            theirs::agreement::PrivateKey::from_private_key(&theirs::agreement::X25519, &scalar)
                .unwrap();
        let ours_parsed = ours::agreement::ParsedPublicKey::try_from(
            ours::agreement::UnparsedPublicKey::new(&ours::agreement::X25519, &form),
        );
        let theirs_parsed = theirs::agreement::ParsedPublicKey::try_from(
            theirs::agreement::UnparsedPublicKey::new(&theirs::agreement::X25519, &form),
        );
        assert_eq!(ours_parsed.is_ok(), theirs_parsed.is_ok(), "{form:02x?}");
        if let (Ok(ours_parsed), Ok(theirs_parsed)) = (ours_parsed, theirs_parsed) {
            assert_eq!(
                format!("{:?}", ours_parsed.format()),
                format!("{:?}", theirs_parsed.format()),
                "{form:02x?}"
            );
            let ours_secret =
                ours::agreement::agree(&ours_key, ours_parsed, (), |secret| Ok(secret.to_vec()));
            let theirs_secret =
                theirs::agreement::agree(&theirs_key, theirs_parsed, (), |secret| {
                    Ok(secret.to_vec())
                });
            assert_eq!(ours_secret, theirs_secret, "{form:02x?}");
        }
    }
}

/// Every public key in Wycheproof's ECDH suites, raw or in a
/// `SubjectPublicKeyInfo`, gets the same verdict, `format()`, and secret from
/// rind-aws-lc-rs as from aws-lc-rs, and a valid one the secret Wycheproof
/// names.
#[test]
fn wycheproof_ecdh_matches_aws_lc() {
    let dir = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../thirdparty/vectors/wycheproof/testvectors_v1/"
    );
    let curves = curves();
    for (file, curve) in [
        ("ecdh_secp256r1_test.json", &curves[0]),
        ("ecdh_secp256r1_ecpoint_test.json", &curves[0]),
        ("ecdh_secp384r1_test.json", &curves[1]),
        ("ecdh_secp384r1_ecpoint_test.json", &curves[1]),
        ("ecdh_secp521r1_test.json", &curves[2]),
        ("ecdh_secp521r1_ecpoint_test.json", &curves[2]),
    ] {
        let json = std::fs::read_to_string(format!("{dir}{file}")).unwrap();
        let json: serde_json::Value = serde_json::from_str(&json).unwrap();
        let (mut count, mut skipped) = (0, 0);
        for test in json["testGroups"]
            .as_array()
            .unwrap()
            .iter()
            .flat_map(|group| group["tests"].as_array().unwrap())
        {
            let public = unhex(test["public"].as_str().unwrap());
            let private = unhex(test["private"].as_str().unwrap());
            let shared = unhex(test["shared"].as_str().unwrap());
            let label = format!("{file} tcId {}", test["tcId"]);

            // Wycheproof's scalars are as long as they need to be, and may
            // carry a sign byte: the curve's length is what both load.
            let significant = &private[private.iter().take_while(|&&b| b == 0).count()..];
            let Some(zeros) = curve.field.checked_sub(significant.len()) else {
                skipped += 1;
                continue;
            };
            let private = [&vec![0; zeros][..], significant].concat();

            let (ours, theirs) = agree(curve, &private, &public);
            assert_eq!(ours, theirs, "{label}");
            if test["result"] == "valid" {
                assert_eq!(ours.0.as_deref(), Some(&shared[..]), "{label}");
            }
            count += 1;
        }
        // Every test in the file either ran or was skipped for the stated
        // reason, as TESTING.md asks of each Wycheproof reader.
        assert_eq!(
            Some(count + skipped),
            json["numberOfTests"].as_u64(),
            "{file}: ran {count}, skipped {skipped}"
        );
        assert!(count > 100, "{file} ran {count} tests");
        if skipped > 0 {
            println!(
                "skipped: {skipped} of {file}'s tests, whose scalar is longer than the curve's field"
            );
        }
    }
}
