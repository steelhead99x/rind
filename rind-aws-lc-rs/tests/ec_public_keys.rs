//! A peer's EC public key in every form aws-lc-rs reads, for ECDH and ECDSA:
//! a raw point uncompressed, compressed, or hybrid, or a
//! `SubjectPublicKeyInfo` as aws-lc reads one (bytes after it ignored, the
//! curve named or spelled out, `id-ecDH` refused). Each verdict, and ECDH's
//! `format()`, matches aws-lc-rs, and each secret and signature RustCrypto's
//! curves, which share no code with rind.

use aws_lc_rs as theirs;
use rind_aws_lc_rs as ours;

/// A curve under both crates, and RustCrypto's view of one fixed peer key.
struct Curve {
    name: &'static str,
    ours: &'static ours::agreement::Algorithm,
    theirs: &'static theirs::agreement::Algorithm,
    ours_ecdsa: &'static ours::signature::EcdsaVerificationAlgorithm,
    theirs_ecdsa: &'static theirs::signature::EcdsaVerificationAlgorithm,
    /// The peer's uncompressed point.
    point: Vec<u8>,
    /// The peer's `SubjectPublicKeyInfo`, naming the curve.
    spki: Vec<u8>,
    /// RustCrypto's ECDH of the peer's key with an uncompressed point.
    ecdh: Box<dyn Fn(&[u8]) -> Vec<u8>>,
    /// RustCrypto's ASN.1 ECDSA signature by the peer's key.
    sign: Box<dyn Fn(&[u8]) -> Vec<u8>>,
}

macro_rules! curve {
    ($name:literal, $krate:ident, $ecdh:ident, $ecdsa:ident, $scalar:expr) => {{
        use $krate::pkcs8::EncodePublicKey;
        let secret = $krate::SecretKey::from_slice(&$scalar).unwrap();
        let public = secret.public_key();
        let signing = $krate::ecdsa::SigningKey::from(&secret);
        Curve {
            name: $name,
            ours: &ours::agreement::$ecdh,
            theirs: &theirs::agreement::$ecdh,
            ours_ecdsa: &ours::signature::$ecdsa,
            theirs_ecdsa: &theirs::signature::$ecdsa,
            point: public.to_sec1_bytes().to_vec(),
            spki: public.to_public_key_der().unwrap().into_vec(),
            ecdh: Box::new(move |point| {
                let point = $krate::PublicKey::from_sec1_bytes(point).unwrap();
                let shared =
                    $krate::ecdh::diffie_hellman(secret.to_nonzero_scalar(), point.as_affine());
                shared.raw_secret_bytes().to_vec()
            }),
            sign: Box::new(move |message| {
                use $krate::ecdsa::signature::Signer;
                let signature: $krate::ecdsa::Signature = signing.sign(message);
                signature.to_der().as_bytes().to_vec()
            }),
        }
    }};
}

fn curves() -> [Curve; 3] {
    [
        curve!("P-256", p256, ECDH_P256, ECDSA_P256_SHA256_ASN1, [7; 32]),
        curve!("P-384", p384, ECDH_P384, ECDSA_P384_SHA384_ASN1, [7; 48]),
        curve!("P-521", p521, ECDH_P521, ECDSA_P521_SHA512_ASN1, [1; 66]),
    ]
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

/// A DER element: `tag`, then `body`'s length and `body`.
fn tlv(tag: u8, body: &[u8]) -> Vec<u8> {
    let len = match body.len() {
        len @ 0..=0x7f => vec![len as u8],
        len @ 0x80..=0xff => vec![0x81, len as u8],
        len => [&[0x82][..], &u16::try_from(len).unwrap().to_be_bytes()].concat(),
    };
    [&[tag][..], &len, body].concat()
}

/// A `SubjectPublicKeyInfo` of `key` under `algorithm`, an encoded
/// `AlgorithmIdentifier`'s contents.
fn spki(algorithm: &[u8], key: &[u8]) -> Vec<u8> {
    let key = tlv(0x03, &[&[0][..], key].concat());
    tlv(0x30, &[tlv(0x30, algorithm), key].concat())
}

/// The `AlgorithmIdentifier` contents of `spki`, a short one.
fn algorithm_of(spki: &[u8]) -> &[u8] {
    let (len, rest) = match spki[1] {
        0x81 => (spki[4], &spki[5..]),
        _ => (spki[3], &spki[4..]),
    };
    &rest[..usize::from(len)]
}

/// The ECDH verdict and `format()` for `bytes`, under both crates.
fn ecdh_format(curve: &Curve, bytes: &[u8]) -> (Option<String>, Option<String>) {
    let ours = ours::agreement::ParsedPublicKey::try_from(ours::agreement::UnparsedPublicKey::new(
        curve.ours, bytes,
    ))
    .ok()
    .map(|key| format!("{:?}", key.format()));
    let theirs = theirs::agreement::ParsedPublicKey::try_from(
        theirs::agreement::UnparsedPublicKey::new(curve.theirs, bytes),
    )
    .ok()
    .map(|key| format!("{:?}", key.format()));
    (ours, theirs)
}

/// Whether each crate's ECDSA verifier takes `bytes` as a public key.
fn ecdsa_parses(curve: &Curve, bytes: &[u8]) -> (bool, bool) {
    (
        ours::signature::ParsedPublicKey::new(curve.ours_ecdsa, bytes).is_ok(),
        theirs::signature::ParsedPublicKey::new(curve.theirs_ecdsa, bytes).is_ok(),
    )
}

/// rind's ECDH secret with `bytes`, and the public key of the private key
/// it agreed with, if it takes `bytes`.
fn agree(curve: &Curve, bytes: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
    let private = ours::agreement::PrivateKey::generate(curve.ours).unwrap();
    let public = private.compute_public_key().unwrap().as_ref().to_vec();
    let peer = ours::agreement::UnparsedPublicKey::new(curve.ours, bytes);
    let secret = ours::agreement::agree(&private, peer, (), |secret| Ok(secret.to_vec())).ok()?;
    Some((public, secret))
}

/// The peer's key in every form, raw or in a `SubjectPublicKeyInfo` with or
/// without bytes after it: each crate takes each, reporting the same format;
/// rind agrees on RustCrypto's secret and verifies RustCrypto's signature.
/// A hybrid prefix naming the other `y` is refused by both.
#[test]
fn forms_match_aws_lc_and_rustcrypto() {
    for curve in curves() {
        let name = curve.name;
        assert_eq!(curve.point[0], 0x04);
        let algorithm = algorithm_of(&curve.spki).to_vec();
        assert_eq!(spki(&algorithm, &curve.point), curve.spki, "{name}");
        let message = b"message";
        let signature = (curve.sign)(message);

        let mut keys = Vec::new();
        for raw in [
            curve.point.clone(),
            compress(&curve.point),
            hybrid(&curve.point),
        ] {
            let wrapped = spki(&algorithm, &raw);
            let trailing = [&wrapped[..], &[0x30, 0x00, 0xff]].concat();
            keys.extend([raw, wrapped, trailing]);
        }
        for key in &keys {
            let (ours, theirs) = ecdh_format(&curve, key);
            assert!(ours.is_some(), "{name} {key:02x?}");
            assert_eq!(ours, theirs, "{name} {key:02x?}");
            let (public, secret) = agree(&curve, key).unwrap();
            assert_eq!(secret, (curve.ecdh)(&public), "{name} {key:02x?}");

            assert_eq!(ecdsa_parses(&curve, key), (true, true), "{name} {key:02x?}");
            for (msg, verifies) in [(&message[..], true), (b"other", false)] {
                let ours = ours::signature::UnparsedPublicKey::new(curve.ours_ecdsa, key);
                let theirs = theirs::signature::UnparsedPublicKey::new(curve.theirs_ecdsa, key);
                assert_eq!(ours.verify(msg, &signature).is_ok(), verifies, "{name}");
                assert_eq!(theirs.verify(msg, &signature).is_ok(), verifies, "{name}");
            }
        }

        let mut other_y = hybrid(&curve.point);
        other_y[0] ^= 1;
        for key in [spki(&algorithm, &other_y), other_y] {
            assert_eq!(ecdh_format(&curve, &key), (None, None), "{name} {key:02x?}");
            assert_eq!(ecdsa_parses(&curve, &key), (false, false), "{name}");
        }
    }
}

/// Every malformed neighbour of a fresh uncompressed, compressed, hybrid, or
/// `0x05` point, raw and wrapped, gets the same verdict from rind as from
/// aws-lc-rs: the other `y`, `x` all ones (at least the field prime), a
/// flipped `x` bit, an off-curve `y`, one byte short or long, and the point
/// at infinity alone or padded.
#[test]
fn edges_match_aws_lc() {
    for curve in curves() {
        let name = curve.name;
        let point = &curve.point;
        let field = (point.len() - 1) / 2;
        let mut fives = point.clone();
        fives[0] = 0x05;
        let bases = [point.clone(), compress(point), hybrid(point), fives];
        let mut keys = vec![vec![], vec![0], vec![0; point.len()]];
        for key in &bases {
            let mut x_max = key.clone();
            x_max[1..=field].fill(0xff);
            let mut x_flip = key.clone();
            x_flip[field] ^= 1;
            let mut other_y = key.clone();
            other_y[0] ^= 1;
            let mut long = key.clone();
            long.push(0);
            keys.extend([x_max, x_flip, other_y, long, key[..key.len() - 1].to_vec()]);
            if key.len() == point.len() {
                let mut off_curve = key.clone();
                off_curve[key.len() - 2] ^= 1;
                keys.push(off_curve);
            }
        }
        keys.extend(bases);
        let algorithm = algorithm_of(&curve.spki).to_vec();
        let wrapped: Vec<_> = keys.iter().map(|key| spki(&algorithm, key)).collect();
        for key in keys.iter().chain(&wrapped) {
            let (ours, theirs) = ecdh_format(&curve, key);
            assert_eq!(ours, theirs, "{name} ECDH {key:02x?}");
            let (ours, theirs) = ecdsa_parses(&curve, key);
            assert_eq!(ours, theirs, "{name} ECDSA {key:02x?}");
        }
    }
}

/// 1.2.840.10045.2.1, `id-ecPublicKey`, and 1.3.132.1.12, `id-ecDH`.
const ID_EC_PUBLIC_KEY: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01];
const ID_ECDH: &[u8] = &[0x2b, 0x81, 0x04, 0x01, 0x0c];

/// A malformed or misnamed `SubjectPublicKeyInfo` gets aws-lc-rs's verdict:
/// `id-ecDH`, which rind's own `from_spki` takes, is refused, as are unused
/// bits, a body longer than its contents, a non-minimal length, a truncated
/// key, and another curve's name, by ECDH and ECDSA alike.
#[test]
fn spki_framing_matches_aws_lc() {
    let curves = curves();
    for curve in &curves {
        let name = curve.name;
        let algorithm = algorithm_of(&curve.spki).to_vec();
        let named = &algorithm[2 + ID_EC_PUBLIC_KEY.len()..];
        let ecdh = spki(&[tlv(0x06, ID_ECDH), named.to_vec()].concat(), &curve.point);
        let mut padded = curve.spki.clone();
        let bit_string = curve.spki.len() - curve.point.len() - 1;
        padded[bit_string] = 1;
        let body = [
            tlv(0x30, &algorithm),
            tlv(0x03, &[&[0][..], &curve.point].concat()),
        ]
        .concat();
        assert_eq!(tlv(0x30, &body), curve.spki, "{name}");
        let inner = tlv(0x30, &[&body[..], &[0]].concat());
        // Every body here is under 256 bytes, so two length bytes are one
        // too many.
        let long_form = [&[0x30, 0x82, 0][..], &[body.len() as u8], &body].concat();
        let mut cases = vec![
            (curve.spki.clone(), true),
            (ecdh, false),
            (padded, false),
            (inner, false),
            (long_form, false),
            (curve.spki[..curve.spki.len() - 1].to_vec(), false),
        ];
        for other in &curves {
            cases.push((other.spki.clone(), other.name == name));
        }
        for (key, accepted) in cases {
            let (ours, theirs) = ecdh_format(curve, &key);
            assert_eq!(ours.is_some(), accepted, "{name} {key:02x?}");
            assert_eq!(ours, theirs, "{name} {key:02x?}");
            assert_eq!(ecdsa_parses(curve, &key), (accepted, accepted), "{name}");
        }
    }

    // X25519: `id-X25519` with no parameters and 32 bytes, bytes after it
    // ignored; a 32-byte input that starts like one but holds no 32-byte
    // key is read raw.
    let private = theirs::agreement::PrivateKey::generate(&theirs::agreement::X25519).unwrap();
    let public = private.compute_public_key().unwrap();
    let der = theirs::encoding::AsDer::as_der(&public)
        .unwrap()
        .as_ref()
        .to_vec();
    let id = tlv(0x06, &[0x2b, 0x65, 0x6e]);
    let key = &der[der.len() - 32..];
    let mut raw = vec![0x30, 0x0b];
    raw.extend_from_slice(&der[2..9]);
    raw.extend([0x03, 0x02, 0x00]);
    raw.resize(32, 9);
    let cases = [
        (der.clone(), true),
        ([&der[..], &[0x05, 0x00]].concat(), true),
        (spki(&[id.clone(), vec![0x05, 0x00]].concat(), key), false),
        (spki(&id, &key[1..]), false),
        (raw, true),
    ];
    for (bytes, accepted) in cases {
        let ours = ours::agreement::ParsedPublicKey::try_from(
            ours::agreement::UnparsedPublicKey::new(&ours::agreement::X25519, &bytes),
        )
        .ok()
        .map(|key| format!("{:?}", key.format()));
        let theirs = theirs::agreement::ParsedPublicKey::try_from(
            theirs::agreement::UnparsedPublicKey::new(&theirs::agreement::X25519, &bytes),
        )
        .ok()
        .map(|key| format!("{:?}", key.format()));
        assert_eq!(ours.is_some(), accepted, "X25519 {bytes:02x?}");
        assert_eq!(ours, theirs, "X25519 {bytes:02x?}");
    }
}

fn unhex(hex: &str) -> Vec<u8> {
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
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

/// A big-endian magnitude as a DER INTEGER's contents.
fn integer(magnitude: Vec<u8>) -> Vec<u8> {
    match magnitude[0] {
        0x80.. => [vec![0], magnitude].concat(),
        _ => magnitude,
    }
}

impl Explicit {
    /// A curve's SEC 2 parameters, in hex, as OpenSSL writes them. P-521's
    /// prime and order have no top bit set in their first byte, so DER
    /// writes them with no leading zero, unlike P-256's and P-384's.
    fn new([p, a, b, gx, gy, n]: [&str; 6]) -> Self {
        Self {
            version: vec![1],
            field_type: unhex("2a8648ce3d0101"),
            prime: integer(unhex(p)),
            a: unhex(a),
            b: unhex(b),
            seed: None,
            base: [vec![4], unhex(gx), unhex(gy)].concat(),
            order: integer(unhex(n)),
            cofactor: None,
            after: vec![],
        }
    }

    /// A `SubjectPublicKeyInfo` for `point` with these parameters.
    fn spki(&self, point: &[u8]) -> Vec<u8> {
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
        domain.extend(self.cofactor.iter().flat_map(|c| tlv(0x02, c)));
        domain.extend_from_slice(&self.after);
        let algorithm = [tlv(0x06, ID_EC_PUBLIC_KEY), tlv(0x30, &domain)].concat();
        spki(&algorithm, point)
    }
}

/// A key whose curve is written out as domain parameters, which aws-lc
/// takes when they are exactly a named curve's: rind agrees on RustCrypto's
/// secret with it, and gives each variant around it aws-lc-rs's verdict, for
/// ECDH and ECDSA, on every curve, P-521 included.
#[test]
fn explicit_parameters_match_aws_lc() {
    let p256 = Explicit::new([
        "ffffffff00000001000000000000000000000000ffffffffffffffffffffffff",
        "ffffffff00000001000000000000000000000000fffffffffffffffffffffffc",
        "5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b",
        "6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296",
        "4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5",
        "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
    ]);
    let p384 = Explicit::new([
        "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff",
        "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000fffffffc",
        "b3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef",
        "aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7",
        "3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f",
        "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
    ]);
    let p521 = Explicit::new([
        "01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
        "01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc",
        "0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00",
        "00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66",
        "011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650",
        "01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409",
    ]);
    let explicit = [p256, p384, p521];
    let curves = curves();
    for (i, curve) in curves.iter().enumerate() {
        let name = curve.name;
        let ours = &explicit[i];
        let other = &explicit[(i + 1) % 3];
        let point = &curve.point;

        let key = ours.spki(point);
        let (public, secret) = agree(curve, &key).expect("rind takes the key");
        assert_eq!(secret, (curve.ecdh)(&public), "{name}");
        let signature = (curve.sign)(b"message");
        ours::signature::UnparsedPublicKey::new(curve.ours_ecdsa, &key)
            .verify(b"message", &signature)
            .unwrap();
        // The point may be compressed or hybrid inside it too.
        for raw in [compress(point), hybrid(point)] {
            let key = ours.spki(&raw);
            assert_eq!(agree(curve, &key).unwrap().1.len(), secret.len(), "{name}");
        }

        let edit = |change: &dyn Fn(&mut Explicit)| {
            let mut explicit = ours.clone();
            change(&mut explicit);
            explicit
        };
        let field = (point.len() - 1) / 2;
        let variants = [
            (ours.clone(), true),
            (edit(&|e| e.seed = Some(vec![0, 0xc4, 0x9d])), true),
            (edit(&|e| e.seed = Some(vec![])), true),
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
            (edit(&|e| e.after = tlv(0x05, &[])), false),
            (edit(&|e| e.version = vec![2]), false),
            (edit(&|e| e.version = vec![0, 1]), false),
            (edit(&|e| e.field_type = unhex("2a8648ce3d0102")), false),
            (edit(&|e| e.prime.insert(0, 0)), false),
            (edit(&|e| e.order.insert(0, 0)), false),
            (edit(&|e| *e.b.last_mut().unwrap() ^= 1), false),
            (edit(&|e| *e.base.last_mut().unwrap() ^= 1), false),
            (edit(&|e| e.a = vec![]), false),
            (other.clone(), false),
        ];
        for (explicit, accepted) in variants {
            let key = explicit.spki(point);
            let (ours, theirs) = ecdh_format(curve, &key);
            assert_eq!(theirs.is_some(), accepted, "{name} {key:02x?}");
            assert_eq!(ours, theirs, "{name} {key:02x?}");
            assert_eq!(ecdsa_parses(curve, &key), (accepted, accepted), "{name}");
        }
    }
}

/// Wycheproof's ECDH suites, keys raw and in a `SubjectPublicKeyInfo`: rind
/// takes each public key exactly when aws-lc-rs does, as ECDH and as ECDSA.
/// The private keys are Wycheproof's own, which neither API loads raw, so
/// only the verdicts compare.
#[test]
fn wycheproof_public_keys_match_aws_lc() {
    let curves = curves();
    let dir = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../thirdparty/vectors/wycheproof/testvectors_v1/"
    );
    for (file, curve) in [
        ("ecdh_secp256r1_test.json", &curves[0]),
        ("ecdh_secp384r1_test.json", &curves[1]),
        ("ecdh_secp521r1_test.json", &curves[2]),
        ("ecdh_secp256r1_ecpoint_test.json", &curves[0]),
        ("ecdh_secp384r1_ecpoint_test.json", &curves[1]),
        ("ecdh_secp521r1_ecpoint_test.json", &curves[2]),
    ] {
        let json = std::fs::read_to_string(format!("{dir}{file}")).unwrap();
        let json: serde_json::Value = serde_json::from_str(&json).unwrap();
        let mut ran = 0;
        for test in json["testGroups"]
            .as_array()
            .unwrap()
            .iter()
            .flat_map(|group| group["tests"].as_array().unwrap())
        {
            let public = unhex(test["public"].as_str().unwrap());
            let id = &test["tcId"];
            let (ours, theirs) = ecdh_format(curve, &public);
            assert_eq!(ours, theirs, "{file} tcId {id}");
            let (ours, theirs) = ecdsa_parses(curve, &public);
            assert_eq!(ours, theirs, "{file} tcId {id}");
            ran += 1;
        }
        assert_eq!(Some(ran), json["numberOfTests"].as_u64(), "{file}");
    }
}
