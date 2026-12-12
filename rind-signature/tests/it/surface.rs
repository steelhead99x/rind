//! The impls upstream offers that the differential tests do not reach: the
//! key conversions, comparisons, and `Debug`, which prints no private key,
//! and multipart DER signatures.

use signature::{MultipartSigner, MultipartVerifier, Signer, Verifier};

macro_rules! ecdsa {
    ($test:ident, $module:ident, $len:expr) => {
        #[test]
        fn $test() {
            use rind_signature::$module::ecdsa::{DerSignature, SigningKey, VerifyingKey};
            let mut scalar = [0x21u8; $len];
            scalar[0] = 0;
            let key = SigningKey::try_from(scalar.as_slice()).unwrap();
            let again = SigningKey::from_bytes(&key.to_bytes()).unwrap();
            assert!(again == key);
            assert!(key.clone() == key);
            scalar[1] ^= 1;
            assert!(SigningKey::try_from(scalar.as_slice()).unwrap() != key);
            let public: &VerifyingKey = key.as_ref();
            assert_eq!(public, key.verifying_key());
            let encoded = public.to_sec1_bytes();
            assert_eq!(&VerifyingKey::try_from(&encoded[..]).unwrap(), public);
            assert!(format!("{public:?}").starts_with("VerifyingKey("));
            let debug = format!("{key:?}");
            assert!(debug.starts_with("SigningKey { verifying_key: VerifyingKey("));
            assert!(debug.ends_with(".. }"));

            let parts: [&[u8]; 2] = [b"multi", b"part"];
            let der: DerSignature = key.try_multipart_sign(&parts).unwrap();
            public.multipart_verify(&parts, &der).unwrap();
            public.verify(b"multipart", &der).unwrap();
            assert!(
                public
                    .multipart_verify(&[b"multi", b"parts"], &der)
                    .is_err()
            );
        }
    };
}

ecdsa!(ecdsa_p256, p256, 32);
ecdsa!(ecdsa_p384, p384, 48);
ecdsa!(ecdsa_p521, p521, 66);

#[test]
fn ed25519() {
    use crypto_common::getrandom::SysRng;
    use crypto_common::{Generate, TryKeyInit};
    use rind_signature::ed25519::{SigningKey, VerifyingKey};

    let seed = [0x44u8; 32];
    let key = SigningKey::from(seed);
    assert!(SigningKey::from(&seed) == key);
    assert!(<SigningKey as TryKeyInit>::new(&seed.into()).unwrap() == key);
    let generated = SigningKey::try_generate_from_rng(&mut SysRng).unwrap();
    assert!(generated != key);

    let public = key.verifying_key();
    assert_eq!(
        VerifyingKey::try_from(AsRef::<[u8]>::as_ref(&public)).unwrap(),
        public
    );
    assert!(public != generated.verifying_key());
    // A point that is not on the curve is refused.
    assert!(VerifyingKey::try_from([0xffu8; 32].as_slice()).is_err());
    assert!(format!("{public:?}").starts_with("VerifyingKey("));
    let debug = format!("{key:?}");
    assert!(debug.starts_with("SigningKey { verifying_key: VerifyingKey("));
    assert!(debug.ends_with(".. }"));

    let parts: [&[u8]; 2] = [b"multi", b"part"];
    let signature = key.try_multipart_sign(&parts).unwrap();
    key.multipart_verify(&parts, &signature).unwrap();
    assert!(
        key.multipart_verify(&[b"multi", b"parts"], &signature)
            .is_err()
    );
}

#[test]
fn ml_dsa() {
    use rind_signature::ml_dsa::{MlDsa44, Seed, Signature, SigningKey, VerifyingKey};

    let key = SigningKey::<MlDsa44>::from_seed(&Seed::from([0x66; 32]));
    let public = key.verifying_key();
    let decoded = VerifyingKey::<MlDsa44>::decode(&public.encode());
    assert!(decoded == public);
    let other = SigningKey::<MlDsa44>::from_seed(&Seed::from([0x67; 32]));
    assert!(other.verifying_key() != public);
    assert_eq!(format!("{public:?}"), "VerifyingKey { .. }");
    assert_eq!(format!("{key:?}"), "SigningKey { .. }");

    let signature: Signature<MlDsa44> = key.sign(b"self");
    key.verify(b"self", &signature).unwrap();
    assert!(key.verify(b"selves", &signature).is_err());
}

#[test]
fn rsa() {
    use rind_signature::rsa::{pkcs1v15, pss};
    use rsa::pkcs8::DecodePrivateKey;
    type Hash = rind_digest::sha2::Sha256;

    let key = rsa::PrivateKey::from_pkcs8_der(include_bytes!("../data/rsa2048.pkcs8.der")).unwrap();
    let signer = pkcs1v15::SigningKey::<Hash>::try_new(key.clone()).unwrap();
    let verifier = signer.verifying_key().clone();
    verifier.verify(b"clone", &signer.sign(b"clone")).unwrap();
    assert_eq!(format!("{verifier:?}"), "VerifyingKey { .. }");
    assert_eq!(format!("{signer:?}"), "SigningKey { .. }");

    let signer = pss::SigningKey::<Hash>::try_new(key).unwrap();
    let verifier = signer.verifying_key().clone();
    verifier.verify(b"clone", &signer.sign(b"clone")).unwrap();
    assert_eq!(format!("{verifier:?}"), "VerifyingKey { .. }");
    assert_eq!(format!("{signer:?}"), "SigningKey { .. }");
}
