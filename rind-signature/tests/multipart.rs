//! A message signed or verified in parts is the whole message, however it
//! is split, empty parts and an empty message included, for each scheme:
//! ECDSA and ML-DSA, which rind streams, and Ed25519 and RSA, which it joins.

#[cfg(any(
    feature = "ed25519",
    feature = "p256",
    feature = "p384",
    feature = "p521",
    feature = "ml-dsa",
))]
use signature::{MultipartSigner, MultipartVerifier, Signer, Verifier};

#[cfg(any(
    feature = "ed25519",
    feature = "p256",
    feature = "p384",
    feature = "p521",
    feature = "ml-dsa",
))]
const MESSAGE: &[u8] = b"a message of some fifty bytes, split every which way";

/// `message` split at each point, with empty parts around and between the
/// halves, and as no parts at all where it is empty.
#[cfg(any(
    feature = "ed25519",
    feature = "p256",
    feature = "p384",
    feature = "p521",
    feature = "ml-dsa",
))]
fn splits(message: &[u8]) -> Vec<Vec<&[u8]>> {
    let mut splits = vec![vec![message]];
    for at in 0..=message.len() {
        let (head, tail) = message.split_at(at);
        splits.push(vec![head, tail]);
        splits.push(vec![&[], head, &[], tail, &[]]);
    }
    if message.is_empty() {
        splits.push(Vec::new());
    }
    splits
}

/// Signs every split of each message in parts and whole, and checks each
/// verifies the other way, and that a changed part fails.
#[cfg(any(
    feature = "ed25519",
    feature = "p256",
    feature = "p384",
    feature = "p521",
    feature = "ml-dsa",
))]
fn check<S, K, V>(key: &K, public: &V)
where
    K: Signer<S> + MultipartSigner<S>,
    V: Verifier<S> + MultipartVerifier<S>,
{
    for message in [MESSAGE, b""] {
        let whole = key.try_sign(message).unwrap();
        for parts in splits(message) {
            let multi = key.try_multipart_sign(&parts).unwrap();
            public.verify(message, &multi).unwrap();
            public.multipart_verify(&parts, &whole).unwrap();
            public.multipart_verify(&parts, &multi).unwrap();
            let mut changed = parts.clone();
            changed.push(b"!");
            assert!(public.multipart_verify(&changed, &whole).is_err());
        }
    }
}

#[cfg(any(feature = "p256", feature = "p384", feature = "p521"))]
macro_rules! ecdsa {
    ($test:ident, $module:ident, $len:expr) => {
        #[test]
        fn $test() {
            use rind_signature::$module::ecdsa::{DerSignature, Signature, SigningKey};
            let mut scalar = [0x21u8; $len];
            scalar[0] = 0;
            let key = SigningKey::try_from(scalar.as_slice()).unwrap();
            check::<Signature, _, _>(&key, key.verifying_key());
            check::<DerSignature, _, _>(&key, key.verifying_key());
        }
    };
}

#[cfg(feature = "p256")]
ecdsa!(ecdsa_p256, p256, 32);
#[cfg(feature = "p384")]
ecdsa!(ecdsa_p384, p384, 48);
#[cfg(feature = "p521")]
ecdsa!(ecdsa_p521, p521, 66);

#[cfg(feature = "ed25519")]
#[test]
fn ed25519() {
    use rind_signature::ed25519::SigningKey;
    let key = SigningKey::from([0x44u8; 32]);
    check(&key, &key.verifying_key());
    check(&key, &key);
    // Ed25519 is deterministic: the parts sign as the whole does.
    for parts in splits(MESSAGE) {
        assert_eq!(key.try_multipart_sign(&parts).unwrap(), key.sign(MESSAGE));
    }
}

#[cfg(feature = "ml-dsa")]
#[test]
fn ml_dsa() {
    use rind_signature::ml_dsa::{MlDsa44, Seed, SigningKey};
    let key = SigningKey::<MlDsa44>::from_seed(&Seed::from([0x66; 32]));
    check(&key, &key.verifying_key());
}

/// `ed25519_dalek::SigningKey::verify` is inherent, so it needs no
/// `Verifier` in scope: this module imports none.
#[cfg(feature = "ed25519")]
mod inherent {
    use rind_signature::ed25519::SigningKey;

    #[test]
    fn ed25519_signing_key_verifies() {
        let key = SigningKey::from([0x44u8; 32]);
        let signature = signature::Signer::sign(&key, b"message");
        key.verify(b"message", &signature).unwrap();
        assert!(key.verify(b"massage", &signature).is_err());
    }
}
