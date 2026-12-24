// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use rind::agreement::*;

use crate::unit::ct;
use crate::vectors::Acvp;

#[test]
fn acvp_x25519_key_gen() {
    for group in crate::vectors::acvp("XECDH-keyGen-RFC7748") {
        for test in group.tests() {
            let key = PrivateKey::from_scalar(&X25519, &test.hex("privateKey")).unwrap();
            assert_eq!(key.public_key().as_ref(), test.hex("publicKey"));
        }
    }
}

/// ACVP checks only an X25519 public key's length.
#[test]
fn acvp_x25519_key_ver() {
    for group in crate::vectors::acvp("XECDH-keyVer-RFC7748") {
        for test in group.tests() {
            let valid = PublicKey::new(&X25519, &test.hex("publicKey")).is_ok();
            assert_eq!(valid, test.flag("testPassed"), "{}", test.str("reason"));
        }
    }
}

#[test]
fn acvp_x25519() {
    for group in crate::vectors::acvp("XECDH-SSC-RFC7748") {
        for test in group.tests() {
            let key = PrivateKey::from_scalar(&X25519, &test.hex("privateIut")).unwrap();
            assert_eq!(key.public_key().as_ref(), test.hex("publicIut"));
            let shared = key.agree(&test.hex("publicServer"));
            match test.flag("testPassed") {
                true => assert_eq!(public(&shared.unwrap()), test.hex("z")),
                false => assert!(shared.is_err()),
            }
        }
    }
}

const ALGORITHMS: [&Algorithm; 4] = [&X25519, &ECDH_P256, &ECDH_P384, &ECDH_P521];

fn public(secret: &SharedSecret) -> Vec<u8> {
    let mut secret = secret.as_ref().to_vec();
    ct::public_slice(&mut secret);
    secret
}

#[test]
fn agrees() {
    for algorithm in ALGORITHMS {
        let alice = PrivateKey::generate(algorithm).unwrap();
        let bob = PrivateKey::generate(algorithm).unwrap();
        let alice_public = alice.public_key();
        let bob_public = bob.public_key();

        let alice_secret = public(&alice.agree(bob_public.as_ref()).unwrap());
        let bob_secret = public(&bob.agree(alice_public.as_ref()).unwrap());
        assert_eq!(alice_secret, bob_secret);
        // A key agrees again, with the same result.
        assert_eq!(
            public(&alice.agree(bob_public.as_ref()).unwrap()),
            alice_secret
        );
    }
}

#[test]
fn round_trips() {
    for algorithm in ALGORITHMS {
        let key = PrivateKey::generate(algorithm).unwrap();
        let peer = PrivateKey::generate(algorithm)
            .unwrap()
            .public_key()
            .clone();
        let secret = public(&key.agree(peer.as_ref()).unwrap());

        let scalar = key.to_scalar();
        let pkcs8 = key.to_pkcs8();
        for loaded in [
            PrivateKey::from_scalar(algorithm, scalar.as_ref()).unwrap(),
            PrivateKey::from_pkcs8(algorithm, pkcs8.as_ref()).unwrap(),
        ] {
            assert_eq!(loaded.public_key().as_ref(), key.public_key().as_ref());
            assert_eq!(public(&loaded.agree(peer.as_ref()).unwrap()), secret);
            let (loaded_scalar, loaded_pkcs8) = (loaded.to_scalar(), loaded.to_pkcs8());
            let loaded_scalar = ct::public_bytes(loaded_scalar.as_ref());
            let scalar = ct::public_bytes(scalar.as_ref());
            let pkcs8 = ct::public_bytes(pkcs8.as_ref());
            assert_eq!(loaded_scalar.as_ref(), scalar.as_ref());
            assert_eq!(loaded_pkcs8.as_ref(), pkcs8.as_ref());
        }
    }
}

// RFC 8410 nests the scalar's OCTET STRING in PKCS#8's, ending the document:
// one a byte short, with every length that holds it cut to match, is refused.
#[test]
fn montgomery_pkcs8_refuses_a_short_scalar() {
    let key = PrivateKey::generate(&X25519).unwrap();
    let mut der = ct::public_bytes(key.to_pkcs8().as_ref()).as_ref().to_vec();
    der.pop();
    let scalar = der.len() - 31;
    for length in [1, scalar - 3, scalar - 1] {
        der[length] -= 1;
    }
    assert_eq!(der[scalar - 4..scalar], [4, 33, 4, 31]);
    let error = PrivateKey::from_pkcs8(&X25519, &der).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("an encoding of the wrong length"),
        "{error}"
    );
}
