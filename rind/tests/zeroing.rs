//! Verification that every value owning a secret (a key, keyed state, or a
//! shared secret) is zeroed on drop, along with every heap block its drop
//! frees.
//!
//! Some of this is subject to whims of the compiler, and
//! hand-written drop impls, so we test it here.
//!
//! Is this test sound? Well, it's a deliberate use-after-drop,
//! so no.
//!
//! To make this work deterministically, we depend on two things:
//!  1. The test checks for zeroisation after dropping
//!     a value but before deallocating it. See the function
//!     `check_zeroed_on_drop` for details.
//!  2. The types whose zeroization is being tested must be
//!     _completely_ filled with zero bytes upon drop, including
//!     any padding bytes. If you have a type like this:
//!     ```
//!     #[repr(C)]
//!     struct Key {
//!         a: u8,
//!         // Note: 7 bytes of padding here, due to the "repr(C)"
//!         b: u64,
//!     }
//!     ```
//!     its drop function can't just do a field-wise zeroing
//!     ```
//!     self.a = 0;
//!     self.b = 0;
//!     ```
//!     because this test will check that the padding bytes between
//!     `a` and `b` have been zeroised too.
//!     Similarly, if the object is an enum wrapping different sized
//!     types, like this:
//!     ```
//!     enum Key {
//!         Key128([u8; 16]),
//!         Key256([u8; 32]),
//!     }
//!     ```
//!     this test will check that all `mem::size_of<Key>` bytes have
//!     been zeroised upon drop, even if the value was a `Key::Key128`
//!     that only initialized half of that space.

use core::cell::Cell;
use core::mem::size_of;
use core::ops::Deref;
use core::pin::Pin;
use core::ptr;
use std::alloc::{GlobalAlloc, Layout, System, dealloc};

/// Counts, for [`check_heap_wiped`], the heap blocks each thread holds, and
/// those a drop under [`check_span_zeroed_on_drop`] frees without wiping.
struct HeapCheck;

thread_local! {
    /// Blocks allocated less blocks freed.
    static LIVE: Cell<isize> = const { Cell::new(0) };
    /// Whether a [`check_heap_wiped`] runs.
    static HEAP: Cell<bool> = const { Cell::new(false) };
    /// Whether a checked value's drop runs.
    static DROPPING: Cell<bool> = const { Cell::new(false) };
    /// How many blocks such a drop freed unwiped, and the last one's size.
    static UNWIPED: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
}

// SAFETY: every call goes to `System`, after only reading the block it frees.
unsafe impl GlobalAlloc for HeapCheck {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        LIVE.set(LIVE.get() + 1);
        // SAFETY: as the caller promises.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        LIVE.set(LIVE.get() - 1);
        // SAFETY: `block` is `layout.size()` readable bytes, as the caller
        // promises.
        if HEAP.get()
            && DROPPING.get()
            && (0..layout.size()).any(|i| unsafe { block.add(i).read() } != 0)
        {
            UNWIPED.set((UNWIPED.get().0 + 1, layout.size()));
        }
        // SAFETY: as the caller promises.
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: HeapCheck = HeapCheck;

/// Runs `f`, which makes a value and checks it with [`check_zeroed_on_drop`],
/// and checks that the value's drop wiped every heap block it freed and that
/// `f` frees every block it allocates: a key's state kept on the heap, such as
/// a context made on first use, is wiped and freed, not leaked, however the
/// key is held.
fn check_heap_wiped(f: impl FnOnce()) {
    let live = LIVE.get();
    HEAP.set(true);
    f();
    HEAP.set(false);
    assert_eq!(LIVE.get(), live, "the value leaked heap blocks");
}

#[test]
fn rsa() {
    use rind::rsa::KeyPair;
    let rsa = KeyPair::from_pkcs1(include_bytes!("../src/high/rsa/rsa8192.der")).unwrap();
    // Encode the public key, which some targets do only on first use.
    rsa.public_key().as_ref();
    check_zeroed_on_drop(Box::pin(rsa.to_pkcs8()));
    check_zeroed_on_drop(Box::pin(rsa));
}

#[test]
fn rsa_oaep() {
    use rind::rsa::*;
    let key =
        DecryptingKey::from_pkcs1(&OAEP_SHA256, include_bytes!("../src/high/rsa/rsa8192.der"))
            .unwrap();
    check_zeroed_on_drop(Box::pin(key));
}

#[test]
fn blind_rsa() {
    use rind::blind_rsa::*;
    let key = KeyPair::from_pkcs8(
        &RSABSSA_SHA384_PSS_RANDOMIZED,
        include_bytes!("../src/high/rsa/rsa8192.pkcs8.der"),
    )
    .unwrap();
    // The client's blinding holds the blind's inverse and the message's
    // random prefix.
    let (_, blinding) = key.public_key().blind(b"message").unwrap();
    check_zeroed_on_drop(Box::pin(blinding));
    check_zeroed_on_drop(Box::pin(key));
}

#[test]
fn ecdsa() {
    use rind::ecdsa::{KeyPair, sign};
    for (algorithm, pkcs8) in [
        (
            &sign::P256_SHA256_ASN1,
            &include_bytes!("../src/high/ecdsa/secp256r1.pkcs8.der")[..],
        ),
        (
            &sign::P384_SHA384_ASN1,
            &include_bytes!("../src/high/ecdsa/secp384r1.pkcs8.der")[..],
        ),
        (
            &sign::P521_SHA512_ASN1,
            &include_bytes!("../src/high/ecdsa/secp521r1.pkcs8.der")[..],
        ),
    ] {
        let key = KeyPair::from_pkcs8(algorithm, pkcs8).unwrap();
        check_zeroed_on_drop(Box::pin(key.to_pkcs8()));
        check_zeroed_on_drop(Box::pin(key.to_scalar()));
        check_zeroed_on_drop(Box::pin(key.to_sec1()));
        check_zeroed_on_drop(Box::pin(key));
    }
}

#[test]
fn ed25519() {
    use rind::ed25519::KeyPair;
    let ed25519 =
        KeyPair::from_pkcs8(include_bytes!("../src/high/asn1/testdata/ed25519-p8v2.bin")).unwrap();
    check_zeroed_on_drop(Box::pin(ed25519.to_pkcs8()));
    check_zeroed_on_drop(Box::pin(ed25519.to_pkcs8v1()));
    check_zeroed_on_drop(Box::pin(ed25519.to_seed()));
    let seed = ed25519.to_seed();
    check_zeroed_on_drop(Box::pin(KeyPair::from_seed(seed.as_ref()).unwrap()));
    check_zeroed_on_drop(Box::pin(ed25519));
}

#[test]
fn ml_dsa() {
    use rind::ml_dsa::{KeyPair, MlDsa44, MlDsa65, MlDsa87, ParameterSet};
    fn check<P: ParameterSet>() {
        let key = KeyPair::<P>::generate().unwrap();
        check_zeroed_on_drop(Box::pin(key.to_pkcs8()));
        check_zeroed_on_drop(Box::pin(key.to_seed().unwrap()));
        let seed = key.to_seed().unwrap();
        check_zeroed_on_drop(Box::pin(KeyPair::<P>::from_seed(seed.as_ref()).unwrap()));
        // Its public key's second verification keeps the expansion, which
        // the drop frees before its wipe.
        let signature = key.sign(b"", b"message").unwrap();
        for _ in 0..2 {
            key.public_key()
                .verify(b"", b"message", signature.as_ref())
                .unwrap();
        }
        check_zeroed_on_drop(Box::pin(key));
    }
    check::<MlDsa44>();
    check::<MlDsa65>();
    check::<MlDsa87>();
}

#[test]
fn slh_dsa() {
    use rind::slh_dsa::{
        KeyPair, ParameterSet, SlhDsaSha2_128f, SlhDsaSha2_192f, SlhDsaSha2_256f, SlhDsaShake128f,
        SlhDsaShake192f, SlhDsaShake256f,
    };
    // The f sets, whose keys are quick to make, cover each key size.
    fn check<P: ParameterSet>() {
        let key = KeyPair::<P>::generate().unwrap();
        check_zeroed_on_drop(Box::pin(key.to_pkcs8()));
        let pkcs8 = key.to_pkcs8();
        check_zeroed_on_drop(Box::pin(KeyPair::<P>::from_pkcs8(pkcs8.as_ref()).unwrap()));
        check_zeroed_on_drop(Box::pin(key));
    }
    check::<SlhDsaSha2_128f>();
    check::<SlhDsaSha2_192f>();
    check::<SlhDsaSha2_256f>();
    check::<SlhDsaShake128f>();
    check::<SlhDsaShake192f>();
    check::<SlhDsaShake256f>();
}

#[test]
fn key_pair() {
    use rind::KeyPair;
    use rind::ml_dsa::{self, MlDsa44, MlDsa87};
    use rind::slh_dsa::{self, SlhDsaShake128f};
    // The enum has no drop of its own, so a caller can move its key out:
    // each variant's key pair wipes its whole value in place, leaving only
    // the tag that names the algorithm.
    let keys = [
        include_bytes!("../src/high/ecdsa/secp256r1.pkcs8.der").to_vec(),
        include_bytes!("../src/high/ecdsa/secp384r1.pkcs8.der").to_vec(),
        include_bytes!("../src/high/ecdsa/secp521r1.pkcs8.der").to_vec(),
        include_bytes!("../src/high/asn1/testdata/ed25519-p8v2.bin").to_vec(),
        include_bytes!("../src/high/rsa/rsa8192.pkcs8.der").to_vec(),
        ml_dsa::KeyPair::<MlDsa44>::generate()
            .unwrap()
            .to_pkcs8()
            .as_ref()
            .to_vec(),
        ml_dsa::KeyPair::<MlDsa87>::generate()
            .unwrap()
            .to_pkcs8()
            .as_ref()
            .to_vec(),
        slh_dsa::KeyPair::<SlhDsaShake128f>::generate()
            .unwrap()
            .to_pkcs8()
            .as_ref()
            .to_vec(),
    ];
    for der in keys {
        let key = Box::pin(KeyPair::from_pkcs8(&der).unwrap());
        let (at, len) = match &*key {
            KeyPair::EcdsaP256(k) | KeyPair::EcdsaP384(k) | KeyPair::EcdsaP521(k) => span(k),
            KeyPair::Ed25519(k) => span(k),
            KeyPair::Rsa(k) => {
                k.public_key().as_ref();
                span(k)
            }
            KeyPair::MlDsa44(k) => span(k),
            KeyPair::MlDsa87(k) => span(k),
            KeyPair::SlhDsaShake128f(k) => span(k),
            other => panic!("no span for {other:?}"),
        };
        let at = at - key.deref() as *const KeyPair as usize;
        check_span_zeroed_on_drop(key, at, len);
    }
}

/// Where `value` starts, and its length.
fn span<T>(value: &T) -> (usize, usize) {
    (value as *const T as usize, size_of::<T>())
}

#[test]
fn ecdh() {
    use rind::agreement::*;
    for algorithm in [&X25519, &ECDH_P256, &ECDH_P384, &ECDH_P521] {
        let key = PrivateKey::generate(algorithm).unwrap();
        let peer = PrivateKey::generate(algorithm)
            .unwrap()
            .public_key()
            .clone();
        check_zeroed_on_drop(Box::pin(key.agree(peer.as_ref()).unwrap()));
        check_zeroed_on_drop(Box::pin(key.to_scalar()));
        check_zeroed_on_drop(Box::pin(key.to_pkcs8()));
        let loaded = PrivateKey::from_pkcs8(algorithm, key.to_pkcs8().as_ref()).unwrap();
        check_zeroed_on_drop(Box::pin(loaded));
        check_zeroed_on_drop(Box::pin(key));
    }
}

#[test]
fn oprf() {
    use rind::oprf::*;
    for suite in [
        &RISTRETTO255_SHA512,
        &P256_SHA256,
        &P384_SHA384,
        &P521_SHA512,
    ] {
        let key = ServerKey::generate(suite).unwrap();
        let (blind, _) = Blind::new(suite, b"input").unwrap();
        check_zeroed_on_drop(Box::pin(key.evaluate(b"input").unwrap()));
        check_zeroed_on_drop(Box::pin(key.to_scalar()));
        check_zeroed_on_drop(Box::pin(blind));
        check_zeroed_on_drop(Box::pin(key));

        let key = voprf::ServerKey::generate(suite).unwrap();
        let (blind, _) = voprf::Blind::new(suite, b"input").unwrap();
        check_zeroed_on_drop(Box::pin(key.to_scalar()));
        check_zeroed_on_drop(Box::pin(blind));
        check_zeroed_on_drop(Box::pin(key));
    }
}

#[test]
fn opaque() {
    use rind::opaque::*;
    // Each suite with its record's length.
    for (suite, record_len) in [
        (&RISTRETTO255_SHA512_ARGON2ID, 192),
        (&P256_SHA256_ARGON2ID, 129),
    ] {
        let setup = ServerSetup::generate(suite).unwrap();
        check_zeroed_on_drop(Box::pin(setup.to_bytes()));
        let (registration, _) = ClientRegistration::start(suite, b"password").unwrap();
        check_zeroed_on_drop(Box::pin(registration));
        // A record whose client key is the server's, so no Argon2id runs.
        let mut record = setup.public_key().to_vec();
        record.resize(record_len, 0xa5);
        let record = RegistrationRecord::new(suite, &record).unwrap();
        let (client, ke1) = ClientLogin::start(suite, b"password").unwrap();
        let credential = Credential {
            identifier: b"user",
            record: &record,
        };
        let (server, _) = setup.login(&ke1, &credential, &Session::default()).unwrap();
        check_zeroed_on_drop(Box::pin(setup.fake_record()));
        check_zeroed_on_drop(Box::pin(client));
        check_zeroed_on_drop(Box::pin(server));
        check_zeroed_on_drop(Box::pin(record));
        check_zeroed_on_drop(Box::pin(setup));
    }
}

#[test]
fn frost() {
    use rind::frost::*;
    for suite in [&ED25519_SHA512, &RISTRETTO255_SHA512, &P256_SHA256] {
        let (mut shares, _) = deal(suite, 2, 3).unwrap();
        let share = shares.pop().unwrap();
        let (nonces, _) = SigningNonces::commit(&share).unwrap();
        check_zeroed_on_drop(Box::pin(share.to_scalar()));
        check_zeroed_on_drop(Box::pin(nonces));
        check_zeroed_on_drop(Box::pin(share));
    }
}

#[test]
fn vrf() {
    use rind::vrf::*;
    for algorithm in [&ECVRF_EDWARDS25519_SHA512_TAI, &ECVRF_P256_SHA256_TAI] {
        let key = KeyPair::generate(algorithm).unwrap();
        check_zeroed_on_drop(Box::pin(key.to_seed()));
        check_zeroed_on_drop(Box::pin(key));
    }
}

#[test]
fn mlkem() {
    use rind::kem::{
        Algorithm, DecapsulationKey, Message, MlKem512, MlKem768, MlKem768P256, MlKem1024,
        MlKem1024P384, XWing,
    };
    fn check<A: Algorithm>() {
        let key = DecapsulationKey::<A>::generate().unwrap();
        check_zeroed_on_drop(Box::pin(key.public_key().clone()));
        let (ciphertext, secret) = key.public_key().encapsulate().unwrap();
        check_zeroed_on_drop(Box::pin(secret));
        let decapsulated = DecapsulationKey::<A>::generate()
            .unwrap()
            .decapsulate(&ciphertext);
        check_zeroed_on_drop(Box::pin(decapsulated));
        let seed = key.to_seed().unwrap();
        check_zeroed_on_drop(Box::pin(
            DecapsulationKey::<A>::from_seed(seed.as_ref()).unwrap(),
        ));
        check_zeroed_on_drop(Box::pin(seed));
        check_zeroed_on_drop(Box::pin(key));
    }
    check::<MlKem512>();
    check::<MlKem768>();
    check::<MlKem1024>();
    check::<XWing>();
    check::<MlKem768P256>();
    check::<MlKem1024P384>();

    // FIPS 203's expanded form, which only ML-KEM has.
    macro_rules! expanded {
        ($($set:ty),*) => {$(
            let bytes = DecapsulationKey::<$set>::generate().unwrap().to_bytes();
            check_zeroed_on_drop(Box::pin(
                DecapsulationKey::<$set>::new(bytes.as_ref()).unwrap(),
            ));
            check_zeroed_on_drop(Box::pin(bytes));
        )*};
    }
    expanded!(MlKem512, MlKem768, MlKem1024);

    // The message an encapsulation is made from, which determines its secret.
    check_zeroed_on_drop(Box::pin(Message::from_random_bytes(&mut [0x5a; 32])));
}

#[test]
fn hpke() {
    use rind::hpke::*;
    for kem in [
        &DHKEM_X25519_HKDF_SHA256,
        &DHKEM_P256_HKDF_SHA256,
        &DHKEM_P384_HKDF_SHA384,
        &DHKEM_P521_HKDF_SHA512,
        &ML_KEM_512,
        &ML_KEM_768,
        &ML_KEM_1024,
        &MLKEM768_X25519,
        &MLKEM768_P256,
        &MLKEM1024_P384,
    ] {
        let key = PrivateKey::generate(kem).unwrap();
        // Each AEAD keys the sealing contexts differently.
        for aead in [&AES_128_GCM, &AES_256_GCM, &CHACHA20_POLY1305] {
            let suite = Suite {
                kdf: &HKDF_SHA256,
                aead,
            };
            let (enc, sender) = Sender::new(suite, key.public_key(), b"info").unwrap();
            check_zeroed_on_drop(Box::pin(sender));
            check_zeroed_on_drop(Box::pin(
                Recipient::new(suite, &key, enc.as_ref(), b"info").unwrap(),
            ));
            // A long message makes the state some CPUs keep for long messages.
            check_heap_wiped(|| {
                let (enc, mut sender) = Sender::new(suite, key.public_key(), b"info").unwrap();
                let mut message = vec![0u8; 16384];
                sender.seal_in_place_append_tag(b"", &mut message).unwrap();
                check_zeroed_on_drop(Box::pin(sender));
                let mut recipient = Recipient::new(suite, &key, enc.as_ref(), b"info").unwrap();
                recipient.open_in_place(b"", &mut message).unwrap();
                check_zeroed_on_drop(Box::pin(recipient));
            });
        }
        for kdf in [&HKDF_SHA256, &HKDF_SHA384, &HKDF_SHA512] {
            let (enc, exporter) = Exporter::sender(kdf, key.public_key(), b"info").unwrap();
            check_zeroed_on_drop(Box::pin(exporter));
            check_zeroed_on_drop(Box::pin(
                Exporter::recipient(kdf, &key, enc.as_ref(), b"info").unwrap(),
            ));
        }
        check_zeroed_on_drop(Box::pin(PrivateKey::derive(kem, b"ikm").unwrap()));
        check_zeroed_on_drop(Box::pin(key.to_bytes()));
        check_zeroed_on_drop(Box::pin(key));
    }
}

#[test]
fn hkdf() {
    use rind::hkdf::*;

    // An `Okm` holds only references to its `Prk` and info, so the keys it
    // converts into are what hold its bytes.
    for algorithm in [&legacy::HKDF_SHA1, &HKDF_SHA256, &HKDF_SHA384, &HKDF_SHA512] {
        let salt = Salt::new(algorithm, b"salt");
        let prk = salt.extract(b"ikm").unwrap();
        let info: &[&[u8]] = &[b"info"];
        check_zeroed_on_drop(Box::pin(Prk::from(prk.expand(info, algorithm).unwrap())));
        check_zeroed_on_drop(Box::pin(rind::hmac::Key::from(
            prk.expand(info, &rind::hmac::HMAC_SHA256).unwrap(),
        )));
        check_zeroed_on_drop(Box::pin(rind::aead::Key::from(
            prk.expand(info, &rind::aead::AES_256_GCM).unwrap(),
        )));
        check_zeroed_on_drop(Box::pin(rind::aead::quic::HeaderProtectionKey::from(
            prk.expand(info, &rind::aead::quic::CHACHA20).unwrap(),
        )));
        check_zeroed_on_drop(Box::pin(Prk::new(algorithm, &[0xff; 32])));
        check_zeroed_on_drop(Box::pin(prk));
        check_zeroed_on_drop(Box::pin(salt));
    }
}

#[test]
fn hmac() {
    use rind::hmac::*;

    for algorithm in [&legacy::HMAC_SHA1, &HMAC_SHA256, &HMAC_SHA384, &HMAC_SHA512] {
        let key = Key::new(algorithm, &[0xffu8; 32]);
        // A partial block leaves message bytes buffered beside the keyed states.
        let mut ctx = Context::with_key(&key);
        ctx.update(&[0xffu8; 3]);
        check_zeroed_on_drop(Box::pin(ctx));
        check_zeroed_on_drop(Box::pin(key));
    }
}

#[test]
fn spake2plus() {
    use rind::spake2plus::*;

    let w0 = [0xff; 32];
    let w1 = [0xee; 32];
    check_zeroed_on_drop(Box::pin(ProverSecrets::new(&w0, &w1).unwrap()));
    check_zeroed_on_drop(Box::pin(VerifierRecord::from_w1(&w0, &w1).unwrap()));

    let (share_p, prover) = ProverSecrets::new(&w0, &w1)
        .unwrap()
        .start(
            &RFC9383,
            &Session {
                context: b"context",
                id_prover: b"prover",
                id_verifier: b"verifier",
            },
        )
        .unwrap();
    let (_, _, verifier) = VerifierRecord::from_w1(&w0, &w1)
        .unwrap()
        .start(
            &RFC9383,
            &Session {
                context: b"context",
                id_prover: b"prover",
                id_verifier: b"verifier",
            },
            &share_p,
        )
        .unwrap();
    check_zeroed_on_drop(Box::pin(prover));
    check_zeroed_on_drop(Box::pin(verifier));

    let (share_p, prover) = ProverSecrets::new(&w0, &w1)
        .unwrap()
        .start(
            &RFC9383,
            &Session {
                context: b"context",
                id_prover: b"prover",
                id_verifier: b"verifier",
            },
        )
        .unwrap();
    let (share_v, confirm_v, _) = VerifierRecord::from_w1(&w0, &w1)
        .unwrap()
        .start(
            &RFC9383,
            &Session {
                context: b"context",
                id_prover: b"prover",
                id_verifier: b"verifier",
            },
            &share_p,
        )
        .unwrap();
    let (_, key) = prover.finish(&share_v, &confirm_v).unwrap();
    check_zeroed_on_drop(Box::pin(key));
}

#[test]
fn pbkdf2() {
    use rind::pbkdf2::*;

    for algorithm in [
        &legacy::PBKDF2_HMAC_SHA1,
        &PBKDF2_HMAC_SHA256,
        &PBKDF2_HMAC_SHA384,
        &PBKDF2_HMAC_SHA512,
    ] {
        check_zeroed_on_drop(Box::pin(Secret::new(algorithm, b"password")));
    }
}

#[test]
fn argon2() {
    check_zeroed_on_drop(Box::pin(rind::argon2::Secret::new(b"password")));
}

#[test]
fn aead() {
    use rind::aead::{
        AES_128_GCM, AES_192_GCM, AES_256_GCM, CHACHA20_POLY1305, Key, Nonce, RandomizedNonceKey,
        Sealer,
    };

    for algorithm in [&AES_128_GCM, &AES_192_GCM, &AES_256_GCM, &CHACHA20_POLY1305] {
        let key = Key::new(algorithm, &[0xffu8; 32][..algorithm.key_len()]).unwrap();
        check_zeroed_on_drop(Box::pin(key.clone()));
        check_zeroed_on_drop(Box::pin(key));
        // A long message makes the state some CPUs keep for long messages,
        // such as Zen 5's verified-garbage key context, which a clone copies
        // into a block of its own.
        check_heap_wiped(|| {
            let key = Key::new(algorithm, &[0xffu8; 32][..algorithm.key_len()]).unwrap();
            let nonce = Nonce::assume_unique_for_key([0; 12]);
            key.seal_in_place_separate_tag(nonce, b"", &mut [0u8; 16384])
                .unwrap();
            check_zeroed_on_drop(Box::pin(key.clone()));
            check_zeroed_on_drop(Box::pin(key));
        });
    }
    check_zeroed_on_drop(Box::pin(RandomizedNonceKey::new(&[0xffu8; 32])));

    // A sealer mid-block, holding unused keystream and a partial block.
    for algorithm in [&AES_128_GCM, &CHACHA20_POLY1305] {
        let key = Key::new(algorithm, &[0xffu8; 32][..algorithm.key_len()]).unwrap();
        let nonce = Nonce::assume_unique_for_key([0xff; 12]);
        let mut sealer = Sealer::new(&key, nonce, &[0xff; 3]).unwrap();
        sealer.update(&mut [0xff; 21]).unwrap();
        check_zeroed_on_drop(Box::pin(sealer));
    }

    use rind::aead::gcm::{self, TagLength};
    use rind::cipher;
    for (algorithm, len) in [
        (&cipher::AES_128, 16),
        (&cipher::AES_192, 24),
        (&cipher::AES_256, 32),
    ] {
        let key = &[0xffu8; 32][..len];
        let key = gcm::Key::new(algorithm, key, TagLength::Truncated32).unwrap();
        check_zeroed_on_drop(Box::pin(key));
        check_heap_wiped(|| {
            let key = &[0xffu8; 32][..len];
            let key = gcm::Key::new(algorithm, key, TagLength::Truncated32).unwrap();
            let iv = gcm::Iv::assume_unique_for_key(&[0; 12]).unwrap();
            key.seal_in_place_separate_tag(iv, b"", &mut [0u8; 16384])
                .unwrap();
            check_zeroed_on_drop(Box::pin(key));
        });
    }

    use rind::aead::quic::{AES_128, AES_256, CHACHA20, HeaderProtectionKey};
    for algorithm in [&AES_128, &AES_256, &CHACHA20] {
        let key = &[0xffu8; 32][..algorithm.key_len()];
        check_zeroed_on_drop(Box::pin(HeaderProtectionKey::new(algorithm, key).unwrap()));
    }
}

#[test]
fn cipher() {
    use rind::cipher::{
        AES_128, AES_192, AES_256, Aes, AesCbcDecryptingKey, AesCbcEncryptingKey, AesCtr, ChaCha20,
    };
    for (algorithm, len) in [(&AES_128, 16), (&AES_192, 24), (&AES_256, 32)] {
        let key = &[0xffu8; 32][..len];
        check_zeroed_on_drop(Box::pin(Aes::new(algorithm, key).unwrap()));
        check_zeroed_on_drop(Box::pin(AesCtr::new(algorithm, key, 128).unwrap()));
        check_zeroed_on_drop(Box::pin(AesCbcEncryptingKey::new(algorithm, key).unwrap()));
        check_zeroed_on_drop(Box::pin(AesCbcDecryptingKey::new(algorithm, key).unwrap()));
    }
    check_zeroed_on_drop(Box::pin(ChaCha20::new(&[0xffu8; 32])));
}

#[test]
fn key_wrap() {
    use rind::key_wrap::{AES_128, AES_192, AES_256, AesKek};
    for (algorithm, len) in [(&AES_128, 16), (&AES_192, 24), (&AES_256, 32)] {
        let key = &[0xffu8; 32][..len];
        check_zeroed_on_drop(Box::pin(AesKek::new(algorithm, key).unwrap()));
    }
}

// With the `zeroize` feature, every type this file checks claims
// `ZeroizeOnDrop`, and the check proves the claim.
#[cfg(feature = "zeroize")]
use zeroize::ZeroizeOnDrop as Wipes;
#[cfg(not(feature = "zeroize"))]
trait Wipes {}
#[cfg(not(feature = "zeroize"))]
impl<T> Wipes for T {}

fn check_zeroed_on_drop<T: Unpin + Wipes>(value: Pin<Box<T>>) {
    check_span_zeroed_on_drop(value, 0, size_of::<T>());
}

/// Checks that dropping `value` zeroes its `len` bytes from offset `at`.
fn check_span_zeroed_on_drop<T: Unpin + Wipes>(value: Pin<Box<T>>, at: usize, len: usize) {
    assert!(at + len <= size_of::<T>());
    // SAFETY: `at + len` is within `value`.
    let ptr = unsafe { (value.deref() as *const T as *const u8).add(at) };
    assert_ne!(len, 0);
    println!("this value is {len} bytes in length");
    let before_drop = read_into_vec(ptr, len);

    // Drop `value` and then read its contents to verify they've been zeroed.
    //
    // Note that we can't just do `drop(value)` and then read the memory where
    // `value` used to be, because of a race condition: if any code in this or
    // any other thread does a heap allocation between the freeing of `value`
    // and the read, that allocation might reuse the same memory where `value`
    // used to live, and those bytes could be overwritten before the read begins.
    //
    // Instead, we unwrap `value`'s `Pin<Box>` to get a raw pointer, call
    // `drop_in_place` on that raw pointer to invoke the object's `Drop`
    // implementation, then make a copy of the memory where `value` used to live,
    // and then finally deallocate the raw pointer to free the memory.

    // SAFETY: After unpinning `value`, we do not do anything that might move it before dropping it.
    let addr = Box::into_raw(unsafe { Pin::into_inner_unchecked(value) });

    // SAFETY: We obtained `addr` by unwrapping a valid `Box<T>`, so it is aligned and non-null.
    DROPPING.set(true);
    UNWIPED.set((0, 0));
    unsafe {
        ptr::drop_in_place(addr);
    }
    DROPPING.set(false);
    let (unwiped, size) = UNWIPED.get();
    assert_eq!(
        unwiped, 0,
        "the drop freed heap blocks it did not wipe, the last {size} bytes"
    );
    let after_drop = read_into_vec(ptr, len);
    // SAFETY: We obtained `addr` by unwrapping a valid `Box<T>`, so it is allocated and `T-`aligned.
    unsafe {
        dealloc(addr as *mut u8, Layout::new::<T>());
    }

    for i in 0..len {
        if after_drop[i] != 0x00 {
            println!("before_drop: {before_drop:02x?}");
            println!("after_drop: {after_drop:02x?}");
            panic!(
                "byte {i} (0x{:x?}) was not cleared after drop",
                after_drop[i]
            );
        }
    }
}

fn read_into_vec(ptr: *const u8, len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(len);

    for i in 0..len {
        // Safety: none
        let byte = unsafe { ptr::read_volatile(ptr.add(i)) };
        out.push(byte);
    }
    out
}
