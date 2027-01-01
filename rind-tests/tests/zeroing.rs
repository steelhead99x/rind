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
use core::marker::PhantomData;
use core::mem::size_of;
use core::ops::Deref;
use core::pin::Pin;
use core::ptr;
use std::alloc::{GlobalAlloc, Layout, System, dealloc};

/// Counts, for [`check_heap_wiped`], the heap blocks each thread holds, and
/// those a call under [`frees_unwiped`] frees without wiping.
struct HeapCheck;

thread_local! {
    /// Count short-lived allocations too, even when a call frees its scratch.
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
    /// Blocks allocated less blocks freed.
    static LIVE: Cell<isize> = const { Cell::new(0) };
    /// Whether a [`check_heap_wiped`] runs.
    static HEAP: Cell<bool> = const { Cell::new(false) };
    /// Whether a call under [`frees_unwiped`] runs.
    static DROPPING: Cell<bool> = const { Cell::new(false) };
    /// How many blocks such a call freed unwiped, and the last one's size.
    static UNWIPED: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
}

// SAFETY: every call goes to `System`, after only reading the block it frees.
unsafe impl GlobalAlloc for HeapCheck {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCATIONS.set(ALLOCATIONS.get().wrapping_add(1));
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
/// `f` frees every block it allocates: what a key keeps on the heap is wiped
/// and freed, not leaked, however the key is held.
fn check_heap_wiped(f: impl FnOnce()) {
    // The first print on a thread allocates the buffer the test harness
    // captures it in, which outlives `f`.
    println!("checking the heap");
    // The first call into rind detects the CPU, which in a debug build frees
    // the names of the variables that deny a feature. On Darwin the ABI
    // harness's mutex allocates on first lock. SHA-512 does both before the
    // count, so neither is taken for the value's.
    let _ = rind::digest::digest(&rind::digest::SHA512, b"");
    let live = LIVE.get();
    let outer = HEAP.replace(true);
    f();
    HEAP.set(outer);
    assert_eq!(LIVE.get(), live, "the value leaked heap blocks");
}

/// Runs `f`, and returns what it returns, how many heap blocks it freed
/// unwiped, and the last one's size. It sees them only while [`HEAP`] is set.
fn frees_unwiped<R>(f: impl FnOnce() -> R) -> (R, usize, usize) {
    UNWIPED.set((0, 0));
    DROPPING.set(true);
    let result = f();
    DROPPING.set(false);
    let (unwiped, size) = UNWIPED.get();
    (result, unwiped, size)
}

/// Runs `op` and checks that it wiped every heap block it freed, and that it
/// leaves none allocated: what it returns must hold no heap.
fn check_scratch_wiped<R>(op: impl FnOnce() -> R) -> R {
    let mut result = None;
    check_heap_wiped(|| {
        let (value, unwiped, size) = frees_unwiped(op);
        assert_eq!(
            unwiped, 0,
            "the call freed heap blocks it did not wipe, the last {size} bytes"
        );
        result = Some(value);
    });
    result.unwrap()
}

/// [`check_scratch_wiped`] sees scratch freed as it was used, so a clean
/// result means something. The count is compared, not a panic caught, since
/// wasm aborts on panic.
#[test]
fn detects_unwiped_scratch() {
    let scratch = |wipe: bool| {
        // ML-DSA-87's signing scratch, `Polys`: 30 polynomials.
        let mut polys = std::hint::black_box(vec![[1i32; 256]; 30].into_boxed_slice());
        if wipe {
            polys.fill([0; 256]);
            std::hint::black_box(&mut polys);
        }
    };
    check_heap_wiped(|| {
        let ((), unwiped, size) = frees_unwiped(|| scratch(false));
        assert_eq!((unwiped, size), (1, 30 * 1024));
    });
    check_scratch_wiped(|| scratch(true));
}

/// A value whose drop wipes `inline` or `heap` if its flag is not 0, for the
/// canaries below. No field needs padding, whose bytes a move need not keep.
#[cfg(not(target_family = "wasm"))]
struct Planted {
    inline: [usize; 4],
    heap: Option<Box<[u8; 32]>>,
    wipes: [usize; 2],
}

#[cfg(all(not(target_family = "wasm"), feature = "zeroize"))]
impl Wipes for Planted {}

#[cfg(not(target_family = "wasm"))]
impl Drop for Planted {
    fn drop(&mut self) {
        let mut heap = self.heap.take();
        if let ([_, 1], Some(heap)) = (self.wipes, &mut heap) {
            **heap = [0; 32];
        }
        std::hint::black_box(&heap);
        drop(heap);
        if self.wipes[0] == 1 {
            self.inline = [0; 4];
        }
        self.wipes = [0; 2];
        std::hint::black_box(self);
    }
}

#[cfg(not(target_family = "wasm"))]
fn planted(wipes: [usize; 2]) -> Planted {
    Planted {
        inline: [1; 4],
        heap: Some(Box::new([1; 32])),
        wipes,
    }
}

/// The check that every key below goes through passes a drop that wipes all,
/// and fails each that leaves something. wasm aborts on panic.
#[cfg(not(target_family = "wasm"))]
#[test]
fn passes_a_wiped_value() {
    check_zeroed_on_drop(|| planted([1, 1]));
}

#[cfg(not(target_family = "wasm"))]
#[test]
#[should_panic(expected = "was not cleared after drop")]
fn detects_an_unwiped_field() {
    check_zeroed_on_drop(|| planted([0, 1]));
}

#[cfg(not(target_family = "wasm"))]
#[test]
#[should_panic(expected = "heap blocks the drop did not wipe")]
fn detects_an_unwiped_heap_block() {
    check_zeroed_on_drop(|| planted([1, 0]));
}

#[cfg(not(target_family = "wasm"))]
#[test]
#[should_panic(expected = "leaked heap blocks")]
fn detects_a_leaked_heap_block() {
    check_zeroed_on_drop(|| {
        let mut value = planted([1, 1]);
        // Without `black_box`, the optimizer can drop the unused allocation.
        std::mem::forget(std::hint::black_box(value.heap.take()));
        value
    });
}

/// A value that is zero before its drop shows nothing of the drop.
#[cfg(not(target_family = "wasm"))]
#[test]
#[should_panic(expected = "was zero before its drop")]
fn detects_a_zero_value() {
    check_zeroed_on_drop(|| Planted {
        inline: [0; 4],
        heap: None,
        wipes: [0; 2],
    });
}

/// A drop checked outside [`check_heap_wiped`] would miss the heap.
#[cfg(not(target_family = "wasm"))]
#[test]
#[should_panic(expected = "not under check_heap_wiped")]
fn refuses_a_drop_outside_the_heap_check() {
    check_span_zeroed_on_drop(Box::pin(planted([1, 1])), 0, size_of::<Planted>());
}

#[test]
fn rsa() {
    use rind::rsa::KeyPair;
    let rsa = KeyPair::from_pkcs1(include_bytes!("../../rind/src/high/rsa/rsa8192.der")).unwrap();
    // Encode the public key, which some targets do only on first use.
    rsa.public_key().as_ref();
    check_zeroed_on_drop(|| rsa.to_pkcs8());
    let pkcs8 = rsa.to_pkcs8();
    check_zeroed_on_drop(|| KeyPair::from_pkcs8(pkcs8.as_ref()).unwrap());
    check_zeroed_on_drop(|| rsa);
}

#[test]
fn rsa_oaep() {
    use rind::rsa::*;
    let key = DecryptingKey::from_pkcs1(
        &OAEP_SHA256,
        include_bytes!("../../rind/src/high/rsa/rsa8192.der"),
    )
    .unwrap();
    let label = OaepLabel::EMPTY;
    let ciphertext = key.public_key().encrypt(b"plaintext", label).unwrap();
    check_zeroed_on_drop(|| key.decrypt(ciphertext.as_ref(), label).unwrap());
    check_zeroed_on_drop(|| key);
    let pkcs8 = include_bytes!("../../rind/src/high/rsa/rsa8192.pkcs8.der");
    check_zeroed_on_drop(|| DecryptingKey::from_pkcs8(&OAEP_SHA256, pkcs8).unwrap());
}

#[test]
fn ecdsa() {
    use rind::ecdsa::{KeyPair, sign};
    for (algorithm, pkcs8) in [
        (
            &sign::P256_SHA256_ASN1,
            &include_bytes!("../../rind/src/high/ecdsa/secp256r1.pkcs8.der")[..],
        ),
        (
            &sign::P384_SHA384_ASN1,
            &include_bytes!("../../rind/src/high/ecdsa/secp384r1.pkcs8.der")[..],
        ),
        (
            &sign::P521_SHA512_ASN1,
            &include_bytes!("../../rind/src/high/ecdsa/secp521r1.pkcs8.der")[..],
        ),
    ] {
        let key = KeyPair::from_pkcs8(algorithm, pkcs8).unwrap();
        // The pair holds its algorithm, which its drop wipes too.
        assert_eq!(key.algorithm(), algorithm);
        check_zeroed_on_drop(|| key.to_pkcs8());
        check_zeroed_on_drop(|| key.to_scalar());
        check_zeroed_on_drop(|| key.to_sec1());
        check_zeroed_on_drop(|| key);
    }
}

#[test]
fn ed25519() {
    use rind::ed25519::KeyPair;
    let ed25519 = KeyPair::from_pkcs8(include_bytes!(
        "../../rind/src/high/asn1/testdata/ed25519-p8v2.bin"
    ))
    .unwrap();
    check_zeroed_on_drop(|| ed25519.to_pkcs8());
    check_zeroed_on_drop(|| ed25519.to_pkcs8v1());
    check_zeroed_on_drop(|| ed25519.to_seed());
    let seed = ed25519.to_seed();
    check_zeroed_on_drop(|| KeyPair::from_seed(seed.as_bytes()));
    check_zeroed_on_drop(|| ed25519);
}

#[test]
fn ml_dsa() {
    use rind::ml_dsa::{KeyPair, MlDsa44, MlDsa65, MlDsa87, ParameterSet};
    fn check<P: ParameterSet>() {
        let key = KeyPair::<P>::generate().unwrap();
        check_zeroed_on_drop(|| key.to_pkcs8());
        check_zeroed_on_drop(|| key.to_seed().unwrap());
        let seed = key.to_seed().unwrap();
        check_zeroed_on_drop(|| KeyPair::<P>::from_seed(seed.as_bytes()));
        // Signing keeps its secret polynomials on the heap, and wipes them.
        let before = ALLOCATIONS.get();
        let signature =
            check_scratch_wiped(|| key.sign(rind::ml_dsa::Context::EMPTY, b"message").unwrap());
        assert_ne!(ALLOCATIONS.get(), before, "signing scratch left the heap");
        let before = ALLOCATIONS.get();
        let _ = check_scratch_wiped(|| {
            let mut signer = key.signer(rind::ml_dsa::Context::EMPTY);
            signer.update(b"message");
            signer.sign().unwrap()
        });
        assert_ne!(ALLOCATIONS.get(), before, "signing scratch left the heap");
        // The first (uncached) verification allocates nothing.
        let before = ALLOCATIONS.get();
        key.public_key()
            .verify(rind::ml_dsa::Context::EMPTY, b"message", signature.as_ref())
            .unwrap();
        assert_eq!(ALLOCATIONS.get(), before, "uncached verification allocated");

        // The second verification keeps the public expansion, the one block
        // that drop may free unwiped.
        check_heap_wiped(|| {
            let key = KeyPair::<P>::from_seed(seed.as_bytes());
            for _ in 0..2 {
                key.public_key()
                    .verify(rind::ml_dsa::Context::EMPTY, b"message", signature.as_ref())
                    .unwrap();
            }
            check_drop(Box::pin(key), 0, size_of::<KeyPair<P>>(), 1);
        });
    }
    check::<MlDsa44>();
    check::<MlDsa65>();
    check::<MlDsa87>();
}

#[test]
fn key_pair() {
    use rind::KeyPair;
    use rind::ml_dsa::{self, MlDsa44, MlDsa65, MlDsa87};
    // The enum has no drop of its own, so a caller can move its key out:
    // each inline variant's key pair wipes its whole value in place, leaving
    // only the tag that names the algorithm, and each boxed one wipes its
    // heap block, leaving the pointer to it.
    let keys = [
        include_bytes!("../../rind/src/high/ecdsa/secp256r1.pkcs8.der").to_vec(),
        include_bytes!("../../rind/src/high/ecdsa/secp384r1.pkcs8.der").to_vec(),
        include_bytes!("../../rind/src/high/ecdsa/secp521r1.pkcs8.der").to_vec(),
        include_bytes!("../../rind/src/high/asn1/testdata/ed25519-p8v2.bin").to_vec(),
        include_bytes!("../../rind/src/high/rsa/rsa8192.pkcs8.der").to_vec(),
        ml_dsa::KeyPair::<MlDsa44>::generate()
            .unwrap()
            .to_pkcs8()
            .as_ref()
            .to_vec(),
        ml_dsa::KeyPair::<MlDsa65>::generate()
            .unwrap()
            .to_pkcs8()
            .as_ref()
            .to_vec(),
        ml_dsa::KeyPair::<MlDsa87>::generate()
            .unwrap()
            .to_pkcs8()
            .as_ref()
            .to_vec(),
    ];
    for der in keys {
        check_heap_wiped(|| {
            let key = Box::pin(KeyPair::from_pkcs8(&der).unwrap());
            let (at, len) = match &*key {
                KeyPair::EcdsaP256(k) | KeyPair::EcdsaP384(k) | KeyPair::EcdsaP521(k) => span(k),
                KeyPair::Ed25519(k) => span(k),
                KeyPair::Rsa(k) => {
                    k.public_key().as_ref();
                    boxed(k)
                }
                KeyPair::MlDsa44(k) => boxed(k),
                KeyPair::MlDsa65(k) => boxed(k),
                KeyPair::MlDsa87(k) => boxed(k),
                other => panic!("no span for {other:?}"),
            };
            let at = at - key.deref() as *const KeyPair as usize;
            check_span_zeroed_on_drop(key, at, len);
        });
        // A caller moves a boxed key pair out of the enum to sign with, as
        // rind-rustls and rind-rcgen do: the `Boxed` it gets still wipes its
        // block before freeing it.
        check_heap_wiped(|| match KeyPair::from_pkcs8(&der).unwrap() {
            KeyPair::Rsa(k) => {
                k.public_key().as_ref();
                check_span_zeroed_on_drop(Box::pin(k), 0, 0);
            }
            KeyPair::MlDsa44(k) => check_span_zeroed_on_drop(Box::pin(k), 0, 0),
            KeyPair::MlDsa65(k) => check_span_zeroed_on_drop(Box::pin(k), 0, 0),
            KeyPair::MlDsa87(k) => check_span_zeroed_on_drop(Box::pin(k), 0, 0),
            _ => {}
        });
    }
}

/// Where the pointer `value` is, and nothing of it: it is no secret, and
/// [`check_heap_wiped`] checks the block it points to.
fn boxed<T>(value: &T) -> (usize, usize) {
    (span(value).0, 0)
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
        check_zeroed_on_drop(|| key.agree(peer.as_ref()).unwrap());
        check_zeroed_on_drop(|| key.to_scalar());
        check_zeroed_on_drop(|| key.to_pkcs8());
        let loaded = PrivateKey::from_pkcs8(algorithm, key.to_pkcs8().as_ref()).unwrap();
        check_zeroed_on_drop(|| loaded);
        check_zeroed_on_drop(|| key);
    }
}

#[test]
fn mlkem() {
    use rind::kem::*;
    fn check<A: Algorithm>() {
        // A key keeps its decoded public key in a block of its own.
        check_zeroed_on_drop(|| DecapsulationKey::<A>::generate().unwrap());
        let key = DecapsulationKey::<A>::generate().unwrap();
        check_zeroed_on_drop(|| key.public_key().clone());
        let (ciphertext, secret) = key.public_key().encapsulate().unwrap();
        // A changed ciphertext decapsulates to a secret of the key's own.
        let mut tampered = ciphertext.as_ref().to_vec();
        tampered[0] ^= 1;
        let tampered = Ciphertext::<A>::new(&tampered).unwrap();
        assert_ne!(key.decapsulate(&tampered).as_ref(), secret.as_ref());
        for ciphertext in [&ciphertext, &tampered] {
            check_zeroed_on_drop(|| key.decapsulate(ciphertext));
            check_scratch_wiped(|| drop(key.decapsulate(ciphertext)));
        }
        check_zeroed_on_drop(|| secret);
        let seed = key.to_seed().unwrap();
        check_zeroed_on_drop(|| DecapsulationKey::<A>::from_seed(seed.as_bytes()));
        check_zeroed_on_drop(|| seed);
    }
    check::<MlKem512>();
    check::<MlKem768>();
    check::<MlKem1024>();
    check::<XWing>();

    // FIPS 203's expanded form, which only ML-KEM has.
    macro_rules! expanded {
        ($($set:ty),*) => {$(
            let bytes = DecapsulationKey::<$set>::generate().unwrap().to_bytes();
            check_zeroed_on_drop(|| DecapsulationKey::<$set>::new(bytes.as_ref()).unwrap());
            check_zeroed_on_drop(|| bytes);
        )*};
    }
    expanded!(MlKem512, MlKem768, MlKem1024);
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
    ] {
        let key = PrivateKey::generate(kem).unwrap();
        // Each AEAD keys the sealing contexts differently.
        for aead in [&AES_128_GCM, &AES_256_GCM, &CHACHA20_POLY1305] {
            let suite = Suite {
                kdf: &HKDF_SHA256,
                aead,
            };
            let (enc, sender) = Sender::new(suite, key.public_key(), b"info").unwrap();
            check_zeroed_on_drop(|| sender);
            check_zeroed_on_drop(|| Recipient::new(suite, &key, &enc, b"info").unwrap());
            // No message, however long, leaves state on the heap.
            check_heap_wiped(|| {
                let (enc, mut sender) = Sender::new(suite, key.public_key(), b"info").unwrap();
                let mut message = vec![0u8; 16384];
                sender.seal_in_place_append_tag(b"", &mut message).unwrap();
                check_zeroed_on_drop(|| sender);
                let mut recipient = Recipient::new(suite, &key, &enc, b"info").unwrap();
                recipient.open_in_place(b"", &mut message).unwrap();
                check_zeroed_on_drop(|| recipient);
            });
        }
        for kdf in [&HKDF_SHA256, &HKDF_SHA384, &HKDF_SHA512] {
            let (enc, exporter) = Exporter::sender(kdf, key.public_key(), b"info").unwrap();
            check_zeroed_on_drop(|| exporter);
            check_zeroed_on_drop(|| Exporter::recipient(kdf, &key, &enc, b"info").unwrap());
        }
        check_zeroed_on_drop(|| PrivateKey::derive(kem, b"ikm").unwrap());
        check_zeroed_on_drop(|| key.to_bytes());
        check_zeroed_on_drop(|| PrivateKey::from_bytes(kem, key.to_bytes().as_ref()).unwrap());
        check_zeroed_on_drop(|| PrivateKey::generate(kem).unwrap());
    }
}

#[test]
fn hkdf() {
    use rind::hkdf::*;

    for algorithm in [&legacy::HKDF_SHA1, &HKDF_SHA256, &HKDF_SHA384, &HKDF_SHA512] {
        let salt = Salt::new(algorithm, b"salt");
        let prk = salt.extract(b"ikm");
        let info: &[&[u8]] = &[b"info"];
        check_zeroed_on_drop(|| prk.expand(info, algorithm));
        check_zeroed_on_drop(|| prk.expand(info, &rind::hmac::HMAC_SHA256));
        check_zeroed_on_drop(|| {
            prk.expand(info, PhantomData::<rind::aead::Key<rind::aead::Aes256Gcm>>)
        });
        check_zeroed_on_drop(|| {
            prk.expand(
                info,
                PhantomData::<rind::aead::quic::HeaderProtectionKey<rind::aead::ChaCha20Poly1305>>,
            )
        });
        check_zeroed_on_drop(|| prk.expand(info, PhantomData::<rind::aead::RandomizedNonceKey>));
        check_zeroed_on_drop(|| Prk::new(algorithm, &[0xff; 32]));
        check_zeroed_on_drop(|| prk);
        check_zeroed_on_drop(|| salt);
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
        check_zeroed_on_drop(|| ctx);
        check_zeroed_on_drop(|| key);
    }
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
        check_zeroed_on_drop(|| Secret::new(algorithm, b"password"));
    }
}

/// A key of `A`'s length with every bit set.
fn aead_key<A: rind::aead::Algorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>() -> A::KeyBytes {
    [0xff; 32][..A::KEY_LEN].try_into().ok().unwrap()
}

#[test]
fn aead() {
    use rind::aead::*;

    fn check<A: Algorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>() {
        let bytes = aead_key::<A>();
        let key = Key::<A>::new(&bytes);
        check_zeroed_on_drop(|| key.clone());
        check_zeroed_on_drop(|| key);
        // No message, however long, leaves state on the heap.
        check_heap_wiped(|| {
            let key = Key::<A>::new(&bytes);
            let nonce = Nonce::assume_unique_for_key([0; 12]);
            let _ = key
                .seal_in_place_separate_tag(nonce, &[], &mut [0u8; 16384])
                .unwrap();
            check_zeroed_on_drop(|| key.clone());
            check_zeroed_on_drop(|| key);
        });

        // A sealer mid-block, holding unused keystream and a partial block.
        let key = Key::<A>::new(&bytes);
        let nonce = Nonce::assume_unique_for_key([0xff; 12]);
        let mut sealer = Sealer::new(&key, nonce, &[&[0xff; 3]]).unwrap();
        // 1045 bytes runs x86_64's vector Poly1305 update (from 512 bytes)
        // while still leaving unused keystream and a partial block.
        sealer.update(&mut [0xff; 1045]).unwrap();
        check_zeroed_on_drop(|| sealer);
    }
    check::<Aes128Gcm>();
    check::<Aes192Gcm>();
    check::<Aes256Gcm>();
    check::<ChaCha20Poly1305>();

    let randomized = RandomizedNonceKey::new(&[0xffu8; 32]);
    check_zeroed_on_drop(|| randomized.clone());
    check_zeroed_on_drop(|| randomized);

    // Its next sequence number is past 0, so it has bits to wipe too.
    let mut nonces = NonceCounter::new(&[0xff; 12]);
    let _ = nonces.next().unwrap();
    check_zeroed_on_drop(|| nonces);
}

#[test]
fn aead_gcm() {
    use rind::aead::gcm::*;
    use rind::aead::{Aes128Gcm, Aes192Gcm, Aes256Gcm};

    fn check<A: AesGcmAlgorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>() {
        let bytes = aead_key::<A>();
        let key = || Key::<A>::new(&bytes, TagLength::Truncated32);
        check_zeroed_on_drop(key);
        check_heap_wiped(|| {
            let key = key();
            let iv = Iv::assume_unique_for_key(&[0; 12]).unwrap();
            let _ = key
                .seal_in_place_separate_tag(iv, &[], &mut [0u8; 16384])
                .unwrap();
            check_zeroed_on_drop(|| key);
        });
    }
    check::<Aes128Gcm>();
    check::<Aes192Gcm>();
    check::<Aes256Gcm>();
}

#[test]
fn aead_quic() {
    use rind::aead::quic::*;
    use rind::aead::{Aes128Gcm, Aes256Gcm, ChaCha20Poly1305};

    fn check<A: QuicAlgorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>() {
        check_zeroed_on_drop(|| HeaderProtectionKey::<A>::new(&aead_key::<A>()));
    }
    check::<Aes128Gcm>();
    check::<Aes256Gcm>();
    check::<ChaCha20Poly1305>();
}

#[test]
fn cipher() {
    use rind::cipher::{
        Aes, Aes128, Aes192, Aes256, AesCbcDecryptingKey, AesCbcEncryptingKey, AesCtr, ChaCha20,
        ChaChaNonce, CtrNonce,
    };
    let key128 = [0xffu8; 16];
    let key192 = [0xffu8; 24];
    let key256 = [0xffu8; 32];
    check_zeroed_on_drop(|| Aes::<Aes128>::new(&key128));
    check_zeroed_on_drop(|| AesCtr::<Aes128, 128>::new(&key128));
    check_zeroed_on_drop(|| AesCbcEncryptingKey::<Aes128>::new(&key128));
    check_zeroed_on_drop(|| AesCbcDecryptingKey::<Aes128>::new(&key128));
    check_zeroed_on_drop(|| Aes::<Aes192>::new(&key192));
    check_zeroed_on_drop(|| AesCtr::<Aes192, 128>::new(&key192));
    check_zeroed_on_drop(|| AesCbcEncryptingKey::<Aes192>::new(&key192));
    check_zeroed_on_drop(|| AesCbcDecryptingKey::<Aes192>::new(&key192));
    check_zeroed_on_drop(|| Aes::<Aes256>::new(&key256));
    check_zeroed_on_drop(|| AesCtr::<Aes256, 128>::new(&key256));
    check_zeroed_on_drop(|| AesCbcEncryptingKey::<Aes256>::new(&key256));
    check_zeroed_on_drop(|| AesCbcDecryptingKey::<Aes256>::new(&key256));
    check_zeroed_on_drop(|| ChaCha20::new(&[0xffu8; 32]));
    // A stream mid-block holds unused keystream.
    macro_rules! ctr_stream {
        ($($aes:ty, $key:expr);*) => {$(
            let ctr = AesCtr::<$aes>::new($key);
            let mut stream = ctr.stream(CtrNonce::assume_unique_for_key([0; 16]));
            stream.apply_keystream(&mut [0xffu8; 17]).unwrap();
            check_zeroed_on_drop(|| stream);
        )*};
    }
    ctr_stream!(Aes128, &key128; Aes192, &key192; Aes256, &key256);
    let chacha = ChaCha20::new(&[0xffu8; 32]);
    let mut chacha_stream = chacha.stream(ChaChaNonce::assume_unique_for_key([0; 12], 0));
    chacha_stream.apply_keystream(&mut [0xffu8; 17]).unwrap();
    check_zeroed_on_drop(|| chacha_stream);
}

#[test]
fn key_wrap() {
    use rind::cipher::{Aes128, Aes192, Aes256};
    use rind::key_wrap::{AesKek, Kw, Kwp};
    let key128 = [0xffu8; 16];
    let key192 = [0xffu8; 24];
    let key256 = [0xffu8; 32];
    check_zeroed_on_drop(|| AesKek::<Aes128, Kw>::new(&key128));
    check_zeroed_on_drop(|| AesKek::<Aes192, Kw>::new(&key192));
    check_zeroed_on_drop(|| AesKek::<Aes256, Kw>::new(&key256));
    check_zeroed_on_drop(|| AesKek::<Aes128, Kwp>::new(&key128));
    check_zeroed_on_drop(|| AesKek::<Aes192, Kwp>::new(&key192));
    check_zeroed_on_drop(|| AesKek::<Aes256, Kwp>::new(&key256));
}

// With the `zeroize` feature, every type this file checks claims
// `ZeroizeOnDrop`, and the check proves the claim.
#[cfg(feature = "zeroize")]
use zeroize::ZeroizeOnDrop as Wipes;
#[cfg(not(feature = "zeroize"))]
trait Wipes {}
#[cfg(not(feature = "zeroize"))]
impl<T> Wipes for T {}

/// Checks that dropping the value `make` returns zeroes it in place and every
/// heap block it holds, and leaks none. `make` must allocate those blocks, so
/// that this counts them.
fn check_zeroed_on_drop<T: Unpin + Wipes>(make: impl FnOnce() -> T) {
    check_heap_wiped(|| check_span_zeroed_on_drop(Box::pin(make()), 0, size_of::<T>()));
}

/// Checks that dropping `value` zeroes its `len` bytes from offset `at`, and
/// every heap block it holds.
fn check_span_zeroed_on_drop<T: Unpin + Wipes>(value: Pin<Box<T>>, at: usize, len: usize) {
    check_drop(value, at, len, 0);
}

/// [`check_span_zeroed_on_drop`], but for `public` heap blocks, which the drop
/// must free unwiped: they hold no secret.
fn check_drop<T: Unpin + Wipes>(value: Pin<Box<T>>, at: usize, len: usize, public: usize) {
    assert!(at + len <= size_of::<T>());
    // SAFETY: `at + len` is within `value`.
    let ptr = unsafe { (value.deref() as *const T as *const u8).add(at) };
    // Outside it, the drop could free unwiped blocks unseen.
    assert!(HEAP.get(), "not under check_heap_wiped");
    println!("this value is {len} bytes in length");
    let before_drop = read_into_vec(ptr, len);
    // A value that is all zero shows nothing. One of no length is a boxed
    // value, whose heap block holds its bytes.
    assert!(
        len == 0 || before_drop.iter().any(|&byte| byte != 0),
        "the value was zero before its drop"
    );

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
    let ((), unwiped, size) = frees_unwiped(|| unsafe { ptr::drop_in_place(addr) });
    assert_eq!(
        unwiped, public,
        "heap blocks the drop did not wipe, the last {size} bytes"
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
