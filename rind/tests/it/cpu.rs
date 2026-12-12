//! Every operation leaves the CPU state it found.

// Legacy SSE code, such as rind's AES-GCM, pays a state transition or a false
// dependency when it follows a 256- or 512-bit kernel that left the upper
// halves of ymm0-15 dirty, so every operation that may run one must return
// with them clean. XINUSE[2] reports that state where `xgetbv` reads XINUSE;
// a CPU or emulator on which `vzeroupper` does not clear it is not checked.
#[cfg(rind_backend = "x86_64")]
#[test]
fn upper_vector_state_left_clean() {
    use core::arch::asm;
    use core::arch::x86_64::{__cpuid_count, _mm256_zeroupper};

    use rind::aead::{AES_128_GCM, AES_256_GCM, CHACHA20_POLY1305, Key, Nonce};
    use rind::agreement::{self, X25519};
    use rind::digest::{SHA256, SHA512, digest, legacy::SHA1};
    use rind::kem::{self, Ciphertext, DecapsulationKey, EncapsulationKey};
    use rind::{ecdsa, rsa};

    fn dirty() -> bool {
        let xinuse: u32;
        // SAFETY: the caller checked CPUID for `xgetbv` with ECX = 1.
        unsafe {
            asm!("xgetbv", in("ecx") 1, out("eax") xinuse, out("edx") _, options(nomem, nostack))
        };
        xinuse & 4 != 0
    }
    #[target_feature(enable = "avx")]
    fn zeroupper() {
        _mm256_zeroupper();
    }
    fn vzeroupper() {
        // SAFETY: the caller checked for AVX.
        unsafe { zeroupper() };
    }

    let xgetbv1 = __cpuid_count(0xd, 1).eax & 4 != 0;
    if !std::arch::is_x86_feature_detected!("avx") || !xgetbv1 {
        std::io::Write::write_all(
            &mut std::io::stdout(),
            b"skipped: upper_vector_state_left_clean: needs avx and XINUSE\n",
        )
        .unwrap();
        return;
    }
    vzeroupper();
    if dirty() {
        std::io::Write::write_all(
            &mut std::io::stdout(),
            b"skipped: upper_vector_state_left_clean: vzeroupper leaves XINUSE[2] set here\n",
        )
        .unwrap();
        return;
    }

    // Checks the state as `operation` leaves it, before anything it returns
    // is dropped: dropping a key wipes it, which may clear the state.
    fn check<T>(what: &str, operation: impl FnOnce() -> T) -> T {
        vzeroupper();
        let output = operation();
        assert!(!dirty(), "{what} left the upper vector state dirty");
        output
    }

    let nonce = || Nonce::assume_unique_for_key([0; 12]);
    for (algorithm, key_len) in [
        (&AES_128_GCM, 16),
        (&AES_256_GCM, 32),
        (&CHACHA20_POLY1305, 32),
    ] {
        let key = check(&format!("{algorithm:?} key"), || {
            Key::new(algorithm, &vec![1; key_len]).unwrap()
        });
        for len in [32, 1200, 16384] {
            let mut data = vec![2; len];
            let tag = check(&format!("{algorithm:?} seal {len}"), || {
                key.seal_in_place_separate_tag(nonce(), b"aad", &mut data)
                    .unwrap()
            });
            data.extend_from_slice(tag.as_ref());
            check(&format!("{algorithm:?} open {len}"), || {
                key.open_in_place(nonce(), b"aad", &mut data).unwrap().len()
            });
        }
        check(&format!("{algorithm:?} key drop"), || drop(key));
    }

    // Each set's compression widths take their own routines.
    fn mlkem<A: kem::Algorithm>(name: &str) {
        let dk = check(&format!("{name} generate"), || {
            DecapsulationKey::<A>::generate().unwrap()
        });
        let ek = EncapsulationKey::<A>::new(dk.public_key().as_ref()).unwrap();
        let (ciphertext, secret) =
            check(&format!("{name} encapsulate"), || ek.encapsulate().unwrap());
        let ciphertext = Ciphertext::<A>::new(ciphertext.as_ref()).unwrap();
        let decapsulated = check(&format!("{name} decapsulate"), || {
            dk.decapsulate(&ciphertext)
        });
        check(&format!("{name} secret drop"), || {
            drop((secret, decapsulated))
        });
    }
    mlkem::<kem::MlKem512>("ML-KEM-512");
    mlkem::<kem::MlKem768>("ML-KEM-768");
    mlkem::<kem::MlKem1024>("ML-KEM-1024");
    mlkem::<kem::XWing>("X-Wing");
    mlkem::<kem::MlKem768P256>("MLKEM768-P256");
    mlkem::<kem::MlKem1024P384>("MLKEM1024-P384");

    for algorithm in [&SHA1, &SHA256, &SHA512] {
        check(&format!("{algorithm:?}"), || digest(algorithm, &[3; 4096]));
    }
    for algorithm in [
        &ecdsa::sign::P256_SHA256_ASN1,
        &ecdsa::sign::P384_SHA384_ASN1,
    ] {
        let key = check(&format!("{algorithm:?} generate"), || {
            ecdsa::KeyPair::generate(algorithm).unwrap()
        });
        check(&format!("{algorithm:?} sign"), || {
            key.sign(b"message").unwrap()
        });
    }
    let ours = check("X25519 generate", || {
        agreement::PrivateKey::generate(&X25519).unwrap()
    });
    let theirs = agreement::PrivateKey::generate(&X25519)
        .unwrap()
        .public_key()
        .clone();
    check("X25519 agree", || ours.agree(theirs.as_ref()).unwrap());
    let rsa =
        rsa::KeyPair::from_pkcs8(include_bytes!("../../src/high/rsa/rsa2048.pkcs8.der")).unwrap();
    check("RSA-2048 sign", || {
        rsa.sign(&rsa::sign::PKCS1_SHA256, b"message").unwrap()
    });
}
