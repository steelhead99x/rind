#[cfg(target_arch = "xtensa")]
fn main() {}

#[cfg(not(target_arch = "xtensa"))]
mod common;

#[cfg(not(target_arch = "xtensa"))]
use std::hint::black_box;

#[cfg(not(target_arch = "xtensa"))]
use common::{Dit, dit};

// X-Wing (draft-connolly-cfrg-xwing-kem), the X25519 and ML-KEM-768 hybrid.
// aws-lc-rs has no X-Wing. libcrux-kem follows draft 06, whose combiner is the
// final draft's, and RustCrypto's `x-wing` the final draft; the tests in
// `rind::kem` check all three against each other byte for byte, and `agree`
// checks them again before any row is timed.
//
// Each row does what a protocol does with one key: keygen draws a seed and
// yields the encapsulation key; encaps parses a received key and
// encapsulates; decaps parses a received ciphertext and decapsulates with a
// key loaded once, as each library keeps it.

#[cfg(not(target_arch = "xtensa"))]
fn libcrux_keypair() -> (libcrux_kem::PrivateKey, libcrux_kem::PublicKey) {
    libcrux_kem::key_gen(
        libcrux_kem::Algorithm::XWingKemDraft06,
        &mut getrandom::SysRng,
    )
    .unwrap()
}

/// Each library decapsulates what the others encapsulate to its key.
#[cfg(not(target_arch = "xtensa"))]
fn agree() {
    use rind::kem::*;
    use x_wing::{Decapsulate, Decapsulator, KeyExport};

    let ours = DecapsulationKey::<XWing>::generate().unwrap();
    let seed = ours.to_seed().unwrap();
    let rustcrypto = x_wing::DecapsulationKey::from(<[u8; 32]>::try_from(seed.as_ref()).unwrap());
    assert_eq!(
        rustcrypto.encapsulation_key().to_bytes().as_slice(),
        ours.public_key().as_ref()
    );
    let (ciphertext, secret) = ours.public_key().encapsulate().unwrap();
    assert_eq!(
        rustcrypto
            .decapsulate(&ciphertext.as_ref().try_into().unwrap())
            .as_slice(),
        secret.as_ref()
    );

    let (libcrux_sk, libcrux_pk) = libcrux_keypair();
    let theirs = EncapsulationKey::<XWing>::new(&libcrux_pk.encode()).unwrap();
    let (ciphertext, secret) = theirs.encapsulate().unwrap();
    let ciphertext =
        libcrux_kem::Ct::decode(libcrux_kem::Algorithm::XWingKemDraft06, ciphertext.as_ref())
            .unwrap();
    assert_eq!(
        ciphertext.decapsulate(&libcrux_sk).unwrap().encode(),
        secret.as_ref()
    );
}

#[cfg(not(target_arch = "xtensa"))]
fn rind_agreed() -> Dit<()> {
    agree();
    dit()
}

#[cfg(not(target_arch = "xtensa"))]
mod xwing_keygen {
    use swole::bench;

    use super::*;

    #[bench]
    fn libcrux_kem() {
        let (sk, pk) = libcrux_keypair();
        black_box((sk.encode(), pk.encode()));
    }

    #[bench]
    fn rustcrypto() {
        use x_wing::{Decapsulator, Generate, KeyExport};
        let key = x_wing::DecapsulationKey::generate();
        black_box(key.encapsulation_key().to_bytes());
    }

    #[bench(setup = rind_agreed)]
    fn rind(_dit: &Dit<()>) {
        use rind::kem::*;
        black_box(DecapsulationKey::<XWing>::generate().unwrap());
    }
}

#[cfg(not(target_arch = "xtensa"))]
mod xwing_encaps {
    use swole::bench;

    use super::*;

    fn libcrux_key() -> Vec<u8> {
        libcrux_keypair().1.encode()
    }

    #[bench(setup = libcrux_key)]
    fn libcrux_kem(bytes: &[u8]) {
        let pk =
            libcrux_kem::PublicKey::decode(libcrux_kem::Algorithm::XWingKemDraft06, bytes).unwrap();
        black_box(pk.encapsulate(&mut getrandom::SysRng).unwrap());
    }

    fn rustcrypto_key() -> Vec<u8> {
        use x_wing::{Decapsulator, Generate, KeyExport};
        let key = x_wing::DecapsulationKey::generate();
        key.encapsulation_key().to_bytes().to_vec()
    }

    #[bench(setup = rustcrypto_key)]
    fn rustcrypto(bytes: &[u8]) {
        use x_wing::Encapsulate;
        let pk = x_wing::EncapsulationKey::try_from(bytes).unwrap();
        black_box(pk.encapsulate());
    }

    fn rind_key() -> Dit<rind::kem::EncapsulationKey<rind::kem::XWing>> {
        use rind::kem::*;
        agree();
        Dit::hold(
            DecapsulationKey::<XWing>::generate()
                .unwrap()
                .public_key()
                .clone(),
        )
    }

    #[bench(setup = rind_key)]
    fn rind(key: &Dit<rind::kem::EncapsulationKey<rind::kem::XWing>>) {
        use rind::kem::*;
        let key = EncapsulationKey::<XWing>::new(key.as_ref()).unwrap();
        black_box(key.encapsulate().unwrap());
    }
}

#[cfg(not(target_arch = "xtensa"))]
mod xwing_decaps {
    use swole::bench;

    use super::*;

    fn libcrux_pair() -> (libcrux_kem::PrivateKey, Vec<u8>) {
        let (sk, pk) = libcrux_keypair();
        let (_, ct) = pk.encapsulate(&mut getrandom::SysRng).unwrap();
        (sk, ct.encode())
    }

    #[bench(setup = libcrux_pair)]
    fn libcrux_kem((sk, bytes): &(libcrux_kem::PrivateKey, Vec<u8>)) {
        let ct = libcrux_kem::Ct::decode(libcrux_kem::Algorithm::XWingKemDraft06, bytes).unwrap();
        black_box(ct.decapsulate(sk).unwrap());
    }

    fn rustcrypto_pair() -> (x_wing::DecapsulationKey, Vec<u8>) {
        use x_wing::{Decapsulator, Encapsulate, Generate};
        let key = x_wing::DecapsulationKey::generate();
        let (ct, _) = key.encapsulation_key().encapsulate();
        (key, ct.as_slice().to_vec())
    }

    #[bench(setup = rustcrypto_pair)]
    fn rustcrypto((key, bytes): &(x_wing::DecapsulationKey, Vec<u8>)) {
        use x_wing::Decapsulate;
        let ct = x_wing::Ciphertext::try_from(bytes.as_slice()).unwrap();
        black_box(key.decapsulate(&ct));
    }

    fn rind_pair() -> Dit<(
        rind::kem::DecapsulationKey<rind::kem::XWing>,
        rind::kem::Ciphertext<rind::kem::XWing>,
    )> {
        use rind::kem::*;
        agree();
        let key = DecapsulationKey::<XWing>::generate().unwrap();
        let (ciphertext, _) = key.public_key().encapsulate().unwrap();
        Dit::hold((key, ciphertext))
    }

    #[bench(setup = rind_pair)]
    fn rind(
        pair: &Dit<(
            rind::kem::DecapsulationKey<rind::kem::XWing>,
            rind::kem::Ciphertext<rind::kem::XWing>,
        )>,
    ) {
        use rind::kem::*;
        let (key, ciphertext) = &**pair;
        let ciphertext = Ciphertext::<XWing>::new(ciphertext.as_ref()).unwrap();
        black_box(key.decapsulate(&ciphertext));
    }
}

#[cfg(not(target_arch = "xtensa"))]
fn main() {
    swole::main();
}
