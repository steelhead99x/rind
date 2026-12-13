use crabgrind::memcheck::{self, MemState};
use crabgrind::valgrind::{self, RunningMode};

use super::{decode, encode};
use crate::KeyPair;

fn mark(value: &[u8], state: MemState) {
    if let RunningMode::Valgrind = valgrind::running_mode() {
        memcheck::mark_memory(value.as_ptr().cast(), value.len(), state).unwrap();
    }
}

/// `admin/ctgrind` runs this under valgrind, which flags any branch or
/// memory index on a private key's bytes while they are PEM encoded and
/// decoded. Whatever the codec only frames is marked public.
#[test]
fn constant_time() {
    let mut keys = vec![include_bytes!("../../../rind/src/high/rsa/rsa2048.pkcs8.der").to_vec()];
    for alg in [
        &rcgen::PKCS_ECDSA_P256_SHA256,
        &rcgen::PKCS_ECDSA_P384_SHA384,
        &rcgen::PKCS_ED25519,
    ] {
        keys.push(KeyPair::generate_for(alg).unwrap().serialize_der());
    }
    for der in keys {
        mark(&der, MemState::Undefined);
        let pem = encode("PRIVATE KEY", &der);
        mark(&der, MemState::Defined);

        // Find the base64 lines while the PEM is public, then mark them.
        mark(pem.as_bytes(), MemState::Defined);
        let base64: Vec<&str> = pem
            .lines()
            .filter(|line| !line.starts_with("-----"))
            .collect();
        for line in &base64 {
            mark(line.as_bytes(), MemState::Undefined);
        }
        // base64ct sizes its output by whether the last two characters
        // are `=`, so memcheck would taint every length derived from the
        // public padding. Keep the final block public; every other block
        // goes through the same transform.
        let last = base64.last().unwrap().as_bytes();
        mark(&last[last.len() - 4..], MemState::Defined);

        let decoded = decode(&pem).unwrap();
        mark(&decoded, MemState::Defined);
        mark(pem.as_bytes(), MemState::Defined);
        assert_eq!(*decoded, der);
    }
}
