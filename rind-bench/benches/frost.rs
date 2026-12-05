//! RFC 9591 group commitment construction and signature share verification.
mod common;

use common::Dit;
use rind::frost::{self, SignatureShare, SigningNonces, SigningPackage, Suite, VssCommitment};

type Input = Dit<(SigningPackage, SignatureShare, VssCommitment)>;

fn share(suite: &'static Suite, count: u16) -> Input {
    let (shares, commitment) = frost::deal(suite, count, count).unwrap();
    let (mut nonces, commitments): (Vec<_>, Vec<_>) = shares
        .iter()
        .map(|s| SigningNonces::commit(s).unwrap())
        .unzip();
    let package = SigningPackage::new(commitment.public_key(), &commitments, b"message").unwrap();
    let signature = nonces
        .pop()
        .unwrap()
        .sign(shares.last().unwrap(), &package)
        .unwrap();
    Dit::hold((package, signature, commitment))
}

macro_rules! verify_share {
    ($name:ident, $suite:ident) => {
        mod $name {
            use swole::bench;

            use super::*;

            fn input(count: u16) -> Input {
                share(&frost::$suite, count)
            }

            #[bench(args = [2u16, 8], setup = input)]
            fn rind(input: &Input) {
                let (package, signature, commitment) = &**input;
                package.verify_share(signature, commitment).unwrap();
            }
        }
    };
}

verify_share!(frost_ed25519_verify_share, ED25519_SHA512);
verify_share!(frost_ristretto255_verify_share, RISTRETTO255_SHA512);
verify_share!(frost_p256_verify_share, P256_SHA256);

type PackageInput = Dit<(frost::PublicKey, Vec<frost::Commitments>)>;

fn commitments(suite: &'static Suite, count: u16) -> PackageInput {
    let (shares, commitment) = frost::deal(suite, count, count).unwrap();
    let commitments = shares
        .iter()
        .map(|s| SigningNonces::commit(s).unwrap().1)
        .collect();
    Dit::hold((*commitment.public_key(), commitments))
}

macro_rules! signing_package {
    ($name:ident, $suite:ident) => {
        mod $name {
            use swole::bench;

            use super::*;

            fn input(count: u16) -> PackageInput {
                commitments(&frost::$suite, count)
            }

            #[bench(args = [2u16, 8], setup = input)]
            fn rind(input: &PackageInput) {
                let (key, commitments) = &**input;
                std::hint::black_box(SigningPackage::new(key, commitments, b"message").unwrap());
            }
        }
    };
}

signing_package!(frost_ed25519_signing_package, ED25519_SHA512);
signing_package!(frost_ristretto255_signing_package, RISTRETTO255_SHA512);

fn main() {
    swole::main();
}
