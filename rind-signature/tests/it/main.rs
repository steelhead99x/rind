// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! rind-signature's integration tests, one binary so the workspace links one
//! test executable per crate rather than one per file.

#[cfg(all(
    feature = "ed25519",
    feature = "p256",
    feature = "p384",
    feature = "p521",
    feature = "ml-dsa",
    feature = "rsa"
))]
mod ctgrind;
#[cfg(all(feature = "p256", feature = "p384", feature = "p521"))]
mod ecdsa;
#[cfg(feature = "ed25519")]
mod ed25519;
#[cfg(feature = "ml-dsa")]
mod ml_dsa;
#[cfg(feature = "rsa")]
mod rsa;
#[cfg(all(
    feature = "ed25519",
    feature = "p256",
    feature = "p384",
    feature = "p521",
    feature = "ml-dsa",
    feature = "rsa"
))]
mod surface;
#[cfg(all(
    feature = "ed25519",
    feature = "p256",
    feature = "p384",
    feature = "p521",
    feature = "ml-dsa",
    feature = "rsa"
))]
mod upstream;
#[cfg(all(
    feature = "ed25519",
    feature = "p256",
    feature = "p384",
    feature = "p521",
    feature = "ml-dsa",
    feature = "rsa"
))]
mod zeroing;
