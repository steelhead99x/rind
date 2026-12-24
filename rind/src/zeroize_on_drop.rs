// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! zeroize's `ZeroizeOnDrop` on every public type that wipes itself on drop.
//!
//! `tests/zeroing.rs` checks each of these, and with the `zeroize` feature
//! requires the trait of every type it checks, so a key type it gains must
//! gain its line here too, and an inventory entry in
//! `admin/drop-glue.rs`, which `admin/drop-manifest` checks against this list.

use zeroize::ZeroizeOnDrop;

macro_rules! wipes {
    ($($ty:ty),* $(,)?) => {
        $(impl ZeroizeOnDrop for $ty {})*
    };
}

wipes!(
    // Its variants wipe their whole values, leaving only the tag that names
    // the algorithm.
    crate::KeyPair,
    crate::aead::Key,
    crate::aead::RandomizedNonceKey,
    crate::aead::Sealer<'_>,
    crate::aead::gcm::Key,
    crate::aead::quic::HeaderProtectionKey,
    crate::agreement::PrivateKey,
    crate::agreement::Scalar,
    crate::agreement::SharedSecret,
    crate::argon2::Secret,
    crate::cipher::Aes,
    crate::cipher::AesCbcDecryptingKey,
    crate::cipher::AesCbcEncryptingKey,
    crate::cipher::AesCtr,
    crate::cipher::ChaCha20,
    crate::ecdsa::KeyPair,
    crate::ecdsa::Scalar,
    crate::ed25519::KeyPair,
    crate::ed25519::Seed,
    crate::encoding::Pkcs8,
    crate::encoding::Sec1,
    crate::hkdf::Prk,
    crate::hkdf::Salt,
    crate::hmac::Context,
    crate::hmac::Key,
    crate::hpke::Exporter,
    crate::hpke::PrivateKey,
    crate::hpke::PrivateKeyBytes,
    crate::hpke::Recipient,
    crate::hpke::Sender,
    crate::key_wrap::AesKek,
    crate::pbkdf2::Secret,
    crate::rsa::DecryptingKey,
    crate::rsa::KeyPair,
);

// Its value wipes itself in its heap block before the block is freed, leaving
// only the pointer, which is no secret.
impl<T: ZeroizeOnDrop> ZeroizeOnDrop for crate::Boxed<T> {}
impl ZeroizeOnDrop for crate::kem::Message {}
impl<A: crate::kem::Algorithm> ZeroizeOnDrop for crate::kem::Seed<A> {}
impl<A: crate::kem::Algorithm> ZeroizeOnDrop for crate::kem::DecapsulationKey<A> {}
impl<A: crate::kem::Algorithm> ZeroizeOnDrop for crate::kem::EncapsulationKey<A> {}
impl<A: crate::kem::MlKem> ZeroizeOnDrop for crate::kem::DecapsulationKeyBytes<A> {}
impl<A: crate::kem::Algorithm> ZeroizeOnDrop for crate::kem::SharedSecret<A> {}
#[cfg(feature = "ml-dsa")]
impl ZeroizeOnDrop for crate::ml_dsa::Seed {}
#[cfg(feature = "ml-dsa")]
impl<P: crate::ml_dsa::ParameterSet> ZeroizeOnDrop for crate::ml_dsa::KeyPair<P> {}
#[cfg(feature = "slh-dsa")]
impl<P: crate::slh_dsa::ParameterSet> ZeroizeOnDrop for crate::slh_dsa::KeyPair<P> {}
