// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
//! Fast cryptography for Rust, with proofs in [Lean](https://lean-lang.org/)
//! from the API down to the assembly. The
//! [README](https://github.com/kixel-ai/rind#readme) says what is proven and
//! what is not yet, for each operation and CPU.
//!
//! To move a program from ring, aws-lc-rs, or a library above them, see the
//! [adapters](https://rind.kixel.me/from), which need few or no code changes.
//!
//! # Quickstart
//!
//! ```
//! use rind::ecdsa::{KeyPair, PublicKey, sign, verify};
//!
//! # fn main() -> Result<(), rind::Error> {
//! let key_pair = KeyPair::generate(&sign::P256_SHA256_ASN1)?;
//! let signature = key_pair.sign(b"hello")?;
//!
//! // The peer parses the public key for the algorithm it accepts.
//! let encoded = key_pair.public_key().as_ref();
//! let public_key = PublicKey::new(&verify::P256_SHA256_ASN1, encoded)?;
//! public_key.verify(b"hello", signature.as_ref())?;
//! # Ok(())
//! # }
//! ```
//!
//! # Modules
//!
//! | To | Use |
//! |---|---|
//! | Encrypt and authenticate messages | [`aead`], or [`hpke`] to a public key |
//! | Agree on a secret with a peer | [`agreement`] (X25519, ECDH), [`kem`] (ML-KEM, X-Wing) |
//! | Sign and verify | [`ed25519`], [`ecdsa`], [`rsa`], [`ml_dsa`](ml_dsa/index.html), or [`KeyPair`] for any supported PKCS#8 signing key |
//! | Hash, and authenticate with a shared key | [`digest`], [`hmac`] |
//! | Derive keys | [`hkdf`] from a secret, [`pbkdf2`] from a password |
//! | Wrap a key with another | [`key_wrap`] |
//! | Meet a protocol that needs a bare cipher | [`cipher`] |
//! | Compare secrets, and encode keys as DER | [`constant_time`], [`encoding`] |
//! | Query the CPU, or hold its timing mode | [`cpu`] |
//!
//! # Features
//!
//! - `alloc`, on by default: what needs a global allocator, which is
//!   [`rsa`], [`ml_dsa`](ml_dsa/index.html), [`kem`], [`hpke`], [`KeyPair`],
//!   and exporting keys as [`encoding::Pkcs8`] or [`encoding::Spki`].
//!   Everything else builds without one, loading those encodings included.
//! - `ml-dsa`, on by default, with `alloc`: the ML-DSA module and its [`KeyPair`] variants.
//!   Turn it off where [`KeyPair::from_pkcs8`] would link an algorithm the
//!   program never uses.
//! - `wasm_js`: random bytes from the JavaScript host's Web Crypto on
//!   `wasm32-unknown-unknown`, through getrandom's feature of that name.
//! - `zeroize`: zeroize's `ZeroizeOnDrop` on each type that wipes itself.
//!
//! Runtime dispatch can link algorithms the caller never selects. An
//! X25519 exchange through [`agreement`] can link all four curves, and
//! [`hpke`] with X25519 can also link ML-KEM and X-Wing, with all three of
//! its AEADs. An RSA-OAEP key links OAEP with every hash, and [`rsa`] signing
//! or verifying with an algorithm chosen at run time links every padding and
//! hash.
//!
//! # What to expect
//!
//! - **`no_std`:** rind needs a global allocator only for its `alloc` feature,
//!   and `std` only where the target has an operating system and a build needs
//!   one, which it detects itself.
//! - **Randomness:** every random byte comes from getrandom 0.4, and no call
//!   takes a source. A target that getrandom does not support needs
//!   [a source of its own](https://github.com/kixel-ai/rind/blob/main/docs/randomness.md).
//! - **Errors:** what caller input can make fail returns an [`Error`], or a
//!   [`KeyRejected`] for a key, rather than panicking.
//! - **Wiping:** keys and keyed state are wiped on drop. Messages, digest
//!   contexts, and copies on the stack or in registers generally are not.
//! - **Timing on Arm:** where [`cpu::Dit`] says the CPU and target support it,
//!   rind turns data-independent timing on and off around each call that
//!   handles a secret. Hold [`cpu::Dit::hold`]'s guard around a
//!   batch of calls to pay that once. It is not `Send`, so never hold it across
//!   an `.await` on a multi-threaded runtime.
#![allow(
    clippy::too_many_arguments,
    reason = "assembly ports and protocol steps take their operands flat, as the specs and C sources do"
)]
#![forbid(unused_must_use)]
#![warn(
    clippy::alloc_instead_of_core,
    clippy::let_underscore_must_use,
    clippy::ptr_as_ptr,
    clippy::ptr_cast_constness,
    clippy::std_instead_of_core,
    clippy::undocumented_unsafe_blocks,
    clippy::upper_case_acronyms,
    clippy::use_self,
    elided_lifetimes_in_paths,
    missing_docs,
    trivial_numeric_casts,
    unreachable_pub,
    unused_import_braces,
    unused_extern_crates,
    unused_qualifications
)]
#![cfg_attr(docsrs, feature(doc_cfg))]
// Without an allocator, the helpers only RSA, the KEMs, HPKE, and the owned
// encodings call go unused. The build with one is a superset, which still
// flags code nothing uses.
#![cfg_attr(
    not(feature = "alloc"),
    expect(
        dead_code,
        unreachable_pub,
        unused_imports,
        reason = "helpers of what needs an allocator"
    )
)]
// Unit tests run on hosted targets and keep `std`'s prelude.
#![cfg_attr(not(test), no_std)]
// Library code never panics by accident: what can fail returns an error, and
// what cannot states why it holds. Tests may panic (clippy.toml).
#![warn(
    clippy::allow_attributes,
    clippy::allow_attributes_without_reason,
    clippy::expect_used,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::todo,
    clippy::unimplemented,
    clippy::unwrap_used
)]
#![cfg_attr(
    not(test),
    warn(
        clippy::arithmetic_side_effects,
        clippy::string_slice,
        clippy::unreachable
    )
)]

#[cfg(feature = "alloc")]
extern crate alloc;

// Only where a build needs an operating system: aarch64's run-time CPU
// detection and the `RIND_CPU_DISABLE_*` switches of debug builds.
// `rind_std` (build.rs) marks the targets that have it.
#[cfg(all(
    not(test),
    rind_std,
    any(
        debug_assertions,
        rind_cpu_disable,
        rind_abi_check,
        rind_backend = "aarch64"
    )
))]
extern crate std;

/// Low level operations.
///
/// `unsafe` is allowed only here.
///
/// Examples: elliptic curve field operations,
/// bignum arithmetic.
mod low;

/// Valgrind client requests used by the workspace's test suites.
#[doc(hidden)]
pub mod __ctgrind {
    pub use crate::low::ctgrind::{
        MemState, RequestError, RunningMode, get_vbits, make_mem_defined, make_mem_undefined,
        mark_memory, running_on_valgrind,
    };
}

/// Mid-level APIs.
///
/// Examples: elliptic curve group operations.
mod mid;

/// High-level APIs.
///
/// Examples: key encodings, high-level constructions.
mod high;

/// Errors.  Common to all layers.
mod error;

#[cfg(feature = "zeroize")]
mod zeroize_on_drop;

/// Test infrastructure.
#[cfg(test)]
mod test;

/// Unit tests for `build.rs`'s target-capability table.
#[cfg(test)]
#[expect(
    dead_code,
    unreachable_pub,
    reason = "compiles build.rs to run its target-capability unit tests"
)]
#[path = "../build.rs"]
mod build_rs;

// vvv Public API
pub use error::{Error, KeyRejected};
#[cfg(feature = "alloc")]
pub use high::signature::any::{Boxed, KeyPair};

/// Runs the examples in the README, which crates.io shows.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;

/// Non-API documentation
#[cfg(doc)]
pub mod doc {
    pub use super::low::inline_assembly_safety;
}

/// Key agreement: X25519, and ECDH on P-256, P-384, and P-521.
///
/// A shared secret is not uniformly random, so derive keys from it with a KDF
/// such as [`hkdf`] rather than using its bytes directly.
///
/// ```
/// use rind::agreement::*;
/// use rind::hkdf;
///
/// let alice = PrivateKey::generate(&X25519).unwrap();
/// let bob = PrivateKey::generate(&X25519).unwrap();
///
/// let alice_pub = alice.public_key();
/// let bob_pub = bob.public_key();
///
/// let alice_secret = alice
///     .agree(bob_pub.as_ref())
///     .expect("bob gave an invalid public key");
/// let bob_secret = bob
///     .agree(alice_pub.as_ref())
///     .expect("alice gave an invalid public key");
///
/// // Each side derives the same key from its secret and the handshake's salt.
/// let salt = hkdf::Salt::new(&hkdf::HKDF_SHA256, b"handshake salt");
/// let mut alice_key = [0u8; 32];
/// let mut bob_key = [0u8; 32];
/// salt.extract(alice_secret.as_ref())
///     .fill(&[b"key"], &mut alice_key)
///     .unwrap();
/// salt.extract(bob_secret.as_ref())
///     .fill(&[b"key"], &mut bob_key)
///     .unwrap();
/// assert_eq!(alice_key, bob_key);
/// ```
pub mod agreement {
    pub use crate::high::agreement::{
        Algorithm, ECDH_P256, ECDH_P384, ECDH_P521, PrivateKey, PublicKey, Scalar, SharedSecret,
        X25519,
    };
}

/// Key encapsulation: ML-KEM-512, ML-KEM-768, ML-KEM-1024, and X-Wing.
///
/// Each type names its algorithm, so a ciphertext of one fails to compile
/// against a key of another. [`XWing`](kem::XWing) is the hybrid of X25519
/// and ML-KEM-768 that draft-connolly-cfrg-xwing-kem specifies (HPKE's
/// MLKEM768-X25519, KEM 0x647A), and its keys work as ML-KEM's do, but for
/// FIPS 203's expanded decapsulation key, which only ML-KEM has: its private
/// key is its 32-byte seed alone.
///
/// X-Wing takes the draft's text on an all-zero X25519 secret, from an
/// encapsulation key or a ciphertext whose X25519 half has a small order:
/// the combiner hashes it as any other, and decapsulation cannot fail. The
/// CFRG has not settled whether implementations should refuse it instead.
///
/// ```
/// # fn main() -> Result<(), rind::Error> {
/// use rind::kem::*;
///
/// // The recipient generates a key pair, and sends the encapsulation key to
/// // the sender.
/// let decapsulation_key = DecapsulationKey::<MlKem768>::generate()?;
/// let encapsulation_key = decapsulation_key.public_key();
///
/// // The sender parses the encapsulation key, encapsulates a fresh secret,
/// // and sends the ciphertext back to the recipient.
/// let peer_key = EncapsulationKey::<MlKem768>::new(encapsulation_key.as_ref())?;
/// let (ciphertext, sender_secret) = peer_key.encapsulate()?;
///
/// // The recipient parses the ciphertext and decapsulates it, recovering the
/// // same secret.
/// let ciphertext = Ciphertext::<MlKem768>::new(ciphertext.as_ref())?;
/// let recipient_secret = decapsulation_key.decapsulate(&ciphertext);
///
/// // Each side derives its keys from the secret with a KDF.
/// let salt = rind::hkdf::Salt::new(&rind::hkdf::HKDF_SHA256, b"session salt");
/// let mut sender_key = [0u8; 32];
/// let mut recipient_key = [0u8; 32];
/// salt.extract(sender_secret.as_ref())
///     .fill(&[b"key"], &mut sender_key)?;
/// salt.extract(recipient_secret.as_ref())
///     .fill(&[b"key"], &mut recipient_key)?;
/// assert_eq!(sender_key, recipient_key);
/// # Ok(())
/// # }
/// ```
#[cfg(feature = "alloc")]
pub mod kem {
    pub use crate::high::kem::{
        Algorithm, Ciphertext, DecapsulationKey, DecapsulationKeyBytes, EncapsulationKey, MlKem,
        MlKem512, MlKem768, MlKem1024, Seed, SharedSecret, XWing,
    };
}

/// Hybrid public key encryption: [RFC 9180]'s base mode and secret export,
/// over DHKEM with X25519, P-256, P-384, and P-521, and [draft-ietf-hpke-pq]'s
/// ML-KEM-512, ML-KEM-768, ML-KEM-1024, and MLKEM768-X25519 (X-Wing).
///
/// A [`hpke::Sender`] encapsulates a fresh secret to a recipient's public
/// key and seals messages in order; the [`hpke::Recipient`] holding the
/// private key opens them in the same order. Both export secrets from the
/// shared context, as an [`hpke::Exporter`], which seals nothing, does
/// alone. Every pairing of a KEM, a KDF, and an AEAD is valid; the KEM is
/// the key's.
///
/// ```
/// # fn main() -> Result<(), rind::Error> {
/// use rind::hpke::*;
///
/// let private_key = PrivateKey::generate(&DHKEM_X25519_HKDF_SHA256)?;
/// let public_key = private_key.public_key();
/// let suite = Suite {
///     kdf: &HKDF_SHA256,
///     aead: &AES_128_GCM,
/// };
///
/// // The sender sends the encapsulated key with its messages.
/// let (enc, mut sender) = Sender::new(suite, &public_key, b"info")?;
/// let mut message = b"hello".to_vec();
/// sender.seal_in_place_append_tag(b"header", &mut message)?;
///
/// let mut recipient = Recipient::new(suite, &private_key, &enc, b"info")?;
/// let plaintext = recipient.open_in_place(b"header", &mut message)?;
/// assert_eq!(plaintext, b"hello");
///
/// // Both sides export the same secrets.
/// let mut ours = [0u8; 32];
/// let mut theirs = [0u8; 32];
/// sender.export(b"context", &mut ours)?;
/// recipient.export(b"context", &mut theirs)?;
/// assert_eq!(ours, theirs);
/// # Ok(())
/// # }
/// ```
///
/// [RFC 9180]: https://www.rfc-editor.org/rfc/rfc9180.html
/// [draft-ietf-hpke-pq]: https://datatracker.ietf.org/doc/draft-ietf-hpke-pq/
#[cfg(feature = "alloc")]
pub mod hpke {
    pub use crate::high::hpke::{
        AES_128_GCM, AES_256_GCM, Aead, CHACHA20_POLY1305, DHKEM_P256_HKDF_SHA256,
        DHKEM_P384_HKDF_SHA384, DHKEM_P521_HKDF_SHA512, DHKEM_X25519_HKDF_SHA256, EncapsulatedKey,
        Exporter, HKDF_SHA256, HKDF_SHA384, HKDF_SHA512, Kdf, Kem, ML_KEM_512, ML_KEM_768,
        ML_KEM_1024, MLKEM768_X25519, PrivateKey, PrivateKeyBytes, PublicKey, Recipient, Sender,
        Suite,
    };
}

/// RSA: PKCS#1 v1.5 and PSS signatures, and RSA-OAEP encryption.
///
/// A [`KeyPair`](rsa::KeyPair) signs with any [`rsa::sign`] algorithm, and
/// a [`PublicKey`](rsa::PublicKey) verifies with any [`rsa::verify`]
/// algorithm whose floor its modulus meets: neither is bound to a padding,
/// as TLS picks one per handshake.
///
/// ```
/// # fn main() -> Result<(), rind::Error> {
/// use rind::rsa::{KeyPair, KeySize, PublicKey, sign, verify};
///
/// let key_pair = KeyPair::generate(KeySize::Rsa2048)?;
/// let signature = key_pair.sign(&sign::PSS_SHA256, b"hello")?;
///
/// let public_key = PublicKey::from_pkcs1(key_pair.public_key().as_ref())?;
/// public_key.verify(&verify::PSS_SHA256, b"hello", signature.as_ref())?;
/// # Ok(())
/// # }
/// ```
///
/// An RSA-OAEP key is bound to its algorithm. PKCS#1 v1.5 encryption,
/// which invites padding-oracle attacks, is refused.
///
/// ```
/// # fn main() -> Result<(), rind::Error> {
/// use rind::rsa::*;
///
/// // The recipient generates a key, and sends its public key to the sender.
/// let decrypting_key = DecryptingKey::generate(&OAEP_SHA256, KeySize::Rsa2048)?;
/// let public_key = decrypting_key.public_key().to_spki();
///
/// // The sender parses the public key for the same algorithm, and encrypts
/// // a message to it.
/// let encrypting_key = EncryptingKey::from_spki(&OAEP_SHA256, public_key.as_ref())?;
/// let ciphertext = encrypting_key.encrypt(b"hello", OaepLabel::EMPTY)?;
///
/// // The recipient decrypts it with the same label.
/// let plaintext = decrypting_key.decrypt(ciphertext.as_ref(), OaepLabel::EMPTY)?;
/// assert_eq!(plaintext.as_ref(), b"hello");
/// # Ok(())
/// # }
/// ```
#[cfg(feature = "alloc")]
pub mod rsa {
    pub use crate::high::oaep::{
        Ciphertext, DecryptingKey, EncryptingKey, OAEP_SHA256, OAEP_SHA384, OAEP_SHA512,
        OaepAlgorithm, OaepLabel, Plaintext,
    };
    pub use crate::high::signature::rsa::{
        KeyPair, KeyPairComponents, PssSaltLength, PublicKey, PublicKeyComponents, Signature,
        SigningAlgorithm, VerificationAlgorithm,
    };
    pub use crate::mid::rsa_key_size::RsaKeySize as KeySize;

    /// Algorithms a key pair signs with.
    pub mod sign {
        pub use crate::high::signature::rsa::sign::{
            PKCS1_SHA256, PKCS1_SHA384, PKCS1_SHA512, PSS_SHA256, PSS_SHA384, PSS_SHA512,
        };
    }

    /// Algorithms a public key verifies with, for moduli of 2048 to 8192
    /// bits.
    pub mod verify {
        pub use crate::high::signature::rsa::verify::{
            PKCS1_SHA256, PKCS1_SHA384, PKCS1_SHA512, PSS_SHA256, PSS_SHA256_ANY_SALT, PSS_SHA384,
            PSS_SHA384_ANY_SALT, PSS_SHA512, PSS_SHA512_ANY_SALT,
        };

        /// Algorithms with another modulus floor, or SHA-1, for old keys
        /// and signatures.
        pub mod legacy {
            pub use crate::high::signature::rsa::verify::legacy::{
                PKCS1_1024_SHA1, PKCS1_1024_SHA256, PKCS1_1024_SHA512, PKCS1_3072_SHA384,
                PKCS1_SHA1,
            };
        }
    }

    /// RSA-OAEP with SHA-1, for protocols that still require it.
    pub mod legacy {
        pub use crate::high::oaep::OAEP_SHA1;
    }
}

/// ECDSA signatures on P-256, P-384, and P-521.
///
/// A key pair signs with an [`ecdsa::sign`] algorithm, and its public key,
/// or a peer's parsed for an [`ecdsa::verify`] algorithm, verifies:
///
/// ```
/// # fn main() -> Result<(), rind::Error> {
/// use rind::ecdsa::{KeyPair, PublicKey, sign, verify};
///
/// let key_pair = KeyPair::generate(&sign::P256_SHA256_ASN1)?;
/// let signature = key_pair.sign(b"hello")?;
///
/// let encoded = key_pair.public_key().as_ref();
/// let public_key = PublicKey::new(&verify::P256_SHA256_ASN1, encoded)?;
/// public_key.verify(b"hello", signature.as_ref())?;
/// # Ok(())
/// # }
/// ```
pub mod ecdsa {
    pub use crate::high::signature::ecdsa::{
        KeyPair, PublicKey, Scalar, Signature, SigningAlgorithm, VerificationAlgorithm,
    };

    /// Algorithms a key pair signs with.
    ///
    /// Each signs as the [`verify`] algorithm of the same name verifies.
    pub mod sign {
        pub use crate::high::signature::ecdsa::sign::{
            P256_SHA256_ASN1, P256_SHA256_FIXED, P256_SHA384_ASN1, P256_SHA384_FIXED,
            P256_SHA512_ASN1, P256_SHA512_FIXED, P384_SHA256_ASN1, P384_SHA256_FIXED,
            P384_SHA384_ASN1, P384_SHA384_FIXED, P384_SHA512_ASN1, P384_SHA512_FIXED,
            P521_SHA256_ASN1, P521_SHA256_FIXED, P521_SHA384_ASN1, P521_SHA384_FIXED,
            P521_SHA512_ASN1, P521_SHA512_FIXED,
        };
    }

    /// Algorithms a public key verifies with.
    pub mod verify {
        pub use crate::high::signature::ecdsa::verify::{
            P256_SHA256_ASN1, P256_SHA256_FIXED, P256_SHA384_ASN1, P256_SHA384_FIXED,
            P256_SHA512_ASN1, P256_SHA512_FIXED, P384_SHA256_ASN1, P384_SHA256_FIXED,
            P384_SHA384_ASN1, P384_SHA384_FIXED, P384_SHA512_ASN1, P384_SHA512_FIXED,
            P521_SHA256_ASN1, P521_SHA256_FIXED, P521_SHA384_ASN1, P521_SHA384_FIXED,
            P521_SHA512_ASN1, P521_SHA512_FIXED,
        };
    }
}

/// Ed25519 signatures ([RFC 8032]).
///
/// ```
/// # fn main() -> Result<(), rind::Error> {
/// use rind::ed25519::{KeyPair, PublicKey};
///
/// let key_pair = KeyPair::generate()?;
/// let signature = key_pair.sign(b"hello");
///
/// let public_key = PublicKey::new(key_pair.public_key().as_ref())?;
/// public_key.verify(b"hello", signature.as_ref())?;
/// # Ok(())
/// # }
/// ```
///
/// [RFC 8032]: https://www.rfc-editor.org/rfc/rfc8032.html
pub mod ed25519 {
    pub use crate::high::signature::ed25519::{KeyPair, PublicKey, Seed, Signature};
}

/// ML-DSA signatures (FIPS 204): ML-DSA-44, ML-DSA-65, and ML-DSA-87, pure,
/// signed and verified under a context string of up to 255 bytes.
///
/// The parameter set is a type, so a key of one set fails to compile where
/// another's is expected, and a signature is a fixed-size array. An
/// [`ml_dsa::Signer`] or [`ml_dsa::Verifier`] takes a message in pieces, so
/// one of any length signs and verifies in constant memory.
///
/// The `ml-dsa` Cargo feature, on by default, builds this module.
///
/// ```
/// # fn main() -> Result<(), rind::Error> {
/// use rind::ml_dsa::{Context, KeyPair, MlDsa65, PublicKey};
///
/// let key_pair = KeyPair::<MlDsa65>::generate()?;
/// let signature = key_pair.sign(Context::EMPTY, b"hello")?;
///
/// let public_key = PublicKey::<MlDsa65>::new(key_pair.public_key().as_ref())?;
/// public_key.verify(Context::EMPTY, b"hello", signature.as_ref())?;
/// # Ok(())
/// # }
/// ```
///
/// The context is a distinct type, so swapping it with the message is a
/// compile-time error.
///
/// ```compile_fail
/// # fn main() -> Result<(), rind::Error> {
/// use rind::ml_dsa::{Context, KeyPair, MlDsa65};
/// let key_pair = KeyPair::<MlDsa65>::generate()?;
/// key_pair.sign(b"hello", Context::EMPTY)?;
/// # Ok(())
/// # }
/// ```
#[cfg(feature = "ml-dsa")]
pub mod ml_dsa {
    pub use crate::high::signature::ml_dsa::{
        Context, KeyPair, ParameterSet, PublicKey, Seed, Signature, Signer, Verifier,
    };
    pub use crate::mid::mldsa::{MlDsa44, MlDsa65, MlDsa87};
}

/// Cryptographic hash functions.
///
/// ```
/// use rind::digest;
///
/// let mut ctx = digest::Context::new(&digest::SHA256);
/// ctx.update(b"hello, ");
/// ctx.update(b"world");
/// assert_eq!(
///     ctx.finish_reset().as_ref(),
///     digest::digest(&digest::SHA256, b"hello, world").as_ref(),
/// );
/// ctx.update(b"next");
/// assert_eq!(
///     ctx.finish().as_ref(),
///     digest::digest(&digest::SHA256, b"next").as_ref(),
/// );
/// ```
pub mod digest {
    pub use super::high::digest::{
        Algorithm, Context, Digest, SHA3_256, SHA3_384, SHA3_512, SHA256, SHA384, SHA512,
        SHA512_256, digest,
    };

    /// Hash functions only legacy protocols should use.
    pub mod legacy {
        pub use crate::high::digest::{MD5, SHA1};
    }
}

/// Message authentication with HMAC.
///
/// A [`hmac::Key`] precomputes its keyed hash states once; each message then
/// signs through a [`hmac::Context`] started from it, or the one-shot
/// [`hmac::sign`] and [`hmac::verify`].
///
/// ```
/// use rind::hmac;
///
/// let key = hmac::Key::new(&hmac::HMAC_SHA256, b"secret");
///
/// let mut ctx = hmac::Context::with_key(&key);
/// ctx.update(b"hello, ");
/// ctx.update(b"world");
/// let tag = ctx.sign_reset();
///
/// hmac::verify(&key, b"hello, world", tag.as_ref()).unwrap();
/// ctx.update(b"next");
/// hmac::verify(&key, b"next", ctx.sign().as_ref()).unwrap();
/// ```
pub mod hmac {
    pub use super::high::hmac::{
        Algorithm, Context, HMAC_SHA256, HMAC_SHA384, HMAC_SHA512, Key, Tag, sign, verify,
    };

    /// HMAC algorithms only legacy protocols should use.
    pub mod legacy {
        pub use crate::high::hmac::HMAC_SHA1;
    }
}

/// Constant-time comparison, for checking a secret such as a MAC or token.
///
/// ```
/// use rind::constant_time;
///
/// constant_time::verify(b"expected", b"expected").unwrap();
/// assert_eq!(
///     constant_time::verify(b"expected", b"presented"),
///     Err(rind::Error::WrongLength)
/// );
/// assert_eq!(
///     constant_time::verify(b"expected", b"Expected"),
///     Err(rind::Error::NotEqual)
/// );
/// ```
pub mod constant_time {
    pub use crate::high::constant_time::verify;
}

/// Key derivation with HKDF.
///
/// A [`hkdf::Salt`] extracts a [`hkdf::Prk`] from a secret, or
/// [`hkdf::Prk::new`] takes one a protocol already holds. It then expands
/// into any number of keys, each exactly as long as what it becomes, or fills
/// a buffer.
///
/// ```
/// # fn main() -> Result<(), rind::Error> {
/// use core::marker::PhantomData;
///
/// use rind::{aead, hkdf, hmac};
///
/// let prk = hkdf::Salt::new(&hkdf::HKDF_SHA256, b"salt").extract(b"input key material");
///
/// let aead_key = prk.expand(&[b"aead"], PhantomData::<aead::Key<aead::Aes256Gcm>>);
/// let hmac_key = prk.expand(&[b"hmac"], &hmac::HMAC_SHA256);
///
/// let info: [&[u8]; 2] = [b"label", b"context"];
/// let mut bytes = [0u8; 16];
/// prk.fill(&info, &mut bytes)?;
///
/// let loaded = hkdf::Prk::new(&hkdf::HKDF_SHA256, &[0x0b; 32]);
/// loaded.fill(&info, &mut bytes)?;
/// # Ok(())
/// # }
/// ```
pub mod hkdf {
    pub use super::high::hkdf::{
        Algorithm, HKDF_SHA256, HKDF_SHA384, HKDF_SHA512, KeyType, Prk, Salt,
    };

    /// HKDF algorithms only legacy protocols should use.
    pub mod legacy {
        pub use crate::high::hkdf::HKDF_SHA1;
    }
}

/// Password-based key derivation with PBKDF2.
///
/// A [`pbkdf2::Secret`] keys HMAC with a password once, then derives a key
/// for a salt and iteration count, or checks one derived before. This
/// example takes the iteration count OWASP suggests for SHA-256, so it is
/// not run as a test.
///
/// ```no_run
/// use std::num::NonZeroU32;
///
/// use rind::pbkdf2;
///
/// let iterations = NonZeroU32::new(600_000).unwrap();
/// let secret = pbkdf2::Secret::new(&pbkdf2::PBKDF2_HMAC_SHA256, b"password");
///
/// let mut stored = [0u8; 32];
/// secret
///     .derive(iterations, b"per-user salt", &mut stored)
///     .unwrap();
///
/// secret
///     .verify(iterations, b"per-user salt", &stored)
///     .unwrap();
/// ```
pub mod pbkdf2 {
    pub use super::high::pbkdf2::{
        Algorithm, PBKDF2_HMAC_SHA256, PBKDF2_HMAC_SHA384, PBKDF2_HMAC_SHA512, Secret,
    };

    /// PBKDF2 algorithms only legacy formats should use.
    pub mod legacy {
        pub use crate::high::pbkdf2::PBKDF2_HMAC_SHA1;
    }
}

/// Authenticated encryption.
///
/// An [`aead::Key`] names its algorithm, takes key bytes of that algorithm's
/// length, and seals with the caller's nonces, which must never repeat under
/// one key. [`aead::Nonce::from_sequence`] builds TLS 1.3's, QUIC's, and HPKE's
/// from an IV and a sequence number, and an [`aead::NonceCounter`] keeps that
/// number. An [`aead::RandomizedNonceKey`] picks its own nonces.
///
/// ```
/// use rind::aead::*;
///
/// let key = Key::<Aes128Gcm>::new(&[0x42; 16]);
///
/// let mut in_out = b"hello".to_vec();
/// // The IV comes from the key exchange, and each message takes the next number.
/// let iv = [0x24; 12];
/// let sequence = 0;
/// key.seal_in_place_append_tag(
///     Nonce::from_sequence(&iv, sequence),
///     &[b"header"],
///     &mut in_out,
/// )
/// .unwrap();
///
/// // The opener derives the same nonce.
/// let nonce = Nonce::from_sequence(&iv, sequence);
/// let plaintext = key
///     .open_in_place(nonce.as_ref(), &[b"header"], &mut in_out)
///     .unwrap();
/// assert_eq!(plaintext, b"hello");
/// ```
pub mod aead;

/// Encoded keys: PKCS#8 and SEC1 private keys, and `SubjectPublicKeyInfo`
/// public keys.
///
/// Every key type that exports itself returns these, whatever its module.
pub mod encoding {
    pub use crate::high::signature::Sec1;
    #[cfg(feature = "alloc")]
    pub use crate::high::signature::{Pkcs8, Spki};
}

/// Unauthenticated ciphers, for protocols that specify one alongside their own integrity protection.
///
/// Prefer [`aead`] unless a protocol requires one of these. Decrypting
/// AES-CBC before verifying a MAC over its ciphertext is a padding oracle.
pub mod cipher;

/// Key wrapping with AES-KW, RFC 3394, as WebCrypto's `AES-KW` and JWE's
/// `A128KW`, `A192KW`, and `A256KW` use it, and with AES-KWP, RFC 5649,
/// which pads keys of any length.
///
/// The type of a key-encryption key fixes its AES size and its
/// [`Mode`](key_wrap::Mode).
///
/// ```
/// use rind::key_wrap::{Aes256, AesKek, Kw, Kwp};
///
/// let kek = AesKek::<Aes256, Kw>::new(&[0x42; 32]);
/// let key = [0x24; 16];
/// let mut wrapped = [0u8; 24];
/// kek.wrap_key(&key, &mut wrapped).unwrap();
/// let mut unwrapped = [0u8; 16];
/// assert_eq!(kek.unwrap_key(&wrapped, &mut unwrapped).unwrap(), key);
///
/// let kek = AesKek::<Aes256, Kwp>::new(&[0x42; 32]);
/// let key = [0x24; 20];
/// let mut wrapped = [0u8; 32];
/// kek.wrap_key(&key, &mut wrapped).unwrap();
/// let mut unwrapped = [0u8; 24];
/// assert_eq!(kek.unwrap_key(&wrapped, &mut unwrapped).unwrap(), key);
/// ```
pub mod key_wrap {
    pub use crate::cipher::{Aes128, Aes192, Aes256};
    pub use crate::mid::aes_kw::{AesKek, Kw, Kwp, Mode};
}

/// CPU support.
pub mod cpu {
    pub use crate::low::cpu::{Dit, has_aes_hardware};
}

/// Random bytes from getrandom's source, the system's by default.
///
/// No rind API takes a random source, so [`rand::fill`] is all a caller
/// needs. It and every draw rind makes itself go through `getrandom::fill`,
/// so an application supplies rind's randomness through getrandom's backends,
/// as [Supplying randomness](https://github.com/kixel-ai/rind#supplying-randomness) shows.
///
/// ```
/// let mut nonce = [0u8; 16];
/// rind::rand::fill(&mut nonce).unwrap();
/// ```
pub mod rand {
    /// Fills the entirety of `out` with random bytes.
    pub fn fill(out: &mut [u8]) -> Result<(), super::Error> {
        use crate::mid::rng::{RandomSource, SystemRandom};
        SystemRandom.fill(out)
    }
}
