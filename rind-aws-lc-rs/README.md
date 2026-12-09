<h1 align="center">rind-aws-lc-rs</h1>
<img width="40%" align="right" src="https://raw.githubusercontent.com/kixel-ai/rind/main/admin/logo.png">

[![Latest release](https://img.shields.io/crates/v/rind-aws-lc-rs)](https://crates.io/crates/rind-aws-lc-rs)
[![Documentation](https://img.shields.io/docsrs/rind-aws-lc-rs)](https://docs.rs/rind-aws-lc-rs/)

This crate offers [aws-lc-rs](https://github.com/aws/aws-lc-rs) 1.x's API, name for name, for every item [rind](https://github.com/kixel-ai/rind/) backs.
rind is a fork of [Graviola](https://github.com/ctz/graviola/) whose assembly lives in Rust source, so this needs no C compiler, CMake, or NASM.
A crate on aws-lc-rs swaps it in by renaming its dependency, with no code changes:

```toml
[dependencies]
aws-lc-rs = { package = "rind-aws-lc-rs", version = "1" }
```

The rename reaches only the crate that makes it. A binary moves every crate
in its tree on aws-lc-rs 1.x to rind, including dependencies that name
aws-lc-rs such as s2n-quic-crypto, by patching aws-lc-rs in its workspace's
root `Cargo.toml` and then running `cargo update -p aws-lc-rs`:

```toml
[patch.crates-io]
aws-lc-rs = { git = "https://github.com/kixel-ai/rind-patch" }
```

Cargo builds the crate named `aws-lc-rs` in
[rind-patch](https://github.com/kixel-ai/rind-patch), which re-exports
rind-aws-lc-rs and accepts every aws-lc-rs feature except `fips`.
crates.io has the name, so that crate is never published. Its version,
1.999.0, meets every aws-lc-rs 1.x requirement. Where the patch is not used,
such as for an exact requirement, a tree that enables `fips`, or before the
lockfile is updated, Cargo builds crates.io's aws-lc-rs and only warns that
the patch was not used, so check that `cargo tree -i aws-lc-rs` prints
`aws-lc-rs v1.999.0` from rind-patch alone. Rustls's default `tls12` feature
requires `tls_prf`, which the published rind-aws-lc-rs 1.0.3 lacks. The
patch fixture tests TLS 1.2 and TLS 1.3 with the adapter from this checkout
([`sh/patch.sh`](../sh/patch.sh)).
A library cannot patch for the binaries that use it, since Cargo applies a
patch only in the workspace that declares it.

It panics wherever aws-lc-rs panics, such as `pbkdf2::derive` asked for more than PBKDF2 allows, so its signatures stay aws-lc-rs's, as rind-ring's stay ring's.

Every aws-lc-rs feature but `fips` is accepted. `ring-io` and `ring-sig-verify` gate the items they gate in aws-lc-rs, and the rest change nothing.

## Wiping keys

Keys, and the adapter's own copies of secrets such as PKCS#8 documents, Ed25519 seeds, and ML-KEM shared secrets, are wiped on drop, as aws-lc-rs wipes them.

## What rind cannot back

These items are left out, so code using them fails to build:

- `signature::PqdsaPrivateKey::as_raw_bytes` and `encoding::PqdsaPrivateKeyRaw`: rind does not export an ML-DSA key's expanded form. `to_pkcs8v1` encodes its seed.
- SHA-224 (`digest::SHA224*`, `hmac::HMAC_SHA224`, `signature::ECDSA_P521_SHA224_*`), ECDSA with SHA-1 or SHA-3 (`signature::ECDSA_*_SHA1_*`, `signature::ECDSA_*_SHA3_*`), and ECDSA on secp256k1 (`signature::ECDSA_P256K1_*`).
- AES-GCM-SIV (`aead::AES_*_GCM_SIV`); AES in ECB, CFB, or OFB mode (`cipher::*::ecb`, `cipher::*::ecb_pkcs7`, `cipher::*::cfb*`, `cipher::*::ofb`, `cipher::OperatingMode::ECB`, `cipher::OperatingMode::CFB*`, `cipher::OperatingMode::OFB`, `cipher::AES_CFB_IV_LEN`, `cipher::AES_OFB_IV_LEN`); ISO 10126 padding (`cipher::PaddedBlockDecryptingKey::cbc_iso10126`); DES under `legacy-des` (`cipher::DES_*`, `cipher::AlgorithmId::Des*`, `cipher::*Context::Iv64`); CMAC (`cmac`); the KBKDF and SSKDF key derivations (`kdf`); and the streaming cipher contexts (`cipher::Streaming*`, `cipher::BufferUpdate`).
- `aead::chacha20_poly1305_openssh`: rind has no SSH consumer.
- `rsa::KeyPair::sign_digest`, `signature::RsaKeyPair::sign_digest`, `digest::Digest::import_less_safe`, and the PKCS#1 v1.5 encryption keys (`rsa::Pkcs1*`): rind signs only digests it computed, and refuses PKCS#1 v1.5 encryption, which invites padding-oracle attacks.
- The `fips` feature, and with it `fips_mode`: rind has no validated FIPS 140-3 module, so `try_fips_mode()` fails with "FIPS mode not enabled!" and `fips_version()` is `None`, as in aws-lc-rs's non-FIPS build.
- `test`, `test_file`, `unstable`, `awslc_version`, `try_fips_self_test`, and the items aws-lc-rs's `dev-tests-only` feature exposes to supply a key or randomness (`agreement::*::generate_for_test`, `rand::unsealed`), since rind draws its own; under that feature rind-aws-lc-rs adds only `rand::SecureRandom::mut_fill`.

## Behaves differently

- `kem::DecapsulationKey::new` refuses bytes that are not a well-formed key (FIPS 203's input check), where aws-lc-rs checks only their length, and a key it loads gives its `encapsulation_key()`, where aws-lc-rs's fails.
- Where aws-lc-rs takes a [`rand::SecureRandom`] to generate a key or sign, rind draws from the system random source itself, as [`rand::SystemRandom`], the only `SecureRandom`, does.
- A [`error::KeyRejected`] from rind's own checks gives rind's reason in its `Display`, and `"InvalidEncoding"` from `description_()`.
- `VerificationAlgorithm::verify_digest_sig` and `verify_digest` fail for RSA, as they do for Ed25519: rind verifies RSA only over a message it hashes itself.
- An Ed25519 public key of small order verifies no signature, and a PKCS#8 v2 Ed25519 key whose public key does not match is refused.
- ECDSA and ECDH key pairs whose curve is given by explicit parameters rather
  than its name are refused, which AWS-LC loads when they match a curve it knows.
- ECDSA and ECDH key pairs whose public key is in the X9.62 hybrid form are
  refused, which AWS-LC loads when the prefix's parity matches y.
- An Ed25519, RSA, or ML-DSA `SubjectPublicKeyInfo` with bytes after it is refused, which aws-lc-rs ignores.
- rind cannot back EC keys on P-224, secp256k1, or the brainpool curves, DSA and DH keys, or RSA and RSASSA-PSS private keys outside the 2048 to 8192 bits it signs with. A loader refusing one as another algorithm checks it as AWS-LC parses it, and names AWS-LC's reason (for an RSA key it checks `RSA_check_key`'s relations in constant time), but for one case: a PKCS#8 EC key on such a curve whose public key is on the curve but not its scalar's. rind has no constant-time arithmetic on those curves to compute the scalar's point, so `signature::PqdsaKeyPair::from_pkcs8` refuses that key as `WrongAlgorithm` where aws-lc-rs reports `InvalidEncoding`.
- An RSA public key, from `rsa::PublicKey::from_der` or elsewhere, must have a modulus of 1024 to 8192 bits, the range rind verifies with.
- `try_fips_cpu_jitter_entropy()` fails, where aws-lc-rs's default build answers `Ok`: rind seeds from the operating system, not from CPU jitter.
- An RSA-OAEP private key is bound to one algorithm in rind, so a `rsa::PrivateDecryptingKey` loads the key again the first time it decrypts with each other algorithm, and keeps it.

## Without `std`

Unlike aws-lc-rs, it builds without `std`, given a global allocator;
[PLATFORMS.md](https://github.com/kixel-ai/rind/blob/main/PLATFORMS.md) says
what else such a target needs.

## WebAssembly

It builds for `wasm32-wasip2` and `wasm32-unknown-unknown`, the browser, for
neither of which aws-lc-rs builds. In the browser, rind needs its JavaScript random source, `getrandom = { version = "0.4",
features = ["wasm_js"] }`. [PLATFORMS.md](https://github.com/kixel-ai/rind/blob/main/PLATFORMS.md) lists what each adapter's
upstream needs there too, and why rind's constant-time checks do not cover wasm.

License: Apache-2.0 OR ISC OR MIT-0
