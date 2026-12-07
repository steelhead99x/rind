# rind-signature

[RustCrypto](https://github.com/RustCrypto)'s [`signature`](https://crates.io/crates/signature) 3 traits on [rind](https://github.com/kixel-ai/rind), so code generic over `Signer` and `Verifier` runs on rind by naming a different type. Each type is a thin wrapper that calls rind: this crate adds no primitive and no encoding, and handles a secret only by passing it to rind. A signing key is only rind's key pair, whose drop wipes its whole value, public key included, so the wrapper keeps no copy of either; since rind's key pair is not `Clone`, a clone of an Ed25519, ECDSA, or ML-DSA key remakes it from its seed or scalar, and RSA's clones share one key pair, wiped when the last drops. Each module keeps the names, paths, and re-exports of the RustCrypto crate it stands in for: `ed25519` (`ed25519_dalek`'s `SigningKey`, `VerifyingKey`, `Signature`, `Signer`, `Verifier`, `SignatureError` and length constants), `p256::ecdsa`, `p384::ecdsa` and `p521::ecdsa` (with `signature::{self, Error}`), `ml_dsa` (with its `signature` and key-trait re-exports), and `rsa::{pkcs1v15, pss}`, so `use p256::ecdsa::{signature::Signer, SigningKey}` becomes `use rind_signature::p256::ecdsa::{signature::Signer, SigningKey}`. `tests/upstream.rs` builds those crates' examples with only the crate in each path swapped.

Each module has a feature named after the crate it stands in for, `ed25519`, `p256`, `p384`, `p521`, `ml-dsa`, and `rsa`, all on by default, so a build that needs only some leaves the others' dependencies out. On a target without SSE, such as `x86_64-unknown-none`, the `rsa` feature's `sha2` dependency builds only with `--cfg sha2_backend="soft"`; the other features need nothing.

`MultipartSigner` and `MultipartVerifier` feed ECDSA's and ML-DSA's message parts to rind in turn, in constant memory, as RustCrypto's feed them to the hash. Ed25519 and RSA, which rind takes only as one slice, join the parts into one buffer first, and fail with an error, rather than panicking or aborting, where their total length overflows or the buffer cannot be allocated.

This crate adapts one upstream, `signature`, and its version begins with that crate's breaking part: a new major of `signature` is a new major of `rind-signature`, and of no other adapter. Both majors are maintained, from separate branches:

| `rind-signature` | `signature` | with | branch |
|---|---|---|---|
| 3.x | 3 | `ed25519-dalek` 3, `p256`/`p384`/`p521` 0.14, `rsa` 0.10, `ml-dsa` 0.1 | `main` |
| 2.x | 2 | `ed25519-dalek` 2, `p256`/`p384`/`p521` 0.13, `rsa` 0.9 (verify only) | [`rustcrypto-prev`](https://github.com/kixel-ai/rind/tree/rustcrypto-prev) |

The older line is a port of this one on the `rustcrypto-prev` branch, which never merges back into `main`: it is released from there, and a fix that applies to both is ported to it by hand.

RSA names its hashes with [rind-digest](../rind-digest/README.md)'s `sha2` types, as `rsa` names them with `sha2`'s, so `rind_signature::rsa::pkcs1v15::SigningKey<rind_digest::sha2::Sha256>` is the type to swap in for `rsa::pkcs1v15::SigningKey<sha2::Sha256>` (3.x only: 2.x verifies with `VerifyingKey` and has no signing keys).

```toml
[dependencies]
rind-signature = "3"
```

```rust
use rind_signature::ed25519::{Signer, SigningKey, Verifier};

let key = SigningKey::from_bytes(&[7; 32]);
let signature = key.sign(b"message");
key.verifying_key().verify(b"message", &signature).unwrap();
```

## What rind cannot back

- Ed25519: `Ed25519ph`, context signatures and `Context`, so `DigestSigner` and `DigestVerifier`: rind signs pure Ed25519 only. `SigningKey::as_bytes`, since rind's key pair lends no view of its seed (`to_bytes` copies it out). `verify_strict`, `is_weak`, `verify_batch`, the `hazmat` module and the Montgomery and Edwards point conversions, for which rind has no public curve arithmetic. `verify` refuses a small-order public key, which `ed25519_dalek`'s `verify` accepts and its `verify_strict` refuses, and accepts a small-order `R`, as `verify` does and `verify_strict` does not. `pkcs8` and serde (rind has its own PKCS#8 on its key types). `Copy` on `VerifyingKey`, which wraps rind's public key.
- ECDSA: the generic `ecdsa::SigningKey<C>` and `ecdsa::VerifyingKey<C>` (each curve has its own type under the module path its RustCrypto crate uses), and the curve crates' other modules and types, such as `p256::PublicKey`, `p256::SecretKey` and `p256::ecdh`: rind has no public curve arithmetic. RFC 6979 deterministic signing: rind signs with a random nonce, so a signature differs from RustCrypto's for the same key and message, and verifies under it. `RandomizedSigner`, `Generate` and other signing from a caller's random source, which rind's ECDSA does not take. `Prehash`, `DigestSigner` and `RecoveryId` with recoverable signing and verification, `SignatureWithOid`, PKCS#8 and PEM, and serde. A verifying key takes a SEC1 point uncompressed, compressed, or compact, as RustCrypto's does, decompressing it through rind's key agreement public key.
- ML-DSA: keys bounded by upstream's `MlDsaParams`: they take a sealed `Params`, which `MlDsa44`, `MlDsa65`, and `MlDsa87` implement. The deterministic `Signer` (rind signs hedged, with the empty context, so a signature differs from RustCrypto's and verifies under it), `ExpandedSigningKey` with the expanded key format and its context, `mu` and deterministic signing, `DigestSigner`, `RandomizedSigner` (rind draws its own randomness), and `pkcs8`. `VerifyingKey::verify_with_context` and the other context-taking methods: `Verifier` uses the empty context, as upstream's does.
- RSA: a modulus under 2048 bits or over 8192 bits (rind refuses it, `rsa` accepts it), and so `new`, `new_with_salt_len`, `new_with_auto_salt_len` and `From<PublicKey>` (and `From<PrivateKey>`), which cannot fail in `rsa` and here are `try_new`, `try_new_with_salt_len`, `try_new_with_auto_salt_len` and `TryFrom`; `RandomizedSigner`; `Generate`, encryption, PKCS#8 and serde. Keys bounded by upstream's `Digest + AssociatedOid`: they take a sealed `Hash`, which rind-digest's `Sha256`, `Sha384`, and `Sha512` implement. A signing key is made from `rsa`'s `PrivateKey` by reading its private integers at their full width, and the CRT values `rsa` precomputed, into rind's component loader through buffers wiped on drop, so the import runs in constant time in a release build and leaves no unwiped copy of its own. The `PrivateKey` it consumes drops as `rsa` drops it, as it would inside `rsa`'s own signing key: `rsa` 0.10.0 leaves the precomputed `q⁻¹ mod p` and its Montgomery parameters unwiped; a key whose precomputed values were cleared is refused until `precompute` restores them. rind's key pair is the only copy this crate keeps.
