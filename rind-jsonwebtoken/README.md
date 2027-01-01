<h1 align="center">rind-jsonwebtoken</h1>

[![Latest release](https://img.shields.io/crates/v/rind-jsonwebtoken)](https://crates.io/crates/rind-jsonwebtoken)
[![Documentation](https://img.shields.io/docsrs/rind-jsonwebtoken)](https://docs.rs/rind-jsonwebtoken/)

This crate provides an integration between [jsonwebtoken](https://github.com/Keats/jsonwebtoken) and [rind](https://github.com/kixel-ai/rind/), fast cryptography with proofs in Lean.

Leave jsonwebtoken's `aws_lc_rs` and `rust_crypto` features off, and add this crate:

```toml
[dependencies]
jsonwebtoken = "12"
rind-jsonwebtoken = "12"
```

Use it like:

```rust
rind_jsonwebtoken::DEFAULT_PROVIDER.install_default().unwrap();
```

And then use jsonwebtoken as normal.
`rind_jsonwebtoken::DEFAULT_PROVIDER` stands in for jsonwebtoken's `crypto::aws_lc::DEFAULT_PROVIDER`.
It signs and verifies HS256/384/512, ES256/384, RS256/384/512, PS256/384/512, and EdDSA, and implements the key utilities jsonwebtoken needs for JWKs.

## What rind cannot back

Nothing: it backs every algorithm jsonwebtoken names.

## Behaves differently

- An ES256 or ES384 public key given as a `SubjectPublicKeyInfo` is read strictly: one with bytes after it, or whose curve is written out as domain parameters rather than named, is refused, which jsonwebtoken's `aws_lc` provider takes. A bare point, uncompressed, compressed, or X9.62 hybrid, is taken as it takes one.
- An RSA or Ed25519 public key given as a `SubjectPublicKeyInfo` with bytes after it, and any private key with bytes after it, is refused, which the `aws_lc` provider takes.
- An RSA `SubjectPublicKeyInfo` for RSASSA-PSS alone, `id-RSASSA-PSS`, is refused, under which the `aws_lc` provider verifies PS256/384/512.
- Reading the modulus and exponent from an RSA public key's DER takes a modulus of 1017 to 8192 bits, where the `aws_lc` provider also takes smaller ones and up to 16384. Both verify only with 2048 to 8192 bits.

## WebAssembly

It builds for `wasm32-wasip2` and `wasm32-unknown-unknown`, the browser, where
rind needs its JavaScript random source, `rind = { version = "0.6",
default-features = false, features = ["wasm_js"] }`. [docs/platforms.md](https://github.com/kixel-ai/rind/blob/main/docs/platforms.md) lists what each adapter's
upstream needs there too, and why rind's constant-time checks do not cover wasm.

License: Apache-2.0 OR ISC OR MIT-0
