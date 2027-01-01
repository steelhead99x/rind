<h1 align="center">rind-object-store</h1>

[![Latest release](https://img.shields.io/crates/v/rind-object-store)](https://crates.io/crates/rind-object-store)
[![Documentation](https://img.shields.io/docsrs/rind-object-store)](https://docs.rs/rind-object-store/)

This crate provides a `CryptoProvider` for [object_store](https://github.com/apache/arrow-rs-object-store), backed by [rind](https://github.com/kixel-ai/rind/), fast cryptography with proofs in Lean.
It signs S3, Azure, and GCS requests.

Build object_store with its `aws-base`, `azure-base`, or `gcp-base` features rather than `aws`, `azure`, or `gcp`, which also compile aws-lc-rs:

```toml
[dependencies]
object_store = { version = "0.14", default-features = false, features = ["gcp-base", "reqwest"] }
reqwest = { version = "0.13", default-features = false, features = ["rustls-no-provider"] }
rind-object-store = "0.14"
rind-rustls = "0.23"
```

The `-base` features bring no HTTP transport: `reqwest` supplies one, and its `rustls-no-provider` feature takes TLS from [rind-rustls](https://github.com/kixel-ai/rind/tree/main/rind-rustls) rather than aws-lc-rs.

Then install rind-rustls's provider once at startup, `rind_rustls::default_provider().install_default().unwrap()`, and hand this crate's to each store's builder:

```rust,no_run
let store = object_store::gcp::GoogleCloudStorageBuilder::new()
    .with_bucket_name("bucket")
    .with_crypto_provider(rind_object_store::default_provider())
    .build()
    .unwrap();
```

## What rind cannot back

Nothing: it computes every digest, HMAC, and signature object_store's `CryptoProvider` names.

## Behaves differently

- A PKCS#8 or PKCS#1 signing key whose PEM section holds bytes after the key's DER is refused, which object_store's `aws_lc_rs` provider takes.

## WebAssembly

It builds for `wasm32-wasip2` and `wasm32-unknown-unknown`, the browser, where
rind needs its JavaScript random source, `rind = { version = "0.6",
default-features = false, features = ["wasm_js"] }`. [docs/platforms.md](https://github.com/kixel-ai/rind/blob/main/docs/platforms.md) lists what each adapter's
upstream needs there too, and why rind's constant-time checks do not cover wasm.

License: Apache-2.0 OR ISC OR MIT-0
