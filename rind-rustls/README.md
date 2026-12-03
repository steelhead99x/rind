<h1 align="center">rind-rustls</h1>
<img width="40%" align="right" src="https://raw.githubusercontent.com/kixel-ai/rind/main/admin/logo.png">

[![Latest release](https://img.shields.io/crates/v/rind-rustls)](https://crates.io/crates/rind-rustls)
[![Documentation](https://img.shields.io/docsrs/rind-rustls)](https://docs.rs/rind-rustls/)

This crate provides an integration between [rustls](https://github.com/rustls/rustls) and [rind](https://github.com/kixel-ai/rind/), a fork of [Graviola](https://github.com/ctz/graviola/).

Turn off rustls's default features, which compile aws-lc-rs, and add this crate:

```toml
[dependencies]
rustls = { version = "0.23", default-features = false, features = ["std", "tls12", "logging"] }
rind-rustls = "0.23"
```

Use it like:

```rust
rind_rustls::default_provider().install_default().unwrap();
```

And then use rustls as normal.

Its API is rustls's `crypto::aws_lc_rs` provider's, item for item, so
replacing `rustls::crypto::aws_lc_rs` with `rind_rustls` changes no other code.
A dependency that turns on rustls's `aws_lc_rs` or `ring` feature still
compiles that library; [MIGRATING.md](https://github.com/kixel-ai/rind/blob/main/MIGRATING.md#crates-with-their-own-crypto-backend)
says which features of each such crate avoid it.

## Small records on Apple silicon

On Apple's platforms, rind turns data-independent timing (DIT) on and off
around each call that handles a secret, and rustls seals or opens each record
in its own call. On an M4 that adds about 40 ns to each seal and open, half
again the time of sealing and opening a 64-byte record. To pay it once,
depend on rind and hold
[`rind::cpu::Dit::hold()`](https://docs.rs/rind/latest/rind/cpu/struct.Dit.html)
around a batch of rustls calls, such as one pass of a connection's read and
write loop. The guard stays on its thread, so an async task holds it only
between `.await`s. Elsewhere rind sets no DIT and the guard does nothing.

## What rind cannot back

Nothing: it backs every item of rustls's `crypto::aws_lc_rs` provider.

## Behaves differently


- `default_provider()` puts ChaCha20-Poly1305 first on a CPU where rind runs
  AES without CPU instructions, for speed.
- `DEFAULT_CIPHER_SUITES` and `ALL_CIPHER_SUITES` list AES-128-GCM before
  AES-256-GCM, for speed.
- `hpke`'s NIST suites refuse a compressed public key, which RFC 9180 does
  not define, where upstream seals to one a message no recipient opens.
- `hpke`'s NIST suites refuse an X9.62 hybrid point (`0x06`/`0x07`) as a
  public or encapsulated key, as rind does everywhere; upstream takes one.
- `Ticketer` seals tickets with XChaCha20-Poly1305, where upstream's uses
  RFC 5077's AES-256-CBC and HMAC-SHA256.
- `sign::any_supported_type` refuses a PKCS#8 private key with bytes after its
  structure, where upstream's takes it.

## Without `std`

Turn off this crate's and rustls's default features for a target without
`std`. As in rustls, `std` gates `Ticketer`. rind still needs a global
allocator; [PLATFORMS.md](https://github.com/kixel-ai/rind/blob/main/PLATFORMS.md)
says what else such a target needs.

## FIPS

The `fips` feature runs part of the provider in [rind-fips](../rind-fips/README.md)'s module. It builds only for glibc Linux on little-endian x86_64 and aarch64, the only targets where rind-fips builds its module, and fails to compile elsewhere rather than offer a `fips` provider that runs nothing in a module. rind-fips is unpublished, so rind-rustls is not released until it is (`release = false` in `.release-plz.toml`): crates.io refuses a package that depends on an unpublished crate, even optionally.

What runs in the module with `fips`: SHA-2, HMAC, and HKDF, so TLS 1.3's key schedule; TLS 1.3 and QUIC AES-128-GCM and AES-256-GCM record protection, with QUIC's AES header protection (a QUIC key seals through the module's TLS 1.3 IV construction, which counts packet numbers from one the key never uses, so any starting packet number and a key update work, and a packet number at or below one already sealed under the key is refused); ECDH on P-256 and P-384; ML-KEM-768 and ML-KEM-1024; and random bytes. Each reports `fips() == true`. X25519, which no module approves, stays in rind with `fips()` false, and counts only as the classical half of `X25519MLKEM768`, as in rustls's aws-lc-rs provider.

HKDF-Expand with an empty `info` follows rustls's aws-lc-rs provider, whose `expand_slice(&[], ..)` succeeds (AWS-LC's FIPS build derives it too). The module refuses an empty `info`, so each TLS 1.3 key the module holds also keeps a copy in rind, wiped on drop, and derives an empty `info` there: such a key is not held only inside the module, and an empty-`info` derivation is not a module service. TLS 1.3's labels are never empty, so the handshake always derives in the module; only a direct `expand_slice(&[], ..)` takes the copy.

With `fips`, `default_provider()` offers only the suites and groups that report `fips()`: the TLS 1.3 AES-GCM suites, and `X25519MLKEM768`, `secp256r1`, and `secp384r1`. It drops ChaCha20-Poly1305 and bare X25519, as rustls's aws-lc-rs provider does under its `fips`. `DEFAULT_CIPHER_SUITES` and `DEFAULT_KX_GROUPS` are those lists. `SECP256R1MLKEM768`, `MLKEM768`, and `MLKEM1024` run in the module too, and report `fips() == true`, but are not in the default list.

What does not yet run in the module, so `CryptoProvider::fips()` is `false`:

- Signature verification, and the signing keys `KeyProvider` loads.
- The TLS 1.2 suites, which report `fips() == false` and are not offered by default: the module seals only TLS 1.3 records. They stay available when named, running outside the module, as the ChaCha20-Poly1305 suites do. rustls's aws-lc-rs provider counts its TLS 1.2 AES-GCM suites as FIPS.

QUIC multipath (draft-ietf-quic-multipath) under `fips`: the AES-GCM suites' packet keys seal on path 0 only, since the module's TLS 1.3 IV construction cannot form another path's nonce, and refuse to seal on any other path. They open on any path. Without `fips`, and for ChaCha20-Poly1305, every path seals. [A rind-fips quest](../quest/m4/fips/quic-multipath-sealing.md) plans sealing on every path inside the module.

## WebAssembly

rind-rustls builds for `wasm32-wasip2`, where CI runs its tests under
wasmtime, and for `wasm32-unknown-unknown`, the browser, where CI runs them
in Node. rustls's aws-lc-rs
provider builds for neither, and its ring one needs a C compiler targeting
wasm. In the browser, turn on rind's JavaScript random source, `getrandom = {
version = "0.4", features = ["wasm_js"] }`, and give rustls a clock, as any
provider needs, such as `rustls-pki-types = { version = "1", features =
["web"] }`. rind's constant-time checks do not cover wasm; [PLATFORMS.md](https://github.com/kixel-ai/rind/blob/main/PLATFORMS.md)
says why.

License: Apache-2.0 OR ISC OR MIT-0
