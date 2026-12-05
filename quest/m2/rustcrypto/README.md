# rind backs code written for RustCrypto

## Goal

A project written against RustCrypto's traits can use rind by passing rind's types to code generic over those traits.

## Plan

Decided 2026-11-12 (maintainer, /quest-audit): of the bets the audit offered for making rind usable across the ecosystem, the maintainer picked ✅ the trait implementations and ✅ the `[patch]` spike, with a `no_std` build and adapters on wasm32, which are [adoption's](/quest/m2/adoption/README.md). An npm package was offered and not picked.

Why this one: much of the Rust ecosystem's crypto goes through RustCrypto (crates.io that day counted about 415 million recent downloads of `digest`, 379 million of `sha2`, and 93 million of `aead`). [Adoption](/quest/m2/adoption/README.md) already counts big names on RustCrypto as the marketing wins, since rind is several times faster there, and today each of them would have to rewrite its calls to try it.

- Each trait adapter follows AGENTS.md's adapter rule and lists what rind cannot back in its README.
- rind files no upstream PRs to get itself adopted (maintainer, 2026-11-11), and nothing here does.
- Decided 2026-11-21 (maintainer, /quest-plan): ✅ support the previous major RustCrypto traits (`rind-digest 0.10.x`, `rind-aead 0.5.x`, `rind-signature 2.x`) from a maintenance branch after the current-major adapters land on `main` (rejected: workspace-excluded directories on `main` and waiting on the patch spike), matching [rind-rustls-0.24](/quest/m2/adoption/rind-rustls-0.24.md).

On 2026-12-03 the maintainer dropped the general-purpose Cargo patch product
and rejected planning compatible shims in `rind-patch`. [Maintainer decision](https://github.com/kixel-ai/rind/pull/1443#issuecomment-7395269311)

In the [consumer trials](/patch/RUSTCRYPTO.md), ed25519-dalek 3.0.0 built outside
its workspace with registry dependencies passed 40/40 tests with rind SHA-2
and showed no detectable signing or verification speed change.
rust-hpke passed 162/162 with rind AES-GCM and processed 64-byte records at
1.72× (seal) and 1.93× (open) the registry throughput. Adding rind SHA-2
failed HKDF's block-level trait bound. RustCrypto SSH's requested features
prevented Cargo from selecting either shim.
