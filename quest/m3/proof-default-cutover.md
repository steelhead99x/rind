# [M] Flip proof into default features for rind and adapters

## Goal

Enable `proof` by default in `rind` (`default = ["proof", "ml-dsa", "slh-dsa"]`) and in `rind-rustls` (plus every other `rind-*` adapter whose full upstream API surface is foundation-proven `✓`), so default builds run strictly foundation-proven implementations and opting into unverified or non-foundation fast paths requires explicit `default-features = false`.

Non-goals: exposing unproven legacy algorithms under `feature = "proof"`, stripping upstream API items out of drop-in adapters (`rind-ring`, `rind-aws-lc-rs`, `rind-str0m`) in violation of `.claude/rules/adapters.md`, weakening `proof`'s compile-time exclusion safeguard, or removing the `!proof` fast lane before fast paths are foundation-proven.

## Plan

Decided 2026-12-16 (maintainer, `/quest-plan` and `/quest-review`):
- ✅ `proof` **must become a default feature** as the forcing function to prove fast algorithms before making them the default, staged behind TLS 1.3 + PQ (`rind-rustls`) foundation-`✓` readiness (rejected: keeping `proof` permanently opt-in; flipping `default` before TLS 1.3 + PQ compiles under `proof`; waiting for 100% non-legacy API parity).
- ✅ **Compile failure on mixed `proof` + unproven crates is intended:** if a downstream binary combines default `rind-rustls` (`proof` ON) with a crate calling an unproven algorithm (such as `rind-str0m` calling `SHA-1` or `AES-CTR`), refusing to compile is the safeguard working as designed. To make those adapters work under `proof` without diverging from upstream APIs, supply foundation-`✓` fallbacks for their missing algorithms (e.g., [sha1](/quest/m3/verified/sha1.md), [aes-portable](/quest/m3/verified/aes-portable.md), or audited slow HACL\*/`libcrux` implementations) rather than adding an `unproven` feature.

Implementation:
- **Pre-cutover readiness check (complete `rind-rustls` surface):** confirm that every primitive `rind-rustls` unconditionally compiles against — `AES-128-GCM`, `AES-256-GCM`, `ChaCha20-Poly1305`, `aead::quic::{AES_128, AES_256, CHACHA20}`, `aead::RandomizedNonceKey`, `SHA-256`, `SHA-384`, `SHA-512`, `HMAC`, `HKDF`, `X25519`, `P-256`, `P-384`, `P-521` (ECDSA sign/verify and HPKE), `Ed25519`, `RSA` (verify and sign), `ML-KEM-768`, `ML-KEM-1024`, `ML-DSA-{44,65,87}`, and `hpke` (all 12 suites in `rind-rustls/src/hpke.rs`) — compiles under `--features proof` on `x86_64`, `aarch64`, and `portable`, passes the compiled foundation audit with zero unaudited foundations across all reachable CPU tiers, has transitive-closure hash-pinned CODEOWNERS sign-off in `HUMAN_REVIEWED_FOUNDATIONS` for every reached non-upstream Lean declaration ([signed foundations](/CONTRIBUTING.md#signed-foundations)), and passes local upstream HOL Light proof replays ([replayed upstream proofs](/proofs/docs/hol-light.md#replayed-upstream-proofs)).
- **Flip `rind/Cargo.toml` defaults:** change `default = ["proof", "ml-dsa", "slh-dsa"]`. Update `README.md` and `docs/architecture.md` to explain default `proof` behavior, how `default-features = false` opts into fast non-foundation paths, and how to drop `ml-dsa`/`slh-dsa` while keeping `proof` (`default-features = false, features = ["proof"]`).
- **Adapters & workspace CI (`sh/select.sh`, `sh/cpu-tiers.sh`):**
  - Enable `proof` in `default` (`proof = ["rind/proof"]`) for `rind-rustls` and every other adapter whose entire public API surface is foundation-`✓`.
  - For drop-in adapters (`rind-ring`, `rind-aws-lc-rs`, `rind-str0m`, `rind-dimpl`, `rind-rcgen`, `rind-jsonwebtoken`, `rind-object-store`), never remove upstream API items to force `proof` into `default` (preserving `.claude/rules/adapters.md` and `admin/adapter-api`). Enable `proof` in an adapter's `default` only once every algorithm that adapter calls has a foundation-`✓` implementation (including slow audited HACL\*/`libcrux` or Aeneas-proven portable fallbacks where needed).
  - For any workspace crate that still lacks a foundation-`✓` fallback at cutover (e.g., `rind-str0m` if `sha1` hasn't landed yet, or `rind-bench` when timing `!proof` algorithms), update `sh/select.sh`, `sh/cpu-tiers.sh`, and `just ci` so `--workspace` never accidentally unifies `rind-rustls`'s default `proof` onto crates being built with `--no-default-features` (running `proof`-default crates and `!proof` crates in separate Cargo invocations).
- **Benchmarks, validation & release notes:** switch `admin/bench-report` and `docs/benchmarks.md` so `rind` names the default (`proof`) series and `rind-fast` names the `!proof` series; run `just ci`, `just portable`, `just wasm`, `admin/prove lean --changed`, and `admin/bench-report render`. Note the 0.x breaking default-API narrowing for `cargo-semver-checks` / release notes, and file a GitHub issue asking the maintainer to try and promote the default `proof` feature once landed.

## Required

- [Add proof feature, compile-time export gates, and foundation enforcement](/quest/m3/proof-feature/feature-and-gates.md) - establishes the `proof` feature, compile-time gates, and foundation checks
- [Register the portable backend's AES proofs](/quest/m3/verified/aes-portable.md) - provides the foundation-`✓` AES-GCM and AES QUIC header-protection fallback for baseline CPU tiers (`!avx`, `!crypto`, `portable`)
- [ML-DSA's FIPS 204 spec is grounded in a publicly maintained upstream spec](/quest/m3/verified/mldsa-cold-tiers.md) - the ML-DSA fallbacks for `!avx2` and `portable` are proven but `?`, and no backend's ML-DSA can compile under `proof` until a publicly maintained FIPS 204 spec exists
- [SLH-DSA's spec is proven equal to an audited one](/quest/m2/tcb/spec-grounding/slh-dsa.md) - required for `slh-dsa` to remain in `default = ["proof", "ml-dsa", "slh-dsa"]` under `feature = "proof"`
- [RSA verification and signing are proven end to end on aarch64](/quest/m1/rsa-aarch64-end-to-end.md) - completes aarch64 RSA proofs for `rind-rustls`

## Related

- [Benchmark proof and non-proof builds side-by-side in rind-bench and site](/quest/m3/proof-feature/dual-benchmarks.md) - only needed if a future low-level `proof` gate makes `proof` and `!proof` diverge
- [Minimize and quarantine Rind's proof foundations](/quest/m1/foundations/README.md) - promotes hot-tier assembly and Rust models onto audited foundations (`Kraken`, `sail-arm`, `SymCrypt`) before cutover
