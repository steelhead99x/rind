# [XS] Discharge open theorem assumptions on TLS 1.3 primitive rows

## Goal

Every pinned theorem behind a TLS 1.3 primitive row in `benchmarks/verified.toml` (AES-GCM, ChaCha20-Poly1305, SHA-256/384/512 + HMAC/HKDF, X25519, P-256/P-384, Ed25519, RSA-2048 verify/sign/load, and ML-KEM-768) leaves no open assumption under the checker introduced by [kixel-ai/rind#2494](https://github.com/kixel-ai/rind/pull/2494), without loosening that checker.

Non-goals: non-TLS-1.3 entries (such as ML-DSA, SLH-DSA, SHA-1, HPKE, P-521, RSA-4096, and X-Wing), loosening `#2494`'s checker, or grounding unaudited foundations themselves.

## Plan

Decided 2026-12-21 (maintainer, `/quest-import`, [kixel-ai/rind#2512](https://github.com/kixel-ai/rind/issues/2512)):
- ✅ Scope: TLS 1.3 primitives first — start with constructor invariants and CPU checks, avoiding duplicate work on VG contracts already being replaced by [vg-spec-equivalence](/quest/m1/foundations/vg-spec-equivalence.md) and [unify-ffi-axioms](/quest/m1/foundations/unify-ffi-axioms.md) (rejected: all `benchmarks/verified.toml` entries in one quest; close for now).
- ✅ Checker strictness: keep `#2494`'s checker strict — compose closed theorems in Lean, pin constructor theorems, reduce CPU checks to reviewed `ENVIRONMENT` checks, and reserve `INPUT_PRECONDITIONS` for documented caller limits (`#2494` already accepts unconditional discharge theorems pinned in the same `benchmarks/verified.toml` entry, such as `sha512Hw`, while rejecting conditional discharge theorems; rejected: loosening the Python checker to accept conditional proofs matched against separate discharge theorems).

Checked baseline: these TLS 1.3 rows report zero open assumptions and need no child quest — `x25519-ecdh` (all backends), `ed25519-{sign,verify}` (all backends), `p256-ecdh` and `p384-ecdh` (`x86_64`, `aarch64`, `armv7`), `aes*-gcm-sealer*` (`aarch64`), `sha256/*`/`hmac-sha256/*` (`armv7`), `sha256/*`/`sha512/*`/`hmac-*`/`hkdf-*` (`portable`), and `rsa2048-load-{spki,pkcs8}` / `rsa2048-*-sign` (`x86_64`) and `rsa2048-*-verify` / `rsa2048-load-spki` (`armv7`). The child quests cover the rest.

[aead](/quest/m1/foundations/discharge-tls13-assumptions/aead.md) closed two families an earlier baseline listed as clean: `aes*-gcm/*` and `aes*-gcm-open/*` on `aarch64` and `armv7` (open on `KeyReady`, through `aes_gcm_seal_append_tag`), and `chacha20poly1305/*` (open on `Seals` and `Opens`, or armv7's `JointInputs`). Still open are x86_64's AES-GCM rows, which that quest keeps, and the `partial` `chacha20poly1305/*` row for macOS on CPUs with SSSE3 but no SSE4.1, where the SSSE3 routine's proof covers only the Linux object.

Apply discharges across every TLS 1.3 family in strict order of preference:
1. **Compose in Lean**: pin a closed theorem with the assumption already supplied so Lean's kernel checks the match (precedent: `rsaPrecomputeRuns` and `rsaPrecomputeClosed` in `proofs/Rind/Aarch64/VgRsaAudit.lean:21`, keeping VG proofs in audit modules per `admin/prove:5622`).
2. **Pin the constructor theorem** that establishes a key or state invariant.
3. **Reduce CPU-only assumptions** to reviewed `ENVIRONMENT` checks in `admin/lean_foundations.py` (never listing claims about code or bypassing non-Linux target guards; `admin/lean_foundations.py` is CODEOWNERS-protected and any non-upstream Lean definitions referenced by `ENVIRONMENT`/`INPUT_PRECONDITIONS` in a `✓` statement closure are hash-pinned in `HUMAN_REVIEWED_FOUNDATIONS`).
4. **Use `INPUT_PRECONDITIONS`** only for documented caller limits (such as armv7's `JointInputs`), preserving `#2494`'s refusal of code claims there.

Once every child quest merges, this final PR:
- Confirms from main's nightly Lean run that zero open assumptions remain on any pinned theorem behind a TLS 1.3 primitive row in `benchmarks/lean-proofs.json` and `benchmarks/verified.toml`.
- Refreshes `benchmarks/lean-proofs.json`, `docs/benchmarks.md`, and `benchmarks/report.json` if needed via `admin/bench-report render`.
- Verifies `admin/test-lean-dependencies`, `admin/bench-report-test`, and `just ci`.

## Hosts

- linux - `admin/prove lean` runs on Linux (`azure-x64` or `azure-arm`)

## Closes

- [#2512](https://github.com/kixel-ai/rind/issues/2512)

## Related

- [Eliminate VG specifications from top-level Rind theorems](/quest/m1/foundations/vg-spec-equivalence.md) - replaces VG specifications rather than duplicating VG contract work
- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - replaces per-routine VG contracts under shared ABI rules
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - grounds AArch64 ISA foundations separately
- [Thin non-SIMD LLM-written Rust hand-models and fuzz remaining models against Rust](/quest/m1/foundations/thin-rust-hand-models.md) - retires remaining non-SIMD hand-models such as `KemModel`
- [Every hand model of untranslated Rust is retired](/quest/m4/aeneas-fn-pointers.md) - retires `Held` and `Entry.new_secret` assumptions (`aeneas-fn-pointers.md:37`)
