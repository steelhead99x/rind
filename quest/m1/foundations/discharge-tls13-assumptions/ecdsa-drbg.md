# [S] Discharge Drbg and DrawsAt on P-256 and P-384 ECDSA signing theorems

## Goal

The pinned `p256_ecdsa_sign` and `p384_ecdsa_sign` theorems behind TLS 1.3 P-256 and P-384 ECDSA rows in `benchmarks/verified.toml` (`x86_64`, `aarch64`, and `armv7`) leave no open `Drbg` or `DrawsAt` assumption under `#2494`'s checker, without loosening the checker.

Non-goals: P-521 ECDSA rows (out of TLS 1.3 scope; reuse the same helper only if zero-cost), or retiring `Held` / `Entry.new_secret` (tracked in [aeneas-fn-pointers](/quest/m2/verified/aeneas-fn-pointers.md)).

## Plan

Decided 2026-12-21 (maintainer, `/quest-import`, [kixel-ai/rind#2512](https://github.com/kixel-ai/rind/issues/2512)): ✅ focus on TLS 1.3 primitives first and keep `#2494`'s checker strict by composing closed theorems in Lean (rejected: all `verified.toml` entries at once; loosening the Python checker).

- **Existing proofs to compose**:
  - `p256_ecdsa_sign` (`proofs/Rind/X86_64/P256Signature.lean:607`) and `p384_ecdsa_sign` (`proofs/Rind/X86_64/P384Signature.lean:507`) already take `Sha256Blocks` and `RunsSha512`, respectively, yet still take `Drbg` (`proofs/Rind/X86_64/P256Ecdsa.lean:2481`) and transitively `DrawsAt` (`proofs/Rind/X86_64/Rng.lean:31`) as open hypotheses across `x86_64`, `aarch64`, and `armv7`.
  - `proofs/Rind/X86_64/Rfc6979.lean:96` (`drbg_spec`) already proves `Drbg` (including `DrawsAt`) for the translated `Rfc6979::new` and `RandomSource::fill`, including the deferred update on retry (and `proofs/Rind/X86_64/Rng.lean:43` proves `system_draws_at` for `SystemRandom`).
- **Discharge in Lean**:
  - For P-256 (`x86_64`, `aarch64`, `armv7`) and P-384 (`aarch64`, `armv7`), compose `drbg_spec` with each curve's digest `HashSpec` (`Sha256Blocks` for P-256; `RunsSha512` for P-384 on `aarch64`/`armv7`) in `P256Signature.lean` / `P384Signature.lean` (propagating through `admin/prove`'s target copies) to produce closed `p256_ecdsa_sign` and `p384_ecdsa_sign` theorems with no `Drbg` or `DrawsAt` parameter.
  - On `x86_64`, P-384's `drbg_spec` (`proofs/Rind/X86_64/Rfc6979.lean:17`) requires `keyed` for SHA-384 HMAC setup (`key_sha384_spec`), which takes `RunsHmac512` (`proofs/Rind/X86_64/VgHmac.lean:188`, wrapping `RunsHmacVg`; cf. `proofs/Rind/X86_64/EcdsaPublicWitnesses.lean:150`). Supply `runsHmac512` from `proofs/Rind/X86_64/VgHmacAudit.lean:42` in an audit module (not in the shared `P384Signature.lean`, respecting `admin/prove:5622`'s rule keeping VG proofs out of main modules) and pin that closed x86_64 P-384 signing theorem in `benchmarks/verified.toml`.
  - Keep existing constructor invariants (`EcdsaKeyPairOf` established by `from_pkcs8`, `from_sec1`, `generate`) and unconditional VG discharge theorems pinned in `benchmarks/verified.toml`.
- **Verify**:
  - Replay on Linux (`admin/prove lean`), refresh `benchmarks/lean-proofs.json` and `docs/benchmarks.md`, confirm zero open assumptions on all P-256 and P-384 ECDSA rows across `x86_64`, `aarch64`, and `armv7`, and run `admin/test-lean-dependencies`, `admin/bench-report-test`, and `just ci`.

## Hosts

- linux - `admin/prove lean` runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Every hand model of untranslated Rust is retired](/quest/m2/verified/aeneas-fn-pointers.md) - notes `drbg_spec` discharge and tracks `Held` / `Entry.new_secret`
