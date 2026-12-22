# [S] Discharge open assumptions on SHA-256/384/512, HMAC, and HKDF theorems

## Goal

Every pinned theorem behind TLS 1.3 SHA-256, SHA-384, SHA-512, HMAC, and HKDF rows in `benchmarks/verified.toml` (`sha256/*`, `sha256-updates/*`, `sha512/*`, `hmac-sha256/*`, `hmac-sha384/*`, `hmac-sha512/*`, `hkdf-sha256/*`, `hkdf-sha384/*`, `hkdf-sha512/*` on `x86_64` and `aarch64`) leaves no open `Compresses`, `Sha1Blocks`, or uncomposed `RunsHmacVg` assumption under `#2494`'s checker, without loosening the checker or proving SHA-1.

Non-goals: SHA-1 rows or `Sha1Blocks` itself (`proofs/Rind/X86_64/Sha256Witnesses.lean:48` only derives `Sha1Blocks` from `Sha1Checks`; SHA-1 is out of TLS 1.3 scope and tracked in [sha1](/quest/m3/verified/sha1.md)).

## Plan

Decided 2026-12-21 (maintainer, `/quest-import`, [kixel-ai/rind#2512](https://github.com/kixel-ai/rind/issues/2512)): ✅ focus on TLS 1.3 primitives first and keep `#2494`'s checker strict by composing closed theorems in Lean rather than loosening the checker (rejected: all `verified.toml` entries at once; loosening the Python checker).

- **Why `Compresses` and `Sha1Blocks` leak into SHA-2/HMAC/HKDF**:
  - `proofs/Rind/X86_64/DigestApi.lean:106` (`digest_spec`, `digest_ctx_update_spec`, `digest_ctx_finish_spec`) takes `RunsDigest a` → `ShaBlocksOf a`, and `proofs/Rind/X86_64/HmacApi.lean:56` (`RunsHmac a`, with key/stream predicates `KeyOf` at `:66` and `StreamOf` at `:75`, used by `key_new_spec`, `sign_spec`, `verify_spec`, `context_*`, and `kdf.{salt_extract_spec,prk_fill_spec,hkdf_fill}`) is polymorphic over `Algorithm`.
  - Because `a` is quantified over `Algorithm`, `kernel-replay.lean`'s `statementOf` expands the `.SHA1`/`.HMAC_SHA1` match arms and surfaces `Sha1Blocks` (`x86_64`) and its `Compresses` (`proofs/Rind/X86_64/Blockwise.lean:566`, `x86_64` and `aarch64`) on every SHA-256, SHA-384, SHA-512, HMAC, and HKDF theorem.
- **Compose algorithm-specialized closed theorems in Lean**:
  - Add closed specializations fixing `a` to `.SHA256` (digest) and `.HMAC_SHA256` / `.HMAC_SHA384` / `.HMAC_SHA512` (HMAC and HKDF) so `ShaBlocksOf` and `RunsHmac` reduce away from `.SHA1`, leaving only `Sha256Blocks` (pure `ENVIRONMENT` + entry checks) or `RunsHmac512` (on `aarch64`, discharged by its pinned unconditional `sha512Hw`/`runsSha512` theorems).
  - Where x86_64 HMAC-SHA-384/SHA-512 takes `RunsHmacVg` (`proofs/Rind/X86_64/VgHmac.lean:68`), compose `hmacVg` (`proofs/Rind/X86_64/VgHmacAudit.lean:40`) / `runsHmac512` (`:42`) inside the audit module (respecting `admin/prove:5622`'s separation of VG proofs from main modules) so the pinned theorem takes no open VG execution assumption.
- **Pin and verify**:
  - Pin the specialized closed theorems in `benchmarks/verified.toml` for the TLS 1.3 SHA-2, HMAC, and HKDF rows on `x86_64` and `aarch64`.
  - Replay on Linux (`admin/prove lean`), refresh `benchmarks/lean-proofs.json` and `docs/benchmarks.md`, confirm zero open assumptions on all touched rows, and run `admin/test-lean-dependencies`, `admin/bench-report-test`, and `just ci`.

## Hosts

- linux - `admin/prove lean` runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - owns `VgHmacAudit` and closed `hmacVg` wiring
- [SHA-1 is proven on every x86_64 and aarch64 tier and the portable backend](/quest/m3/verified/sha1.md) - out-of-scope SHA-1 proof work
