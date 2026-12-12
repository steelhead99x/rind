# [M] Compiled Lean spec-server runs as a differential fuzzer oracle

## Goal

Weekly fuzzing runs compiled Lean specifications from `proofs/Rind/SpecTest/Server.lean` as a differential oracle against `rind` via a long-lived `spec-server` child process per worker with opt-in length-prefixed binary framing, housed in its own separate fuzz crate/manifest outside `fuzz/`'s default `cargo fuzz list` so neither OSS-Fuzz nor `fuzz.yml`'s non-Lean architecture replay jobs ever build or run it, and without adding Lean to PR `just ci`.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ invoke `spec-server` as a long-lived child process per fuzz worker with opt-in length-prefixed binary framing in a dedicated weekly fuzz job (rejected: linking Lean's compiled C objects in-process via FFI into the Rust fuzz binary, which complicates `fuzz/` builds, sanitizer instrumentation, and OSS-Fuzz packaging; running inside PR `just ci`; dropping).

- **Opt-in binary framing in `proofs/Rind/SpecTest/Server.lean`:** Preserve the existing space-separated line protocol (`admin/spec-tests` sends space-separated lowercase hex, `-`, and decimal tokens and reads newline-terminated replies) as the default, and add an opt-in `--binary` length-prefixed request/response framing mode so per-input IPC overhead stays small during fuzzing. Ensure clean EOF/error handling and bounded memory across 100k+ sequential requests.
- **Separate crate/manifest outside `fuzz/`'s default `cargo fuzz list`:** `fuzz/oss-fuzz/build.sh` builds every `cargo fuzz list` target except `python`, and `fuzz.yml` builds and replays every listed target on x86_64, aarch64, armv7, and portable (none of which ship `spec-server`). Keep the Lean-oracle fuzz target in its own separate Cargo manifest/crate (for example `admin/spec-fuzz/`) built and run exclusively by the dedicated Lean-oracle job, avoiding any changes to `fuzz/oss-fuzz/build.sh`, upstream OSS-Fuzz, or the existing `fuzz.yml` replay matrix.
- **Oracle coverage and workflow:** Route arbitrary fuzzer inputs through a persistent `SpecServer` child process per worker across every primitive exposed by `Server.lean` (AEAD, hashes, X25519, Ed25519, NIST curves, RSA, ML-KEM, X-Wing, plus RFC 6979/9381/9497/9591 once `/quest/m2/confidence/rfc-spec-tests.md` lands). Because `rind` shares `s2n-bignum`/`mlkem-native`/`mldsa-native` assembly with `aws-lc-rs`, this oracle cross-checks both `rind` and its formal specs independently. Build `spec-server` once in the dedicated weekly workflow job using the pinned Nix Lean shell and document the oracle in `TESTING.md` and `AUDIT.md`.

## Related

- [admin/spec-tests covers RFC 6979, RFC 9381, RFC 9497, and RFC 9591](/quest/m2/confidence/rfc-spec-tests.md) - expands the set of specs `Server.lean` serves to this oracle
- [OSS-Fuzz](/quest/m2/confidence/oss-fuzz.md) - stays decoupled from Lean runtime linking and untouched by this separate manifest
