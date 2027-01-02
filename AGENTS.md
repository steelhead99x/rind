`rind` is a fast, formally verified cryptography library replacing `ring` and `aws-lc-rs` in Rust—and `OpenSSL`/`BoringSSL` long term ([VISION.md](VISION.md)).
This workspace holds `rind`, its `rind-<consumer>` adapters, and unpublished support/benchmark crates.
See [docs/architecture.md](docs/architecture.md) (`low`/`mid`/`high` layers), [docs/platforms.md](docs/platforms.md) (CPU tiers), and [CONTRIBUTING.md](CONTRIBUTING.md) (tests, proofs, releases).

# Required

## Security & API

- Exactly one backend compiles per target (the pure-Rust `portable` backend where `rind` has no assembly), requiring only the CPU features the target enables at compile time.
- Hostile inputs (keys, signatures, ciphertexts, encodings) return errors, never panic, and have bounded cost. Clippy's panic lints enforce this in `rind` and its adapters (tests may panic): rewrite the code so it cannot panic, or state the bound in a targeted `#[expect(lint, reason = "...")]`. `rind-aws-lc-rs` panics only where `aws-lc-rs` does.
- Secret-dependent code runs in constant time: no secret-dependent branch, memory index, or variable-time instruction. Every new secret-handling path needs coverage by `admin/ct-binsec` or an audited-ISA CT proof (plus `admin/ctgrind`, `admin/ct-sde`, or `admin/ct-qemu` where BINSEC cannot decode).
- Test every primitive against Wycheproof (where vectors exist), differentially against `aws-lc-rs` (dev-dependency only), against an independent Rust oracle sharing no code with `rind`, and with property/fuzz tests for new parsers or constructions. Where `aws-lc-rs` lacks the algorithm, follow the RFC/FIPS/LAMPS/IETF standard.
- Give the API one way to do each job: prefer monomorphic, compile-time-checked types where misuse fails to compile. In `rind` core, choose the strictest standard-compliant, misuse-resistant behavior; isolate legacy or compatibility quirks in `::legacy` or adapters (`aws-lc-rs` is a tiebreaker only when security is equal, or for `rind-aws-lc-rs` parity).
- Key types wipe their whole value on drop (enums of only such key types omit `Drop` so callers can move keys out), along with keyed state, private-key-derived heap scratch, and RSA-OAEP key-transport plaintexts (`low::zeroise`/`low::zeroise_value`), checked by `rind-tests/tests/zeroing.rs`, `rind-tests/tests/heap_scratch.rs`, `admin/drop-manifest`, and release-ELF drop proofs. Leave ordinary plaintexts, digest contexts, and stack temporaries unwiped; keep built-in wipes in imported proven routines.
- Benchmark performance-sensitive changes with `swole` against `main` and `aws-lc-rs` (and `OpenSSL`/`BoringSSL` where relevant).
- Follow the [adapter rules](.claude/rules/adapters.md) on `rind-*` adapter crates.

## Formal Verification, TCB & Pruning

- Prove every new hot-tier (`x86_64`, `aarch64`) and `portable` path in Lean in the same PR (functional correctness, panic freedom, and assembly constant time). Where an audited, permissively licensed verified source exists, use the fastest one; otherwise prove it in Lean. Do not add unproven fast paths, new HOL Light proofs, or bespoke cold-tier assembly.
- Minimize what proofs trust and prune ruthlessly: every custom axiom, Rind-authored spec, hand model, ABI binding, cosimulated ISA slice, vendored proof mirror, and bloated `admin/` script is debt to shrink or delete over time. Prefer clean rewrites (monomorphic Rust for Aeneas; owned assembly proven directly on `Kraken`/`Sail`) over bolting onto weak foundations, while preserving existing proofs when simplifying shipped code.
  - Drop any existing unproven fast path once a proven one stays within 20% on `docs/benchmarks.md`; for existing >20% wins, prove them in Lean or replace them with a faster proven kernel rather than leaving them unproven.
- Treat LLM-generated projects (such as `verified-garbage`) as `rind`'s own source—never as an audited upstream foundation, and never name them in external/marketing copy (`admin/audit` and `site/` enforce this on `README.md` and the site).
- A `✓` requires an end-to-end kernel-replayed Lean proof with zero `sorry`, zero `native_decide`, zero unpinned compiler overrides, zero open hypotheses (`open_assumptions`), and every reached Lean axiom explicitly allowlisted in `proofs/allowed-axioms.jsonl` and published verbatim on `rind.kixel.me`. Non-upstream trust-base items (Arm Sail ISA `¹`, cosimulated x86-64 ISA `²`, ABI call axioms `³`, Rind-authored specs `⁴`, Rind/forked HOL Light proofs `⁵`, SIMD/Rust hand models `⁶`) are disclosed mechanically via `TRUST_FOOTNOTES` in `admin/lean_foundations.py`, each with a direct link to every non-audited proof, model, and spec behind it, rather than requiring manual maintainer sign-off ([axioms and footnotes](CONTRIBUTING.md#axioms-and-footnotes)). Keep `AUDITED_FOUNDATIONS`, `VENDORED_UPSTREAM`, and `PINNED_UPSTREAM` pinned accurately to upstream revisions.
- Never loosen a mechanical verification gate (`admin/kernel-replay.lean`, `proofs/allowed-axioms.jsonl`, `open_assumptions`, `admin/olean-audit.lean`, `admin/tcb-allowlist`, `cake_lpr` LRAT checks, `#check_witness` / `#check_spec_boundary`, release-byte checks) to make a change pass. Nor loosen `SPECS_AWAITING_GROUNDING`, `STATED_MODULES`, or `TRUST_FOOTNOTES` in `admin/lean_foundations.py`: never remove or narrow a spec or footnote that still applies, or list as stated a module that holds a `rind` spec or hand model. Any new axiom in `proofs/allowed-axioms.jsonl` needs the maintainer's approval. Fix the underlying code or delete genuinely dead machinery, trace what the check protects, and prove with a negative test that it still rejects bad evidence.

# Development

PRs target `main`. Check a PR's Lean proofs with `just prove lean --changed` (run full `admin/prove lean` only when `--changed` asks for it); fix a failed nightly run before other proof work.

- **Org tooling:** `kixel-ai/swole` (benchmarks) and `kixel-ai/quest` (third-party upstreams are in [UPSTREAM.md](UPSTREAM.md)).
- **Downstreams:** `moq-dev/moq`, `moq-dev/web-transport`, `moq-dev/kodecs`, and `kixel-ai/kixel.ai` (private)—transitively `moq-dev/moq.pro` (private) and `moq-dev/studio`.
- **Posting:** Agents may post in `kixel-ai`, `kixelated`, and `moq-dev`; ask the maintainer before posting elsewhere.
- **Upstreams:** Never fork a trusted verifier, spec, or ISA foundation (`Lean`, `Aeneas`, `Charon`, `Kraken`), and do not expand the existing `thirdparty/s2n-bignum` fork with new ISA-model or spec edits—restructure `rind` or prove directly in Lean instead. For non-TCB code and build tooling, fork or patch rather than waiting ([CONTRIBUTING.md](CONTRIBUTING.md#upstream)); only adapters wait. Report generic bugs upstream, never file feature requests or PRs just to unblock `rind`.
- **Quests:** Before any work, run `quest context` and follow it unless this session already holds its rules.
