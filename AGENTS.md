[Rind](VISION.md) aims for fast, verified Rust crypto. See [architecture](docs/architecture.md), [targets](docs/platforms.md) and [contributing](CONTRIBUTING.md).

Quests: [milestones](quest/README.md).

# Required

## Security & API

- Compile one backend per target (pure Rust `portable` without assembly). Require only compile-time CPU features.
- Reject hostile input at bounded cost without panics. State the bound in each panic-lint `#[expect]`. Only `rind-aws-lc-rs` may mirror upstream panics.
- Constant time forbids secret-dependent branches, indices and variable-time instructions. New secret paths need BINSEC or audited-ISA proofs, plus dynamic tests for decode gaps.
- Test every primitive against available Wycheproof vectors, `aws-lc-rs` (dev-only) and an independent Rust oracle. Property-test and fuzz new parsers and constructions.
- One monomorphic core API per job. Reject misuse at compile time. Choose the strictest standard-compliant behavior. `aws-lc-rs` breaks equal-security ties only. Isolate quirks in `::legacy` or adapters.
- On drop wipe whole keys (key-only enums rely on field drops), keyed state, private-key-derived heap scratch and RSA-OAEP key-transport plaintexts. Spare ordinary plaintexts, digest contexts and stack temporaries. Keep imported proven routines' wipes.
- Benchmark performance-sensitive changes with `swole` against `main`, `aws-lc-rs` and relevant OpenSSL/BoringSSL.
- Each adapter has its own `rind-<consumer>` crate, exposes exactly upstream's provider API, lists gaps in its README, fixes divergences in patch releases and favors concise differential tests against upstream (dev-only) over vendored suites.

## Formal Verification, TCB & Pruning

- Prove correctness, panic freedom and assembly constant time in Lean for each new hot-tier or portable path in its PR. Use the fastest audited, permissively licensed verified source where available. No new unproven fast paths, HOL Light proofs or cold-tier assembly.
- Prune the TCB. Preserve proofs. Drop unproven fast paths when proven ones come within [20%](docs/benchmarks.md), else prove them or use faster proven kernels.
- LLM projects are our code, never audited foundations. Omit names from external copy (README, landing pages). Audit and ledger links may cite vendored sources.
- A ✓ needs end-to-end Lean kernel replay without `sorry`, `native_decide`, unpinned compiler overrides or open hypotheses. Allowlist and publish reached axioms verbatim. New axioms need maintainer approval. Pin upstreams and mechanically disclose non-upstream [trust](proofs/docs/trust-base.md).
- Never weaken [gates or disclosures](CONTRIBUTING.md#axioms-and-footnotes). Trace each check, fix the cause or delete dead machinery, and add negative tests.

# Development

Fix failed nightlies before other proof work. Check with `just prove lean --changed`.

Never fork or extend trusted verifiers, specs or ISA foundations (Lean, Aeneas, Charon, Kraken, s2n-bignum) or file [upstream](CONTRIBUTING.md#upstream) feature requests or PRs just to unblock rind.
