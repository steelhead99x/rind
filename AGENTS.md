rind is a fast, formally verified cryptography library for [MoQ](https://github.com/moq-dev/moq), derived from [graviola](https://github.com/ctz/graviola), which it no longer tracks.
This one Rust workspace holds the `rind` library, its `rind-<consumer>` adapter crates, and unpublished support crates such as the `rind-fips` module.
[ARCHITECTURE.md](ARCHITECTURE.md) covers the `low`/`mid`/`high` layering, [PLATFORMS.md](PLATFORMS.md) the CPU requirements, and [CONTRIBUTING.md](CONTRIBUTING.md) how to run the tests.

# Required

- Exactly one backend compiles per target, the portable one where rind has no assembly, and it requires only the CPU features its target enables at compile time.
- Keys, signatures, ciphertexts, and encodings are hostile input: a malformed one is an error, never a panic, and its cost is bounded by design.
  Clippy's panic lints enforce this in `rind` and its adapters except `rind-ring` (tests may panic): rewrite the code so it cannot panic, or state the bound in a targeted `#[expect(lint, reason = "...")]`.
- Secret-dependent code runs in constant time: no branch, memory index, or variable-time instruction depends on a secret, and new secret-handling paths get a ctgrind test (`admin/ctgrind`).
  The one exception is Argon2id's data-dependent addressing (after its first pass's first half), which RFC 9106 and RFC 9807 accept; it declassifies each such index so ctgrind checks the rest.
- Pick the fastest permissively licensed source for each primitive on each backend. Prefer a formally verified one only where it measures as fast at every size; otherwise run the fastest and plan its proof. New arithmetic states where its correctness argument comes from.
- The long-term goal is every path proven in Lean (functional correctness and the assembly's constant time, upstream theorems as axioms). Speed still wins: until then a path keeps whatever proofs it has.
- Test every primitive against Wycheproof where vectors exist, differentially against aws-lc-rs (dev-dependency only), and against a Rust implementation sharing no code with rind's path. Where aws-lc-rs lacks the algorithm, use the latter alone and follow the standard and its LAMPS or IETF profile.
- Give the API one way to do each job. Borrow an aws-lc-rs or ring name only when it is as clear; the migration guide maps theirs to rind's.
- When in doubt about behavior (what to accept, refuse, or wipe), follow aws-lc-rs.
- A key type wipes its whole value on drop, public parts included (FIPS 140-3 zeroises public parameters too; `rind/tests/zeroing.rs` checks every byte). An enum of only such key types, such as `rind::KeyPair`, has no `Drop` of its own, so callers can move keys out.
  Wipe keyed state and private-key-derived heap scratch before freeing, through `low::zeroise` or `low::zeroise_value`. Wipe nothing else (digest contexts, plaintexts, stack temporaries, other scratch, copies inside a call): safe Rust cannot read them, so it costs speed for nothing. Keep a wipe an imported proven routine builds in, since editing it would void the proof.
- `rind-fips` also wipes the SSPs that live only inside a call, by zeroing each service's stack and every heap block it frees.
- Benchmark performance-sensitive changes against aws-lc-rs. A dispatched `bench`, `ctgrind`, or `prove` run names only the targets, jobs, and matrix rows the change reaches in its `benches` or `jobs` input (see `sh/select-jobs.sh`); without one it runs everything.
- When designing or reviewing a third-party adapter, follow the [adapter rules](.claude/rules/adapters.md).

# Development

PRs target `main`.

- **Org tooling**: `kixel-ai/swole` (benchmarks) and `kixel-ai/quest` (third-party upstreams are tracked in [UPSTREAM.md](UPSTREAM.md)).
- **Downstreams**: `moq-dev/moq`, `moq-dev/web-transport`, `moq-dev/kodecs`, and `kixel-ai/kixel.ai` (private) — and transitively `moq-dev/moq.pro` (private) and `moq-dev/studio`.

Agents may post in the kixel-ai, kixelated, and moq-dev orgs; anywhere else, ask the maintainer first, with no standing approval.

Fork or patch upstreams instead of waiting on them ([CONTRIBUTING.md](CONTRIBUTING.md#upstream)); only adapters wait. Report generic bugs upstream, but never file feature requests or pull requests to unblock rind.

Quests: before any work, run `quest context` and follow it, unless this session already holds its rules.
