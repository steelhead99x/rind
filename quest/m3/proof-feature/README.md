# Proof-only feature

## Goal

Add a `proof` Cargo feature to `rind` that restricts compilation and dispatch strictly to foundation-proven (`✓`) implementations, excludes unproven APIs at compile time via `#[cfg(not(feature = "proof"))]`, benchmarks both modes side-by-side if they diverge, and prepares `rind` and its adapters for the `default = ["proof", ...]` cutover in [proof-default-cutover](/quest/m3/proof-default-cutover.md) once TLS 1.3 and post-quantum fallbacks are foundation-proven.

Non-goals: shipping new unproven fast paths behind `#[cfg(not(feature = "proof"))]` (`fast-unproven-splits.md` was dropped on 2026-12-22), keeping `proof` permanently opt-in, silently falling back to non-foundation code when `proof` is enabled, adding an `unproven` escape hatch that lets unproven algorithms sneak into a `proof` build via Cargo unification, or redefining which upstream projects qualify as foundations (settled in [signed foundations](/CONTRIBUTING.md#signed-foundations)).

## Plan

- ✅ Decided 2026-12-22 (maintainer, `/quest-plan` verification-first backlog audit): move this parked epic from `m1` to `m3` right ahead of [proof-default-cutover](/quest/m3/proof-default-cutover.md) and drop `fast-unproven-splits.md` so no unproven `!proof` fast-path splits are planned (rejected: keeping in `m1`; keeping `fast-unproven-splits.md`).
- ✅ Decided 2026-12-17 (maintainer, [#2167](https://github.com/kixel-ai/rind/pull/2167#issuecomment-7832043228)): park the `proof` feature and close [#2167](https://github.com/kixel-ai/rind/pull/2167) unmerged. As it stood, it would export only SHA-3, on aarch64 and portable targets, while adding upkeep on four backends and a public Cargo feature that becomes semver once released. Its purpose, proof builds choosing slower proven code over fast unproven code, needs `admin/prove` to translate the proof build first, and the ✓/? marks are already public on `/rigor#foundations` and in `benchmarks/verified.toml`. Resume per `## Waiting`.
  - ✅ Confirmed for the resume: the export-only design, where `proof` narrows the public API in `rind/src/lib.rs` and compiles every file unchanged. Gating fast paths in `rind/src/low/` makes the proof build diverge, so it waits for that build's translation and is replanned then.
  - Closed PR [#2167](https://github.com/kixel-ai/rind/pull/2167) holds the prior reference work (feature plumbing, `lib.rs` export gates, `admin/audit` checks, and CI tasks). Its `sha3_family_finish_reset` theorem and SHA-3 crosscheck landed separately in [#2211](https://github.com/kixel-ai/rind/pull/2211).
- Enabling `proof` anywhere in a dependency graph unifies `rind/proof` ON across the build, deliberately failing compilation if another crate in the same binary (such as `rind-str0m` or `rind-ring`) calls an unproven algorithm — that compile failure is the intended safeguard, and the fix for needed algorithms is a foundation-`✓` fallback (Aeneas-proven portable Rust or an audited slow upstream such as HACL\*/`libcrux`).
- [feature-and-gates](/quest/m3/proof-feature/feature-and-gates.md) adds the `proof` policy to `AGENTS.md`, including the rule that an algorithm is exposed under `feature = "proof"` on a target only when every reachable runtime CPU tier on that target runs a foundation-`✓` implementation (publicly maintained upstream foundations with named human reviewers, local upstream HOL Light replays, and transitive hash-pinned `HUMAN_REVIEWED_FOUNDATIONS` sign-off for all reached non-upstream declarations).

## Waiting

- Rind proofs: resume once a TLS 1.3 cipher suite (its AEAD and hash) is ✓ on a tier-1 target such as x86_64 or aarch64 Linux, and `admin/prove` translates the `proof` build ([maintainer decision](https://github.com/kixel-ai/rind/pull/2167#issuecomment-7832043228)). Check that `benchmarks/verified.toml` has `full` entries for `aes128-gcm`, `aes256-gcm` or `chacha20-poly1305`, plus that suite's hash, covering every reachable CPU tier of such a target, and that `admin/prove` has a leg translating `rind` with `feature = "proof"` enabled, as it translates the Portable and Mcu builds through `RUSTFLAGS` cfgs. Every algorithm being proven is not the condition: `AGENTS.md` still allows maintainer-approved ≥20% exceptions.

## Related

- [Minimize and quarantine Rind's proof foundations](/quest/m1/foundations/README.md) - grounds VG/RindIsa on `AeneasVerif/kraken`, `sail-arm`, and `microsoft/SymCrypt` so fast paths promote into `proof` (`✓`) without slow fallbacks
- [Flip proof into default features for rind and adapters](/quest/m3/proof-default-cutover.md) - promotes `proof` to a default feature once TLS 1.3 + PQ foundation fallbacks land
- [Prune vendored VG proofs to owned high-win routines](/quest/m0/proof-speed/prune-vg-proofs.md) - coordinates which VG routines stay behind `not(feature = "proof")`
- [Extract rind/src/low into a workspace crate rind-low](/quest/m4/extract-rind-low.md) - forward `proof` to `rind-low/proof` if `rind-low` lands first
