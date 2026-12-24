# [M] Badge an unaudited operation ?² when two sources prove it

## Goal

The first operation whose unaudited parts all have an independent, tested second source shows `?²`, and the tools refuse the badge to any that doesn't qualify.

✓, ? and ◐ keep their meanings: `?²` is still a ?, and `AGENTS.md` doesn't change.

Non-goals: labelling single assumptions on the coverage page, importing another machine model, and writing the second proof.

## Plan

Decided 2026-12-21 (maintainer): ✅ [badge the operation](https://github.com/kixel-ai/rind/pull/2516#issuecomment-7938563274) once every unaudited part has a second source that agrees and is tested. ✅ [Build the check, glyph and legend when a row is close](https://github.com/kixel-ai/rind/pull/2516#issuecomment-7939679095) (rejected: building them up front). The rule itself is in CONTRIBUTING.md's "Benchmark proof marks", written by the quest under `## Required`.

**How a match ties to an entry's blockers.** The dependency graph sees a whole step function, not one instruction, so it can't subtract matched instructions from a blocker, and splitting the step function wouldn't help: it would still reach every arm. Ask it about the second proof instead. That proof never reaches Rind's step function, so its own blockers show whether anything was left unreplaced. The per-instruction matches are how such a proof gets built.

- `benchmarks/verified.toml`: a rind entry with `status = "assumed"` may add `second = [theorems]`, explained in the file's comment. There is no new status.
- `admin/lean_foundations.py`: each source in `SECOND_SOURCES` also lists its modules, its tests, and each unaudited specification it replaces as a pair, Rind's definition and the source's, with the theorem that proves them equal. That theorem belongs to neither `theorems` nor `second`, and may be blocked only by that pair and other listed pairs.
- `admin/lean_dependencies.py`: replays `second` theorems as roots like any other and records their blockers and assumptions the same way. It also records which of the entry's theorems each one restates, by comparing the conclusions `admin/kernel-replay.lean` already emits after swapping each listed pair's source definition for Rind's, and which inventory programs it reaches.
- `admin/bench-report`: accepts `second` only if its theorems have no open assumption among themselves, every blocker they have is a registered second-source module, no blocker of `theorems` is one, every theorem that isn't there just to discharge an assumption is restated, and every program reached is tested. Otherwise it fails, as it does for a false ✓.
- Tests cover each refusal: a shared unaudited definition, an unreplaced call axiom, a weaker second claim, an untested form, an equality theorem with another blocker, and a composite with a plain ? part. Others accept two complete entries, one with an audited specification and one with a listed pair.

**What a reader sees.** The cell changes from `? 7` to `?² 7`, and:

- Legend, which already lists only marks the grid uses (with Rind's `✓` covering functional correctness + Rust panic-freedom and constant time in its own column per [replay-freshness-and-ct-badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md)): "**?² 7**: the seventh proof covers it here and is still unaudited, but each unaudited part has a second, separately written source, and both prove the same result."
- Under Proofs: "?² `x25519-ecdh`, on x86_64 with AVX-512 IFMA. Not a ✓: its sources are unaudited. A second source proves the same result, and every instruction passes tests on a real CPU." Where it applies, the last part reads "every instruction passes tests on a real CPU, except `VPMADD52LUQ` in its AVX-IFMA form, tested only on Intel's emulator."

The site names no LLM-generated project (`AGENTS.md`) and links the ledger, which does. `docs/benchmarks.md`'s tables show the same glyph.

**Shares.** `?²` counts as ? everywhere: the ✓ share, the summary's columns, "What blocks a ✓" and the README's comparison don't move. The unaudited line adds "of which N have a second source".

**The likeliest first row** is `x25519-ecdh` on x86_64 with AVX-512 IFMA, since Kraken lacks IFMA and could otherwise take it to ✓. On [#2494](https://github.com/kixel-ai/rind/pull/2494)'s evidence it still needs all of these:

- **A closed generic call rule.** The axiom `vg_x25519_exchange_ffi` states the routine's result outright, which hides the instructions behind it. [Closed call rules](/quest/m1/foundations/unify-ffi-axioms.md) and the generic `CallDesc` descriptor ([generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)) replace it.
- **Maintainer review of that rule.** Rind wrote it, and would write the one for a second machine too, so neither has a second source. Transitive-closure hash-pinned CODEOWNERS sign-off in `HUMAN_REVIEWED_FOUNDATIONS` ([maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md)) brings it under the reviewed trust base (distinct from publicly maintained upstream foundations with named human reviewers).
- **A grounded specification.** Rind's X25519 specification is already proven equal to the transliterated upstream one, so state the claim over it rather than the unaudited X25519 and Ed25519 specifications the row reaches today.
- **A second machine.** An unchanged copy of another project's memory and calling-convention model, and of every instruction the routine runs, not just the two IFMA ones the pilot matches. No quest plans that import yet.
- **The second proof**, over that machine. No quest plans it yet either, and this one only checks and shows it.

Other rows may also need their Rust hand models [thinned](/quest/m1/foundations/thin-rust-hand-models.md) or [moved to assembly](/quest/m1/foundations/simd-to-asm/README.md), since a translation names one model and a second proof can't swap it. Because Rind's `✓` and `?`/`?²` marks cover functional correctness + Rust panic-freedom while constant time has its own badge/column ([replay-freshness-and-ct-badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md)), any separate constant-time proof claim needs its own timing source (as Rattle says nothing of timing).

## Waiting

- Rind proofs: start once a first candidate row's second proof is in review or landed, and nothing else it needs is missing. For `x25519-ecdh` with AVX-512 IFMA, check that `grep -c vg_x25519_exchange_ffi proofs/allowed-axioms.jsonl` prints 0, `HUMAN_REVIEWED_FOUNDATIONS` lists the call rule that replaced it, the entry's blockers in `benchmarks/lean-proofs.json` name no `VerifiedGarbage.Spec` module, and `proofs/ledger/second-sources.md` lists an unchanged copy covering the memory model and every form `proofs/verified-garbage/Cosim/`'s x86_64 inventory gives that routine. Then link the pull request holding the proof. Another row clears this if it meets the same conditions first. None did on 2026-12-21.

## Required

- [Record second-source matches and the rule for the ?² badge](/quest/m4/second-source-evidence.md) - the rule, inventory and registry this enforces

## Closes

- [#2482](https://github.com/kixel-ai/rind/issues/2482)

## Related

- [Ground Lean's x86_64 ISA semantics against Kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - the route to ✓, which a badge doesn't replace
