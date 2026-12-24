# [M] Record second-source matches and the rule for the ?² badge

## Goal

CONTRIBUTING.md says what an operation needs to show `?²`. A checked-in x86_64 inventory lists every instruction form Rind's proven programs run and whether each was tested on a real CPU or only under Intel SDE. The axiom ledger lists each match between Rind's models and a second source, starting with the pilot's four instructions in `proofs/Rind/X86_64/RattleMatch.lean`.

Non-goals: the `?²` check, glyph and legend, which [wait for a candidate row](/quest/m4/second-source-badge.md), and any change to a proof mark, the published page or `AGENTS.md`.

## Plan

Decided 2026-12-21 ([maintainer](https://github.com/kixel-ai/rind/pull/2516#issuecomment-7938563274)): ✅ badge the operation `?²` once every unaudited part has a second source (rejected: `²` on the assumption alone; a fourth mark `2` or `A`). ✅ Require agreement plus tests on real hardware, with forms no test CPU supports run on Intel's emulator and labelled so (rejected: agreement alone, since two LLMs reading one manual can make the same mistake).

Decided 2026-12-21 ([maintainer](https://github.com/kixel-ai/rind/pull/2516#issuecomment-7939679095)): ✅ land the rule, the inventory and the ledger record now, and build the check, glyph and legend when a row is close (rejected: building it all up front).

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ move from `m1/foundations` to `m4` beside [second-source-badge](/quest/m4/second-source-badge.md) so `m1` stays focused on hardening and signing off `✓` first (rejected: keeping in `m1`; dropping `?²` entirely).

**The rule**, added to CONTRIBUTING.md's "Benchmark proof marks". `?²` is still a ?, and counts as one in every share. An operation on any architecture earns it with:

- **Two proofs of the same claim.** The second states what the first states about the operation, proven for every input over the second source. Where a specification is unaudited, each proof uses its own, and a third theorem proves the two definitions equal.
- **Every unaudited part replaced**: specifications, instruction and memory models, call axioms and Rust models. The two proofs share only publicly maintained upstream foundations with named human reviewers and transitive-hash-pinned CODEOWNERS-reviewed non-upstream declarations (`HUMAN_REVIEWED_FOUNDATIONS`), which need no second source.
- **An independent source.** An importer copies it unchanged from a pinned commit of another project, and neither source derives from the other. A Rind-written adaptation, such as the pilot's two lines, is evidence for the ledger but not a second source.
- **Tests.** Every instruction form the operation runs passes Rind's cosimulation on a real CPU, or under Intel SDE where no test CPU has it, and is labelled so. Specifications pass published vectors, Rust models the tests against the compiled Rust or CPU, and call axioms `sh/abi-check.sh`.
- **Composites** (`needs`) take their weakest part's mark, ordered ✓, `?²`, ?, ◐ (functional correctness + Rust panic-freedom; constant time is tracked in its own badge/column per [replay-freshness-and-ct-badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md)).

Say there that no row has the badge and that `admin/bench-report` can't grant it yet, so nobody writes it by hand.

**The inventory.** `admin/prove vg` writes and compares an x86_64 list, as `Cosim/aarch64-inventory.txt` is for aarch64: each program's instruction forms, and whether each ran on the CPU or under SDE. Every host checks the list of forms, and one that lacks a feature still passes under SDE. Only the command that updates the inventory records CPU or SDE, and it refuses to turn a CPU row into an SDE one.

**The ledger record.** `SECOND_SOURCES` in `admin/lean_foundations.py` names each source's importer, its limits, and its matches, each with its theorem, its forms and whether the definition was copied or adapted. `admin/ledger` renders `proofs/ledger/second-sources.md` from it, with where each form was tested. `check` refuses a match whose theorem is gone or whose forms the inventory lacks, and tests cover both refusals. The page says a match is evidence, not a badge. It may name Rattle; the site may not (`AGENTS.md`).

## Hosts

- linux - x86_64 with AVX512-IFMA and VAES, to record the inventory

## Related

- [#2482](https://github.com/kixel-ai/rind/issues/2482) - stays open for the badge
- [Badge an unaudited operation ?² when two sources prove it](/quest/m4/second-source-badge.md) - enforces and shows this rule
