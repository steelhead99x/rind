# [M] Add end-to-end ✓ red-team mutation tests and run axiom-consistency and Sail-Keccak spikes

## Goal

1. Build an automated end-to-end `✓` red-team mutation test suite covering the full pipeline (`admin/hol-axioms`, `admin/prove-bytes`, `admin/apple-bytes`, `admin/lean_dependencies.py`, `admin/ledger`, and `admin/bench-report`) so every planted defect—wrong axiom, swapped arguments, corrupted spec, unreviewed shim, mismatched assembly bytes, unsatisfiable ABI constructor, or stale evidence—is mechanically refused a `✓`.
2. Run two time-boxed throwaway spikes and record measured verdicts in `docs/` (following [docs/hol-light-replay.md](/docs/hol-light-replay.md)):
   - **Axiom-bundle consistency witness**: bundle the axioms of today's `✓` entries into one Lean structure, parameterize theorems over it, and construct one concrete instance (proving the axioms are mutually consistent, and confirming a broken `copyrow`-style bound fails instantiation).
   - **Sail-native aarch64 Keccak**: measure proving `sha3_keccak_f1600` directly in Lean over `ArmPilot` Sail so its HOL Light axiom can be deleted completely.

Non-goals: landing either spike's prototype into production proofs; each spike ends with a measured go/no-go recommendation under `docs/`.

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ add an end-to-end `✓` red-team mutation test suite AND run throwaway spikes for axiom-bundle consistency structures and Sail-native aarch64 Keccak (rejected: skipping red-team tests; skipping the two spikes).

- **End-to-end `✓` red-team mutation suite (`admin/`):**
  - Extend [PR #2494](https://github.com/kixel-ai/rind/pull/2494)'s classifier mutation tests across the entire trust boundary:
    1. Mutate a generated HOL Light Lean axiom (drop a premise, swap two operands, widen a postcondition) → `admin/prove bytes` (`admin/hol-axioms check <statements.json> <out>`) and hash-pinned `HUMAN_REVIEWED_FOUNDATIONS` must both reject; mutate an upstream HOL Light proof or statement snapshot → `admin/prove hol-light` must reject.
    2. Mutate an assembly byte or constant-table relocation (Linux and macOS) → `admin/prove-bytes` / `admin/apple-bytes` must reject.
    3. Mutate a transliterated spec or reached `Core.lean`/dispatch shim definition → transitive hash check must reject `✓`.
    4. Introduce an unreviewed or unsatisfiable `*Linked` constructor → statement-channel classifier and `#check_spec_boundary` must reject.
    5. Age `benchmarks/lean-proofs.json` or inject consecutive scheduled failures → freshness check must flag stale / demote `✓`.
  - Wire the fast offline mutations into `just ci` and any Lean/byte mutations into `prove.yml`.
- **Spike 1 — Axiom-bundle consistency structure (`docs/axiom-consistency-spike.md`):**
  - On a throwaway branch/scratch module (this spike and Spike 2 have no prerequisites and may run independently ahead of the mutation suite if split), replace the six axioms under today's `✓` entries (`aarch64` `curve25519_x25519`, `curve25519_x25519base`, `bignum_eq`, `sha3_keccak_f1600`, `sha3_keccak_f1600_alt`, and `x86_64` `sha3_keccak_f1600`) with fields of one Lean `structure`, parameterize the top-level theorems over an instance, and construct one concrete Lean inhabitant (proving the bundle cannot derive `False`).
  - Test the same pattern against the unfixed `copyrow` axiom from [kixel-ai/rind#2552](https://github.com/kixel-ai/rind/issues/2552) to confirm Lean rejects instantiation.
  - Measure ergonomics, proof churn, build time, and compatibility with `kernel-replay` / `nanoda` / `con-leche`, and write a crisp go/no-go recommendation.
- **Spike 2 — Sail-native aarch64 Keccak (`docs/sail-keccak-spike.md`):**
  - Prototype proving `sha3_keccak_f1600` (or `sha3_keccak_f1600_alt`) directly over `ArmPilot`'s Arm Sail model so `aarch64 sha3` drops its HOL Light axiom entirely.
  - Measure proof LOC, wall-clock replay time, peak RSS, and `bv_decide` certificate count, and write a crisp go/no-go recommendation comparing Sail-native proof vs. keeping locally replayed + human-reviewed HOL Light axioms.

## Role

- advice - red-team threat modeling and go/no-go spike evaluation require judgment

## Hosts

- linux - Lean replays, byte checks, and `ArmPilot` Sail run on Linux (`azure-x64` or `azure-arm`)

## Required

- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - supplies the `#check_spec_boundary` entry/output satisfiability checks exercised by mutation 4
- [Enforce replay freshness on the site and add a separate constant-time badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md) - supplies the stale/demotion freshness logic exercised by mutation 5
