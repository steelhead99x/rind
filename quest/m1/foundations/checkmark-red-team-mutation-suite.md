# [S] Add end-to-end ✓ red-team mutation tests

## Goal

Build an automated end-to-end `✓` red-team mutation test suite covering the full pipeline (`admin/hol-axioms`, `admin/prove-bytes`, `admin/apple-bytes`, `admin/lean_dependencies.py`, `admin/ledger`, and `admin/bench-report`) so every planted defect—wrong axiom, swapped arguments, corrupted spec, unreviewed shim, mismatched assembly bytes, unsatisfiable ABI constructor, or stale evidence—is mechanically refused a `✓`.

Non-goals: running the axiom-consistency and Sail-Keccak spikes (both finished as no-go in [docs/axiom-consistency-spike.md](/docs/axiom-consistency-spike.md) and [docs/sail-keccak-spike.md](/docs/sail-keccak-spike.md)).

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ add an end-to-end `✓` red-team mutation test suite AND run throwaway spikes for axiom-bundle consistency structures and Sail-native aarch64 Keccak (rejected: skipping red-team tests; skipping the two spikes).

- **End-to-end `✓` red-team mutation suite (`admin/`):**
  - Extend [PR #2494](https://github.com/kixel-ai/rind/pull/2494)'s classifier mutation tests across the entire trust boundary:
    1. Mutate a generated HOL Light Lean axiom (drop a premise, swap two operands, widen a postcondition) → `admin/prove bytes` (`admin/hol-axioms check <statements.json> <out>`) must reject; mutate one of Rind's own or forked HOL Light proofs, or its statement snapshot → `admin/prove hol-light` must reject.
    2. Mutate an assembly byte or constant-table relocation (Linux and macOS) → `admin/prove-bytes` / `admin/apple-bytes` must reject.
    3. Mutate a transliterated spec or reached `Core.lean`/dispatch shim definition → transitive hash check must reject `✓`.
    4. Introduce an unreviewed or unsatisfiable `*Linked` constructor → statement-channel classifier and `#check_spec_boundary` must reject.
    5. Age `benchmarks/lean-proofs.json` or inject consecutive scheduled failures → freshness check must flag stale / demote `✓`.
  - Wire the fast offline mutations into `just ci` and any Lean/byte mutations into `prove.yml`.

## Role

- advice - red-team threat modeling requires judgment

## Hosts

- linux - Lean replays and byte checks run on Linux (`azure-x64` or `azure-arm`)
