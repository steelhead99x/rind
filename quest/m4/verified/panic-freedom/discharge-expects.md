# [L] Discharge every remaining translated clippy panic-expect baseline entry in mid and high

## Goal

Every remaining translated `#[expect(clippy::indexing_slicing)]` and `#[expect(clippy::arithmetic_side_effects)]` site in `rind/src/mid/` and `rind/src/high/` (roughly 367 sites across `mid`/`high` not already discharged by public parser/entry-point theorems) is either rewritten without the `expect` or backed by a Lean-type-checked `PanicFree` theorem registered in the `expect-guard` manifest, emptying the translated baseline allowlist and leaving only audited untranslated `low/` wrappers allowlisted.

## Plan

Split from `/quest/m4/verified/panic-freedom/expect-guard.md` after multi-line attribute auditing showed ~367 `indexing_slicing` / `arithmetic_side_effects` sites in `mid`/`high` (~710 across all of `rind/src/`, including `mid/mlkem.rs`, `mid/mldsa.rs`, `mid/slhdsa.rs`, `mid/p256.rs`/`p384.rs`/`p521.rs`, `mid/argon2.rs`, and `mid/half_size.rs`), too large to bundle with building the guard itself in one `[M]` PR.

- **Prefer simplification where free:** Where a slice/index bound in `mid`/`high` can be eliminated cleanly (without hurting speed or Aeneas translatability), delete the `#[expect(...)]` instead of proving it.
- **Prove remaining internal helpers:** For every translated internal helper that keeps its `#[expect(...)]` for speed or Aeneas loop structure, prove its `PanicFree` theorem (`∀ args, ∀ e, f args ≠ .fail e` over the full domain, or `∀ args, Pre args → ∀ e, f args ≠ .fail e` with a pinned precondition `Pre` plus Lean proofs that its translated callers establish `Pre`), register it in `PanicGuard.lean`, and clear all pinned caller-obligation entries until the translated `mid`/`high` baseline list is empty.
- **Docs:** Update `AUDIT.md` and `proofs/README.md` once the translated baseline reaches zero to document that every panic-lint `expect` in translated `mid`/`high` code is machine-checked in Lean.

## Required

- [Automated attribute-parsing guard checks translated clippy panic-expects against Lean PanicFree statements](/quest/m4/verified/panic-freedom/expect-guard.md) - provides the attribute parser, Lean type-checker, and baseline ratchet
