# Total hostile-input panic-freedom is machine-checked in Lean

## Goal

Every public hostile-input parser, verification, and decapsulation entry point in `rind` has a Lean-type-checked theorem over Aeneas's translation proving `PanicFree` (`Rind/PanicFree.lean`: `∀ e, f args ≠ Result.fail e`, no Aeneas failure constructor, including `.panic`, `.arrayOutOfBounds`, `.integerOverflow`, `.divisionByZero`, or `.undef`) for every input of its translated parameter types, under only the hypotheses [parsers-and-entries](/quest/m2/tcb/panic-freedom/parsers-and-entries.md) states (outside facts, quote-checked hand models, the invariant the receiver's constructors establish, and `maxInput`), and every translated internal function carrying `#[expect(clippy::indexing_slicing)]` or `#[expect(clippy::arithmetic_side_effects)]` (across all ~710 multi-line attribute sites in `rind/src/`, ~367 in `mid`/`high`) has a Lean-type-checked `PanicFree` theorem (full-domain or over an explicit pinned precondition `Pre` discharged by its translated callers), mechanically enforced by CI so unchecked panic-lint reasons cannot drift or creep in.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ prove total panic-freedom over arbitrary byte slices for public hostile-input parsers and verification/decapsulation entry points, and pair it with an automated CI guard mapping every `#[expect(clippy::indexing_slicing | arithmetic_side_effects)]` in translated modules to a Lean-type-checked panic-freedom theorem (rejected: proving parsers/entry points without mechanically tracking the clippy-expect sites; dropping).

- Always quantify `PanicFree` over all Aeneas `Error` constructors (`∀ e, ... ≠ .fail e`, allowing `.ok` including `Err(...)` values and `.div`), and use Aeneas's `Slice U8` (or the function's exact translated parameter types), never `≠ .fail .panic` alone.
- Parse Rust attributes cleanly (handling multi-line and multi-lint `#[expect(...)]` attributes, never single-line regexes) and stage discharging the ~367 translated `mid`/`high` sites behind an automated baseline ratchet so no new unchecked expect can land while existing sites burn down.
- Non-goal: proving panic-freedom for adapter crates outside `rind` or proving OOM freedom on allocator failure.
