# [M] Automated attribute-parsing guard checks translated clippy panic-expects against Lean PanicFree statements

## Goal

`admin/ledger` (and `admin/prove`) parses Rust attributes across `rind/src/` (handling multi-line and multi-lint `#[expect(...)]` attributes covering all ~710 `indexing_slicing` and `arithmetic_side_effects` sites, ~367 in `mid`/`high`), maps every covered site to a manifest entry whose Lean theorem is type-checked by Lean against either the `PanicFree` statement shape [parsers-and-entries](/quest/m2/tcb/panic-freedom/parsers-and-entries.md) states (including the verification statics of [kixel-ai/rind#2177](https://github.com/kixel-ai/rind/pull/2177)) or a pinned caller-enforced precondition `Pre` (for internal helpers, checked by Lean at each caller), and fails CI whenever any new unchecked panic-lint `expect` is added to a translated module (ratcheting an explicit baseline allowlist for yet-undischarged translated sites and untranslated `low/` wrappers).

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ add an automated CI guard mapping translated `#[expect(clippy::indexing_slicing | arithmetic_side_effects)]` sites to Lean panic-freedom theorems so unchecked bounds arguments cannot silently drift (rejected: proving parsers/entry points without mechanically tracking the clippy-expect sites; dropping).

- **Real attribute parsing (never single-line grep):** Roughly 90% of the ~710 `indexing_slicing` / `arithmetic_side_effects` expect attributes across 154 files in `rind/src/` are multi-line or multi-lint (`#[expect(clippy::arithmetic_side_effects, clippy::indexing_slicing, reason = "...")]`), including `mid/mlkem.rs` (~47), `mid/mldsa.rs` (~36), `mid/slhdsa.rs` (~25), `mid/argon2.rs`, and `mid/half_size.rs`. Parse attributes with a proper Rust attribute parser (for example a small `syn`-based tool under `admin/` or a multi-line token-aware parser tested against multi-line and nested fixtures) so zero expect sites can be skipped.
- **Lean statement type-checking (public full-domain vs. internal-helper preconditions):** Generate or check a Lean verification file (`proofs/Rind/<Arch>/PanicGuard.lean`) that type-checks every manifest entry against its expected statement (with zero extra non-pinned axioms):
  1. **Public entry points** (from `parsers-and-entries` and the verification statics): must state `PanicFree (<translated_fn> args)` for every input of its translated parameter types, under only the hypotheses admitted by `parsers-and-entries` (outside facts, minimal quote-checked dispatch shims hash-pinned in `HUMAN_REVIEWED_FOUNDATIONS` when reached by `✓`, the invariant the receiver's constructors establish, and `maxInput`), with a verifier reachable only through its key's constructor stated within that constructor's post. The manifest pins each theorem's full statement, so one weakened to valid inputs fails the check even if its name and axioms stay unchanged.
  2. **Internal helpers** (such as `mid::mlkem::decompress_vector`, whose bounds depend on caller-enforced slice lengths): each manifest entry pins an explicit precondition `Pre` checked by Lean in `∀ args, Pre args → ∀ e, <translated_fn> args ≠ .fail e`, paired with a Lean proof that every translated caller of that helper establishes `Pre` (or, for helpers whose caller is not yet proven, an explicit pinned caller-obligation entry reviewed on any diff).
- **Baseline ratchet:** Record every site already covered by `parsers-and-entries` or the verification statics in the theorem manifest, put untranslated `low/` assembly/intrinsic wrappers in an audited `low/` allowlist, and place remaining undischarged translated `mid`/`high` sites in a shrinking baseline file (failing CI on any added or stale entry) for `/quest/m2/tcb/panic-freedom/discharge-expects.md` to burn down to zero.

## Required

- [Public hostile-input parsers and verification/decapsulation entry points are proven panic-free in Lean](/quest/m2/tcb/panic-freedom/parsers-and-entries.md) - covers public hostile-input entry points except the verification statics, whose theorems landed in [kixel-ai/rind#2177](https://github.com/kixel-ai/rind/pull/2177)

## Related

- [Enforce replay freshness on the site and add a separate constant-time badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md) - defines Rind's `✓` as functional correctness + Rust panic-freedom
