# Ground Rind-authored specs in publicly maintained upstream specs

## Goal

Every spec `admin/lean_foundations.py`'s `SPECS_AWAITING_GROUNDING` lists is proven equal to a publicly maintained upstream spec with named human reviewers and leaves the list, so the rows that depend on it drop footnote `⁴` (vector-tested Rind-authored spec).

## Plan

Rind-authored specs in `SPECS_AWAITING_GROUNDING` do not block `✓`; they add footnote `⁴` (`rind-spec`) beside the `✓` mark until proven equal to a publicly maintained upstream spec (see [proofs/docs/trust-base.md](/proofs/docs/trust-base.md)).

- Ground a spec by preferring verbatim vendored upstream Lean (like `Rind.SymCrypt.*`), or by transliterating pinned publicly maintained upstream definitions with named human reviewers (HACL*'s F*, Vale's, aws-lc-verification's Cryptol, HOL Light's) into Lean and proving the Rind spec equal to it in Lean. Keep the Rind spec as the statement, delete its `SPECS_AWAITING_GROUNDING` entry, and refresh `benchmarks/lean-proofs/` to drop footnote `⁴`.
- A Lean port of an unaudited spec, such as Galois's `cryptol-specs` outside what aws-lc-verification proves, grounds nothing. Where no publicly maintained upstream spec exists, the spec stays in `SPECS_AWAITING_GROUNDING` with footnote `⁴`.
- Thin glue over grounded specs, such as RFC 9001's five-byte masks or X-Wing's combiner, stays in `SPECS_AWAITING_GROUNDING` with footnote `⁴` unless grounded in an upstream spec.

## Hosts

- linux - `admin/prove lean` replays the proofs on Linux
- macos - `admin/prove lean` replays the proofs on aarch64 macOS
