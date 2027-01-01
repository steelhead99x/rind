# [S] Trim Core/FunsExternal shims and DerLink

## Goal

Every ✓ carries footnote ⁶, since each proof reaches some Lean written by hand for Rust that Aeneas does not translate. Remove or translate the avoidable ones, so that ⁶ marks only proofs over models that matter, and some ✓s need no footnote:

1. The small shims in `Rind.Core.{Basic,Num,Alloc,Fmt,Random}`, `Rind.Hide`, `Rind.FunsExternal`, and `Rind.*.{FunsExternal,TypesExternal}`.
2. `Rind.*.DerLink`, which only converts between two translations of the same Rust types.

Non-goals: duplicating [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md)'s deletion of `*DigestDispatch`, or [der](/quest/m2/tcb/spec-grounding/der.md)'s deletion of `Rind.Der.FunsExternal`.

## Plan

Decided 2026-12-30 (maintainer, `/quest-plan` 24h PR audit): ✅ plan this `[S]` quest to shrink the shims (rejected: leaving shim sprawl untouched). [#3224](https://github.com/kixel-ai/rind/pull/3224) already deleted `Graph.alias()` and the signed table, the quest's other half.

1. **Trim the shims:** list what each ✓'s statement reaches in [the hand models](/admin/lean_foundations.py) with `admin/lean_dependencies.py --reach`. Replace each shim with Aeneas's own model, translated Rust, or an `opaque` where no proof needs its value, and record why any that stay must.
2. **Eliminate `DerLink`:** share the `asn1` and `error` types across Aeneas's extraction groups, so `rind.der.*` and `rind.<target>.*` are one translation.
3. **Validate:** run `admin/test-lean-dependencies`, `admin/ledger check`, `just prove lean --changed`, and `just ci`, and report how many ✓s still carry footnote ⁶, before and after.

## Hosts

- linux - runs Charon/Aeneas extraction, `admin/test-lean-dependencies`, and `just prove lean --changed` on Linux (`azure-x64` or `azure-arm`)

## Related

- [Monomorphic typed digest API and non-consuming fork_finish](/quest/m1/foundations/monomorphic-digest.md) - separately deletes the 17 `*DigestDispatch`/`DigestAlgorithm` shims
- [Rule on the DER schemas rind states over EverParse](/quest/m2/tcb/spec-grounding/der.md) - separately retires `Rind.Der.FunsExternal`
- [Consolidate and shrink the 118k-LOC admin/ verification tooling tree](/quest/m0/scope-diet/prune-admin-tooling.md) - sibling `admin/` and `site/` pruning quest
