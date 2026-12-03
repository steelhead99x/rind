# [XS] admin/prove dalek fails closed on what it cannot follow

## Goal

`admin/prove dalek` and `admin/dalek-closure` fail closed rather than silently passing when BAIF's translation contains a multi-config suffix that includes armv7, an unresolved `Curve25519Dalek` reference, or an unreviewed change to the applied `translation-patches/*.patch` set.

## Plan

Found by the re-review of [kixel-ai/rind#1087](https://github.com/kixel-ai/rind/pull/1087) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309).

Decided 2026-12-01 (maintainer, `/quest-import`): ✅ pin the exact set and SHA-256 hashes of applied `translation-patches/*.patch` in `admin/prove` alongside `dalek_copied`, failing closed on any new or modified patch until reviewed (rejected: heuristically parsing added Rust lines in each patch to infer copied function names).

- `admin/dalek-closure`:
  - Check against BAIF's translation whether Aeneas ever writes a definition suffixed with multiple configurations; fix `follow` so a name is skipped only when it holds another configuration's suffix and NOT `config`'s (`not (any(o in name for o in others) and config not in name)`).
  - Instead of ignoring every unresolved `NAME` token, fail closed on unresolved names in the `Curve25519Dalek` namespace (including qualified `Curve25519Dalek.*` references) while continuing to ignore Aeneas/Lean standard-library names.
- `admin/prove`:
  - Pin the exact filename list and SHA-256 hashes of the `translation-patches/*.patch` files applied during `admin/prove dalek` alongside `dalek_copied`, so adding a root or bumping BAIF's revision with a new/modified inlining patch fails loudly until `dalek_copied` is audited and updated.
- Add unit/smoke checks verifying each of the three fail-closed paths triggers a non-zero exit.

## Closes

- [#1373](https://github.com/kixel-ai/rind/issues/1373)
