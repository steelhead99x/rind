# rind's fork of elliptic-curve

This directory is rind's fork of Beneficial AI Foundation's
[elliptic-curve](https://github.com/Beneficial-AI-Foundation/elliptic-curve),
the Lean library BAIF's curve25519-dalek specs, which `proofs/curve25519-dalek`
vendors, state X25519 and edwards25519 over. `proofs/lakefile.toml` takes it by
path, since Lake cannot patch a Git dependency, and builds it against the
Mathlib Aeneas pins, which is newer than the one upstream builds with.

Upstream's own `lean-toolchain`, `lakefile`, and `CONTRIBUTING.md` still name
its older Lean and Mathlib; build and check the fork from `proofs/`, with
rind's.

Base: `4015c7cfab714640e77500bdbde6e64face3fbaa`

Every file here is upstream's at that commit, the revision BAIF's fork pins at
`admin/import-dalek`'s REV, unchanged, except this one and those listed under
"Changed files", so each change can be offered upstream. `admin/prove dalek`
checks both: that the tree is that, and that BAIF's fork pins this base.

## Moving the base

The fork holds upstream's whole tree, so moving the base is a merge: apply
upstream's changes from the base to the new commit, which
`admin/upstream elliptic-curve <commit>` checks out into
`.tmp/upstream/elliptic-curve@<commit>`, resolve them against each change
below, delete a change upstream has made, and set the base above. Once
upstream builds on rind's Mathlib with no change, delete the fork and take
upstream by Git again.

## Changed files

Each bullet names one file.

- `EllipticCurve/Weierstrass/Generic.lean`: reads a polynomial's coefficients
  as `p.coeff n`. Mathlib v4.36 made `Polynomial` an `AddMonoidAlgebra`, whose
  `coeff` is `AddMonoidAlgebra.coeff`, so `open Polynomial` no longer brings a
  bare `coeff` into scope.
- `EllipticCurve/Weierstrass/Iso.lean`: the same, at its three uses.
