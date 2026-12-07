# [M] Axioms restating Lean theorems are generated from them

## Goal

Each axiom that restates one of rind's own Lean assembly proofs is generated from that theorem's statement in the same Lean environment, and the hand-written statement is proven from it under the same name. `admin/prove` fails when a generated axiom differs from what its theorem states. That covers:

- rind's own Lean proofs of its assembly: `Aarch64/Sha256Hw`, `Aarch64/ChaCha20Poly1305`'s `seal_aws_lc_spec` and `open_aws_lc_spec`, and `X86_64/RsaMont`'s `bn_mul4x_mont`, `bn_mulx4x_mont`, `bn_sqrx8x_mont`, and `bn_sqr8x_mont`.

(BAIF's twelve `Armv7/Dalek` axioms were moved on 2026-12-04 to [baif-dalek-proofs](/quest/m5/verified-armv7/baif-dalek-proofs.md), which vendors and checks BAIF's proofs directly so Dalek has one owner; VG's axioms are owned by [vg-proofs/bridge-from-checked](/quest/m4/verified/vg-proofs/bridge-from-checked.md).)

## Plan

- **rind's own Lean assembly proofs.**
  - The theorem about the program lives in the same Lean environment. A Lean metaprogram reads its type and emits the axiom about the wrapper, under [the HOL Light generator's](/quest/m4/verified/axiom-generation/generator.md) rules: the program's memory reads become the wrapper's arguments, its result becomes the wrapper's result, and the frame is checked before it drops.
  - The trusted bridge narrows to "this wrapper runs that program", which `admin/prove lean`'s byte check already backs.
- Generated axioms go in `Rind/<Arch>/Generated/` beside the HOL Light ones, are checked the same way, and move their `Axioms.lean` pins and `admin/ledger` groups with them.
- This quest needs nothing from the HOL Light generator, so it can land first. If it does, it owns the `Generated/` layout and the generator follows it.

## Related

- [Bridge VG claims directly from checked vendored theorems](/quest/m4/verified/vg-proofs/bridge-from-checked.md) - reuses the `Generated/` layout and Lean-to-wrapper bridge metaprogram for vendored VG proofs
- [BAIF's curve25519-dalek Lean proofs are vendored and checked](/quest/m5/verified-armv7/baif-dalek-proofs.md) - sole owner of BAIF's twelve `Armv7/Dalek` contracts
