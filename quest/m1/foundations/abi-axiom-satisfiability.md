# [M] Prove every *Linked ABI constructor satisfiable

## Goal

Empty `exemptions` in `proofs/Rind/CallBoundary.lean`, so that every calling rule names a theorem that its calls are possible and [kixel-ai/rind#2552](https://github.com/kixel-ai/rind/issues/2552) can close. A call with no entry state, or an exit no Rust result matches, makes its rule prove `False`.

Non-goals: migrating remaining VG/assembly families onto closed ABI rules (tracked in [unify-ffi-axioms](/quest/m1/foundations/unify-ffi-axioms.md)) or onto `CallDesc` ([generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)).

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ fix `#2552` and make entry and output satisfiability witnesses mandatory in `#check_spec_boundary` for every `*Linked` constructor (rejected: fixing `copyrow` ad hoc without a structural guard).

`#check_spec_boundary rule using theorem` requires `rind.abi.Possible` of every call: an entry state its run relation describes, and a result for every exit within the frame. Without a theorem the rule needs a line in `exemptions`, and `admin/prove lean --changed` refuses a line or call the base lacks. Of the 120 constructors, 68 have theirs. The 52 others were audited on paper and none admits an impossible call.

- **20 families are exempt, with 52 constructors.** 43 belong to families that [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md) moves, and 9 to x86_64's VG families in `Generated/VgLinked.lean` that [unify-ffi-axioms](/quest/m1/foundations/unify-ffi-axioms.md) moves. The PR that moves a family names its theorem after `using` and deletes its line. For one described by a `CallDesc` that is one line for all its constructors, as in x86_64's `mldsa_possible` and `keccak_possible` and, on Arm's Sail model, aarch64's `aes_possible` and `mldsa_possible`.
- **A family needs one run relation.** The generated tables range over any, so a family leaving them fixes its own. A relation new to its target also needs a `rind.abi.Represents` instance saying which entry states it describes. On Arm's Sail model those are the states of a machine at the loaded code: `Aarch64/CallBoundary.lean` has `SailRun`, `SailBlock`, `CallsRun` and `VgRun`, and `Mont.SailRun` and `MachineRun` have none yet.
- **Do not write the 52 by hand.** A family that never moves needs its witnesses written out, at roughly 50 to 200 lines for each constructor, as aarch64's `mixadd` has in `MixWitness.lean`. Its `sha1` already has its entry half in `Sha1Witness.lean`.
- Run `admin/prove lean --changed` and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Closes

- [#2552](https://github.com/kixel-ai/rind/issues/2552)

## Related

- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - new `*Linked` families inherit the `#check_spec_boundary` satisfiability check
- [Add end-to-end ✓ red-team mutation tests and run axiom-consistency and Sail-Keccak spikes](/quest/m1/foundations/checkmark-red-team-and-spikes.md) - spikes bundling axioms into a single consistency structure
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - proves entry and output satisfiability once for every described call, which supplies most of the witnesses
