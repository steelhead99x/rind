# Imported theorems' axioms are generated, not hand-restated

## Goal

`admin/prove` fails when an axiom in `proofs/Rind/<Arch>/` that restates a theorem from another proof, other than VG's and BAIF's, says more than that theorem at its pinned revision. Each such axiom is generated from the theorem's own statement, and the statement a proof uses is a Lean theorem derived from the generated axiom. Only the generator, its vocabulary table, and its list of dropped machine preconditions are trusted in place of about 190 hand restatements. Vale's, SAW's, and NSym's 7 axioms are quoted and pinned instead. Out of scope: re-proving established upstream theorems in Lean ([the m4 rules](/quest/m4/verified/README.md#rules) settle that), VG's proofs and axioms ([the binding checks](/admin/vg-binding) check the current imports, and [vg-proofs](/quest/m4/verified/vg-proofs/README.md) vendors and checks VG's proofs and bridges its axioms directly), BAIF's 12 `curve25519-dalek` axioms ([baif-dalek-proofs](/quest/m5/verified-armv7/baif-dalek-proofs.md) vendors and checks BAIF's proofs directly), and porting rind's HOL Light proofs to Lean ([m5](/quest/m5/verified/hol-light-to-lean.md)).

## Plan

Why (maintainer, 2026-12-04, /quest-plan): today each axiom is hand-written Lean whose docstring links its theorem, and only review keeps a restatement from saying more than the theorem. `admin/vg-binding` checks VG's citations, but nothing checks the others: s2n-bignum's 141, mlkem-native's and s2n-bignum's ML-KEM and ML-DSA routines' 17, rind's own HOL Light proofs' ~27, rind's Lean assembly proofs' 5, Vale's 5, aws-lc-verification's SAW 1, and NSym's 1. (VG's 58 axioms and BAIF's 12 dalek axioms are replaced by vendored, checked proofs under `vg-proofs` and `baif-dalek-proofs`.) One over-strong restatement makes every theorem resting on it unsound, and no tool would catch it.

- Depth: ✅ generate each axiom from the theorem's statement and prove the hand-written statement from it (rejected: quote each theorem's statement and check the quote against the pinned source, which still leaves the Lean side to review; check only that the citation names the routine's theorem, as `admin/vg-binding` does, which misses an over-strong statement). Why: the reshaping a restatement does becomes a Lean proof. That includes reading machine state as the wrapper's arrays (`bignum_from_memory (res,4) s` as `wordsNat r.val`), discharging preconditions safe Rust guarantees, and stating results with rind's predicates such as `p256Represents`, and what is trusted becomes one generator rather than each of ~190 statements.
- Sources: ✅ generate from HOL Light and Lean, and quote and pin the rest, Vale's, SAW's, and NSym's (rejected: HOL Light only, which leaves the Lean-to-Lean seams to review even though Lean reads those statements directly; every source, which writes F*, SAW, and NSym parsers for 7 axioms). The maintainer's pick named Vale and NSym; the review of this plan found the SAW axiom (`X86_64/AwsLc`'s `compress_avx_spec`), which takes the same treatment.
- Milestone: m4, beside the other work on [the epic](/quest/m4/verified/README.md)'s goal of the smallest trust base.
- The composition rule still holds: one axiom per routine, about its opaque Rust wrapper. What changes is who writes the axiom.

The epic's own work, once every child lands:

- Amend [the composition rule](/quest/m4/verified/README.md#composition-rule): the axiom is generated, the hand-written statement is a theorem proven from it, and its trust line names the generator, the vocabulary table, and the dropped-precondition list rather than each restatement.
- Make `admin/ledger` fail on an `axiom` outside the generated files (`Rind/<Arch>/Generated/`), the quoted Vale, SAW, and NSym axioms (each named by declaration rather than by file), and any interim `Vg*.lean` or `Armv7/Dalek.lean` files only while [vg-proofs/bridge-from-checked](/quest/m4/verified/vg-proofs/bridge-from-checked.md) or [baif-dalek-proofs](/quest/m5/verified-armv7/baif-dalek-proofs.md) has not yet landed. Once each of those quests lands, its exemption expires and `admin/ledger` must reject hand-written axioms there too, so this finalizer must not re-open a blanket `Vg*.lean` or `Armv7/Dalek.lean` exemption if it lands after them. Each child keeps the ledger passing as it lands by moving its files' groups and `Axioms.lean` pins; only this final rule waits for the end.
- Update [`proofs/README.md`](/proofs/README.md#tcb--axiom-ledger)'s ledger and trust base, and `admin/ledger`'s "Checked" column, to say what each group's check is now.

## Related

- [rind's HOL Light proofs are ported to Lean](/quest/m5/verified/hol-light-to-lean.md) - moves rind's own HOL Light axioms to this epic's Lean generator when it ports them
- [No pinned theorem rests on hypotheses that cannot hold together](/quest/m4/verified/hypothesis-witnesses.md) - checks that the generated axioms' hypotheses can hold together
- [pyca/verified-garbage's proofs are vendored and checked by rind](/quest/m4/verified/vg-proofs/README.md) - vendors VG's Lean proofs and replaces VG's hand-restated axioms with direct theorems and generated FFI bridges
- [BAIF's curve25519-dalek Lean proofs are vendored and checked](/quest/m5/verified-armv7/baif-dalek-proofs.md) - vendors and checks BAIF's `curve25519-dalek` Lean proofs on cold tiers
