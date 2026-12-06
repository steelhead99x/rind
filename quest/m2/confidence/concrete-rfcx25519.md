# [S] rfcx25519 is a concrete, spec-tested RFC 7748 definition

## Goal

`rind.spec.rfcx25519` in `proofs/Rind/Spec.lean` is a concrete RFC 7748 X25519 definition (not an `opaque` uninterpreted constant), proven equal to the vendored VG and BAIF RFC 7748 specs, and tested directly by `admin/spec-tests` against RFC 7748, Wycheproof, and ACVP vectors (including edge cases such as `u >= p` after top-bit masking and small-order points) without `Rind/SpecTest/Upstream.lean`'s stand-in. Every X25519 theorem across `x86_64`, `aarch64`, and `armv7` then states a concrete, executable RFC 7748 function, with the HOL-to-Lean definition equivalence recorded explicitly in `proofs/README.md`'s trust base.

## Plan

Decided 2026-12-04 (maintainer, `/quest-plan`): ✅ replace `opaque rfcx25519` with a concrete, spec-tested RFC 7748 definition, placed in `quest/m2/confidence/` (rejected: keeping `rfcx25519` opaque; placing in `m4/verified`). Why: today `Rind/Spec.lean:48` declares `opaque rfcx25519 : Nat -> Nat -> Nat`, so `admin/spec-tests` cannot test `rfcx25519` itself and substitutes `Rind/SpecTest/Upstream.lean`'s copy, leaving a critique that s2n-bignum's X25519 theorems only prove equality to an uninterpreted constant.

- **Reuse an existing concrete ladder (no third copy):** Promote `rind.spec.upstream.x25519` (`proofs/Rind/SpecTest/Upstream.lean:25-53`, which already implements RFC 7748 clamping, top-bit masking, the Montgomery ladder mod `2^255 - 19`, and inversion with the exact `Nat -> Nat -> Nat` signature) into `proofs/Rind/Spec.lean` as `rind.spec.rfcx25519`, or define `rfcx25519` via `dalekX25519` (`proofs/Rind/Dalek.lean:21-23`) so one of the cross-spec bridges is `rfl`.
- **Cross-spec bridges:** Prove `rind.spec.rfcx25519` equal to VG's vendored `VG.Spec.X25519` (`proofs/Rind/VgCurve25519.lean`) and BAIF's vendored `curve25519.X25519` (`proofs/Rind/Dalek.lean`), so all three X25519 theorem families (`s2n-bignum`, VG, BAIF) target one concrete RFC 7748 function.
- **Explicit HOL-to-Lean trust row:** HOL Light's `s2n-bignum` theorems state `rfcx25519` in terms of `purex25519` (a group-theoretic definition in `EC/x25519.ml`, proven in HOL Light to equal the RFC 7748 ladder). Making `rfcx25519` concrete as the RFC 7748 Montgomery ladder turns the `s2n-bignum` and `x25519_NEON` axioms' vocabulary mapping into a semantic equivalence between HOL Light's `rfcx25519` and Lean's concrete ladder that Lean itself does not prove. Record that equivalence explicitly as a named row in `proofs/README.md`'s Trust base (as an explicit exception to the composition rule's transliteration clause), and test edge inputs (`u >= p` after bit-255 clearing, small-order points, clamping boundaries) in `admin/spec-tests`.
- **Executable spec tests:** Remove `rfcx25519`'s stand-in from `proofs/Rind/SpecTest/Upstream.lean` and run `rind.spec.rfcx25519` directly in `admin/spec-tests` over RFC 7748, Wycheproof, ACVP, and random differential cases.
- **Docs:** Update `proofs/README.md` (Trust base and Spec tests) and confirm [m4/verified/README.md](/quest/m4/verified/README.md) and [axiom-generation/generator.md](/quest/m4/verified/axiom-generation/generator.md) name the concrete `rfcx25519` and its trusted HOL-to-Lean equivalence.

## Related

- [HOL Light theorems generate their Lean axioms](/quest/m4/verified/axiom-generation/generator.md) - maps HOL Light's `rfcx25519` to this concrete definition in its vocabulary table
- [Correctness announcement](/quest/m4/correctness-announcement.md) - waits on this quest
