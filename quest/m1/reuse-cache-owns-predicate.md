# [M] ReuseCache's ownership invariant takes a value predicate

## Goal

`rind.reuseCache.Owns` (`proofs/Rind/ReuseCache.lean`) states what a ready cache's value satisfies, `c.state = .ready → P c.value`, instead of naming the owner's build. The ECDSA, signing-key, and ML-DSA invariants then state the property they need directly, and the proofs that a build matches the owner's are no longer needed.

## Plan

Why (from [kixel-ai/rind#1741](https://github.com/kixel-ai/rind/pull/1741)'s review): `Owns c b` ties a cache to a build computation `b`. So every use site has to show that its build returns what `b` returns, and x86_64's checked P-256 encoding store has to prove byte equality with the key's own encoding, including 68 padding bytes (`proofs/Rind/X86_64/P256KeyKeep.lean`).

- **`ReuseCache.lean`.** Make `Owns c P` take `P : T → Prop`.
  - `get_or_build_spec`, `get_or_build_dspec`, and `get_or_build_now_spec` take `hc : Owns c Q` and drop `b` and `hb`.
  - The `*_leaves_owns` lemmas take `hb : ∀ v, B.call_once build () = ok v → P v`.
- **ECDSA.** State each curve's `Caches` (`P256Ecdsa.lean`, `P384Ecdsa.lean`, `P521Ecdsa.lean`) over the odd-multiples predicates. This removes the `do let o ← public_odd_multiples …` builds and the `WP.spec_bind hodd_spec` arguments at each `get_or_build*` call.
- **Signing keys.** `SigningKeyOf`'s cache conjunct becomes `Owns key.public_key (fun ep => ep.len.val = 65 ∧ p256PublicKey d (ep.bytes.val.take 65))`. This also:
  - deletes `P256KeyKeep.lean`;
  - drops the trailing-zero postconditions from `P256Signature.point_build_spec` and `P256KeyCheck.key_check_build_spec`;
  - reduces `key_check_keeps` to a short lemma in `P256KeyCheck.lean`.
- **ML-DSA.** `Owned` instantiates `P := fun v => verify_internal.closure.call_once P pk () = ok v`.
- Update `proofs/README.md`'s ReuseCache, ECDSA, and ML-DSA paragraphs and both `Axioms.lean` prose blocks. Keep the `admin/prove lean` pins unchanged.

## Waiting

- Maintainer: adopt the predicate form? Recommendation: yes. It deletes `P256KeyKeep.lean` and the per-curve build equalities, and the build form is a special case of it. Rejected alternative: keep `Owns` over the owner's build, which [kixel-ai/rind#1741](https://github.com/kixel-ai/rind/pull/1741) landed with. It proves the one foreign store (`key_check_keeps`) by build equality; per-use preservation stays argued in the model's doc in either form.
