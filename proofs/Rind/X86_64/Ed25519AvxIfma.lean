module
public import Rind.X86_64.Ed25519Ifma
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Ed25519 verification on rind's AVX-IFMA re-encoding of VG's

On a CPU whose AVX-512 IFMA check returns none (`NoCurveIfma`) and whose
AVX-IFMA check returns a token (`AvxIfma (some t)`), a key loaded from its
bytes verifies on rind's AVX-IFMA re-encoding of pyca/verified-garbage's
(VG's) verification, whose contract `Rind.X86_64.AvxIfmaCurve25519` restates;
signing and a key pair's own verification run rind's arithmetic there, as
`Rind.X86_64.Ed25519` and `Rind.X86_64.Ed25519Verify` prove. Rind's glue is
proven here, from the signature API down to that axiom, with the results in
terms of VG's RFC 8032 spec, as `Rind.X86_64.Ed25519Ifma` states them on VG's
own routines.
-/

namespace rind.x86_64

open low.x86_64.curve25519_avx_ifma (Curve25519AvxIfma)

open Classical in
/-- On the AVX-IFMA routines, a key loads as on the other CPUs, but runs
their verification on its bytes. -/
theorem mid_from_bytes_avx_ifma_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hi : NoCurveIfma) {t : Curve25519AvxIfma} (ha : AvxIfma (some t)) (bytes : Slice U8) :
    mid.ed25519.VerifyingKey.from_bytes bytes ⦃ r =>
      if bytes.length = 32 then
        if edValidEncode (leNat bytes.val) then
          ∃ vk, r = .Ok vk ∧ vk.bytes.val = bytes.val ∧ vk.path = .AvxIfma t
        else r = .Err (.KeyRejected .NotOnCurve)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold mid.ed25519.VerifyingKey.from_bytes
  rw [hheld, bind_ok]
  step with try_from_shared_spec 32#usize bytes as ⟨r, hr⟩
  by_cases hl : bytes.length = 32
  · simp only [hl, ↓reduceIte] at hr ⊢
    obtain ⟨a, rfl, ha'⟩ := hr
    simp only
    step as ⟨r1, hr1⟩
    rw [ha'] at hr1
    split_ifs at hr1 ⊢ with hv
    · obtain ⟨pt, rfl, hpt⟩ := hr1
      rw [AvxIfma] at ha
      rw [hi]
      simp [core.result.Result.Insts.CoreOpsTry.branch, ha, ha']
    · subst hr1
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · simp only [hl, ↓reduceIte] at hr ⊢
    obtain ⟨e, rfl⟩ := hr
    simp [error.Error.Insts.CoreConvertFromKeyFormatError.from]

/-- `verify` with a key on the AVX-IFMA routines: VG's RFC 8032
verification of the key's bytes. -/
theorem mid_verify_avx_ifma_spec (vk : mid.ed25519.VerifyingKey) {t : Curve25519AvxIfma}
    (hp : vk.path = .AvxIfma t) (sig : Std.Array U8 64#usize) (msg : Slice U8) :
    mid.ed25519.VerifyingKey.verify vk sig msg ⦃ r =>
      r = if VG.Spec.Ed25519.verify (bvs vk.bytes.val) (bvs msg.val) (bvs sig.val) then
        (.Ok () : core.result.Result Unit error.Error) else .Err .BadSignature ⦄ := by
  unfold mid.ed25519.VerifyingKey.verify
  rw [hp]
  simp only
  step as ⟨b, hb⟩
  rw [← hb]
  split <;> simp_all

theorem high_verify_avx_ifma_spec (h : Runs) (vk : high.ed25519.Ed25519VerifyingKey) {t : Curve25519AvxIfma}
    (hp : vk.path = .AvxIfma t) (sig msg : Slice U8) :
    high.ed25519.Ed25519VerifyingKey.verify vk sig msg ⦃ r =>
      r = if VG.Spec.Ed25519.verify (bvs (mid.ed25519.VerifyingKey.bytes vk).val) (bvs msg.val) (bvs sig.val) then
        (.Ok () : core.result.Result Unit error.Error) else .Err .BadSignature ⦄ := by
  unfold high.ed25519.Ed25519VerifyingKey.verify
  step
  step with try_from_shared_spec 64#usize sig as ⟨r, hr⟩
  by_cases hl : sig.length = 64
  · simp only [hl, ↓reduceIte] at hr
    obtain ⟨a, rfl, ha⟩ := hr
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
    step*
    step with mid_verify_avx_ifma_spec vk hp a msg as ⟨r, hr⟩
    rw [hr, ha]
  · simp only [hl, ↓reduceIte] at hr
    obtain ⟨e, rfl⟩ := hr
    have hn := vg_verify_length (bvs (mid.ed25519.VerifyingKey.bytes vk).val) (bvs msg.val) (bvs sig.val)
      (by rw [length_bvs]; exact hl)
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      high.ed25519.Ed25519VerifyingKey.verify.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hn]

open Classical in
/-- An Ed25519 public key parsed from its encoding on the AVX-IFMA routines:
refused as on the other CPUs, unless it is 32 bytes, if its y-coordinate is
one of libsodium's small-order list, and unless it encodes a point of the
group, and otherwise its verification is VG's RFC 8032 verification with
those bytes. -/
theorem ed25519_public_key_new_avx_ifma (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hi : NoCurveIfma) {t : Curve25519AvxIfma} (ha : AvxIfma (some t)) (key : Slice U8) :
    high.signature.ed25519.PublicKey.new key ⦃ r =>
      if key.length ≠ 32 then r = .Err (.KeyRejected .WrongLength)
      else if leNat key.val % 2 ^ 255 ∈ edSmallOrderY then r = .Err (.KeyRejected .SmallOrder)
      else if edValidEncode (leNat key.val) then
        ∃ pk, r = .Ok pk ∧ ∀ msg sig : Slice U8,
          high.signature.ed25519.PublicKey.verify pk msg sig ⦃ v =>
            v = if VG.Spec.Ed25519.verify (bvs key.val) (bvs msg.val) (bvs sig.val) then
              (.Ok () : core.result.Result Unit error.Error) else .Err .BadSignature ⦄
      else r = .Err (.KeyRejected .NotOnCurve) ⦄ := by
  unfold high.signature.ed25519.PublicKey.new
  step with high_from_bytes_of h (fun vk => vk.path = .AvxIfma t) key
    (mid_from_bytes_avx_ifma_spec h hheld hi ha key) as ⟨r, hr⟩
  split_ifs at hr ⊢ with hl hso hv
  · subst hr; simp [core.result.Result.map]
  · subst hr; simp [core.result.Result.map]
  · obtain ⟨vk, rfl, hvb, hvp⟩ := hr
    simp only [core.result.Result.map, P.Insts.CoreOpsFunctionFnOnceTupleEd25519VerifyingKeyPublicKey.call_once,
      high.signature.ed25519.PublicKey.constructor, bind_ok, WP.spec_ok]
    refine ⟨_, rfl, fun msg sig => ?_⟩
    simp only [high.signature.ed25519.PublicKey.verify]
    have := high_verify_avx_ifma_spec h vk hvp sig msg
    rwa [hvb] at this
  · subst hr; simp [core.result.Result.map]

end rind.x86_64
