module
public import Rind.X86_64.Ristretto255
public import Rind.X86_64.CtEqual
public import Rind.X86_64.Xmd
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.xmd curve25519

namespace rind.x86_64

abbrev RistrettoXmd := mid.sha2.Sha512Context.Insts.RindMidHash_to_curveXmd

set_option maxHeartbeats 1000000 in
private theorem expand64 (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (msg : Slice (Slice U8)) (dst : Slice U8)
    (bound : valid 64 64 dst.length → rind.xmd.HashBounds
      (xmdTraitOps RistrettoXmd 128#usize 64#usize) (2 ^ 64 - 1) (xmdParts msg).flatten (bv dst.val)) :
    let buf := Array.repeat 64#usize 0#u8
    mid.hash_to_curve.expand_message_xmd RistrettoXmd msg dst buf.to_slice ⦃ r =>
      match expand sha512Bytes 128 64 (xmdParts msg).flatten (bv dst.val) 64 with
      | some b => r.1 = .Ok () ∧ (buf.from_slice r.2).val = ofBv b
      | none => r.1 = .Err .WrongLength ⦄ :=
  expand_array_spec RistrettoXmd 128#usize 64#usize (by with_unfolding_all rfl) (by with_unfolding_all rfl) (sha512_trait_contract h64 sha) msg dst (Array.repeat 64#usize 0#u8) bound

/-- The ristretto255-SHA512 HashToScalar caller reduces the expansion
little-endian modulo the scalar order, including zero. -/
theorem ristretto255_hash_to_scalar (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (msg : Slice (Slice U8)) (dst : Slice U8)
    (bound : valid 64 64 dst.length → rind.xmd.HashBounds
      (xmdTraitOps RistrettoXmd 128#usize 64#usize) (2^64-1) (xmdParts msg).flatten (bv dst.val)) :
    high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.hash_to_scalar msg dst
      ⦃ r => match expand sha512Bytes 128 64 (xmdParts msg).flatten (bv dst.val) 64 with
             | none => r = .Err .WrongLength
             | some b => ∃ s, r = .Ok s ∧ wordsNat s.val = leNat (ofBv b) % n25519 ⦄ := by
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.hash_to_scalar
  simp only [Array.to_slice_mut, lift, bind_ok]
  step with expand64 h64 sha msg dst bound as ⟨r, written, post⟩
  cases e : expand sha512Bytes 128 64 (xmdParts msg).flatten (bv dst.val) 64 with
  | none =>
    rw [e] at post
    subst r
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | some b =>
    rw [e] at post
    obtain ⟨rfl, hw⟩ := post
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with ristretto255_scalar_from_uniform_bytes as ⟨s, hs⟩
    exact ⟨s, rfl, hw ▸ hs⟩

open Classical in
/-- The ristretto255-SHA512 HashToGroup caller rejects invalid XMD inputs
and the identity class, and otherwise returns the RFC 9496 derivation. -/
theorem ristretto255_hash_to_group (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (h64 : System.Platform.numBits = 64) (sha : RunsSha512) (msg dst : Slice U8)
    (bound : valid 64 64 dst.length → rind.xmd.HashBounds
      (xmdTraitOps RistrettoXmd 128#usize 64#usize) (2^64-1) (bv msg.val) (bv dst.val)) :
    high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.hash_to_group msg dst
      ⦃ r => match expand sha512Bytes 128 64 (bv msg.val) (bv dst.val) 64 with
             | none => r = .Err .WrongLength
             | some b =>
               let P := Ristretto.fromUniformRepNat (leNat (ofBv b))
               (edwards.Rel P 0 → r = .Err (.KeyRejected .SmallOrder)) ∧
               (¬edwards.Rel P 0 → ∃ q, r = .Ok q ∧ ExProjective (ofDalek P) q.val) ⦄ := by
  classical
  let parts := (Array.make 1#usize [msg]).to_slice
  have flat : (xmdParts parts).flatten = bv msg.val := by simp [parts, xmdParts, Array.make]
  unfold high.oprf.Ristretto255.Insts.RindHighOprfGroupSha512ContextScalarElement.hash_to_group
  simp only [Array.to_slice_mut, lift, bind_ok]
  step with expand64 h64 sha parts dst (by simpa only [flat] using bound) as ⟨r, written, post⟩
  rw [flat] at post
  cases e : expand sha512Bytes 128 64 (bv msg.val) (bv dst.val) 64 with
  | none =>
    rw [e] at post
    subst r
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | some b =>
    rw [e] at post
    obtain ⟨rfl, hw⟩ := post
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with ristretto255_from_uniform_bytes h held as ⟨q, hq⟩
    rw [hw] at hq
    let P := Ristretto.fromUniformRepNat (leNat (ofBv b))
    have even : Even P := Ristretto.even_fromUniformRepNat _
    obtain ⟨z, hz, eq⟩ := pack_of_exProjective P q hq
    have encoded := ristretto255_to_bytes h held P even z hz
    dsimp only at encoded
    rw [← eq] at encoded
    step with encoded as ⟨bytes, hbytes⟩
    step with ct_equal_spec held as ⟨zero, hzero⟩
    let zeros := Array.repeat 32#usize 0#u8
    have zbytes : leNat zeros.val = 0 := by decide +kernel
    have isId : bytes.val = zeros.val ↔ edwards.Rel P 0 := by
      rw [← Ristretto.encodeRepNat_eq_iff even (by exact ⟨0, by simp⟩), Ristretto.encodeRepNat_zero,
        ← hbytes, ← zbytes]
      exact ⟨congrArg leNat, leNat_inj _ _ (by simp)⟩
    simp only [low.ct.into_public, lift, bind_ok, hzero, Array.val_to_slice, decide_eq_true_eq]
    change (if bytes.val = zeros.val then _ else _) ⦃ r => _ ⦄
    by_cases id : edwards.Rel P 0
    · rw [if_pos (isId.mpr id)]
      simp [high.oprf.IDENTITY_ERROR, error.Error.Insts.CoreConvertFromKeyFormatError.from,
        P, id, WP.spec_ok] at *
    · rw [if_neg (fun eq => id (isId.mp eq)), WP.spec_ok]
      exact ⟨fun hid => (id hid).elim, fun _ => ⟨q, rfl, hq⟩⟩

end rind.x86_64
