module
public import Rind.X86_64.NistBytes
public import Rind.X86_64.NistPoints
public import Rind.X86_64.Xmd
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.xmd

namespace rind.x86_64

/-- A finite Jacobian representative of the signed SWU output. -/
def Mapped {C : Type} {p : Nat} [Fact p.Prime] (repr : ZMod p → C)
    (a b z : ZMod p) (pt : Array C 3#usize) (u : ZMod p) : Prop :=
  let P := swuAffine a b z u
  ∃ d : ZMod p, d ≠ 0 ∧ pt = triple repr (P.1 * d^2) (P.2 * d^3) d

private theorem finite_swuPoint {p : Nat} [Fact p.Prime] (P : ZMod p × ZMod p)
    (d : ZMod p) (hd : d ≠ 0) :
    swuPoint (P.1 * d^2) (P.2 * d^3) d = some (P.1.val, P.2.val) := by
  simp [swuPoint, hd]

/-- The affine result of mapping one field element in the suite. -/
noncomputable def rfcMap {p : Nat} [Fact p.Prime] (a b z u : ZMod p) : nist.Point :=
  let P := swuAffine a b z u
  some (P.1.val, P.2.val)

/-- Joining the XMD, hash-to-field, two maps and complete-addition contracts
at the translated generic random-oracle entry point. -/
theorem random_oracle {C H : Type} {p : Nat} [Fact p.Prime]
    (ops : mid.hash_to_curve.Curve C) (inst : mid.hash_to_curve.Xmd H)
    (B L width : Usize) (hb : inst.BLOCK = ok B) (hl : inst.OUTPUT = ok L)
    (ow : ops.L = ok width) (fits : 2 * width.val ≤ 196)
    (hash : Bytes → Bytes) (maxLen : Nat) {absorbed : Bytes → H → Prop}
    (hc : rind.xmd.Contract (xmdTraitOps inst B L) hash maxLen absorbed)
    (repr : ZMod p → C) (a b z : ZMod p)
    (wide : ∀ (s : Slice U8), s.length = width.val → ops.from_wide s = ok (repr (beNat s.val)))
    (mapped : ∀ u, mid.hash_to_curve.map_to_curve ops (repr u) ⦃ pt => Mapped repr a b z pt u ⦄)
    (add : ∀ (x y d X Y D : ZMod p), d ≠ 0 → D ≠ 0 →
      mid.hash_to_curve.sum ops (triple repr x y d) (triple repr X Y D) ⦃ q =>
        JacobianRep repr q (nist.add p (swuPoint x y d) (swuPoint X Y D)) ⦄)
    (msg dst : Slice U8)
    (bound : valid (2*width.val) L.val dst.length →
      rind.xmd.HashBounds (xmdTraitOps inst B L) maxLen (bv msg.val) (bv dst.val)) :
    mid.hash_to_curve.hash_to_curve ops inst msg dst ⦃ r =>
      match expand hash B.val L.val (bv msg.val) (bv dst.val) (2*width.val) with
      | none => r = .Err .WrongLength
      | some bytes => ∃ q, r = .Ok q ∧ JacobianRep repr q (nist.add p
          (rfcMap a b z (beNat ((ofBv bytes).take width.val)))
          (rfcMap a b z (beNat ((ofBv bytes).drop width.val)))) ⦄ := by
  have xmd (m : Slice (Slice U8)) (out : Slice U8) (hm : m.val = [msg])
      (len : out.length = 2*width.val) := expand_trait_spec inst B L hb hl hc m dst out
        (by simpa [len, xmdParts, hm] using bound)
  cases he : expand hash B.val L.val (bv msg.val) (bv dst.val) (2*width.val) with
  | some bytes =>
    apply hash_to_curve_compose ops inst repr (JacobianRep repr) (Mapped repr a b z)
      (rfcMap a b z) (nist.add p) width ow fits msg dst (ofBv bytes)
      (by simpa [ofBv] using rind.xmd.expand_length hc _ _ _ he) _ wide mapped
    · intro pt qt u v hu hv
      obtain ⟨d, hd, rfl⟩ := hu
      obtain ⟨D, hD, rfl⟩ := hv
      let P := swuAffine a b z u
      let Q := swuAffine a b z v
      have computed := add (P.1 * d^2) (P.2 * d^3) d (Q.1 * D^2) (Q.2 * D^3) D hd hD
      rw [finite_swuPoint P d hd, finite_swuPoint Q D hD] at computed
      exact computed
    · intro m out hm len
      simpa only [xmdParts, hm, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, len, he] using xmd m out hm len
  | none =>
    simp only [mid.hash_to_curve.hash_to_curve, ow, bind_ok]
    step as ⟨n, hn⟩
    step as ⟨out, back, hs, hlen, _⟩
    simp only [lift, bind_ok]
    let parts := (Array.make 1#usize [msg]).to_slice
    have flat : (xmdParts parts).flatten = bv msg.val := by simp [parts, xmdParts, Array.make]
    have len : out.length = 2*width.val := by simpa [hn] using hlen
    have run := xmd parts out rfl len
    rw [flat, len, he] at run
    step with run as ⟨tag, written, eq⟩
    obtain ⟨tagEq, _⟩ := eq
    subst tag
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]


/-- The P-256 random-oracle suite, including the invalid-DST branch. -/
theorem P256.Swu.hash_to_curve (h : Runs) (h64 : System.Platform.numBits = 64)
    (sha : Sha256Blocks) (msg dst : Slice U8)
    (bound : valid 96 32 dst.length → rind.xmd.HashBounds
      (xmdTraitOps mid.sha2.Sha256Context.Insts.RindMidHash_to_curveXmd 64#usize 32#usize)
      maxInput (bv msg.val) (bv dst.val)) :
    mid.hash_to_curve.hash_to_curve mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve
      mid.sha2.Sha256Context.Insts.RindMidHash_to_curveXmd msg dst ⦃ r =>
      match expand sha256.hash 64 32 (bv msg.val) (bv dst.val) 96 with
      | none => r = .Err .WrongLength
      | some bytes => ∃ q, r = .Ok q ∧ JacobianRep P256.Swu.repr q (nist.add p256
          (rfcMap (p := p256) (-3) b256 (-10) (beNat ((ofBv bytes).take 48)))
          (rfcMap (p := p256) (-3) b256 (-10) (beNat ((ofBv bytes).drop 48)))) ⦄ :=
  random_oracle mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve
    mid.sha2.Sha256Context.Insts.RindMidHash_to_curveXmd 64#usize 32#usize 48#usize (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide)
    _ _ (sha256_trait_contract h64 sha) P256.Swu.repr (-3) b256 (-10) (P256.Swu.from_wide h)
    (P256.Swu.map_affine h) (P256.Swu.sum h) msg dst bound

/-- The P-384 random-oracle suite, including the invalid-DST branch. -/
theorem P384.Swu.hash_to_curve (h : Runs) (h64 : System.Platform.numBits = 64)
    (sha : RunsSha512) (msg dst : Slice U8)
    (bound : valid 144 48 dst.length → rind.xmd.HashBounds
      (xmdTraitOps mid.sha2.Sha384Context.Insts.RindMidHash_to_curveXmd 128#usize 48#usize)
      (2^64-1) (bv msg.val) (bv dst.val)) :
    mid.hash_to_curve.hash_to_curve mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve
      mid.sha2.Sha384Context.Insts.RindMidHash_to_curveXmd msg dst ⦃ r =>
      match expand sha384Bytes 128 48 (bv msg.val) (bv dst.val) 144 with
      | none => r = .Err .WrongLength
      | some bytes => ∃ q, r = .Ok q ∧ JacobianRep P384.Swu.repr q (nist.add p384
          (rfcMap (p := p384) (-3) b384 (-12) (beNat ((ofBv bytes).take 72)))
          (rfcMap (p := p384) (-3) b384 (-12) (beNat ((ofBv bytes).drop 72)))) ⦄ :=
  random_oracle mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve
    mid.sha2.Sha384Context.Insts.RindMidHash_to_curveXmd 128#usize 48#usize 72#usize (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide)
    _ _ (sha384_trait_contract h64 sha) P384.Swu.repr (-3) b384 (-12) (P384.Swu.from_wide h)
    (P384.Swu.map_affine h) (P384.Swu.sum h) msg dst bound

/-- The P-521 random-oracle suite, including the invalid-DST branch. -/
theorem P521.Swu.hash_to_curve (h : Runs) (h64 : System.Platform.numBits = 64)
    (sha : RunsSha512) (msg dst : Slice U8)
    (bound : valid 196 64 dst.length → rind.xmd.HashBounds
      (xmdTraitOps mid.sha2.Sha512Context.Insts.RindMidHash_to_curveXmd 128#usize 64#usize)
      (2^64-1) (bv msg.val) (bv dst.val)) :
    mid.hash_to_curve.hash_to_curve mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve
      mid.sha2.Sha512Context.Insts.RindMidHash_to_curveXmd msg dst ⦃ r =>
      match expand sha512Bytes 128 64 (bv msg.val) (bv dst.val) 196 with
      | none => r = .Err .WrongLength
      | some bytes => ∃ q, r = .Ok q ∧ JacobianRep P521.Swu.repr q (nist.add p521
          (rfcMap (p := p521) (-3) b521 (-4) (beNat ((ofBv bytes).take 98)))
          (rfcMap (p := p521) (-3) b521 (-4) (beNat ((ofBv bytes).drop 98)))) ⦄ :=
  random_oracle mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve
    mid.sha2.Sha512Context.Insts.RindMidHash_to_curveXmd 128#usize 64#usize 98#usize (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide)
    _ _ (sha512_trait_contract h64 sha) P521.Swu.repr (-3) b521 (-4) (P521.Swu.from_wide h)
    (P521.Swu.map_affine h) (P521.Swu.sum h) msg dst bound

end rind.x86_64
