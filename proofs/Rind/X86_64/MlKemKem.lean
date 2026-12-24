module
public import Rind.Slice
public import Rind.X86_64.MlKemKeygen
public import Rind.X86_64.CtEqual
-- BEGIN vg_encaps
public import Rind.X86_64.VgMlKem
public import Rind.VgMlKemSpec
-- END vg_encaps
-- portable: public import Rind.X86_64.Entry
import all Aeneas.Std.Core.Cmp -- Unfold the slice dictionary's default ne in slice_ne_spec.
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.s2n rind.x86_64.mlkem

/-!
# ML-KEM's key encapsulation on x86_64

FIPS 203's `ML-KEM.Encaps_internal` and `Decaps_internal` for each
parameter set, and the encapsulation key check, over K-PKE's proofs, SHA-3's
contexts and sponge, and the constant-time compare: `encaps_rind` and
`decaps_rind` are the Fujisaki-Okamoto transform (`encaps_rind_fips`,
`decaps_rind_fips`), and the `_mitigated` entry points each `Params` method
calls reach them: decapsulation for a key that holds its decoded form, and
encapsulation and the encapsulation key check on every CPU. Key generation,
and decapsulation for a key without its decoded form, which need
`DecapKey::decode`, are in `Rind.X86_64.MlKemDecapKey`. Where VG's
encapsulation runs, which is for ML-KEM-768 alone, they compose its
contracts (`Rind.X86_64.VgMlKem`) with the bridge from VG's FIPS 203 to
SymCrypt's (`Rind.VgMlKemSpec`), and fall back to rind's arithmetic where
VG's `SampleNTT` reaches its bound. A successful VG call witnesses `Halts`
for every matrix entry. If any sample diverges, VG must report its bound
and rind's fallback diverges without failing or panicking. `parse_mitigated`
runs the modulus check before any sampling.
-/

namespace rind.x86_64

namespace MlKemKem

open MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemEncrypt MlKemSample MlKemKeygen
open MlKemCbd (toVec_toList shake256_congr)

/-! ## The constant-time copy and compare -/

theorem sel_true (a b : U8) : b ^^^ (255#u8 &&& (a ^^^ b)) = a := by
  apply UScalar.eq_of_val_eq
  have hx : a.val ^^^ b.val < 2 ^ 8 := Nat.xor_lt_two_pow (by scalar_tac) (by scalar_tac)
  simp only [UScalar.val_xor, UScalar.val_and]
  rw [show (255#u8 : U8).val = 2 ^ 8 - 1 from rfl, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt hx, Nat.xor_comm a.val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem sel_false (a b : U8) : b ^^^ (0#u8 &&& (a ^^^ b)) = b := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val_xor, UScalar.val_and]
  rw [show (0#u8 : U8).val = 0 from rfl, Nat.zero_and, Nat.xor_zero]

/-- The copying loop of `ct_copy`: each byte `mask`'s choice of the output's
and `if_false`'s. -/
theorem ct_copy_loop_spec {N : Usize} (output if_false : Std.Array U8 N) (mask : U8) (cond : Bool)
    (hm : mask = if cond then 255#u8 else 0#u8) (it : core.ops.range.Range Usize) (hs : it.start.val = 0)
    (he : it.end.val = N.val) :
    low.generic.ct_copy.ct_copy_loop it output if_false mask ⦃ r =>
      r = if cond then output else if_false ⦄ := by
  unfold low.generic.ct_copy.ct_copy_loop
  apply WP.spec_mono (range_loop N.val (fun c (s : Std.Array U8 N) => ∀ p < N.val,
    s.val[p]! = if p < c then (if cond then output.val[p]! else if_false.val[p]!) else output.val[p]!)
    _ ?_ it output he (by omega) (fun p hp => by simp [hs]))
  · intro r hr
    have hl : r.val.length = N.val := r.property
    cases cond <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢
    · apply Aeneas.Std.Array.ext
      exact ext_getElem! (by rw [hl, if_false.property]) fun i hi => by
        rw [hr i (by omega), MlKemPoly.ite_pos (by omega)]
    · apply Aeneas.Std.Array.ext
      exact ext_getElem! (by rw [hl, output.property]) fun i hi => by
        rw [hr i (by omega), MlKemPoly.ite_pos (by omega)]
  · intro it s he hs' hinv
    simp only
    unfold low.generic.ct_copy.ct_copy_loop.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      simp only [lift, bind_ok]
      step as ⟨a2, ha2⟩
      refine ⟨by rw [he1]; exact he, hst, by omega, fun p hp => ?_⟩
      rw [ha2, Std.Array.set_val_eq]
      by_cases hpi : p = it.start.val
      · subst hpi
        rw [getElem!_set_self _ _ _ (by have : s.val.length = N.val := s.property; omega),
          MlKemPoly.ite_pos (show it.start.val < it1.start.val by omega), hx, hy, ← getElem!_pos, ← getElem!_pos, hinv _ hp,
          MlKemPoly.ite_neg (show ¬it.start.val < it.start.val by omega), hm]
        split
        · exact sel_true _ _
        · exact sel_false _ _
      · rw [getElem!_set_ne _ _ _ _ (Ne.symm hpi), hinv p hp]
        by_cases hpc : p < it.start.val
        · rw [MlKemPoly.ite_pos hpc, MlKemPoly.ite_pos (show p < it1.start.val by omega)]
        · rw [MlKemPoly.ite_neg hpc, MlKemPoly.ite_neg (show ¬p < it1.start.val by omega)]
    · obtain ⟨rfl, hst⟩ := ho
      apply (WP.spec_ok _).2
      have : it.start.val = N.val := by omega
      rw [this] at hinv
      exact hinv

/-- `ct_copy` keeps `output` if `cond` is 1, and takes `if_false` if it is 0. -/
theorem ct_copy_spec {N : Usize} (cond : U64) (hc : cond.val ≤ 1) (output if_false : Std.Array U8 N) :
    low.generic.ct_copy.ct_copy cond output if_false ⦃ r => r = if cond.val = 1 then output else if_false ⦄ := by
  unfold low.generic.ct_copy.ct_copy core.hint.black_box core.num.U64.wrapping_neg
  have hcases : cond = 0#u64 ∨ cond = 1#u64 := by
    rcases (show cond.val = 0 ∨ cond.val = 1 by omega) with h | h
    · exact Or.inl (UScalar.eq_of_val_eq (by simp [h]))
    · exact Or.inr (UScalar.eq_of_val_eq (by simp [h]))
  rcases hcases with rfl | rfl
  · have hm : UScalar.cast .U8 (⟨-(0#u64).bv⟩ : U64) = 0#u8 := by decide
    simp only [bind_ok, lift, hm]
    apply WP.spec_mono (ct_copy_loop_spec output if_false _ false (by decide) _ rfl rfl)
    intro r hr
    simp [hr]
  · have hm : UScalar.cast .U8 (⟨-(1#u64).bv⟩ : U64) = 255#u8 := by decide
    simp only [bind_ok, lift, hm]
    apply WP.spec_mono (ct_copy_loop_spec output if_false _ true (by decide) _ rfl rfl)
    intro r hr
    simp [hr]

/-! ## `Encaps_internal` -/

open scoped Spec.Notations

theorem bv_append32 (m h : Std.Array U8 32#usize) :
    bv (m.val ++ h.val) = (toVec 32 m.val m.property ‖ toVec 32 h.val h.property).toList := by
  rw [vappend_toList, toVec_toList, toVec_toList]
  simp [bv]

/-- `encaps_rind` is FIPS 203's `ML-KEM.Encaps_internal`, given the key's hash
`H(E)` and a decoded form whose `t̂` and transposed matrix are those `E`
encodes. -/
theorem encaps_rind_fips (hv : Simd) (h : RunsSha3) (ps : ParameterSet) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (ek : EncapKey ps X) (E : 𝔹 (384 * k ps + 32))
    (hh : toVec 32 ek.h_ek.val ek.h_ek.property = H E) (D : Decoded ps X) (hD : EkDecoded ps D E)
    (m : mid.mlkem.Message) :
    mid.mlkem.EncapKey.encaps_rind P ek D m ⦃ r =>
      toVec 32 r.1.val r.1.property = (Encaps_internal ps E (toVec 32 m.val m.property)).1 ∧
        toVec _ r.2.val (ct_length ps r.2) = (Encaps_internal ps E (toVec 32 m.val m.property)).2 ⦄ := by
  unfold mid.mlkem.EncapKey.encaps_rind
  step with sha3ctx_new_spec 72#usize 64#usize (by decide) (by decide) as ⟨g, hg⟩
  step as ⟨s, hs⟩
  step with sha3ctx_update_spec h (by decide) g [] hg s as ⟨g1, hg1⟩
  step as ⟨s1, hs1⟩
  step with sha3ctx_update_spec h (by decide) g1 _ hg1 s1 as ⟨g2, hg2⟩
  step with sha3ctx_finish_spec h (by decide) g2 _ hg2 as ⟨kr, hkr⟩
  step as ⟨s2, hs2⟩
  step as ⟨k1, r1, hkl, hrl, hkv, hrv⟩
  have hkrl : kr.val.length = 64 := kr.property
  have hs2v : s2.val = kr.val := by rw [hs2, Std.Array.val_to_slice]
  have hrl' : r1.length = 32 := by rw [hrl]; show s2.val.length - 32 = 32; rw [hs2v, hkrl]
  rw [try_copy_eq 32#usize _ k1 hkl, try_copy_eq 32#usize _ r1 hrl']
  simp only [core.result.Result.unwrap, low.ct.into_public, bind_ok]
  have hM : bv ([] ++ s.val ++ s1.val) = (toVec 32 m.val m.property ‖ H E).toList := by
    rw [List.nil_append, hs, hs1, Std.Array.val_to_slice, Std.Array.val_to_slice, ← hh]
    exact bv_append32 m ek.h_ek
  rw [hM] at hkr
  obtain ⟨hK, hR⟩ := g_eq kr.val hkrl _ hkr
  have hr : toVec 32 (Std.Array.from (n := 32#usize) r1.val hrl').val (Std.Array.property _) =
      (G (toVec 32 m.val m.property ‖ H E)).2 := by
    rw [← hR]
    apply toVec_congr
    rw [Std.Array.from_val, hrv, hs2v]
    simp [sub, List.take_of_length_le, hkrl]
  step with kpke_encrypt_fips hv h ps P hP D E hD m _ as ⟨c, hc⟩
  refine ⟨?_, ?_⟩
  · rw [show (Encaps_internal ps E (toVec 32 m.val m.property)).1 =
      (G (toVec 32 m.val m.property ‖ H E)).1 from rfl, ← hK]
    apply toVec_congr
    rw [Std.Array.from_val, hkv, hs2v]
    rfl
  · rw [hc, hr]
    rfl

/-! ## `Decaps_internal` -/

/-- FIPS 203's encoding of a decapsulation key from its fields:
`dkPKE ‖ ek ‖ h ‖ z`. -/
def dkBytes (ps : ParameterSet) (dkp : Enc ps) (ek : EkBytes ps) (hh z : Std.Array U8 32#usize) :
    𝔹 (768 * k ps + 96) :=
  toVec (768 * k ps + 96) (dkp.val.flatMap (·.val) ++ ek.val ++ hh.val ++ z.val) (by
    have := enc_flat_length ps dkp
    have := ek_length ps ek
    have : hh.val.length = 32 := hh.property
    have : z.val.length = 32 := z.property
    simp only [List.length_append]
    omega)

theorem toVec_inj (n : ℕ) (l l' : List U8) (h : l.length = n) (h' : l'.length = n) :
    toVec n l h = toVec n l' h' ↔ l = l' := by
  constructor
  · intro e
    have e' := congrArg Vector.toList e
    rw [toVec_toList, toVec_toList] at e'
    exact List.map_injective_iff.mpr (fun a b hab => by cases a; cases b; simp_all) e'
  · intro e
    exact toVec_congr n l l' h h' e

theorem bv_inj (l l' : List U8) : bv l = bv l' ↔ l = l' := by
  constructor
  · exact fun e => List.map_injective_iff.mpr (fun a b hab => by cases a; cases b; simp_all) e
  · intro e; rw [e]

/-- Bytes that are SHAKE256's first 32 of `M` are `J(M)`. -/
theorem j_eq {n : ℕ} (x : List U8) (hl : x.length = 32) (M : 𝔹 n) (hx : bv x = shake256 M.toList 32) :
    toVec 32 x hl = J M := by
  apply Vector.toList_inj.mp
  rw [toVec_toList, hx, shake256_eq]
  unfold J
  rw [shake256_congr (toB M.toList) M (by simp [toB])]

/-- `Decaps_internal` on the encoding of a key's fields. -/
theorem decaps_eq (ps : ParameterSet) (dkp : Enc ps) (ek : EkBytes ps) (hh z : Std.Array U8 32#usize)
    (c : 𝔹 (32 * (dᵤ ps * k ps + dᵥ ps))) :
    Decaps_internal ps (dkBytes ps dkp ek hh z) c =
      if c ≠ K_PKE.Encrypt ps (toVec _ ek.val (ek_length ps ek)) (K_PKE.Decrypt ps (dkPke ps dkp) c)
          (G (K_PKE.Decrypt ps (dkPke ps dkp) c ‖ toVec 32 hh.val hh.property)).2
      then J (toVec 32 z.val z.property ‖ c)
      else (G (K_PKE.Decrypt ps (dkPke ps dkp) c ‖ toVec 32 hh.val hh.property)).1 := by
  have hf := enc_flat_length ps dkp
  have he := ek_length ps ek
  have hl : hh.val.length = 32 := hh.property
  have hz : z.val.length = 32 := z.property
  have e0 : slice (dkBytes ps dkp ek hh z) 0 (384 * k ps) (by omega) = dkPke ps dkp := by
    unfold dkBytes dkPke
    rw [slice_toVec]
    apply toVec_congr
    simp [sub, hf]
  have e1 : slice (dkBytes ps dkp ek hh z) (384 * k ps) (384 * k ps + 32) (by omega) =
      toVec _ ek.val (ek_length ps ek) := by
    unfold dkBytes
    rw [slice_toVec]
    apply toVec_congr
    simp [sub, hf, he]
  have e2 : slice (dkBytes ps dkp ek hh z) (768 * k ps + 32) 32 (by omega) = toVec 32 hh.val hh.property := by
    unfold dkBytes
    rw [slice_toVec]
    apply toVec_congr
    simp only [sub]
    rw [List.append_assoc (dkp.val.flatMap (·.val) ++ ek.val),
      List.drop_left' (by simp only [List.length_append]; omega), List.take_left' hl]
  have e3 : slice (dkBytes ps dkp ek hh z) (768 * k ps + 64) 32 (by omega) = toVec 32 z.val z.property := by
    unfold dkBytes
    rw [slice_toVec]
    apply toVec_congr
    simp only [sub]
    rw [List.drop_left' (by simp only [List.length_append]; omega), List.take_of_length_le (by omega)]
  unfold Decaps_internal
  rw [e0, e1, e2, e3]

/-- `decaps_rind` is FIPS 203's `ML-KEM.Decaps_internal` on the encoding of the
key's fields, given the decoded form `D` of its encapsulation key. -/
theorem decaps_rind_fips (hv : Simd) (h : RunsSha3) (ps : ParameterSet) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (key : DecapKey ps X) (D : Decoded ps X)
    (hDH : EkDecoded ps D (toVec _ key.ek_pke.bytes.val (ek_length ps key.ek_pke.bytes))) (c : CtBytes ps) :
    mid.mlkem.DecapKey.decaps_rind P key D c ⦃ k =>
      toVec 32 k.val k.property =
        Decaps_internal ps (dkBytes ps key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z)
          (toVec _ c.val (ct_length ps c)) ⦄ := by
  rw [decaps_eq]
  unfold mid.mlkem.DecapKey.decaps_rind
  simp only [hP.ct.as_ref]
  -- `m' ← K-PKE.Decrypt(dkPKE, c)`.
  step with kpke_decrypt_fips hv ps P hP key c as ⟨m', hm'⟩
  -- `(K', r') ← G(m' ‖ h)`.
  step with sha3ctx_new_spec 72#usize 64#usize (by decide) (by decide) as ⟨g, hg⟩
  step as ⟨s, hs⟩
  step with sha3ctx_update_spec h (by decide) g [] hg s as ⟨g1, hg1⟩
  step as ⟨s1, hs1⟩
  step with sha3ctx_update_spec h (by decide) g1 _ hg1 s1 as ⟨g2, hg2⟩
  step with sha3ctx_finish_spec h (by decide) g2 _ hg2 as ⟨kr, hkr⟩
  step as ⟨s2, hs2⟩
  step as ⟨k1, r1, hkl, hrl, hkv, hrv⟩
  have hkrl : kr.val.length = 64 := kr.property
  have hs2v : s2.val = kr.val := by rw [hs2, Std.Array.val_to_slice]
  have hrl' : r1.length = 32 := by rw [hrl]; show s2.val.length - 32 = 32; rw [hs2v, hkrl]
  rw [try_copy_eq 32#usize _ k1 hkl, try_copy_eq 32#usize _ r1 hrl']
  simp only [core.result.Result.unwrap, bind_ok]
  have hM : bv ([] ++ s.val ++ s1.val) =
      (toVec 32 m'.val m'.property ‖ toVec 32 key.ek_pke.h_ek.val key.ek_pke.h_ek.property).toList := by
    rw [List.nil_append, hs, hs1, Std.Array.val_to_slice, Std.Array.val_to_slice]
    exact bv_append32 m' key.ek_pke.h_ek
  rw [hM] at hkr
  obtain ⟨hK, hR⟩ := g_eq kr.val hkrl _ hkr
  have hk : toVec 32 (Std.Array.from (n := 32#usize) k1.val hkl).val (Std.Array.property _) =
      (G (toVec 32 m'.val m'.property ‖ toVec 32 key.ek_pke.h_ek.val key.ek_pke.h_ek.property)).1 := by
    rw [← hK]
    apply toVec_congr
    rw [Std.Array.from_val, hkv, hs2v]
    rfl
  have hr : toVec 32 (Std.Array.from (n := 32#usize) r1.val hrl').val (Std.Array.property _) =
      (G (toVec 32 m'.val m'.property ‖ toVec 32 key.ek_pke.h_ek.val key.ek_pke.h_ek.property)).2 := by
    rw [← hR]
    apply toVec_congr
    rw [Std.Array.from_val, hrv, hs2v]
    simp [sub, List.take_of_length_le, hkrl]
  -- `K̄ ← J(z ‖ c)`.
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨j, hj⟩
  step as ⟨s3, hs3⟩
  step with sponge_absorb_spec h (by decide) j [] hj s3 as ⟨j1, hj1⟩
  step as ⟨s4, hs4⟩
  step with sponge_absorb_spec h (by decide) j1 _ hj1 s4 as ⟨j2, hj2⟩
  step with sponge_finish_spec (by decide) j2 _ hj2 as ⟨ss, hss⟩
  step as ⟨s5, back, hs5, hback⟩
  step with squeezing_squeeze_spec h (by decide) ss _ _ 0 hss s5 as ⟨ss', s6, hs6l, hs6, _⟩
  -- `c' ← K-PKE.Encrypt(ek, m', r')`.
  step with kpke_encrypt_fips hv h ps P hP D _ hDH m' _ as ⟨c', hc'⟩
  step as ⟨s7, hs7⟩
  -- armv7: have hs4l : s4.length < 2 ^ 32 := by show s4.val.length < _; rw [hs4, ct_length]; cases ps <;> decide
  step with ct_equal_word_spec h.2.1 s4 s7 /- armv7: hs4l -/ as ⟨b, hb⟩
  step with ct_copy_spec b (by rw [hb]; split <;> simp) _ _ as ⟨a4, ha4⟩
  have hs5l : s5.length = 32 := by show s5.val.length = _; rw [hs5]; rfl
  have hbs : (back s6).val = s6.val := by
    rw [hback, Std.Array.from_slice_val _ _ (by show s6.length = _; rw [hs6l, hs5l]; rfl)]
  have hkbar : toVec 32 (back s6).val (Std.Array.property _) =
      J (toVec 32 key.z.val key.z.property ‖ toVec _ c.val (ct_length ps c)) := by
    rw [toVec_congr 32 _ s6.val _ (by show s6.length = 32; rw [hs6l, hs5l]) hbs]
    apply j_eq
    rw [hs6, hs5l, vappend_toList, toVec_toList, toVec_toList, Nat.mul_zero, List.drop_zero, Nat.zero_add,
      List.nil_append, hs3, hs4, Std.Array.val_to_slice]
    rfl
  rw [← hm', ← hr, ← hc', ← hk]
  have hcmp : (toVec _ c.val (ct_length ps c) ≠ toVec _ c'.val (ct_length ps c')) ↔ ¬ c.val = c'.val := by
    rw [ne_eq, toVec_inj]
  by_cases hcc : c.val = c'.val
  · have hbt : b.val = 1 := by rw [hb, hs4, hs7]; simp [hcc]
    rw [ha4, hbt, MlKemPoly.ite_pos rfl, MlKemPoly.ite_neg (by rw [hcmp]; exact not_not.mpr hcc)]
  · have hbf : b.val = 0 := by rw [hb, hs4, hs7]; simp [hcc]
    rw [ha4, hbf, MlKemPoly.ite_neg (by simp), MlKemPoly.ite_pos (by rw [hcmp]; exact hcc), hkbar]

/-! ## The entry points -/

/-- The seed's `d`, its first 32 bytes. -/
abbrev seedD (seed : Std.Array U8 64#usize) : 𝔹 32 :=
  toVec 32 (sub seed.val 0 32) (sub_length _ _ _ (by have : seed.val.length = 64 := seed.property; omega))

/-- The seed's `z`, its last 32 bytes. -/
abbrev seedZ (seed : Std.Array U8 64#usize) : 𝔹 32 :=
  toVec 32 (sub seed.val 32 32) (sub_length _ _ _ (by have : seed.val.length = 64 := seed.property; omega))

theorem keygen_internal_snd (ps : ParameterSet) (d z : 𝔹 32) :
    (KeyGen_internal ps d z).2.toList =
      (K_PKE.KeyGen ps d).2.toList ++ (K_PKE.KeyGen ps d).1.toList ++
        (H (K_PKE.KeyGen ps d).1).toList ++ z.toList := by
  unfold KeyGen_internal
  simp only [Vector.toList_cast, vappend_toList]

/-- `decaps_mitigated`, which `Params::decaps` runs, is FIPS 203's
`ML-KEM.Decaps_internal`, through rind's arithmetic, for a key whose
encapsulation key holds its decoded form, as every key rind's key generation
makes does, or, once `split_encapsulation_key` has moved that form to the
key `ek` it returned, given `ek`. -/
theorem decaps_mitigated_fips (hv : Simd) (h : RunsSha3) (ps : ParameterSet) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (key : DecapKey ps X) (ek : EncapKey ps X) (D : Decoded ps X)
    (hD : key.ek_pke.decoded = some D ∨ (key.ek_pke.decoded = none ∧ ek.decoded = some D))
    (hDH : EkDecoded ps D (toVec _ key.ek_pke.bytes.val (ek_length ps key.ek_pke.bytes))) (c : CtBytes ps) :
    mid.mlkem.DecapKey.decaps_mitigated P key ek c ⦃ k =>
      toVec 32 k.val k.property =
        Decaps_internal ps (dkBytes ps key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z)
          (toVec _ c.val (ct_length ps c)) ⦄ := by
  unfold mid.mlkem.DecapKey.decaps_mitigated
  rcases hD with hD | ⟨hn, hD⟩
  · simp only [hD]
    exact decaps_rind_fips hv h ps P hP key D hDH c
  · simp only [hn, hD]
    exact decaps_rind_fips hv h ps P hP key D hDH c

theorem decoded_clone (ps : ParameterSet) {X : Type} (P : Params ps X) (hP : IsSet ps P) (D : Decoded ps X) :
    mid.mlkem.Decoded.Insts.CoreCloneClone.clone P D = ok D := by
  obtain ⟨⟨t1, ⟨⟩⟩, ⟨t2, ⟨⟩⟩⟩ := D
  unfold mid.mlkem.Decoded.Insts.CoreCloneClone.clone mid.mlkem.Coeffs.Insts.CoreCloneClone.clone
  simp only [hP.vec.clone, hP.mat.clone, bind_ok]
  erw [bind_ok, bind_ok]

/-! ## The encapsulation key check -/

theorem slice_ne_spec (x y : Slice U8) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) x y ⦃ b =>
      b ↔ x.val ≠ y.val ⦄ := by
  unfold core.cmp.impls.PartialEqShared.ne
  rw [slice_ne_eq_default]
  apply WP.spec_mono (core.cmp.PartialEq.ne.trait_default.spec (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) x y
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 x y (fun a b => by simp [liftFun2])))
  intro b hb
  rw [hb, ne_eq, ne_eq, Slice.eq_iff]

/-- `Encaps.KeyCheck`'s body, for every parameter set: unfolding it at
ML-KEM-768's lengths makes the kernel recurse too deep. -/
theorem keyCheck_def (p : ParameterSet) (E : 𝔹 (384 * k p + 32)) :
    Encaps.KeyCheck p E = decide (PolyVector.ByteEncode 12 (PolyVector.ByteDecode (k := k p) 12
      (slice E 0 (384 * k p) (by omega)) (by omega)) (by omega) = (slice E 0 (384 * k p) (by omega)).cast (by
        cases p <;> rfl)) := rfl

/-- FIPS 203's encapsulation key check: `ByteEncode_12` of the decoded `t̂` is
the key's first `384 k` bytes. -/
theorem keycheck_iff (ps : ParameterSet) (E : 𝔹 (384 * k ps + 32)) :
    Encaps.KeyCheck ps E = true ↔
      enc12 (k ps) (fun j => (PolyVector.ByteDecode (k := k ps) 12 (slice E 0 (384 * k ps)))[j]!) =
        (slice E 0 (384 * k ps)).toList := by
  rw [keyCheck_def, decide_eq_true_iff, ← Vector.toList_inj, Vector.toList_cast]
  unfold enc12
  rcases ps
  · rw [encode12_2, flatMap_range2]
    simp (disch := decide) only [vget!]
  · rw [encode12_3, flatMap_range3]
    simp (disch := decide) only [vget!]
  · rw [encode12_4, flatMap_range4]
    simp (disch := decide) only [vget!]

/-- `parse_mitigated` where rind's arithmetic runs, which
pyca/verified-garbage's encapsulation does not (`hvg`): it refuses any key
`Encaps.KeyCheck` refuses before sampling, accepts a key `Encaps.KeyCheck`
accepts with its bytes, hash, and decoded form (`EkHolds`) when `SampleNTT`
finishes on each matrix input, and diverges without failing or panicking
otherwise. -/
theorem parse_rind_fips (hv : Simd) (h : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    {X : Type} (P : Params ps X) (hP : IsSet ps P) (hvg : mid.mlkem.vg_encaps P = ok none) (input : EkBytes ps) :
    ((Encaps.KeyCheck ps (toVec _ input.val (ek_length ps input)) = true →
        ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (slice (toVec _ input.val (ek_length ps input)) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖
            #v[(j : Byte)]).toList) →
      mid.mlkem.EncapKey.parse_mitigated P input ⦃ r => match r with
        | .Ok ek => Encaps.KeyCheck ps (toVec _ input.val (ek_length ps input)) = true ∧
            EkHolds ps ek (toVec _ input.val (ek_length ps input))
        | .Err _ => Encaps.KeyCheck ps (toVec _ input.val (ek_length ps input)) = false ⦄) ∧
    (Encaps.KeyCheck ps (toVec _ input.val (ek_length ps input)) = true →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (slice (toVec _ input.val (ek_length ps input)) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖
            #v[(j : Byte)]).toList) →
      mid.mlkem.EncapKey.parse_mitigated P input ⦃ _ => False ⦄div) := by
  have hil := ek_length ps input
  have hkU := kU_val ps
  have hk := k_bounds ps
  have hk4 := kU_le ps
  constructor
  · intro hH
    unfold mid.mlkem.EncapKey.parse_mitigated
    simp only [hvg, hP.K, hP.ek.as_ref, hP.enc.as_ref, hP.ek.clone, bind_ok]
    step as ⟨s, hs⟩
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = 384 * k ps := by rw [hi1, hkU, Nat.mul_comm]
    step as ⟨t_hat, rho, htl, hrl, htv, hrv⟩
    have htl' : t_hat.length = 384 * k ps := by rw [htl, hi1v]
    have htv' : toVec _ t_hat.val htl' = slice (toVec _ input.val hil) 0 (384 * k ps) := by
      rw [slice_toVec]
      exact toVec_congr _ _ _ _ _ (by rw [htv, hi1v, hs]; simp [sub])
    step with decode_t_hat_spec hv ps P hP t_hat htl' as ⟨th_c, hth_c⟩
    obtain ⟨th, ⟨⟩⟩ := th_c
    rw [htv'] at hth_c
    refine WP.spec_bind (to_bytes_spec hv P.VectorInst hP.vec hP.enc th
      (fun j => (PolyVector.ByteDecode (k := k ps) 12 (slice (toVec _ input.val hil) 0 (384 * k ps)))[j]!)
      (fun j hj => hth_c j (by rw [← hkU]; exact hj))) ?_
    intro enc henc
    step as ⟨s1, hs1⟩
    step with as_flattened_spec s1 (by rw [array_length s1 enc hs1, hkU]; scalar_tac) as ⟨s2, hs2⟩
    step with slice_ne_spec t_hat s2 as ⟨b, hb⟩
    have hts : bv t_hat.val = (slice (toVec _ input.val hil) 0 (384 * k ps)).toList := by
      rw [← htv', toVec_toList]
    have hencb : bv s2.val = enc12 (k ps) (fun j =>
        (PolyVector.ByteDecode (k := k ps) 12 (slice (toVec _ input.val hil) 0 (384 * k ps)))[j]!) := by
      rw [hs2, hs1]
      exact bv_flat (k ps) enc.val (by rw [enc.property, hkU]) _ (fun j hj => henc j (by rw [hkU]; exact hj))
    have hkc : b = true ↔ Encaps.KeyCheck ps (toVec _ input.val hil) = false := by
      rw [hb, ← Bool.not_eq_true, keycheck_iff, ← hts, ← hencb, ne_eq, bv_inj, eq_comm]
    split
    · rename_i hbt
      have hkf := hkc.mp hbt
      unfold error.Error.Insts.CoreConvertFromKeyFormatError.from
      simp only [bind_ok, WP.spec_ok]
      exact hkf
    · rename_i hbf
      have hkt : Encaps.KeyCheck ps (toVec _ input.val hil) = true := by
        cases hc : Encaps.KeyCheck ps (toVec _ input.val hil)
        · exact absurd (hkc.mpr hc) hbf
        · rfl
      rw [MlKemSample.boxed_eq P hP, bind_ok]
      obtain ⟨a1, ha1, ha1v⟩ := try_from32 rho (by rw [hrl, hi1v]; simp [Slice.length, hs, hil])
      rw [ha1]
      simp only [core.result.Result.unwrap, bind_ok]
      have hρ : bv a1.val = (slice (toVec _ input.val hil) (384 * k ps) 32).toList := by
        rw [ha1v, hrv, hs, hi1v, slice_toVec, MlKemCbd.toVec_toList, sub,
          List.take_of_length_le (by simp [hil])]
      step with sample_transposed_spec hv h ps h8x P.FixedArraySelf_MatrixMlkemPolyInst hP.mat (Std.Array.repeat (kkU ps) (Std.Array.repeat 256#usize 0#i16), ()) a1 _ hρ (hH hkt)
        as ⟨ta, hta⟩
      step with encap_key_new_spec h ps P hP input _ as ⟨ek, hb', hh', hs', hd'⟩
      have hh2 : bv ek.h_ek.val = sha3_256 (toVec _ ek.bytes.val (ek_length ps ek.bytes)).toList := by
        rw [toVec_toList, hb']; exact hh'
      refine ⟨hkt, ⟨by rw [hb'], ?_, hs', _, hd', ⟨hth_c, hta⟩⟩⟩
      rw [h_eq _ _ _ hh2]
      congr 1
      rw [hb']
  · intro hkt hn
    unfold mid.mlkem.EncapKey.parse_mitigated
    simp only [hvg, hP.K, hP.ek.as_ref, hP.enc.as_ref, hP.ek.clone, bind_ok]
    step as ⟨s, hs⟩
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = 384 * k ps := by rw [hi1, hkU, Nat.mul_comm]
    step as ⟨t_hat, rho, htl, hrl, htv, hrv⟩
    have htl' : t_hat.length = 384 * k ps := by rw [htl, hi1v]
    have htv' : toVec _ t_hat.val htl' = slice (toVec _ input.val hil) 0 (384 * k ps) := by
      rw [slice_toVec]
      exact toVec_congr _ _ _ _ _ (by rw [htv, hi1v, hs]; simp [sub])
    refine WP.dspec_bind (WP.spec_dspec _ _ _ (decode_t_hat_spec hv ps P hP t_hat htl')) ?_
    rintro ⟨th, ⟨⟩⟩ hth_c
    rw [htv'] at hth_c
    step with to_bytes_spec hv P.VectorInst hP.vec hP.enc th
      (fun j => (PolyVector.ByteDecode (k := k ps) 12 (slice (toVec _ input.val hil) 0 (384 * k ps)))[j]!)
      (fun j hj => hth_c j (by rw [← hkU]; exact hj)) as ⟨enc, henc⟩
    step as ⟨s1, hs1⟩
    step with as_flattened_spec s1 (by rw [array_length s1 enc hs1, hkU]; scalar_tac) as ⟨s2, hs2⟩
    step with slice_ne_spec t_hat s2 as ⟨b, hb⟩
    have hts : bv t_hat.val = (slice (toVec _ input.val hil) 0 (384 * k ps)).toList := by
      rw [← htv', toVec_toList]
    have hencb : bv s2.val = enc12 (k ps) (fun j =>
        (PolyVector.ByteDecode (k := k ps) 12 (slice (toVec _ input.val hil) 0 (384 * k ps)))[j]!) := by
      rw [hs2, hs1]
      exact bv_flat (k ps) enc.val (by rw [enc.property, hkU]) _ (fun j hj => henc j (by rw [hkU]; exact hj))
    have hkc : b = true ↔ Encaps.KeyCheck ps (toVec _ input.val hil) = false := by
      rw [hb, ← Bool.not_eq_true, keycheck_iff, ← hts, ← hencb, ne_eq, bv_inj, eq_comm]
    split
    · rename_i hbt
      have hkf := hkc.mp hbt
      rw [hkt] at hkf
      cases hkf
    · rw [MlKemSample.boxed_eq P hP, bind_ok]
      obtain ⟨a1, ha1, ha1v⟩ := try_from32 rho (by rw [hrl, hi1v]; simp [Slice.length, hs, hil])
      rw [ha1]
      simp only [core.result.Result.unwrap, bind_ok]
      have hρ : bv a1.val = (slice (toVec _ input.val hil) (384 * k ps) 32).toList := by
        rw [ha1v, hrv, hs, hi1v, slice_toVec, MlKemCbd.toVec_toList, sub,
          List.take_of_length_le (by simp [hil])]
      step with sample_transposed_dspec hv h ps h8x P.FixedArraySelf_MatrixMlkemPolyInst hP.mat (Std.Array.repeat (kkU ps) (Std.Array.repeat 256#usize 0#i16), ()) a1 _ hρ as ⟨_, hH⟩
      exact absurd hH hn


/-! ## pyca/verified-garbage's encapsulation -/

/-- pyca/verified-garbage's encapsulation does not run for `ps`, by the CPU
probe its dispatch reads (`NoEncaps`). -/
def NoVgEncaps (ps : ParameterSet) : Prop := NoEncaps (k ps)

/-- VG's encapsulation check, which reads only the CPU, returns, where it runs
at all: for ML-KEM-768. -/
def VgEncapsChecks (ps : ParameterSet) : Prop := EncapsProbe (k ps)

theorem vg_encaps_none_iff (ps : ParameterSet) {X : Type} (P : Params ps X) (hP : IsSet ps P) :
    mid.mlkem.vg_encaps P = ok none ↔ NoVgEncaps ps := by
  unfold mid.mlkem.vg_encaps
  simp only [hP.K, bind_ok]
  rcases ps
  · exact ⟨fun _ => noEncaps_of_ne (by decide), fun _ => rfl⟩
  · exact noEncaps_iff.symm
  · exact ⟨fun _ => noEncaps_of_ne (by decide), fun _ => rfl⟩

theorem vg_encaps_checks (ps : ParameterSet) (hv : VgEncapsChecks ps) {X : Type} (P : Params ps X)
    (hP : IsSet ps P) : ∃ o, mid.mlkem.vg_encaps P = ok o := by
  unfold mid.mlkem.vg_encaps
  simp only [hP.K, bind_ok]
  rcases ps
  · exact ⟨none, rfl⟩
  · exact encaps_check hv
  · exact ⟨none, rfl⟩

-- BEGIN vg_encaps
/-- VG's encapsulation runs only for ML-KEM-768. -/
theorem vg_encaps_some {ps : ParameterSet} {X : Type} (P : Params ps X) (hP : IsSet ps P)
    {vg : low.x86_64.mlkem768_vg.Encaps} (h : mid.mlkem.vg_encaps P = ok (some vg)) : ps = .ML_KEM_768 := by
  unfold mid.mlkem.vg_encaps at h
  simp only [hP.K, bind_ok] at h
  rcases ps
  · have h' : (ok none : Result (Option low.x86_64.mlkem768_vg.Encaps)) = ok (some vg) := h
    exact absurd h' (by simp)
  · rfl
  · have h' : (ok none : Result (Option low.x86_64.mlkem768_vg.Encaps)) = ok (some vg) := h
    exact absurd h' (by simp)

/-- `vg_array` of a slice of `L` bytes is the array of them. -/
theorem vg_array_spec (L : Usize) (s : Slice U8) (h : s.length = L.val) :
    mid.mlkem.vg_array L s = ok (Std.Array.from s.val h) := by
  unfold mid.mlkem.vg_array core.array.TryFromSharedArraySlice.try_from
  have hs : s.len = L := UScalar.eq_of_val_eq (by rw [Slice.len_val, h])
  simp [hs, core.result.Result.expect]

/-- The slice converted back to VG's fixed array has the original parameter
set's bytes, even though the two lengths have different expressions. -/
theorem vg_array_bytes (n : Usize) (s : Slice U8) (h : s.length = n.val)
    {m : Usize} (a : Std.Array U8 m) (hs : s.val = a.val) :
    vgBytes (Std.Array.from (n := n) s.val h) = vgBytes a := by
  simp only [vgBytes, Std.Array.from_val, hs]

/-- The bytes VG's specs read of an array are those of the vector it holds. -/
theorem vgBytes_toVec {n : Usize} (a : Std.Array U8 n) (m : ℕ) (h : a.val.length = m) :
    vgBytes a = (toVec m a.val h).toList := by
  rw [toVec_toList]; rfl
-- END vg_encaps

/-! ## Encapsulation -/

/-- The encapsulation key `ek` holds `E`: its bytes, their hash where it
holds it, and, if it has one, the decoded form rind's encryption reads, with
the hash. A key VG's check parsed holds neither; one `public_key` returns on
a CPU where VG encapsulates holds no decoded form. -/
structure EkHas (ps : ParameterSet) {X : Type} (ek : EncapKey ps X) (E : 𝔹 (384 * k ps + 32)) : Prop where
  bytes : toVec _ ek.bytes.val (ek_length ps ek.bytes) = E
  h_ek : ek.hashed = true → toVec 32 ek.h_ek.val ek.h_ek.property = H E
  decoded : ∀ D, ek.decoded = some D → EkDecoded ps D E ∧ ek.hashed = true

theorem EkHolds.has {ps : ParameterSet} {X : Type} {ek : EncapKey ps X} {E : 𝔹 (384 * k ps + 32)}
    (h : EkHolds ps ek E) : EkHas ps ek E := by
  obtain ⟨hb, hh, hs, D, hD, hDE⟩ := h
  exact ⟨hb, fun _ => hh, fun D' hD' => by rw [hD] at hD'; cases hD'; exact ⟨hDE, hs⟩⟩

-- BEGIN vg_encaps
/-- The optional hash supplied to VG belongs to the bytes it receives. -/
theorem EkHas.vg_hash {ps : ParameterSet} {X : Type} {ek : EncapKey ps X} {E : 𝔹 (384 * k ps + 32)}
    (he : EkHas ps ek E) (h' : Std.Array U8 32#usize)
    (hh' : (if ek.hashed then some ek.h_ek else none) = some h') :
    vgBytes h' = VG.Spec.MlKem.H (vgBytes ek.bytes) := by
  split at hh'
  · rename_i hs
    cases hh'
    rw [vgBytes_toVec ek.bytes _ (ek_length ps ek.bytes), he.bytes,
      vgBytes_toVec ek.h_ek 32 ek.h_ek.property, he.h_ek hs, rind.spec.vgMlKem.H_eq]
  · cases hh'
-- END vg_encaps

/-- `encaps_mitigated`, which `Params::encaps` runs, is FIPS 203's
`ML-KEM.Encaps_internal` for an encapsulation key holding `E`: through its
decoded form and hash, if it holds them; otherwise, where
pyca/verified-garbage's encapsulation runs, through VG's routine, as its
contract and the bridge to SymCrypt's spec give it, falling back to rind's
arithmetic where VG's `SampleNTT` reaches its bound. With no decoded form,
encapsulation returns exactly when `SampleNTT` finishes on each matrix input
and diverges otherwise without failing or panicking. -/
theorem encaps_mitigated_fips (hv : Simd) (h : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hvc : VgEncapsChecks ps) {X : Type} (P : Params ps X) (hP : IsSet ps P) (ek : EncapKey ps X)
    (E : 𝔹 (384 * k ps + 32)) (he : EkHas ps ek E) (m : mid.mlkem.Message) :
    ((ek.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.EncapKey.encaps_mitigated P ek m ⦃ r =>
        toVec 32 r.1.val r.1.property = (Encaps_internal ps E (toVec 32 m.val m.property)).1 ∧
          toVec _ r.2.val (ct_length ps r.2) = (Encaps_internal ps E (toVec 32 m.val m.property)).2 ⦄) ∧
    (ek.decoded = none →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice E (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.EncapKey.encaps_mitigated P ek m ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    unfold mid.mlkem.EncapKey.encaps_mitigated
    simp only [low.ct.secret_slice, Array.to_slice_mut,
      uncurry_apply_pair, Array.from_slice_self, lift, bind_ok]
    cases hd : ek.decoded with
    | some D =>
      obtain ⟨hD, hs⟩ := he.decoded D hd
      exact encaps_rind_fips hv h ps P hP ek E (he.h_ek hs) D hD m
    | none =>
      have hE := he.bytes
      obtain ⟨o, hvg⟩ := vg_encaps_checks ps hvc P hP
      simp only [hvg, bind_ok]
      cases o with
      | none =>
        simp only [hP.ek.clone, bind_ok]
        subst hE
        step with (decoded_new_spec hv h ps h8x P hP ek.bytes).1 (hH hd) as ⟨D, hD⟩
        simp only [decoded_clone ps P hP, bind_ok]
        step with encap_key_new_spec h ps P hP ek.bytes _ as ⟨ek', hb', hh', hs', hd'⟩
        exact encaps_rind_fips hv h ps P hP ek' _ (h_eq _ _ _ (by rw [toVec_toList]; exact hh')) _ hD m
      | some vg =>
        -- portable: cases vg
        -- BEGIN vg_encaps
        obtain rfl := vg_encaps_some P hP hvg
        simp only [core.bool.Bool.then_some, hP.ek.as_ref, bind_ok]
        step as ⟨sl, hsv⟩
        have hl : sl.length = (1184#usize).val := by
          show sl.val.length = _
          rw [hsv, ek_length]; rfl
        simp only [vg_array_spec 1184#usize sl hl, bind_ok]
        have hek := vg_array_bytes 1184#usize sl hl ek.bytes hsv
        step with vg_mlkem768_encaps_spec vg _ (if ek.hashed then some ek.h_ek else none) m (by
          intro h' hh'
          rw [hek]
          exact he.vg_hash h' hh') as ⟨o1, ho1⟩
        simp only [mid.mlkem.vg_ran, bind_ok]
        cases o1 with
        | none =>
          simp only [hP.ek.clone, bind_ok]
          subst hE
          step with (decoded_new_spec hv h _ h8x P hP ek.bytes).1 (hH hd) as ⟨D, hD⟩
          simp only [decoded_clone _ P hP, bind_ok]
          step with encap_key_new_spec h _ P hP ek.bytes _ as ⟨ek', hb', hh', hs', hd'⟩
          exact encaps_rind_fips hv h _ P hP ek' _ (h_eq _ _ _ (by rw [toVec_toList]; exact hh')) _ hD m
        | some kc =>
          obtain ⟨K, c⟩ := kc
          obtain ⟨iters, hi⟩ := ho1
          beta_reduce at hi
          rw [hek, vgBytes_toVec ek.bytes _ (ek_length .ML_KEM_768 ek.bytes), hE, vgBytes_toVec m 32 m.property] at hi
          obtain ⟨hK, hc⟩ := rind.spec.vgMlKem.encapsInternal_eq iters E _ _ _ hi
          have hcl : (Std.Array.to_slice c).length = (ctU .ML_KEM_768).val := by
            show (Std.Array.to_slice c).val.length = _
            rw [Std.Array.val_to_slice, c.property]; rfl
          split
          · rename_i hkc
            cases hkc
          rename_i p hkc
          cases hkc
          simp only [uncurry_apply_pair, hP.ct.from_slice _ hcl, ofOption, core.option.Option.unwrap, low.ct.into_public, bind_ok, WP.spec_ok]
          constructor
          · apply Vector.toList_inj.mp
            rw [hK, toVec_toList]; rfl
          · apply Vector.toList_inj.mp
            rw [hc, toVec_toList, Std.Array.from_val, Std.Array.val_to_slice]; rfl
        -- END vg_encaps
  · intro hd hn
    unfold mid.mlkem.EncapKey.encaps_mitigated
    obtain ⟨o, hvg⟩ := vg_encaps_checks ps hvc P hP
    simp only [low.ct.secret_slice, Array.to_slice_mut,
      uncurry_apply_pair, Array.from_slice_self, lift, hd, hvg, bind_ok]
    have hE := he.bytes
    subst hE
    have hdiv := (decoded_new_spec hv h ps h8x P hP ek.bytes).2 hn
    cases o with
    | none => exact WP.dspec_bind hdiv (fun _ h => h.elim)
    | some vg =>
      -- portable: cases vg
      -- BEGIN vg_encaps
      obtain rfl := vg_encaps_some P hP hvg
      simp only [core.bool.Bool.then_some, hP.ek.as_ref, bind_ok]
      step as ⟨sl, hsv⟩
      have hl : sl.length = (1184#usize).val := by
        show sl.val.length = _
        rw [hsv, ek_length]; rfl
      simp only [vg_array_spec 1184#usize sl hl, bind_ok]
      have hek := vg_array_bytes 1184#usize sl hl ek.bytes hsv
      step with vg_mlkem768_encaps_spec vg _ (if ek.hashed then some ek.h_ek else none) m (by
        intro h' hh'
        rw [hek]
        exact he.vg_hash h' hh') as ⟨o1, ho1⟩
      simp only [mid.mlkem.vg_ran, bind_ok]
      cases o1 with
      | none => exact WP.dspec_bind hdiv (fun _ h => h.elim)
      | some kc =>
        obtain ⟨iters, hi⟩ := ho1
        beta_reduce at hi
        rw [hek, vgBytes_toVec ek.bytes _ (ek_length .ML_KEM_768 ek.bytes)] at hi
        exact absurd (rind.spec.vgMlKem.encapsInternal_halts _ hi) hn
      -- END vg_encaps

/-- `parse_mitigated`, which `Params::parse` runs, is FIPS 203's encapsulation
key check: it refuses any key `Encaps.KeyCheck` refuses before sampling. Where
pyca/verified-garbage's encapsulation runs, VG's check returns unconditionally,
with neither hash nor decoded form; where rind's arithmetic runs, it accepts a
key `Encaps.KeyCheck` accepts with its hash and decoded form (`EkHolds`) when
`SampleNTT` finishes on each matrix input, and diverges without failing or
panicking otherwise. -/
theorem parse_mitigated_fips (hv : Simd) (h : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (hvc : VgEncapsChecks ps) {X : Type} (P : Params ps X) (hP : IsSet ps P) (input : EkBytes ps) :
    ((mid.mlkem.vg_encaps P = ok none → Encaps.KeyCheck ps (toVec _ input.val (ek_length ps input)) = true →
        ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (slice (toVec _ input.val (ek_length ps input)) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖
            #v[(j : Byte)]).toList) →
      mid.mlkem.EncapKey.parse_mitigated P input ⦃ r => match r with
        | .Ok ek => Encaps.KeyCheck ps (toVec _ input.val (ek_length ps input)) = true ∧
            EkHas ps ek (toVec _ input.val (ek_length ps input))
        | .Err _ => Encaps.KeyCheck ps (toVec _ input.val (ek_length ps input)) = false ⦄) ∧
    (mid.mlkem.vg_encaps P = ok none → Encaps.KeyCheck ps (toVec _ input.val (ek_length ps input)) = true →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (slice (toVec _ input.val (ek_length ps input)) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖
            #v[(j : Byte)]).toList) →
      mid.mlkem.EncapKey.parse_mitigated P input ⦃ _ => False ⦄div) := by
  obtain ⟨o, hvg⟩ := vg_encaps_checks ps hvc P hP
  cases o with
  | none =>
    constructor
    · intro hH
      apply WP.spec_mono ((parse_rind_fips hv h ps h8x P hP hvg input).1 (hH hvg))
      intro r hr
      cases r with
      | Ok ek => exact ⟨hr.1, EkHolds.has hr.2⟩
      | Err e => exact hr
    · intro _ hkt hn
      exact (parse_rind_fips hv h ps h8x P hP hvg input).2 hkt hn
  | some vg =>
    -- portable: cases vg
    -- BEGIN vg_encaps
    obtain rfl := vg_encaps_some P hP hvg
    constructor
    · intro _
      unfold mid.mlkem.EncapKey.parse_mitigated
      simp only [hvg, hP.ek.as_ref, hP.ek.clone, bind_ok]
      step as ⟨sl, hsv⟩
      have hl : sl.length = (1184#usize).val := by
        show sl.val.length = _
        rw [hsv, ek_length]; rfl
      simp only [vg_array_spec 1184#usize sl hl, bind_ok]
      have hek : vgBytes (Std.Array.from (n := 1184#usize) sl.val hl) =
          (toVec _ input.val (ek_length _ input)).toList := by
        rw [toVec_toList]
        show (Std.Array.from (n := 1184#usize) sl.val hl).val.map (·.bv) = bv input.val
        rw [Std.Array.from_val, hsv]; rfl
      step with vg_mlkem768_check_ek_spec vg _ as ⟨b, hb⟩
      rw [hek, rind.spec.vgMlKem.ekCheck_eq] at hb
      subst hb
      split
      · rename_i hkt
        simp only [WP.spec_ok]
        refine ⟨hkt, { bytes := rfl, h_ek := fun hs => ?_, decoded := fun D hD => ?_ }⟩
        · cases hs
        · cases hD
      · rename_i hkf
        unfold error.Error.Insts.CoreConvertFromKeyFormatError.from
        simp only [bind_ok, WP.spec_ok]
        simpa using hkf
    · intro hnone
      have heq : (some vg : Option _) = none := by
        have h1 : (ok (some vg) : Result _) ⦃ fun x => x = some vg ⦄ := (WP.spec_ok _).2 rfl
        rw [← hvg, hnone, WP.spec_ok] at h1
        exact h1.symm
      cases heq
    -- END vg_encaps

end MlKemKem

end rind.x86_64
