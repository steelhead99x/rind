module
public import Rind.X86_64.MlDsaVerify
@[expose] public section

/-!
# ML-DSA's verification on x86_64, against FIPS 204

`verify_internal` against VG's `verifyMu` (Algorithm 8 from `μ` on): the
decoders' closed forms, `‖z‖∞`'s, and `w'₁`'s, then the theorem for any
parameter set whose constants satisfy `verify_internal_spec`'s hypotheses,
and for ML-DSA-44, -65, and -87.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64

namespace MlDsaVerifyFips

open MlKemCoding MlDsaRoutines MlDsaPack MlDsaBall MlDsaExpand MlDsaHints MlDsaW1 MlDsaVerify

/-! ## `‖z‖∞` -/

theorem foldl_max_lt (B : ℕ) : ∀ (l : List ℕ) (a : ℕ), l.foldl max a < B ↔ a < B ∧ ∀ x ∈ l, x < B
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, foldl_max_lt B l (max a x)]
    simp only [List.mem_cons, forall_eq_or_imp, max_lt_iff]
    tauto

/-- `‖z‖∞ < B`, coefficientwise. -/
theorem normR_lt (zs : List IPoly) (B : ℕ) (hB : 0 < B) :
    normR zs < B ↔ ∀ w ∈ zs, ∀ i < 256, (w[i]!).natAbs < B := by
  unfold normR
  rw [foldl_max_lt]
  constructor
  · rintro ⟨-, h⟩ w hw i hi
    apply h
    refine List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨w[i]!, ?_, rfl⟩⟩
    rw [getElem!_pos w i hi]
    simp
  · intro h
    refine ⟨hB, fun x hx => ?_⟩
    obtain ⟨w, hw, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hi' : i < 256 := by simpa using hi
    have := h w hw i hi'
    rwa [getElem!_pos w i hi', ← Vector.getElem_toList] at this

/-! ## The decoders -/

theorem bv_sub (l : List U8) (a b : ℕ) : ((bv l).drop a).take b = bv ((l.drop a).take b) := by
  simp [bv, List.map_drop, List.map_take]

/-- `HintBitUnpack` accepts just the encodings `HintsOk` describes, and reads
`hintVec`'s. -/
theorem hint_some (ω k : ℕ) (y : List Byte) (hv : List (Vector Bool n))
    (h : hintBitUnpack ω k y = some hv) : HintsOk y ω k ∧ hv = (List.range k).map (hintVec y ω) :=
  hintBitUnpack_cases ω k y (fun o => o = some hv → HintsOk y ω k ∧ hv = (List.range k).map (hintVec y ω))
    (fun hok e => ⟨hok, (Option.some.inj e).symm⟩) (fun _ e => by cases e) h

theorem hint_none (ω k : ℕ) (y : List Byte) (h : hintBitUnpack ω k y = none) : ¬HintsOk y ω k :=
  hintBitUnpack_cases ω k y (fun o => o = none → ¬HintsOk y ω k) (fun _ e => by cases e) (fun hn _ => hn) h

/-- `sigDecode`'s `z[k]`, coefficientwise, is what `unpack_signature_z` reads. -/
theorem z_get (sig : List U8) (CT ZP bits k i : ℕ)
    (hb : bitlen (2 ^ bits - 1 + 2 ^ bits) = bits + 1) (hi : i < 256) :
    (bitUnpack (((bv sig).drop (CT + ZP * k)).take ZP) (2 ^ bits - 1) (2 ^ bits))[i]! =
      zInts sig CT ZP bits k i := by
  rw [bv_sub, bv, bitUnpack_leNat _ _ _ _ hi, hb, zInts, mul_comm ZP k, mul_comm i (bits + 1)]
  push_cast
  rfl

/-- `NTT(z)`, from `sigDecode`'s `z`. -/
theorem zHat_eq (sig : List U8) (CT ZP bits L : ℕ) (hb : bitlen (2 ^ bits - 1 + 2 ^ bits) = bits + 1) :
    ((pieces (bv sig) CT ZP L).map (bitUnpack · (2 ^ bits - 1) (2 ^ bits))).map (fun zi => ntt (toRq zi)) =
      zHatOf sig CT ZP bits L := by
  simp only [pieces, zHatOf, List.map_map]
  refine List.map_congr_left fun k _ => congrArg ntt (Vector.ext fun i hi => ?_)
  rw [← getElem!_pos _ i hi, ← getElem!_pos _ i hi, rind.spec.s2n.mldsa.poly_get _ i hi]
  simp only [Function.comp, toRq]
  rw [getElem!_pos _ i hi, Vector.getElem_map, ← getElem!_pos _ i hi, z_get sig CT ZP bits k i hb hi]

/-- `‖z‖∞ < γ₁ - β`, coefficientwise, as `unpack_signature_z` checks it. -/
theorem zNorm_iff (sig : List U8) (CT ZP bits L N : ℕ) (hN : 0 < N)
    (hb : bitlen (2 ^ bits - 1 + 2 ^ bits) = bits + 1) :
    normR ((pieces (bv sig) CT ZP L).map (bitUnpack · (2 ^ bits - 1) (2 ^ bits))) < N ↔
      ∀ k < L, ∀ i < 256, |zInts sig CT ZP bits k i| < N := by
  rw [normR_lt _ _ hN]
  simp only [pieces, List.map_map, List.forall_mem_map, List.mem_range, Function.comp]
  refine forall_congr' fun k => imp_congr_right fun _ => forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [z_get sig CT ZP bits k i hb hi, Int.abs_eq_natAbs, Nat.cast_lt]

/-- `t̂₁`, from `pkDecode`'s `t₁`. -/
theorem t1Hat_eq (pk : List U8) (k : ℕ) :
    ((List.range k).map fun i => simpleBitUnpack (((bv pk).drop (32 + 32 * (bitlen (q - 1) - d) * i)).take
        (32 * (bitlen (q - 1) - d))) t1Max).map (fun ti => ntt (ti.map fun c => ofInt (c * 2 ^ d : ℕ))) =
      (List.range k).map (t1Row pk) := by
  have h320 : 32 * (bitlen (q - 1) - d) = 320 := by decide
  rw [h320, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, t1Row, bv_sub]

/-- `w'₁`, row by row. -/
theorem w1_eq (γ k : ℕ) (H : ℕ → Vector Bool n) (Ahat : List (List Poly)) (hAk : Ahat.length = k)
    (zHat : List Poly) (cHat : Poly) (T : ℕ → Poly) :
    List.zipWith (fun hi wi => Vector.zipWith (fun hj wj => (useHint γ hj wj).toNat) hi wi)
        ((List.range k).map H)
        ((subVec (matrixVectorNTT Ahat zHat) (scalarVectorNTT cHat ((List.range k).map T))).map nttInv) =
      (List.range k).map fun i => w1Row γ (H i) (wApprox (Ahat[i]!) zHat cHat (T i)) := by
  apply List.ext_getElem
  · simp [subVec, matrixVectorNTT, scalarVectorNTT, hAk]
  · intro i h1 h2
    have hi : i < k := by simpa using h2
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, subVec, matrixVectorNTT,
      scalarVectorNTT, w1Row, wApprox]
    rw [getElem!_pos Ahat i (by omega)]

/-! ## The theorem -/

/-- `verify_internal` is FIPS 204's `ML-DSA.Verify_internal` from `μ` on
(`verifyMu`), with the lengths `ML-DSA.Verify` expects, for a parameter set
whose constants `P` holds, within any bounds its samplers finish in. -/
theorem verify_mu_fips (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L ZP CT OM W1P TAU : Usize) (G2 G B : I32) (bits : U32)
    (hK : P.K = ok K) (hL : P.L = ok L) (hZ : P.Z_PACKED = ok ZP) (hCT : P.CTILDE_LEN = ok CT)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG2 : P.GAMMA2 = ok G2) (hT : P.TAU = ok TAU)
    (hG : P.GAMMA1 = ok G) (hB : P.BETA = ok B) (hbits : P.GAMMA1_BITS = ok bits)
    (p : Params) (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (hpτ : p.τ = TAU.val) (hpω : p.ω = OM.val)
    (hpct : p.ctildeLen = CT.val) (hpγ1 : p.γ₁ = 2 ^ bits.val) (hpγ2 : (p.γ₂ : ℤ) = G2.val)
    (hpβ : (p.β : ℤ) = B.val)
    (hbv : bits.val = 17 ∨ bits.val = 19) (hZP : ZP.val = 32 * (bits.val + 1))
    (hGv : G.val = 2 ^ bits.val) (hBv : 0 ≤ B.val ∧ B.val < G.val)
    (hγv : (p.γ₂ = 95232 ∧ W1P.val = 192) ∨ (p.γ₂ = 261888 ∧ W1P.val = 128))
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 256) (hOv : OM.val ≤ 100)
    (b : Bounds) (pk : Slice U8) (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs)))
    (hkept : Kept P expanded pk) (mu : Std.Array U8 64#usize) (sig : Slice U8) (v : Bool)
    (hv : verifyMu p b (bv pk.val) (bv mu.val) (bv sig.val) = some v) :
    mid.mldsa.verify_internal P pk expanded mu sig ⦃ r =>
      r = if pk.length = p.pkLen ∧ sig.length = p.sigLen ∧ v = true then .Ok () else .Err .BadSignature ⦄ := by
  have hb : bitlen (2 ^ bits.val - 1 + 2 ^ bits.val) = bits.val + 1 := by
    rcases hbv with e | e <;> rw [e] <;> decide
  have hlenZ : 32 * (1 + bitlen (2 ^ bits.val - 1)) = ZP.val := by
    rcases hbv with e | e <;> rw [hZP, e] <;> decide
  have hpkLen : p.pkLen = 32 + 320 * K.val := by
    unfold Params.pkLen
    rw [hpk, show bitlen (q - 1) - d = 10 by decide]
    ring
  have hsigLen : p.sigLen = CT.val + L.val * ZP.val + OM.val + K.val := by
    unfold Params.sigLen
    rw [hpct, hpl, hpγ1, hpω, hpk, ← hlenZ]
    ring
  set Bw := (q - 1) / (2 * p.γ₂) - 1 with hBw
  have hγv' : (p.γ₂ = 95232 ∧ W1P.val = 192 ∧ Bw = 43) ∨ (p.γ₂ = 261888 ∧ W1P.val = 128 ∧ Bw = 15) := by
    rcases hγv with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨e1, e2, by rw [hBw, e1]; decide⟩
    · exact Or.inr ⟨e1, e2, by rw [hBw, e1]; decide⟩
  have hβlt : p.β < 2 ^ bits.val := by
    have : (p.β : ℤ) < 2 ^ bits.val := by rw [hpβ, ← hGv]; exact hBv.2
    exact_mod_cast this
  have hN : (((2 ^ bits.val - p.β : ℕ)) : ℤ) = G.val - B.val := by
    rw [Nat.cast_sub hβlt.le, hpβ, hGv]
    push_cast
    rfl
  unfold verifyMu at hv
  simp only [pkDecode, sigDecode] at hv
  simp only [hpω, hpk, hpct, hpl, hpτ, hpγ1, hlenZ] at hv
  simp only [t1Hat_eq, zHat_eq _ _ _ _ _ hb] at hv
  have hy : sig.length = CT.val + L.val * ZP.val + OM.val + K.val →
      (List.drop (CT.val + ZP.val * L.val) (bv sig.val)).take (OM.val + K.val) =
        bv (sig.val.drop (CT.val + L.val * ZP.val)) := fun hl => by
    rw [mul_comm ZP.val, List.take_of_length_le (by simp [bv]; rw [show sig.val.length = sig.length from rfl]; omega)]
    simp [bv, List.map_drop]
  cases hhint : hintBitUnpack OM.val K.val
      ((List.drop (CT.val + ZP.val * L.val) (bv sig.val)).take (OM.val + K.val)) with
  | none =>
    rw [hhint] at hv
    simp only [pure, Option.some.injEq] at hv
    subst hv
    have hno := hint_none _ _ _ hhint
    apply WP.spec_mono (verify_internal_spec havx h hmcdt P K L ZP CT OM W1P TAU G2 G B bits p.γ₂ Bw
      hK hL hZ hCT hO hW1P hG2 hT hG hB hbits hbv hZP hGv hBv hpγ2 hγv' hLv hKv hKW hCTv hTv hOv
      pk expanded hkept mu sig p b hpk hpl [] (Vector.replicate 256 0)
      (fun hl hok => absurd (by rw [hy hl]; exact hok) hno))
    intro r hr
    rw [ite_eq_right (by simp)]
    exact hr.2 fun hc => hno (by rw [hy hc.2.1]; exact hc.2.2.2.1)
  | some hvec =>
    obtain ⟨hok, rfl⟩ := hint_some _ _ _ _ hhint
    rw [hhint] at hv
    cases hA : expandA p b (List.take 32 (bv pk.val)) with
    | none => simp [hA] at hv
    | some Ahat =>
    cases hc : sampleInBall TAU.val b.ball (List.take CT.val (bv sig.val)) with
    | none => simp [hA, hc] at hv
    | some c =>
    simp only [hA, hc, Option.bind_eq_bind, pure] at hv
    dsimp only [Option.bind] at hv
    simp only [Option.some.injEq] at hv
    obtain ⟨hAk, -⟩ := expandA_shape p b _ Ahat hA
    rw [hpk] at hAk
    rw [w1_eq p.γ₂ K.val _ Ahat hAk, w1Encode, List.flatMap_map, H, vgSha3.shake256_eq_vg] at hv
    have hbt : ∀ (l : List U8) (n : ℕ), List.take n (bv l) = bv (l.take n) := fun l n => by
      simp [bv, List.map_take]
    rw [hbt] at hv hc hA
    set y := (List.drop (CT.val + ZP.val * L.val) (bv sig.val)).take (OM.val + K.val) with hydef
    have hvt : v = true ↔ (∀ k < L.val, ∀ i < 256, |zInts sig.val CT.val ZP.val bits.val k i| < G.val - B.val) ∧
        bv (sig.val.take CT.val) = shake256 (bv mu.val ++ (List.range K.val).flatMap fun i =>
          simpleBitPack (w1Row p.γ₂ (hintVec y OM.val i)
            (wApprox (Ahat[i]!) (zHatOf sig.val CT.val ZP.val bits.val L.val) (ntt (toRq c))
              (t1Row pk.val i))) Bw) CT.val := by
      rw [← hv, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq, zNorm_iff _ _ _ _ _ _ (by omega) hb, hN]
    apply WP.spec_mono (verify_internal_spec havx h hmcdt P K L ZP CT OM W1P TAU G2 G B bits p.γ₂ Bw
      hK hL hZ hCT hO hW1P hG2 hT hG hB hbits hbv hZP hGv hBv hpγ2 hγv' hLv hKv hKW hCTv hTv hOv
      pk expanded hkept mu sig p b hpk hpl Ahat c (fun _ _ => ⟨hA, hc⟩))
    intro r hr
    by_cases hl : pk.length = 32 + 320 * K.val ∧ sig.length = CT.val + L.val * ZP.val + OM.val + K.val
    · obtain ⟨hpl', hsl'⟩ := hl
      have hyv : y = bv (sig.val.drop (CT.val + L.val * ZP.val)) := hy hsl'
      rw [hyv] at hvt hok
      by_cases hvv : v = true
      · rw [ite_eq_left ⟨by rw [hpkLen]; exact hpl', by rw [hsigLen]; exact hsl', hvv⟩]
        obtain ⟨hz, hhash⟩ := hvt.1 hvv
        exact hr.1 ⟨hpl', hsl', hz, hok, hhash⟩
      · rw [ite_eq_right (fun hc => hvv hc.2.2)]
        exact hr.2 fun hc => hvv (hvt.2 ⟨hc.2.2.1, hc.2.2.2.2⟩)
    · rw [ite_eq_right (fun hc => hl ⟨by rw [← hpkLen]; exact hc.1, by rw [← hsigLen]; exact hc.2.1⟩)]
      exact hr.2 fun hc => hl ⟨hc.1, hc.2.1⟩

/-! ## ML-DSA-44, -65, and -87 -/

theorem eq_ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | _ => simp at h

/-- `GAMMA1`'s default, `1 << GAMMA1_BITS`, for ML-DSA-44's 17 bits. -/
theorem gamma1_default_17 {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (h : P.GAMMA1_BITS = ok 17#u32) : mid.mldsa.Params.GAMMA1.default P = ok 131072#i32 := by
  unfold mid.mldsa.Params.GAMMA1.default
  rw [h, bind_ok]
  rfl

/-- `GAMMA1`'s default, `1 << GAMMA1_BITS`, for ML-DSA-65's and -87's 19 bits. -/
theorem gamma1_default_19 {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (h : P.GAMMA1_BITS = ok 19#u32) : mid.mldsa.Params.GAMMA1.default P = ok 524288#i32 := by
  unfold mid.mldsa.Params.GAMMA1.default
  rw [h, bind_ok]
  rfl

/-- `Z_PACKED`'s default, `32 (GAMMA1_BITS + 1)`. -/
theorem z_packed_default {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (bits : U32)
    (h : P.GAMMA1_BITS = ok bits) (hb : bits.val = 17 ∨ bits.val = 19) :
    mid.mldsa.Params.Z_PACKED.default P ⦃ r => r.val = 32 * (bits.val + 1) ⦄ := by
  unfold mid.mldsa.Params.Z_PACKED.default
  rw [h, bind_ok]
  simp only [lift, bind_ok]
  have : bits.val ≤ 19 := by omega
  step*

/-- `W1_PACKED`'s default: 192 bytes for `γ₂ = (q - 1)/88`, else 128. -/
theorem w1_packed_default {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (G2 : I32)
    (h : P.GAMMA2 = ok G2) (hv : G2.val = 95232 ∨ G2.val = 261888) :
    mid.mldsa.Params.W1_PACKED.default P ⦃ r =>
      (G2.val = 95232 ∧ r.val = 192) ∨ (G2.val = 261888 ∧ r.val = 128) ⦄ := by
  unfold mid.mldsa.Params.W1_PACKED.default mid.mldsa.Q
  simp only [h]
  step*

/-- `BETA`'s default, `TAU · ETA`. -/
theorem beta_default {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (TAU : Usize) (ETA : I32)
    (h1 : P.TAU = ok TAU) (h2 : P.ETA = ok ETA) (hT : TAU.val ≤ 64) (hE : 0 ≤ ETA.val ∧ ETA.val ≤ 4) :
    mid.mldsa.Params.BETA.default P ⦃ r => r.val = TAU.val * ETA.val ⦄ := by
  unfold mid.mldsa.Params.BETA.default
  rw [h1, bind_ok, h2]
  step with UScalar.hcast_inBounds_spec .I32 TAU (by scalar_tac) as ⟨i1, hi1⟩
  have hb : 0 ≤ i1.val * ETA.val ∧ i1.val * ETA.val ≤ 256 := by
    rw [hi1]
    have : ((TAU.val : ℕ) : ℤ) ≤ 64 := by exact_mod_cast hT
    exact ⟨mul_nonneg (by positivity) hE.1, by nlinarith⟩
  step*

/-- `P` is the `Params` impl `params!` writes for a parameter set: its
constants, and the trait's defaults for those it derives. -/
structure IsSet {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L TAU OM CT : Usize) (ETA G2 : I32) (bits : U32) : Prop where
  K : P.K = ok K
  L : P.L = ok L
  ETA : P.ETA = ok ETA
  TAU : P.TAU = ok TAU
  GAMMA1_BITS : P.GAMMA1_BITS = ok bits
  GAMMA2 : P.GAMMA2 = ok G2
  OMEGA : P.OMEGA = ok OM
  CTILDE_LEN : P.CTILDE_LEN = ok CT
  BETA : P.BETA = mid.mldsa.Params.BETA.default P
  GAMMA1 : P.GAMMA1 = mid.mldsa.Params.GAMMA1.default P
  Z_PACKED : P.Z_PACKED = mid.mldsa.Params.Z_PACKED.default P
  W1_PACKED : P.W1_PACKED = mid.mldsa.Params.W1_PACKED.default P
  ETA_PACKED : P.ETA_PACKED = mid.mldsa.Params.ETA_PACKED.default P

/-- ML-DSA-44's: `K = 4, L = 4, ETA = 2, TAU = 39, GAMMA1 = 2^17,
GAMMA2 = (Q - 1) / 88, OMEGA = 80, LAMBDA = 128`. -/
abbrev Is44 {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) : Prop :=
  IsSet P 4#usize 4#usize 39#usize 80#usize 32#usize 2#i32 95232#i32 17#u32

/-- ML-DSA-65's: `K = 6, L = 5, ETA = 4, TAU = 49, GAMMA1 = 2^19,
GAMMA2 = (Q - 1) / 32, OMEGA = 55, LAMBDA = 192`. -/
abbrev Is65 {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) : Prop :=
  IsSet P 6#usize 5#usize 49#usize 55#usize 48#usize 4#i32 261888#i32 19#u32

/-- ML-DSA-87's: `K = 8, L = 7, ETA = 2, TAU = 60, GAMMA1 = 2^19,
GAMMA2 = (Q - 1) / 32, OMEGA = 75, LAMBDA = 256`. -/
abbrev Is87 {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) : Prop :=
  IsSet P 8#usize 7#usize 60#usize 75#usize 64#usize 2#i32 261888#i32 19#u32

/-- `verify_mu_fips` from a parameter set's constants. -/
theorem verify_set_fips (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L TAU OM CT : Usize) (ETA G2 G : I32) (bits : U32) (hP : IsSet P K L TAU OM CT ETA G2 bits)
    (hGd : mid.mldsa.Params.GAMMA1.default P = ok G) (hGv : G.val = 2 ^ bits.val)
    (p : Params) (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (hpτ : p.τ = TAU.val) (hpω : p.ω = OM.val)
    (hpct : p.ctildeLen = CT.val) (hpγ1 : p.γ₁ = 2 ^ bits.val) (hpγ2 : (p.γ₂ : ℤ) = G2.val)
    (hpη : (p.η : ℤ) = ETA.val)
    (hbv : bits.val = 17 ∨ bits.val = 19) (hG2v : G2.val = 95232 ∨ G2.val = 261888)
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8)
    (hKW : K.val * (if G2.val = 95232 then 192 else 128) ≤ 1024) (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 64)
    (hOv : OM.val ≤ 100) (hE : 0 ≤ ETA.val ∧ ETA.val ≤ 4) (hβ : (TAU.val : ℤ) * ETA.val < 2 ^ bits.val)
    (b : Bounds) (pk : Slice U8) (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs)))
    (hkept : Kept P expanded pk) (mu : Std.Array U8 64#usize) (sig : Slice U8) (v : Bool)
    (hv : verifyMu p b (bv pk.val) (bv mu.val) (bv sig.val) = some v) :
    mid.mldsa.verify_internal P pk expanded mu sig ⦃ r =>
      r = if pk.length = p.pkLen ∧ sig.length = p.sigLen ∧ v = true then .Ok () else .Err .BadSignature ⦄ := by
  obtain ⟨ZP, hZd, hZv⟩ := eq_ok_of_spec (z_packed_default P bits hP.GAMMA1_BITS hbv)
  obtain ⟨W1P, hWd, hWv⟩ := eq_ok_of_spec (w1_packed_default P G2 hP.GAMMA2 hG2v)
  obtain ⟨B, hBd, hBv⟩ := eq_ok_of_spec (beta_default P TAU ETA hP.TAU hP.ETA hTv hE)
  have hpβ : (p.β : ℤ) = B.val := by
    rw [hBv]
    unfold Params.β
    push_cast
    rw [hpτ, hpη]
  have hγv : (p.γ₂ = 95232 ∧ W1P.val = 192) ∨ (p.γ₂ = 261888 ∧ W1P.val = 128) := by
    rcases hWv with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨by omega, e2⟩
    · exact Or.inr ⟨by omega, e2⟩
  have hKW' : K.val * W1P.val ≤ 1024 := by
    rcases hWv with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e2]; rw [ite_eq_left e1] at hKW; exact hKW
    · rw [e2]; rw [ite_eq_right (by omega)] at hKW; exact hKW
  have hB0 : 0 ≤ B.val ∧ B.val < G.val := by
    rw [hBv, hGv]
    exact ⟨mul_nonneg (by positivity) hE.1, hβ⟩
  exact verify_mu_fips havx h hmcdt P K L ZP CT OM W1P TAU G2 G B bits hP.K hP.L (hP.Z_PACKED.trans hZd)
    hP.CTILDE_LEN hP.OMEGA (hP.W1_PACKED.trans hWd) hP.GAMMA2 hP.TAU (hP.GAMMA1.trans hGd)
    (hP.BETA.trans hBd) hP.GAMMA1_BITS p hpk hpl hpτ hpω hpct hpγ1 hpγ2 hpβ hbv hZv hGv hB0 hγv hLv hKv
    hKW' hCTv (by omega) hOv b pk expanded hkept mu sig v hv

/-- ML-DSA-44's `verify_internal` is FIPS 204's `ML-DSA.Verify_internal` from
`μ` on, with the lengths `ML-DSA.Verify` expects. -/
theorem verify_mu_44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (hP : Is44 P)
    (b : Bounds) (pk : Slice U8) (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs)))
    (hkept : Kept P expanded pk) (mu : Std.Array U8 64#usize) (sig : Slice U8) (v : Bool)
    (hv : verifyMu mlDsa44 b (bv pk.val) (bv mu.val) (bv sig.val) = some v) :
    mid.mldsa.verify_internal P pk expanded mu sig ⦃ r =>
      r = if pk.length = 1312 ∧ sig.length = 2420 ∧ v = true then .Ok () else .Err .BadSignature ⦄ :=
  verify_set_fips havx h hmcdt P _ _ _ _ _ _ _ _ _ hP (gamma1_default_17 P hP.GAMMA1_BITS) (by decide)
    mlDsa44 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b pk expanded hkept mu sig v hv

/-- ML-DSA-65's `verify_internal` is FIPS 204's `ML-DSA.Verify_internal` from
`μ` on, with the lengths `ML-DSA.Verify` expects. -/
theorem verify_mu_65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (hP : Is65 P)
    (b : Bounds) (pk : Slice U8) (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs)))
    (hkept : Kept P expanded pk) (mu : Std.Array U8 64#usize) (sig : Slice U8) (v : Bool)
    (hv : verifyMu mlDsa65 b (bv pk.val) (bv mu.val) (bv sig.val) = some v) :
    mid.mldsa.verify_internal P pk expanded mu sig ⦃ r =>
      r = if pk.length = 1952 ∧ sig.length = 3309 ∧ v = true then .Ok () else .Err .BadSignature ⦄ :=
  verify_set_fips havx h hmcdt P _ _ _ _ _ _ _ _ _ hP (gamma1_default_19 P hP.GAMMA1_BITS) (by decide)
    mlDsa65 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b pk expanded hkept mu sig v hv

/-- ML-DSA-87's `verify_internal` is FIPS 204's `ML-DSA.Verify_internal` from
`μ` on, with the lengths `ML-DSA.Verify` expects. -/
theorem verify_mu_87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (hP : Is87 P)
    (b : Bounds) (pk : Slice U8) (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs)))
    (hkept : Kept P expanded pk) (mu : Std.Array U8 64#usize) (sig : Slice U8) (v : Bool)
    (hv : verifyMu mlDsa87 b (bv pk.val) (bv mu.val) (bv sig.val) = some v) :
    mid.mldsa.verify_internal P pk expanded mu sig ⦃ r =>
      r = if pk.length = 2592 ∧ sig.length = 4627 ∧ v = true then .Ok () else .Err .BadSignature ⦄ :=
  verify_set_fips havx h hmcdt P _ _ _ _ _ _ _ _ _ hP (gamma1_default_19 P hP.GAMMA1_BITS) (by decide)
    mlDsa87 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b pk expanded hkept mu sig v hv

/-- ML-DSA-87's `verify_internal`, given `μ = H(BytesToBits(tr) ‖ M′, 64)`, is
FIPS 204's `ML-DSA.Verify_internal(pk, M′, σ)` (Algorithm 8). -/
theorem verify_internal_87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (hP : Is87 P)
    (b : Bounds) (pk : Slice U8) (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs)))
    (hkept : Kept P expanded pk) (M' : List Byte) (mu : Std.Array U8 64#usize)
    (hmu : bv mu.val = messageRep (pkTr (bv pk.val)) M') (sig : Slice U8) (v : Bool)
    (hv : verifyInternal mlDsa87 b (bv pk.val) M' (bv sig.val) = some v) :
    mid.mldsa.verify_internal P pk expanded mu sig ⦃ r =>
      r = if pk.length = 2592 ∧ sig.length = 4627 ∧ v = true then .Ok () else .Err .BadSignature ⦄ := by
  unfold verifyInternal at hv
  rw [← hmu] at hv
  exact verify_mu_87 havx h hmcdt P hP b pk expanded hkept mu sig v hv

/-- ML-DSA-65's, as `verify_internal_87`. -/
theorem verify_internal_65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (hP : Is65 P)
    (b : Bounds) (pk : Slice U8) (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs)))
    (hkept : Kept P expanded pk) (M' : List Byte) (mu : Std.Array U8 64#usize)
    (hmu : bv mu.val = messageRep (pkTr (bv pk.val)) M') (sig : Slice U8) (v : Bool)
    (hv : verifyInternal mlDsa65 b (bv pk.val) M' (bv sig.val) = some v) :
    mid.mldsa.verify_internal P pk expanded mu sig ⦃ r =>
      r = if pk.length = 1952 ∧ sig.length = 3309 ∧ v = true then .Ok () else .Err .BadSignature ⦄ := by
  unfold verifyInternal at hv
  rw [← hmu] at hv
  exact verify_mu_65 havx h hmcdt P hP b pk expanded hkept mu sig v hv

/-- ML-DSA-44's, as `verify_internal_87`. -/
theorem verify_internal_44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (hP : Is44 P)
    (b : Bounds) (pk : Slice U8) (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs)))
    (hkept : Kept P expanded pk) (M' : List Byte) (mu : Std.Array U8 64#usize)
    (hmu : bv mu.val = messageRep (pkTr (bv pk.val)) M') (sig : Slice U8) (v : Bool)
    (hv : verifyInternal mlDsa44 b (bv pk.val) M' (bv sig.val) = some v) :
    mid.mldsa.verify_internal P pk expanded mu sig ⦃ r =>
      r = if pk.length = 1312 ∧ sig.length = 2420 ∧ v = true then .Ok () else .Err .BadSignature ⦄ := by
  unfold verifyInternal at hv
  rw [← hmu] at hv
  exact verify_mu_44 havx h hmcdt P hP b pk expanded hkept mu sig v hv

end MlDsaVerifyFips

end rind.x86_64
