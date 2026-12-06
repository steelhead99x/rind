module
public import Rind.X86_64.MlDsaSign
@[expose] public section

/-!
# ML-DSA signing on x86_64, against FIPS 204

`MlDsaSign` proves what each step of rind's `attempt` computes; this file ties
one attempt to Algorithm 7's loop iteration, the loop to its rejection sampling
loop, and `sign_internal` to `ML-DSA.Sign_internal`.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64

namespace MlDsaSignFips

open MlKemCoding MlDsaRoutines MlDsaPack MlDsaW1 MlDsaVerify MlDsaMask MlDsaPackZ MlDsaKeyPack MlDsaComputeT MlDsaKeygen
open Fin.CommRing rind.spec.s2n.mldsa MlDsaBall MlDsaVerifyFips MlDsaSign

/-- Lines 16-28 of Algorithm 7 for a `c` that `SampleInBall` returned. -/
def sigResult (p : Params) (ŝ₁ ŝ₂ t₀Hat : List Poly) (y : List IPoly) (w : List Poly) (c : IPoly) :
    Option (List Poly × List (Vector Bool n)) :=
  let ĉ := ntt (toRq c)
  let cs₁ := ŝ₁.map fun s => nttInv (multiplyNTT ĉ s)
  let cs₂ := ŝ₂.map fun s => nttInv (multiplyNTT ĉ s)
  let z := addVec (y.map toRq) cs₁
  let r₀ := (subVec w cs₂).map fun ri => ri.map (lowBits p.γ₂)
  if normRq z ≥ p.γ₁ - p.β ∨ normR r₀ ≥ p.γ₂ - p.β then none else
  let ct₀ := t₀Hat.map fun t => nttInv (multiplyNTT ĉ t)
  let h := List.zipWith (fun u v => Vector.zipWith (makeHint p.γ₂) u v)
    (ct₀.map neg) (addVec (subVec w cs₂) ct₀)
  let ones := (h.map fun hi => (hi.toList.filter id).length).sum
  if normRq ct₀ ≥ p.γ₂ ∨ ones > p.ω then none else some (z, h)

theorem signIteration_eq (p : Params) (b : Bounds) (Â : List (List Poly)) (ŝ₁ ŝ₂ t₀Hat : List Poly)
    (μ ρ'' : List Byte) (κ : ℕ) :
    signIteration p b Â ŝ₁ ŝ₂ t₀Hat μ ρ'' κ =
      (sampleInBall p.τ b.ball (signCommit p Â μ ρ'' κ).2.2).map fun c =>
        ((signCommit p Â μ ρ'' κ).2.2,
          sigResult p ŝ₁ ŝ₂ t₀Hat (signCommit p Â μ ρ'' κ).1 (signCommit p Â μ ρ'' κ).2.1 c) := by
  unfold signIteration sigResult
  generalize signCommit p Â μ ρ'' κ = sc
  obtain ⟨y, w, ct⟩ := sc
  dsimp only
  cases sampleInBall p.τ b.ball ct with
  | none => rfl
  | some c =>
    rw [Option.map_some]
    change Option.bind (some c) _ = _
    rw [Option.bind_some]
    split_ifs <;> rfl

/-- `‖v‖∞ < B`, coefficientwise. -/
theorem normRq_lt (v : List Poly) (B : ℕ) (hB : 0 < B) :
    normRq v < B ↔ ∀ i < v.length, ∀ j < 256, normZq ((v[i]!)[j]!) < B := by
  unfold normRq
  rw [foldl_max_lt]
  constructor
  · rintro ⟨-, h⟩ i hi j hj
    apply h
    refine List.mem_flatMap.2 ⟨v[i]!, ?_, List.mem_map.2 ⟨(v[i]!)[j]!, ?_, rfl⟩⟩
    · rw [getElem!_pos v i hi]; exact List.getElem_mem hi
    · rw [getElem!_pos (v[i]!) j hj]; simp
  · intro h
    refine ⟨hB, fun x hx => ?_⟩
    obtain ⟨w, hw, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hj' : j < 256 := by simpa using hj
    have := h i hi j hj'
    rwa [getElem!_pos v i hi, getElem!_pos _ j hj', ← Vector.getElem_toList] at this

theorem zipWith_get {α β γ : Type} [Inhabited α] [Inhabited β] [Inhabited γ] (f : α → β → γ)
    (l₁ : List α) (l₂ : List β) (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    (List.zipWith f l₁ l₂)[i]! = f l₁[i]! l₂[i]! := by
  rw [getElem!_pos _ i (by simp; omega), List.getElem_zipWith, getElem!_pos l₁ i h₁, getElem!_pos l₂ i h₂]

theorem vzip_get {α β γ : Type} [Inhabited α] [Inhabited β] [Inhabited γ] (f : α → β → γ)
    (a : Vector α 256) (b : Vector β 256) (j : ℕ) (hj : j < 256) :
    (Vector.zipWith f a b)[j]! = f a[j]! b[j]! := by
  rw [getElem!_pos _ j hj, Vector.getElem_zipWith, getElem!_pos a j hj, getElem!_pos b j hj]

theorem vmap_get {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (a : Vector α 256) (j : ℕ) (hj : j < 256) :
    (a.map f)[j]! = f a[j]! := by
  rw [getElem!_pos _ j hj, Vector.getElem_map, getElem!_pos a j hj]

theorem vecs_ext {α : Type} [Inhabited α] (l l' : List (Vector α 256)) (hl : l.length = l'.length)
    (h : ∀ i < l.length, ∀ j < 256, (l[i]!)[j]! = (l'[i]!)[j]!) : l = l' := by
  refine List.ext_getElem hl fun i h₁ h₂ => Vector.ext fun j hj => ?_
  have := h i h₁ j hj
  rwa [getElem!_pos l i h₁, getElem!_pos l' i h₂, getElem!_pos _ j hj, getElem!_pos _ j hj] at this


theorem forall_mem_get {α : Type} [Inhabited α] (l : List α) (P : α → Prop) :
    (∀ w ∈ l, P w) ↔ ∀ i < l.length, P l[i]! := by
  constructor
  · intro h i hi
    rw [getElem!_pos l i hi]
    exact h _ (List.getElem_mem hi)
  · intro h w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have := h i hi
    rwa [getElem!_pos l i hi] at this

theorem sigResult_some (p : Params) (ŝ₁ ŝ₂ t₀Hat : List Poly) (y : List IPoly) (w : List Poly) (c : IPoly)
    (zs : List Poly) (hs : List (Vector Bool n)) :
    sigResult p ŝ₁ ŝ₂ t₀Hat y w c = some (zs, hs) ↔
      normRq (addVec (y.map toRq) (ŝ₁.map fun s => nttInv (multiplyNTT (ntt (toRq c)) s))) < p.γ₁ - p.β ∧
      normR ((subVec w (ŝ₂.map fun s => nttInv (multiplyNTT (ntt (toRq c)) s))).map
        fun ri => ri.map (lowBits p.γ₂)) < p.γ₂ - p.β ∧
      normRq (t₀Hat.map fun t => nttInv (multiplyNTT (ntt (toRq c)) t)) < p.γ₂ ∧
      (hs.map fun hi => (hi.toList.filter id).length).sum ≤ p.ω ∧
      zs = addVec (y.map toRq) (ŝ₁.map fun s => nttInv (multiplyNTT (ntt (toRq c)) s)) ∧
      hs = List.zipWith (fun u v => Vector.zipWith (makeHint p.γ₂) u v)
        ((t₀Hat.map fun t => nttInv (multiplyNTT (ntt (toRq c)) t)).map neg)
        (addVec (subVec w (ŝ₂.map fun s => nttInv (multiplyNTT (ntt (toRq c)) s)))
          (t₀Hat.map fun t => nttInv (multiplyNTT (ntt (toRq c)) t))) := by
  unfold sigResult
  dsimp only
  split_ifs with h1 h2
  · simp only [false_iff]
    omega
  · simp only [false_iff]
    rintro ⟨-, -, h3, h4, -, rfl⟩
    omega
  · simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨by omega, by omega, by omega, by omega, rfl, rfl⟩
    · rintro ⟨-, -, -, -, rfl, rfl⟩
      exact ⟨rfl, rfl⟩

theorem hintVecs_get' (H : ℕ → ℕ → Bool) (k i j : ℕ) (hi : i < k) (hj : j < 256) :
    ((hintVecs H k)[i]!)[j]! = H i j := by
  rw [hintVecs, list_map_get _ _ _ (by simpa using hi), getElem!_pos _ i (by simpa using hi),
    List.getElem_range, getElem!_pos _ j hj, Vector.getElem_ofFn]

set_option maxHeartbeats 4000000 in
/-- One attempt against Algorithm 7's iteration with counter `κ`: rind accepts just if it
yields `(z, h)`, and then writes `sigEncode(c̃, z mod± q, h)`. -/
theorem attempt_spec (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L ZP CT OM W1P TAU : Usize) (G2 G B : I32) (bits : U32)
    (hK : P.K = ok K) (hL : P.L = ok L) (hZ : P.Z_PACKED = ok ZP) (hCT : P.CTILDE_LEN = ok CT)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG2 : P.GAMMA2 = ok G2) (hT : P.TAU = ok TAU)
    (hG : P.GAMMA1 = ok G) (hB : P.BETA = ok B) (hbits : P.GAMMA1_BITS = ok bits)
    (p : Params) (b : Bounds)
    (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (hpγ1 : p.γ₁ = 2 ^ bits.val) (hpγ2 : (p.γ₂ : ℤ) = G2.val)
    (hpτ : p.τ = TAU.val) (hpω : p.ω = OM.val) (hpct : p.ctildeLen = CT.val)
    (hγv : (p.γ₂ = 95232 ∧ W1P.val = 192) ∨ (p.γ₂ = 261888 ∧ W1P.val = 128))
    (hbv : bits.val = 17 ∨ bits.val = 19) (hZP : ZP.val = 32 * (bits.val + 1))
    (hGv : G.val = 2 ^ bits.val) (hBη : B.val = p.τ * p.η) (hBv : B.val ≤ 1000)
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 256) (hOv : OM.val ≤ 100)
    (expanded : Slice Coeffs) (hel : K.val * L.val + L.val + K.val + K.val ≤ expanded.length)
    (Ahat : List (List Poly)) (hAl0 : Ahat.length = K.val) (hAl : ∀ i < K.val, (Ahat[i]!).length = L.val)
    (hA : ∀ i < K.val, ∀ m < L.val, ∀ j < 256,
      ((expanded.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ))
    (s1Hat s2Hat t0Hat : List Poly) (s2 : List IPoly)
    (hs1l : s1Hat.length = L.val) (hs2l : s2Hat.length = K.val) (ht0l : t0Hat.length = K.val)
    (hS1 : ∀ m < L.val, nttPoly (expanded.val[K.val * L.val + m]!) = s1Hat[m]! ∧
      ∀ j < 256, |((expanded.val[K.val * L.val + m]!).val[j]!).val| ≤ 75423752)
    (hS2 : ∀ i < K.val, nttPoly (expanded.val[K.val * L.val + L.val + i]!) = s2Hat[i]! ∧
      ∀ j < 256, |((expanded.val[K.val * L.val + L.val + i]!).val[j]!).val| ≤ 75423752)
    (hs2 : ∀ i < K.val, s2Hat[i]! = ntt (toRq (s2[i]!)) ∧ ∀ j < 256, |(s2[i]!)[j]!| ≤ (p.η : ℤ))
    (hT0 : ∀ i < K.val, nttPoly (expanded.val[K.val * L.val + L.val + K.val + i]!) = t0Hat[i]! ∧
      ∀ j < 256, |((expanded.val[K.val * L.val + L.val + K.val + i]!).val[j]!).val| ≤ 75423752)
    (mu rho : Std.Array U8 64#usize) (kappa : U16) (hk : kappa.val + L.val ≤ 2 ^ 16)
    (scratch : Slice Coeffs) (hsc : scratch.length = 2 * L.val + 2 * K.val)
    (sig : Slice U8) (hsig : sig.length = CT.val + L.val * ZP.val + OM.val + K.val)
    (ct : List Byte) (res : Option (List Poly × List (Vector Bool n)))
    (hsi : signIteration p b Ahat s1Hat s2Hat t0Hat (bv mu.val) (bv rho.val) kappa.val = some (ct, res)) :
    mid.mldsa.attempt P expanded mu rho kappa scratch sig ⦃ r =>
      r.2.1.length = scratch.length ∧ r.2.2.length = sig.length ∧
      (r.1 = true ↔ res.isSome) ∧
      (∀ zs hs, res = some (zs, hs) →
        bv r.2.2.val = sigEncode p ct (zs.map fun zi => zi.map fun c => modPm c.val q) hs) ⦄ := by
  rw [signIteration_eq] at hsi
  obtain ⟨c, hc, hres⟩ := Option.map_eq_some_iff.1 hsi
  simp only [Prod.mk.injEq] at hres
  obtain ⟨hct, hres⟩ := hres
  have hγv3 : (p.γ₂ = 95232 ∧ W1P.val = 192 ∧ (q - 1) / (2 * p.γ₂) - 1 = 43) ∨
      (p.γ₂ = 261888 ∧ W1P.val = 128 ∧ (q - 1) / (2 * p.γ₂) - 1 = 15) := by
    rcases hγv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2, by rw [h1]; rfl⟩
    · exact Or.inr ⟨h1, h2, by rw [h1]; rfl⟩
  set yv := expandMask p (bv rho.val) kappa.val with hyv
  have hyl : yv.length = L.val := by rw [hyv]; simp [expandMask, hpl]
  have hw1 : w1Encode p ((((matrixVectorNTT Ahat (yv.map fun yi => ntt (toRq yi))).map nttInv).map
      fun wi => wi.map fun c => (highBits p.γ₂ c).toNat)) =
      w1Bytes p.γ₂ ((q - 1) / (2 * p.γ₂) - 1) K.val Ahat (yHatOf yv) := by
    rw [w1Encode, flatMap_by_index, List.length_map, List.length_map, matrixVectorNTT, List.length_map, hAl0,
      w1Bytes]
    refine List.flatMap_congr fun i hi => ?_
    rw [List.mem_range] at hi
    rw [list_map_get _ _ _ (by simp [hAl0]; exact hi), list_map_get _ _ _ (by simp [hAl0]; exact hi),
      list_map_get _ _ _ (by rw [hAl0]; exact hi)]
    rfl
  have hcm : (signCommit p Ahat (bv mu.val) (bv rho.val) kappa.val).2.2 =
      shake256 (bv mu.val ++ w1Bytes p.γ₂ ((q - 1) / (2 * p.γ₂) - 1) K.val Ahat (yHatOf yv)) CT.val := by
    rw [signCommit]
    dsimp only
    rw [hw1, hpct, H, vgSha3.shake256_eq_vg]
  have hBη' : B.val = TAU.val * p.η := by rw [hBη, hpτ]
  refine WP.spec_mono (attempt_rust_spec havx h P K L ZP CT OM W1P TAU G2 G B bits hK hL hZ hCT hO hW1P hG2 hT hG hB
    hbits p.γ₂ ((q - 1) / (2 * p.γ₂) - 1) p.η hpγ2 hγv3 hbv hZP hGv hBη' hBv hLv hKv hKW hCTv hTv hOv p hpl hpγ1
    expanded hel Ahat hAl hA s1Hat s2Hat t0Hat s2 hS1 hS2 hs2 hT0 mu rho kappa hk scratch hsc sig hsig b.ball c
    (by rw [← hcm, ← hpτ]; exact hc)) ?_
  rintro r ⟨hl1, hl2, hiff, hbytes⟩
  refine ⟨hl1, hl2, ?_⟩
  subst hres
  have hcw : (signCommit p Ahat (bv mu.val) (bv rho.val) kappa.val).2.1 =
      Ahat.map fun row => wRow row (yHatOf yv) := by
    rw [signCommit]
    dsimp only
    rw [matrixVectorNTT, List.map_map]
    rfl
  have hcy : (signCommit p Ahat (bv mu.val) (bv rho.val) kappa.val).1 = yv := by
    rw [signCommit]
  rw [hcw, hcy]
  -- `z`
  have hzl : (addVec (yv.map toRq) (s1Hat.map fun s => nttInv (multiplyNTT (ntt (toRq c)) s))).length = L.val := by
    simp [addVec, hyl, hs1l]
  have hzget : ∀ m < L.val, (addVec (yv.map toRq) (s1Hat.map fun s => nttInv (multiplyNTT (ntt (toRq c)) s)))[m]! =
      zRow (ntt (toRq c)) (s1Hat[m]!) (yv[m]!) := fun m hm => by
    rw [addVec, zipWith_get _ _ _ _ (by simp [hyl]; omega) (by simp [hs1l]; omega),
      list_map_get _ _ _ (by omega), list_map_get _ _ _ (by omega)]
    rfl
  have hβ : p.β = p.τ * p.η := rfl
  have hβ1 : p.β ≤ 1000 := by rw [hβ]; have := hBv; rw [hBη] at this; exact_mod_cast this
  have hγ1 : 2 ^ 17 ≤ p.γ₁ := by
    rw [hpγ1]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hGB : ((p.γ₁ - p.β : ℕ) : ℤ) = G.val - B.val := by
    rw [Nat.cast_sub (by omega), hGv, hBη, hpγ1, hβ]
    push_cast
    ring
  have hZe : normRq (addVec (yv.map toRq) (s1Hat.map fun s => nttInv (multiplyNTT (ntt (toRq c)) s))) <
      p.γ₁ - p.β ↔ ∀ m < L.val, ∀ j < 256,
        (normZq ((zRow (ntt (toRq c)) (s1Hat[m]!) (yv[m]!))[j]!) : ℤ) < G.val - B.val := by
    rw [normRq_lt _ _ (by omega), hzl, ← hGB]
    constructor
    · intro hh m hm j hj
      have := hh m hm j hj
      rw [hzget m hm] at this
      exact_mod_cast this
    · intro hh m hm j hj
      rw [hzget m hm]
      exact_mod_cast hh m hm j hj
  -- `r₀`
  have hwl : (Ahat.map fun row => wRow row (yHatOf yv)).length = K.val := by simp [hAl0]
  have hwget : ∀ i < K.val, (Ahat.map fun row => wRow row (yHatOf yv))[i]! = wRow (Ahat[i]!) (yHatOf yv) :=
    fun i hi => list_map_get _ _ _ (by omega)
  have hcsget : ∀ (l : List Poly), ∀ i < l.length,
      (l.map fun s => nttInv (multiplyNTT (ntt (toRq c)) s))[i]! = csRow (ntt (toRq c)) (l[i]!) :=
    fun l i hi => list_map_get _ _ _ hi
  have hγ2 : 95232 ≤ p.γ₂ := by rcases hγv with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  have hRe : normR ((subVec (Ahat.map fun row => wRow row (yHatOf yv))
      (s2Hat.map fun s => nttInv (multiplyNTT (ntt (toRq c)) s))).map fun ri => ri.map (lowBits p.γ₂)) <
      p.γ₂ - p.β ↔ ∀ i < K.val, ∀ j < 256,
        |lowBits p.γ₂ ((wRow (Ahat[i]!) (yHatOf yv))[j]! - (csRow (ntt (toRq c)) (s2Hat[i]!))[j]!)| <
          (p.γ₂ : ℤ) - B.val := by
    have hl : ((subVec (Ahat.map fun row => wRow row (yHatOf yv))
        (s2Hat.map fun s => nttInv (multiplyNTT (ntt (toRq c)) s))).map fun ri => ri.map (lowBits p.γ₂)).length =
        K.val := by simp [subVec, hAl0, hs2l]
    have hg : ∀ i < K.val, ∀ j < 256, (((subVec (Ahat.map fun row => wRow row (yHatOf yv))
        (s2Hat.map fun s => nttInv (multiplyNTT (ntt (toRq c)) s))).map fun ri => ri.map (lowBits p.γ₂))[i]!)[j]! =
        lowBits p.γ₂ ((wRow (Ahat[i]!) (yHatOf yv))[j]! - (csRow (ntt (toRq c)) (s2Hat[i]!))[j]!) :=
      fun i hi j hj => by
        rw [list_map_get _ _ _ (by simp [subVec, hAl0, hs2l]; omega), subVec,
          zipWith_get _ _ _ _ (by rw [hwl]; exact hi) (by simp [hs2l]; omega), hwget i hi,
          hcsget _ i (by omega), vmap_get _ _ _ hj, sub, vzip_get _ _ _ _ hj]
    have hBβ : B.val = (p.β : ℤ) := by rw [hBη, hβ]; push_cast; ring
    rw [normR_lt _ _ (by omega), forall_mem_get, hl]
    constructor
    · intro hh i hi j hj
      have := hh i hi j hj
      rw [hg i hi j hj] at this
      rw [hBβ, abs_lt]
      omega
    · intro hh i hi j hj
      have := hh i hi j hj
      rw [hg i hi j hj]
      rw [hBβ, abs_lt] at this
      omega
  -- `c t₀`
  have hCe : normRq (t0Hat.map fun t => nttInv (multiplyNTT (ntt (toRq c)) t)) < p.γ₂ ↔
      ∀ i < K.val, ∀ j < 256, (normZq ((csRow (ntt (toRq c)) (t0Hat[i]!))[j]!) : ℤ) < p.γ₂ := by
    rw [normRq_lt _ _ (by omega), List.length_map, ht0l]
    constructor
    · intro hh i hi j hj
      have := hh i hi j hj
      rw [hcsget _ i (by omega)] at this
      exact_mod_cast this
    · intro hh i hi j hj
      rw [hcsget _ i (by omega)]
      exact_mod_cast hh i hi j hj
  -- The hints
  have hHe : List.zipWith (fun u v => Vector.zipWith (makeHint p.γ₂) u v)
      ((t0Hat.map fun t => nttInv (multiplyNTT (ntt (toRq c)) t)).map neg)
      (addVec (subVec (Ahat.map fun row => wRow row (yHatOf yv))
        (s2Hat.map fun s => nttInv (multiplyNTT (ntt (toRq c)) s)))
        (t0Hat.map fun t => nttInv (multiplyNTT (ntt (toRq c)) t))) =
      hintVecs (hintOf p.γ₂ Ahat (yHatOf yv) (ntt (toRq c)) s2Hat t0Hat) K.val := by
    refine vecs_ext _ _ (by simp [addVec, subVec, hintVecs, hAl0, hs2l, ht0l]) fun i hi j hj => ?_
    have hi' : i < K.val := by simpa [addVec, subVec, hAl0, hs2l, ht0l] using hi
    rw [hintVecs_get' _ _ _ _ hi' hj, hintOf,
      zipWith_get _ _ _ _ (by simp [ht0l]; omega) (by simp [addVec, subVec, hAl0, hs2l, ht0l]; omega),
      list_map_get _ _ _ (by simp [ht0l]; omega), hcsget _ i (by omega), vzip_get _ _ _ _ hj, neg,
      vmap_get _ _ _ hj, addVec, zipWith_get _ _ _ _ (by simp [subVec, hAl0, hs2l]; omega) (by simp [ht0l]; omega),
      hcsget _ i (by omega), add, vzip_get _ _ _ _ hj, subVec,
      zipWith_get _ _ _ _ (by rw [hwl]; exact hi') (by simp [hs2l]; omega), hwget i hi',
      hcsget _ i (by omega), sub, vzip_get _ _ _ _ hj]
  constructor
  · constructor
    · intro hacc
      obtain ⟨hz, hr, hct0, hom⟩ := hiff.mp hacc
      rw [Option.isSome_iff_exists]
      exact ⟨_, (sigResult_some _ _ _ _ _ _ _ _ _).2 ⟨hZe.2 hz, hRe.2 hr, hCe.2 hct0,
        by rw [hHe, hpω]; exact hom, rfl, rfl⟩⟩
    · intro hsome
      obtain ⟨⟨zs, hs⟩, hss⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨hz, hr, hct0, hom, -, rfl⟩ := (sigResult_some _ _ _ _ _ _ _ _ _).1 hss
      rw [hHe, hpω] at hom
      exact hiff.mpr ⟨hZe.1 hz, hRe.1 hr, hCe.1 hct0, hom⟩
  · intro zs hs hss
    obtain ⟨hz, hr, hct0, hom, rfl, rfl⟩ := (sigResult_some _ _ _ _ _ _ _ _ _).1 hss
    rw [hHe, hpω] at hom
    have hzf : ((addVec (yv.map toRq) (s1Hat.map fun s => nttInv (multiplyNTT (ntt (toRq c)) s))).map
        fun zi => zi.map fun c => modPm c.val q).flatMap (bitPack · (p.γ₁ - 1) p.γ₁) =
        (List.range L.val).flatMap (zBytes (ntt (toRq c)) s1Hat yv bits.val) := by
      rw [flatMap_by_index, List.length_map, hzl]
      refine List.flatMap_congr fun m hm => ?_
      rw [List.mem_range] at hm
      rw [list_map_get _ _ _ (by rw [hzl]; exact hm), hzget m hm, zBytes, hpγ1]
    rw [hbytes (hiff.mpr ⟨hZe.1 hz, hRe.1 hr, hCe.1 hct0, hom⟩), sigEncode, ← hct, hcm, hzf, hHe, hpω, hpk]

/-! ## The rejection sampling loop -/

theorem body_true {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (expanded : Slice Coeffs)
    (mu rho : Std.Array U8 64#usize) (scratch : Slice Coeffs) (sig : Slice U8) (kappa : Usize) :
    mid.mldsa.sign_internal_loop.body P expanded mu rho scratch sig true kappa =
      ok (ControlFlow.done (scratch, sig, true)) := by
  simp only [mid.mldsa.sign_internal_loop.body, ↓reduceIte]

/-- What one attempt does, against Algorithm 7's iteration with its counter. -/
def AttemptSpec {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (L : Usize) (expanded : Slice Coeffs)
    (mu rho : Std.Array U8 64#usize) (scrLen sigLen : ℕ) (p : Params) (b : Bounds) (Ahat : List (List Poly))
    (s1Hat s2Hat t0Hat : List Poly) : Prop :=
  ∀ (kappa : U16) (scratch : Slice Coeffs) (sig : Slice U8) (ct : List Byte)
    (res : Option (List Poly × List (Vector Bool n))),
    kappa.val + L.val ≤ 2 ^ 16 → scratch.length = scrLen → sig.length = sigLen →
    signIteration p b Ahat s1Hat s2Hat t0Hat (bv mu.val) (bv rho.val) kappa.val = some (ct, res) →
    mid.mldsa.attempt P expanded mu rho kappa scratch sig ⦃ r =>
      r.2.1.length = scrLen ∧ r.2.2.length = sigLen ∧ (r.1 = true ↔ res.isSome) ∧
      (∀ zs hs, res = some (zs, hs) →
        bv r.2.2.val = sigEncode p ct (zs.map fun zi => zi.map fun c => modPm c.val q) hs) ⦄

theorem body_false_spec {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (L : Usize) (hL : P.L = ok L)
    (expanded : Slice Coeffs) (mu rho : Std.Array U8 64#usize) (scrLen sigLen : ℕ)
    (p : Params) (b : Bounds) (Ahat : List (List Poly)) (s1Hat s2Hat t0Hat : List Poly)
    (hatt : AttemptSpec P L expanded mu rho scrLen sigLen p b Ahat s1Hat s2Hat t0Hat)
    (kappa : Usize) (scratch : Slice Coeffs) (sig : Slice U8) (ct : List Byte)
    (res : Option (List Poly × List (Vector Bool n))) (hb : kappa.val + L.val ≤ 65535)
    (hsc : scratch.length = scrLen) (hsig : sig.length = sigLen)
    (hsi : signIteration p b Ahat s1Hat s2Hat t0Hat (bv mu.val) (bv rho.val) kappa.val = some (ct, res)) :
    mid.mldsa.sign_internal_loop.body P expanded mu rho scratch sig false kappa ⦃ r =>
      ∃ s1 g1 a1 k1, r = ControlFlow.cont (s1, g1, a1, k1) ∧ k1.val = kappa.val + L.val ∧
        s1.length = scrLen ∧ g1.length = sigLen ∧ (a1 = true ↔ res.isSome) ∧
        (∀ zs hs, res = some (zs, hs) →
          bv g1.val = sigEncode p ct (zs.map fun zi => zi.map fun c => modPm c.val q) hs) ⦄ := by
  have hk16 : (UScalar.cast UScalarTy.U16 kappa).val = kappa.val := by
    rw [UScalar.cast_val_eq]
    simp [UScalarTy.numBits]
    omega
  unfold mid.mldsa.sign_internal_loop.body
  simp only [Bool.false_eq_true, ↓reduceIte, hL, bind_ok, lift, mid.mldsa.MAX_KAPPA]
  step as ⟨i1, hi1⟩
  rw [ite_eq_left (by scalar_tac)]
  step with hatt (UScalar.cast UScalarTy.U16 kappa) scratch sig ct res (by rw [hk16]; omega) hsc hsig
    (by rw [hk16]; exact hsi) as ⟨acc, scratch1, sig1, hl1, hl2, hacc, hbytes⟩
  step as ⟨kappa1, hk1⟩
  exact ⟨_, _, _, _, rfl, hk1, hl1, hl2, hacc, hbytes⟩

/-- Given what each attempt does, rind's loop from counter `κ` signs as Algorithm 7's loop
from `κ` with `iters` iterations left, while `κ` stays below `MAX_KAPPA`. -/
theorem sign_loop_spec {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (L : Usize) (hL : P.L = ok L)
    (expanded : Slice Coeffs) (mu rho : Std.Array U8 64#usize) (scrLen sigLen : ℕ)
    (p : Params) (b : Bounds) (hpl : p.ℓ = L.val) (Ahat : List (List Poly)) (s1Hat s2Hat t0Hat : List Poly)
    (hatt : AttemptSpec P L expanded mu rho scrLen sigLen p b Ahat s1Hat s2Hat t0Hat) :
    ∀ (iters : ℕ) (kappa : Usize) (scratch : Slice Coeffs) (sig : Slice U8) (ct : List Byte) (zs : List Poly)
      (hs : List (Vector Bool n)), scratch.length = scrLen → sig.length = sigLen →
      kappa.val + iters * L.val ≤ 65535 →
      signLoop p b Ahat s1Hat s2Hat t0Hat (bv mu.val) (bv rho.val) iters kappa.val = some (ct, zs, hs) →
      mid.mldsa.sign_internal_loop P expanded mu scratch sig rho false kappa ⦃ r =>
        r.1.length = scrLen ∧ r.2.1.length = sigLen ∧ r.2.2 = true ∧
        bv r.2.1.val = sigEncode p ct (zs.map fun zi => zi.map fun c => modPm c.val q) hs ⦄ := by
  intro iters
  induction iters with
  | zero =>
    intro kappa scratch sig ct zs hs _ _ _ hsl
    simp [signLoop] at hsl
  | succ iters ih =>
    intro kappa scratch sig ct zs hs hsc hsig hb hsl
    rw [signLoop] at hsl
    obtain ⟨⟨ct', res⟩, hsi, hrest⟩ := Option.bind_eq_some_iff.1 hsl
    unfold mid.mldsa.sign_internal_loop
    rw [loop]
    apply WP.spec_bind (body_false_spec P L hL expanded mu rho scrLen sigLen p b Ahat s1Hat s2Hat t0Hat hatt
      kappa scratch sig ct' res (by rw [Nat.succ_mul] at hb; omega) hsc hsig hsi)
    rintro r ⟨s1, g1, a1, k1, rfl, hk1, hl1, hl2, hacc, hbytes⟩
    cases res with
    | some zh =>
      obtain ⟨z, h'⟩ := zh
      simp only at hrest
      obtain ⟨rfl, rfl, rfl⟩ := hrest
      have ha1 : a1 = true := hacc.mpr rfl
      subst ha1
      simp only
      rw [loop]
      simp only [body_true, bind_ok, WP.spec_ok]
      exact ⟨hl1, hl2, trivial, hbytes _ _ rfl⟩
    | none =>
      have ha1 : a1 = false := by simpa using hacc
      subst ha1
      exact ih k1 s1 g1 ct zs hs hl1 hl2 (by rw [hk1]; rw [Nat.succ_mul] at hb; omega)
        (by rw [hk1, ← hpl]; exact hrest)

/-! ## `sign_internal` -/

set_option maxHeartbeats 4000000 in
/-- `sign_internal` is FIPS 204's `ML-DSA.Sign_internal` from `μ` on (`signMu`): when that
returns `σ` within bounds whose signing loop fits below `MAX_KAPPA`, rind returns `Ok` and `σ`. -/
theorem sign_internal_spec (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L ZP CT OM W1P TAU : Usize) (G2 G B : I32) (bits : U32)
    (hK : P.K = ok K) (hL : P.L = ok L) (hZ : P.Z_PACKED = ok ZP) (hCT : P.CTILDE_LEN = ok CT)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG2 : P.GAMMA2 = ok G2) (hT : P.TAU = ok TAU)
    (hG : P.GAMMA1 = ok G) (hB : P.BETA = ok B) (hbits : P.GAMMA1_BITS = ok bits)
    (p : Params) (b : Bounds)
    (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (hpγ1 : p.γ₁ = 2 ^ bits.val) (hpγ2 : (p.γ₂ : ℤ) = G2.val)
    (hpτ : p.τ = TAU.val) (hpω : p.ω = OM.val) (hpct : p.ctildeLen = CT.val)
    (hγv : (p.γ₂ = 95232 ∧ W1P.val = 192) ∨ (p.γ₂ = 261888 ∧ W1P.val = 128))
    (hbv : bits.val = 17 ∨ bits.val = 19) (hZP : ZP.val = 32 * (bits.val + 1))
    (hGv : G.val = 2 ^ bits.val) (hBη : B.val = p.τ * p.η) (hBv : B.val ≤ 1000)
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 256) (hOv : OM.val ≤ 100) (hsign : b.sign * L.val ≤ 65535)
    (sk : Slice U8) (hskl : 64 ≤ sk.length) (expanded : Slice Coeffs) (hold : Holds p b (bv sk.val) expanded)
    (mu : Std.Array U8 64#usize) (rnd : Std.Array U8 32#usize)
    (scratch : Slice Coeffs) (hsc : scratch.length = 2 * L.val + 2 * K.val)
    (sig : Slice U8) (hsig : sig.length = CT.val + L.val * ZP.val + OM.val + K.val)
    (σ : List Byte) (hσ : signMu p b (bv sk.val) (bv mu.val) (bv rnd.val) = some σ) :
    mid.mldsa.sign_internal P sk expanded mu rnd scratch sig ⦃ r =>
      r.1 = .Ok () ∧ bv r.2.2.val = σ ∧ r.2.1.length = scratch.length ∧ r.2.2.length = sig.length ⦄ := by
  generalize hd : skDecode p (bv sk.val) = dec at hσ
  obtain ⟨ρ, Kb, tr, s1, s2, t0⟩ := dec
  simp only [signMu, hd, Option.bind_eq_bind, Option.pure_def] at hσ
  obtain ⟨Ahat, hAe, hσ⟩ := Option.bind_eq_some_iff.1 hσ
  obtain ⟨⟨ct, zs, hh⟩, hloop, hσ⟩ := Option.bind_eq_some_iff.1 hσ
  simp only [Option.some.injEq] at hσ
  obtain ⟨hel, hA, hS1, hS2, hs2η, hT0⟩ := hold ρ Kb tr s1 s2 t0 hd Ahat hAe
  have hd' := hd
  simp only [skDecode, Prod.mk.injEq] at hd'
  obtain ⟨-, hKb, -, hs1d, hs2d, ht0d⟩ := hd'
  have hs1l : s1.length = L.val := by rw [← hs1d, hpl.symm]; simp [pieces]
  have hs2l : s2.length = K.val := by rw [← hs2d, hpk.symm]; simp [pieces]
  have ht0l : t0.length = K.val := by rw [← ht0d, hpk.symm]; simp [pieces]
  obtain ⟨hAl0, hAl⟩ := expandA_lengths p b ρ Ahat hAe
  rw [hpk, hpl] at hel hA hS1 hS2 hT0 hAl
  rw [hpk] at hAl0 hs2η
  have hS1' : ∀ m < L.val, nttPoly (expanded.val[K.val * L.val + m]!) = (s1.map fun s => ntt (toRq s))[m]! ∧
      ∀ j < 256, |((expanded.val[K.val * L.val + m]!).val[j]!).val| ≤ 75423752 := fun m hm => by
    rw [list_map_get _ _ _ (by omega)]; exact hS1 m hm
  have hS2' : ∀ i < K.val, nttPoly (expanded.val[K.val * L.val + L.val + i]!) = (s2.map fun s => ntt (toRq s))[i]! ∧
      ∀ j < 256, |((expanded.val[K.val * L.val + L.val + i]!).val[j]!).val| ≤ 75423752 := fun i hi => by
    rw [list_map_get _ _ _ (by omega)]; exact hS2 i hi
  have hs2' : ∀ i < K.val, (s2.map fun s => ntt (toRq s))[i]! = ntt (toRq (s2[i]!)) ∧
      ∀ j < 256, |(s2[i]!)[j]!| ≤ (p.η : ℤ) := fun i hi => ⟨list_map_get _ _ _ (by omega), hs2η i hi⟩
  have hT0' : ∀ i < K.val, nttPoly (expanded.val[K.val * L.val + L.val + K.val + i]!) =
      (t0.map fun s => ntt (toRq s))[i]! ∧
      ∀ j < 256, |((expanded.val[K.val * L.val + L.val + K.val + i]!).val[j]!).val| ≤ 75423752 := fun i hi => by
    rw [list_map_get _ _ _ (by omega)]; exact hT0 i hi
  have hatt : ∀ rho : Std.Array U8 64#usize, AttemptSpec P L expanded mu rho (2 * L.val + 2 * K.val)
      (CT.val + L.val * ZP.val + OM.val + K.val) p b Ahat (s1.map fun s => ntt (toRq s))
      (s2.map fun s => ntt (toRq s)) (t0.map fun s => ntt (toRq s)) :=
    fun rho kappa scratch sig ct res hk hsc hsig hsi => WP.spec_mono (attempt_spec havx h P K L ZP CT OM W1P TAU G2 G B bits hK hL hZ hCT hO hW1P hG2 hT hG hB hbits p b hpk hpl
        hpγ1 hpγ2 hpτ hpω hpct hγv hbv hZP hGv hBη hBv hLv hKv hKW hCTv hTv hOv expanded hel Ahat hAl0 hAl hA
        _ _ _ s2 (by simp [hs1l]) (by simp [hs2l]) (by simp [ht0l]) hS1' hS2' hs2' hT0' mu rho kappa hk scratch
        hsc sig hsig ct res hsi) fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1.trans hsc, h2.trans hsig, h3, h4⟩
  obtain ⟨g, hg⟩ := hmcdt
  unfold mid.mldsa.sign_internal
  simp only [hg, bind_ok, lift, mid.mldsa.SEED_LEN]
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hsp⟩
  step as ⟨i, hi⟩
  step as ⟨s, hs, hsl⟩
  step with sponge_absorb_spec h (by decide) sp [] hsp s as ⟨sp1, hsp1⟩
  step with sponge_absorb_spec h (by decide) sp1 _ hsp1 rnd.to_slice as ⟨sp2, hsp2⟩
  step with sponge_absorb_spec h (by decide) sp2 _ hsp2 mu.to_slice as ⟨sp3, hsp3⟩
  step with shake_new_spec (by decide) sp3 _ hsp3 as ⟨xof, hxof⟩
  simp only [Std.Array.to_slice_mut]
  step with shake_read_spec h (by decide) xof _ 0 hxof as ⟨xof1, s5, hs5l, hs5, _⟩
  have hl64 : (Std.Array.repeat 64#usize 0#u8).to_slice.length = 64 := by simp [Slice.length, Std.Array.to_slice]
  have hb5 : ((Std.Array.repeat 64#usize 0#u8).from_slice s5).val = s5.val :=
    Std.Array.from_slice_val _ _ (by rw [show s5.val.length = s5.length from rfl, hs5l, hl64]; rfl)
  have hrho : bv ((Std.Array.repeat 64#usize 0#u8).from_slice s5).val = H (Kb ++ bv rnd.val ++ bv mu.val) 64 := by
    have hsv : bv s.val = Kb := by
      rw [hs, hi, List.slice, ← hKb]
      simp [bv, List.map_take, List.map_drop]
    rw [hb5, hs5, List.drop_zero, Nat.zero_add, hl64, List.nil_append, hsv, Std.Array.val_to_slice,
      Std.Array.val_to_slice, H, vgSha3.shake256_eq_vg]
    rfl
  step with sign_loop_spec P L hL expanded mu _ (2 * L.val + 2 * K.val) (CT.val + L.val * ZP.val + OM.val + K.val)
    p b hpl Ahat _ _ _ (hatt _) b.sign 0#usize scratch sig ct zs hh hsc hsig (by simp; omega)
    (by rw [hrho]; exact hloop) as ⟨scratch1, sig1, acc, hl1, hl2, hacc, hbytes⟩
  simp only [hacc, ↓reduceIte, WP.spec_ok]
  exact ⟨trivial, hbytes.trans hσ, hl1.trans hsc.symm, hl2.trans hsig.symm⟩

/-- `sign_internal_spec` from a parameter set's constants. -/
theorem sign_set_fips (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L TAU OM CT : Usize) (ETA G2 G : I32) (bits : U32) (hP : IsSet P K L TAU OM CT ETA G2 bits)
    (hGd : mid.mldsa.Params.GAMMA1.default P = ok G) (hGv : G.val = 2 ^ bits.val)
    (p : Params) (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (hpτ : p.τ = TAU.val) (hpω : p.ω = OM.val)
    (hpct : p.ctildeLen = CT.val) (hpγ1 : p.γ₁ = 2 ^ bits.val) (hpγ2 : (p.γ₂ : ℤ) = G2.val)
    (hpη : (p.η : ℤ) = ETA.val)
    (hbv : bits.val = 17 ∨ bits.val = 19) (hG2v : G2.val = 95232 ∨ G2.val = 261888)
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8)
    (hKW : K.val * (if G2.val = 95232 then 192 else 128) ≤ 1024) (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 64)
    (hOv : OM.val ≤ 100) (hE : 0 ≤ ETA.val ∧ ETA.val ≤ 4)
    (b : Bounds) (hsign : b.sign * L.val ≤ 65535)
    (sk : Slice U8) (hskl : 64 ≤ sk.length) (expanded : Slice Coeffs) (hold : Holds p b (bv sk.val) expanded)
    (mu : Std.Array U8 64#usize) (rnd : Std.Array U8 32#usize)
    (scratch : Slice Coeffs) (hsc : scratch.length = 2 * L.val + 2 * K.val)
    (sig : Slice U8) (hsig : sig.length = p.sigLen)
    (σ : List Byte) (hσ : signMu p b (bv sk.val) (bv mu.val) (bv rnd.val) = some σ) :
    mid.mldsa.sign_internal P sk expanded mu rnd scratch sig ⦃ r =>
      r.1 = .Ok () ∧ bv r.2.2.val = σ ∧ r.2.1.length = scratch.length ∧ r.2.2.length = sig.length ⦄ := by
  obtain ⟨ZP, hZd, hZv⟩ := eq_ok_of_spec (z_packed_default P bits hP.GAMMA1_BITS hbv)
  obtain ⟨W1P, hWd, hWv⟩ := eq_ok_of_spec (w1_packed_default P G2 hP.GAMMA2 hG2v)
  obtain ⟨B, hBd, hBv⟩ := eq_ok_of_spec (beta_default P TAU ETA hP.TAU hP.ETA hTv hE)
  have hγv : (p.γ₂ = 95232 ∧ W1P.val = 192) ∨ (p.γ₂ = 261888 ∧ W1P.val = 128) := by
    rcases hWv with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨by omega, e2⟩
    · exact Or.inr ⟨by omega, e2⟩
  have hKW' : K.val * W1P.val ≤ 1024 := by
    rcases hWv with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e2]; rw [ite_eq_left e1] at hKW; exact hKW
    · rw [e2]; rw [ite_eq_right (by omega)] at hKW; exact hKW
  have hBη : B.val = p.τ * p.η := by
    rw [hBv, hpτ, hpη]
  have hB1 : B.val ≤ 1000 := by
    rw [hBv]
    have : (TAU.val : ℤ) ≤ 64 := by exact_mod_cast hTv
    nlinarith [hE.1, hE.2]
  have hlenZ : 32 * (1 + bitlen (2 ^ bits.val - 1)) = ZP.val := by
    rcases hbv with e | e <;> rw [hZv, e] <;> decide
  have hsigLen : p.sigLen = CT.val + L.val * ZP.val + OM.val + K.val := by
    unfold Params.sigLen
    rw [hpct, hpl, hpγ1, hpω, hpk, ← hlenZ]
    ring
  exact sign_internal_spec havx h hmcdt P K L ZP CT OM W1P TAU G2 G B bits hP.K hP.L (hP.Z_PACKED.trans hZd)
    hP.CTILDE_LEN hP.OMEGA (hP.W1_PACKED.trans hWd) hP.GAMMA2 hP.TAU (hP.GAMMA1.trans hGd)
    (hP.BETA.trans hBd) hP.GAMMA1_BITS p b hpk hpl hpγ1 hpγ2 hpτ hpω hpct hγv hbv hZv hGv hBη hB1 hLv hKv
    hKW' hCTv (by omega) hOv hsign sk hskl expanded hold mu rnd scratch hsc sig (hsig.trans hsigLen) σ hσ

/-- ML-DSA-44's `sign_internal` is FIPS 204's `ML-DSA.Sign_internal` from `μ` on:
when that returns `σ`, within bounds whose signing loop fits below `MAX_KAPPA`, so does rind. -/
theorem sign_mu_44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (hP : Is44 P)
    (b : Bounds) (hsign : b.sign * 4 ≤ 65535) (sk : Slice U8) (hskl : 64 ≤ sk.length)
    (expanded : Slice Coeffs) (hold : Holds mlDsa44 b (bv sk.val) expanded)
    (mu : Std.Array U8 64#usize) (rnd : Std.Array U8 32#usize)
    (scratch : Slice Coeffs) (hsc : scratch.length = 16) (sig : Slice U8) (hsig : sig.length = 2420)
    (σ : List Byte) (hσ : signMu mlDsa44 b (bv sk.val) (bv mu.val) (bv rnd.val) = some σ) :
    mid.mldsa.sign_internal P sk expanded mu rnd scratch sig ⦃ r =>
      r.1 = .Ok () ∧ bv r.2.2.val = σ ∧ r.2.1.length = 16 ∧ r.2.2.length = 2420 ⦄ := by
  rw [← hsc, ← hsig]
  exact sign_set_fips havx h hmcdt P _ _ _ _ _ _ _ _ _ hP (gamma1_default_17 P hP.GAMMA1_BITS) (by decide)
    mlDsa44 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) b hsign sk hskl expanded hold mu rnd scratch
    hsc sig hsig σ hσ

/-- ML-DSA-65's, as `sign_mu_44`. -/
theorem sign_mu_65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (hP : Is65 P)
    (b : Bounds) (hsign : b.sign * 5 ≤ 65535) (sk : Slice U8) (hskl : 64 ≤ sk.length)
    (expanded : Slice Coeffs) (hold : Holds mlDsa65 b (bv sk.val) expanded)
    (mu : Std.Array U8 64#usize) (rnd : Std.Array U8 32#usize)
    (scratch : Slice Coeffs) (hsc : scratch.length = 22) (sig : Slice U8) (hsig : sig.length = 3309)
    (σ : List Byte) (hσ : signMu mlDsa65 b (bv sk.val) (bv mu.val) (bv rnd.val) = some σ) :
    mid.mldsa.sign_internal P sk expanded mu rnd scratch sig ⦃ r =>
      r.1 = .Ok () ∧ bv r.2.2.val = σ ∧ r.2.1.length = 22 ∧ r.2.2.length = 3309 ⦄ := by
  rw [← hsc, ← hsig]
  exact sign_set_fips havx h hmcdt P _ _ _ _ _ _ _ _ _ hP (gamma1_default_19 P hP.GAMMA1_BITS) (by decide)
    mlDsa65 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) b hsign sk hskl expanded hold mu rnd scratch
    hsc sig hsig σ hσ

/-- ML-DSA-87's, as `sign_mu_44`. -/
theorem sign_mu_87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (hP : Is87 P)
    (b : Bounds) (hsign : b.sign * 7 ≤ 65535) (sk : Slice U8) (hskl : 64 ≤ sk.length)
    (expanded : Slice Coeffs) (hold : Holds mlDsa87 b (bv sk.val) expanded)
    (mu : Std.Array U8 64#usize) (rnd : Std.Array U8 32#usize)
    (scratch : Slice Coeffs) (hsc : scratch.length = 30) (sig : Slice U8) (hsig : sig.length = 4627)
    (σ : List Byte) (hσ : signMu mlDsa87 b (bv sk.val) (bv mu.val) (bv rnd.val) = some σ) :
    mid.mldsa.sign_internal P sk expanded mu rnd scratch sig ⦃ r =>
      r.1 = .Ok () ∧ bv r.2.2.val = σ ∧ r.2.1.length = 30 ∧ r.2.2.length = 4627 ⦄ := by
  rw [← hsc, ← hsig]
  exact sign_set_fips havx h hmcdt P _ _ _ _ _ _ _ _ _ hP (gamma1_default_19 P hP.GAMMA1_BITS) (by decide)
    mlDsa87 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) b hsign sk hskl expanded hold mu rnd scratch
    hsc sig hsig σ hσ

/-! ## What a returned signature is, without termination

The theorems above assume bounds within which every loop finishes. Those below
assume one only for `ExpandA`, which key generation and loading supply:
whenever rind returns a signature, some `SampleInBall` and signing-loop bounds
make `ML-DSA.Sign_internal` return it. -/

theorem ballLoop_append (τ : ℕ) (hb : Array Bool) : ∀ (l l' : List Byte) (c x : IPoly) (i : ℕ),
    ballLoop τ hb c i l = some x → ballLoop τ hb c i (l ++ l') = some x := by
  intro l
  induction l with
  | nil =>
    intro l' c x i hx
    by_cases hi : 256 ≤ i
    · rw [ballLoop_done τ hb c i hi] at hx
      rw [ballLoop_done τ hb c i hi]
      exact hx
    · rw [ballLoop_nil τ hb c i (by omega)] at hx
      cases hx
  | cons j l ih =>
    intro l' c x i hx
    rw [List.cons_append]
    by_cases hi : 256 ≤ i
    · rw [ballLoop_done τ hb c i hi] at hx
      rw [ballLoop_done τ hb c i hi]
      exact hx
    · by_cases hj : i < j.toNat
      · rw [ballLoop_skip τ hb c i j l (by omega) hj] at hx
        rw [ballLoop_skip τ hb c i j _ (by omega) hj]
        exact ih l' c x i hx
      · rw [ballLoop_take τ hb c i j l (by omega) (by omega)] at hx
        rw [ballLoop_take τ hb c i j _ (by omega) (by omega)]
        exact ih l' _ x _ hx

/-- `SampleInBall` returns within a larger bound what it returns within a
smaller one. -/
theorem sampleInBall_mono (τ bound bound' : ℕ) (ρ : List Byte) (c : IPoly) (hle : bound ≤ bound')
    (h : sampleInBall τ bound ρ = some c) : sampleInBall τ bound' ρ = some c := by
  have hl : ∀ m, (H ρ m).length = m := fun m => by
    rw [H, vgSha3.shake256_eq_vg, MlDsaExpandS.length_shake256]
  have ht : (H ρ bound').take bound = H ρ bound := by
    rw [H, H, vgSha3.shake256_eq_vg, vgSha3.shake256_eq_vg, MlDsaExpandS.shake256_take _ _ _ hle]
  unfold sampleInBall at h ⊢
  dsimp only at h ⊢
  rw [hl] at h ⊢
  by_cases h8 : bound < 8
  · rw [ite_eq_left h8] at h
    cases h
  rw [ite_eq_right h8] at h
  rw [ite_eq_right (by omega)]
  have hsplit : H ρ bound' = H ρ bound ++ (H ρ bound').drop bound := by
    conv_lhs => rw [← List.take_append_drop bound (H ρ bound')]
    rw [ht]
  rw [hsplit, List.take_append_of_le_length (by rw [hl]; omega),
    List.drop_append_of_le_length (by rw [hl]; omega)]
  exact ballLoop_append τ _ _ _ _ _ _ h

/-- An iteration of Algorithm 7's loop reads only `b.ball` of its bounds,
and returns within a larger one what it returns within a smaller one. -/
theorem signIteration_mono (p : Params) (b b' : Bounds) (hle : b.ball ≤ b'.ball) (Ahat : List (List Poly))
    (s1Hat s2Hat t0Hat : List Poly) (μ ρ'' : List Byte) (κ : ℕ)
    (x : List Byte × Option (List Poly × List (Vector Bool n)))
    (h : signIteration p b Ahat s1Hat s2Hat t0Hat μ ρ'' κ = some x) :
    signIteration p b' Ahat s1Hat s2Hat t0Hat μ ρ'' κ = some x := by
  rw [signIteration_eq] at h ⊢
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [sampleInBall_mono _ _ _ _ _ hle hc]
  rfl

/-- Algorithm 7's loop, as `signIteration_mono`. -/
theorem signLoop_mono (p : Params) (b b' : Bounds) (hle : b.ball ≤ b'.ball) (Ahat : List (List Poly))
    (s1Hat s2Hat t0Hat : List Poly) (μ ρ'' : List Byte) :
    ∀ (iters κ : ℕ) (x : List Byte × List Poly × List (Vector Bool n)),
      signLoop p b Ahat s1Hat s2Hat t0Hat μ ρ'' iters κ = some x →
      signLoop p b' Ahat s1Hat s2Hat t0Hat μ ρ'' iters κ = some x := by
  intro iters
  induction iters with
  | zero =>
    intro κ x h
    simp [signLoop] at h
  | succ iters ih =>
    intro κ x h
    rw [signLoop] at h ⊢
    obtain ⟨⟨ct, res⟩, hsi, hrest⟩ := Option.bind_eq_some_iff.1 h
    rw [signIteration_mono p b b' hle _ _ _ _ _ _ κ _ hsi]
    cases res with
    | some zh => exact hrest
    | none => exact ih _ _ hrest

set_option maxHeartbeats 4000000 in
/-- One attempt, whenever it returns, against Algorithm 7's iteration with
counter `κ` within some `SampleInBall` bound. -/
theorem attempt_returns (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L ZP CT OM W1P TAU : Usize) (G2 G B : I32) (bits : U32)
    (hK : P.K = ok K) (hL : P.L = ok L) (hZ : P.Z_PACKED = ok ZP) (hCT : P.CTILDE_LEN = ok CT)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG2 : P.GAMMA2 = ok G2) (hT : P.TAU = ok TAU)
    (hG : P.GAMMA1 = ok G) (hB : P.BETA = ok B) (hbits : P.GAMMA1_BITS = ok bits)
    (p : Params) (b : Bounds)
    (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (hpγ1 : p.γ₁ = 2 ^ bits.val) (hpγ2 : (p.γ₂ : ℤ) = G2.val)
    (hpτ : p.τ = TAU.val) (hpω : p.ω = OM.val) (hpct : p.ctildeLen = CT.val)
    (hγv : (p.γ₂ = 95232 ∧ W1P.val = 192) ∨ (p.γ₂ = 261888 ∧ W1P.val = 128))
    (hbv : bits.val = 17 ∨ bits.val = 19) (hZP : ZP.val = 32 * (bits.val + 1))
    (hGv : G.val = 2 ^ bits.val) (hBη : B.val = p.τ * p.η) (hBv : B.val ≤ 1000)
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 256) (hOv : OM.val ≤ 100)
    (expanded : Slice Coeffs) (hel : K.val * L.val + L.val + K.val + K.val ≤ expanded.length)
    (Ahat : List (List Poly)) (hAl0 : Ahat.length = K.val) (hAl : ∀ i < K.val, (Ahat[i]!).length = L.val)
    (hA : ∀ i < K.val, ∀ m < L.val, ∀ j < 256,
      ((expanded.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ))
    (s1Hat s2Hat t0Hat : List Poly) (s2 : List IPoly)
    (hs1l : s1Hat.length = L.val) (hs2l : s2Hat.length = K.val) (ht0l : t0Hat.length = K.val)
    (hS1 : ∀ m < L.val, nttPoly (expanded.val[K.val * L.val + m]!) = s1Hat[m]! ∧
      ∀ j < 256, |((expanded.val[K.val * L.val + m]!).val[j]!).val| ≤ 75423752)
    (hS2 : ∀ i < K.val, nttPoly (expanded.val[K.val * L.val + L.val + i]!) = s2Hat[i]! ∧
      ∀ j < 256, |((expanded.val[K.val * L.val + L.val + i]!).val[j]!).val| ≤ 75423752)
    (hs2 : ∀ i < K.val, s2Hat[i]! = ntt (toRq (s2[i]!)) ∧ ∀ j < 256, |(s2[i]!)[j]!| ≤ (p.η : ℤ))
    (hT0 : ∀ i < K.val, nttPoly (expanded.val[K.val * L.val + L.val + K.val + i]!) = t0Hat[i]! ∧
      ∀ j < 256, |((expanded.val[K.val * L.val + L.val + K.val + i]!).val[j]!).val| ≤ 75423752)
    (mu rho : Std.Array U8 64#usize) (kappa : U16) (hk : kappa.val + L.val ≤ 2 ^ 16)
    (scratch : Slice Coeffs) (hsc : scratch.length = 2 * L.val + 2 * K.val)
    (sig : Slice U8) (hsig : sig.length = CT.val + L.val * ZP.val + OM.val + K.val) :
    mid.mldsa.attempt P expanded mu rho kappa scratch sig ⦃ r =>
      r.2.1.length = scratch.length ∧ r.2.2.length = sig.length ∧
      ∃ ball ct res, signIteration p { b with ball := ball } Ahat s1Hat s2Hat t0Hat (bv mu.val) (bv rho.val)
          kappa.val = some (ct, res) ∧ (r.1 = true ↔ res.isSome) ∧
        (∀ zs hs, res = some (zs, hs) →
          bv r.2.2.val = sigEncode p ct (zs.map fun zi => zi.map fun c => modPm c.val q) hs) ⦄div := by
  by_cases hex : ∃ ball ct res, signIteration p { b with ball := ball } Ahat s1Hat s2Hat t0Hat (bv mu.val)
      (bv rho.val) kappa.val = some (ct, res)
  · obtain ⟨ball, ct, res, hsi⟩ := hex
    exact WP.dspec_mono (WP.spec_dspec _ _ _ (attempt_spec havx h P K L ZP CT OM W1P TAU G2 G B bits hK hL hZ hCT
      hO hW1P hG2 hT hG hB hbits p { b with ball := ball } hpk hpl hpγ1 hpγ2 hpτ hpω hpct hγv hbv hZP hGv hBη hBv
      hLv hKv hKW hCTv hTv hOv expanded hel Ahat hAl0 hAl hA s1Hat s2Hat t0Hat s2 hs1l hs2l ht0l hS1 hS2 hs2 hT0
      mu rho kappa hk scratch hsc sig hsig ct res hsi)) fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, ball, ct, res, hsi, h3, h4⟩
  · have hγv3 : (p.γ₂ = 95232 ∧ W1P.val = 192 ∧ (q - 1) / (2 * p.γ₂) - 1 = 43) ∨
        (p.γ₂ = 261888 ∧ W1P.val = 128 ∧ (q - 1) / (2 * p.γ₂) - 1 = 15) := by
      rcases hγv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2, by rw [h1]; rfl⟩
      · exact Or.inr ⟨h1, h2, by rw [h1]; rfl⟩
    set yv := expandMask p (bv rho.val) kappa.val with hyv
    have hyl : yv.length = L.val := by rw [hyv]; simp [expandMask, hpl]
    have hw1 : w1Encode p ((((matrixVectorNTT Ahat (yv.map fun yi => ntt (toRq yi))).map nttInv).map
        fun wi => wi.map fun c => (highBits p.γ₂ c).toNat)) =
        w1Bytes p.γ₂ ((q - 1) / (2 * p.γ₂) - 1) K.val Ahat (yHatOf yv) := by
      rw [w1Encode, flatMap_by_index, List.length_map, List.length_map, matrixVectorNTT, List.length_map, hAl0,
        w1Bytes]
      refine List.flatMap_congr fun i hi => ?_
      rw [List.mem_range] at hi
      rw [list_map_get _ _ _ (by simp [hAl0]; exact hi), list_map_get _ _ _ (by simp [hAl0]; exact hi),
        list_map_get _ _ _ (by rw [hAl0]; exact hi)]
      rfl
    have hcm : (signCommit p Ahat (bv mu.val) (bv rho.val) kappa.val).2.2 =
        shake256 (bv mu.val ++ w1Bytes p.γ₂ ((q - 1) / (2 * p.γ₂) - 1) K.val Ahat (yHatOf yv)) CT.val := by
      rw [signCommit]
      dsimp only
      rw [hw1, hpct, H, vgSha3.shake256_eq_vg]
    refine WP.dspec_mono (attempt_diverges havx h P K L ZP CT OM W1P TAU G2 bits hK hL hZ hCT hW1P hG2 hT hbits
      p.γ₂ ((q - 1) / (2 * p.γ₂) - 1) hpγ2 hγv3 hbv hZP hLv hKv hKW hCTv hTv p hpl hpγ1 expanded hel Ahat hAl hA
      mu rho kappa hk scratch hsc sig hsig fun bound c hc => hex ⟨bound,
        (signCommit p Ahat (bv mu.val) (bv rho.val) kappa.val).2.2,
        sigResult p s1Hat s2Hat t0Hat (signCommit p Ahat (bv mu.val) (bv rho.val) kappa.val).1
          (signCommit p Ahat (bv mu.val) (bv rho.val) kappa.val).2.1 c, ?_⟩) fun _ h => h.elim
    rw [signIteration_eq]
    dsimp only
    rw [hcm, hpτ, hc]
    rfl

/-- What one attempt does when it returns, against Algorithm 7's iteration with its counter. -/
def AttemptReturns {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (L : Usize) (expanded : Slice Coeffs)
    (mu rho : Std.Array U8 64#usize) (scrLen sigLen : ℕ) (p : Params) (b : Bounds) (Ahat : List (List Poly))
    (s1Hat s2Hat t0Hat : List Poly) : Prop :=
  ∀ (kappa : U16) (scratch : Slice Coeffs) (sig : Slice U8),
    kappa.val + L.val ≤ 2 ^ 16 → scratch.length = scrLen → sig.length = sigLen →
    mid.mldsa.attempt P expanded mu rho kappa scratch sig ⦃ r =>
      r.2.1.length = scrLen ∧ r.2.2.length = sigLen ∧
      ∃ ball ct res, signIteration p { b with ball := ball } Ahat s1Hat s2Hat t0Hat (bv mu.val) (bv rho.val)
          kappa.val = some (ct, res) ∧ (r.1 = true ↔ res.isSome) ∧
        (∀ zs hs, res = some (zs, hs) →
          bv r.2.2.val = sigEncode p ct (zs.map fun zi => zi.map fun c => modPm c.val q) hs) ⦄div

/-- Given what each attempt does when it returns, whenever rind's loop from
counter `κ` accepts, Algorithm 7's loop from `κ` returns its signature within
some bounds. -/
theorem sign_loop_returns {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (L : Usize) (hL : P.L = ok L)
    (hL7 : L.val ≤ 7) (expanded : Slice Coeffs) (mu rho : Std.Array U8 64#usize) (scrLen sigLen : ℕ)
    (p : Params) (b : Bounds) (hpl : p.ℓ = L.val) (Ahat : List (List Poly)) (s1Hat s2Hat t0Hat : List Poly)
    (hatt : AttemptReturns P L expanded mu rho scrLen sigLen p b Ahat s1Hat s2Hat t0Hat)
    (scratch : Slice Coeffs) (sig : Slice U8) (kappa : Usize)
    (hsc : scratch.length = scrLen) (hsig : sig.length = sigLen) :
    mid.mldsa.sign_internal_loop P expanded mu scratch sig rho false kappa ⦃ r =>
      r.1.length = scrLen ∧ r.2.1.length = sigLen ∧
      (r.2.2 = true → ∃ ball iters ct zs hs,
        signLoop p { b with ball := ball } Ahat s1Hat s2Hat t0Hat (bv mu.val) (bv rho.val) iters kappa.val =
          some (ct, zs, hs) ∧
        bv r.2.1.val = sigEncode p ct (zs.map fun zi => zi.map fun c => modPm c.val q) hs) ⦄div := by
  let Post : Slice Coeffs × Slice U8 × Bool × Usize → Slice Coeffs × Slice U8 × Bool → Prop := fun x y =>
    y.1.length = scrLen ∧ y.2.1.length = sigLen ∧
      (y.2.2 = true → (x.2.2.1 = true → y.2.1 = x.2.1) ∧ (x.2.2.1 = false → ∃ ball iters ct zs hs,
        signLoop p { b with ball := ball } Ahat s1Hat s2Hat t0Hat (bv mu.val) (bv rho.val) iters x.2.2.2.val =
          some (ct, zs, hs) ∧
        bv y.2.1.val = sigEncode p ct (zs.map fun zi => zi.map fun c => modPm c.val q) hs))
  unfold mid.mldsa.sign_internal_loop
  refine WP.dspec_mono (loop_dspec_dep (fun x => x.1.length = scrLen ∧ x.2.1.length = sigLen) Post _ ?_
    (scratch, sig, false, kappa) ⟨hsc, hsig⟩) fun y hy => ⟨hy.1, hy.2.1, fun ha => (hy.2.2 ha).2 rfl⟩
  rintro ⟨s, g, a, k⟩ ⟨hs, hg⟩
  dsimp only
  cases a with
  | true =>
    rw [body_true]
    exact (WP.dspec_ok _).mpr ⟨hs, hg, fun _ => ⟨fun _ => rfl, fun h' => by cases h'⟩⟩
  | false =>
    unfold mid.mldsa.sign_internal_loop.body
    simp only [Bool.false_eq_true, ↓reduceIte, hL, bind_ok, lift, mid.mldsa.MAX_KAPPA]
    step as ⟨i1, hi1⟩
    split
    · rename_i hki
      have hk16 : (UScalar.cast UScalarTy.U16 k).val = k.val := by
        rw [UScalar.cast_val_eq]
        simp [UScalarTy.numBits]
        scalar_tac
      refine WP.dspec_bind (hatt (UScalar.cast UScalarTy.U16 k) s g (by rw [hk16]; scalar_tac) hs hg)
        fun r hr => ?_
      obtain ⟨a1, s1, g1⟩ := r
      obtain ⟨hl1, hl2, ball, ct, res, hsi, hacc, hbytes⟩ := hr
      simp only [hk16] at hsi
      step as ⟨k1, hk1⟩
      refine (WP.dspec_ok _).mpr ⟨hl1, hl2, fun y hy => ?_⟩
      obtain ⟨hy1, hy2, hy3⟩ := hy
      refine ⟨hy1, hy2, fun hacc' => ⟨fun h' => (by cases h'), fun _ => ?_⟩⟩
      obtain ⟨hy3a, hy3b⟩ := hy3 hacc'
      cases a1 with
      | false =>
        have hres : res = none := by simpa using hacc
        subst hres
        obtain ⟨ball2, iters, ct2, zs, hs2, hloop, hb2⟩ := hy3b rfl
        refine ⟨max ball ball2, iters + 1, ct2, zs, hs2, ?_, hb2⟩
        rw [signLoop, signIteration_mono p { b with ball := ball } { b with ball := max ball ball2 }
          (le_max_left _ _) _ _ _ _ _ _ _ _ hsi]
        dsimp only at hloop
        rw [hk1, ← hpl] at hloop
        exact signLoop_mono p _ _ (le_max_right _ _) _ _ _ _ _ _ _ _ _ hloop
      | true =>
        obtain ⟨⟨zs, hs2⟩, hres⟩ := Option.isSome_iff_exists.1 (hacc.1 rfl)
        subst hres
        refine ⟨ball, 1, ct, zs, hs2, ?_, ?_⟩
        · rw [signLoop, hsi]
          rfl
        · rw [hy3a rfl]
          exact hbytes zs hs2 rfl
    · exact (WP.dspec_ok _).mpr ⟨hs, hg, fun h' => by cases h'⟩

set_option maxHeartbeats 4000000 in
/-- `sign_internal`, whenever it returns `Ok`, is FIPS 204's `ML-DSA.Sign_internal` from `μ`
on (`signMu`) within some bounds: given only that `expandA` finishes on the key's `ρ`,
rind never returns a signature that FIPS 204 would not. -/
theorem sign_internal_returns (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L ZP CT OM W1P TAU : Usize) (G2 G B : I32) (bits : U32)
    (hK : P.K = ok K) (hL : P.L = ok L) (hZ : P.Z_PACKED = ok ZP) (hCT : P.CTILDE_LEN = ok CT)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG2 : P.GAMMA2 = ok G2) (hT : P.TAU = ok TAU)
    (hG : P.GAMMA1 = ok G) (hB : P.BETA = ok B) (hbits : P.GAMMA1_BITS = ok bits)
    (p : Params) (b : Bounds)
    (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (hpγ1 : p.γ₁ = 2 ^ bits.val) (hpγ2 : (p.γ₂ : ℤ) = G2.val)
    (hpτ : p.τ = TAU.val) (hpω : p.ω = OM.val) (hpct : p.ctildeLen = CT.val)
    (hγv : (p.γ₂ = 95232 ∧ W1P.val = 192) ∨ (p.γ₂ = 261888 ∧ W1P.val = 128))
    (hbv : bits.val = 17 ∨ bits.val = 19) (hZP : ZP.val = 32 * (bits.val + 1))
    (hGv : G.val = 2 ^ bits.val) (hBη : B.val = p.τ * p.η) (hBv : B.val ≤ 1000)
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 256) (hOv : OM.val ≤ 100)
    (sk : Slice U8) (hskl : 64 ≤ sk.length) (expanded : Slice Coeffs) (hold : Holds p b (bv sk.val) expanded)
    (mu : Std.Array U8 64#usize) (rnd : Std.Array U8 32#usize)
    (scratch : Slice Coeffs) (hsc : scratch.length = 2 * L.val + 2 * K.val)
    (sig : Slice U8) (hsig : sig.length = CT.val + L.val * ZP.val + OM.val + K.val)
    (hA : ∃ Ahat, expandA p b ((bv sk.val).take 32) = some Ahat) :
    mid.mldsa.sign_internal P sk expanded mu rnd scratch sig ⦃ r =>
      r.2.1.length = scratch.length ∧ r.2.2.length = sig.length ∧
      (r.1 = .Ok () → ∃ ball iters, signMu p { b with ball := ball, sign := iters } (bv sk.val) (bv mu.val)
        (bv rnd.val) = some (bv r.2.2.val)) ⦄div := by
  generalize hd : skDecode p (bv sk.val) = dec
  obtain ⟨ρ, Kb, tr, s1, s2, t0⟩ := dec
  have hρ : (bv sk.val).take 32 = ρ := congrArg (·.1) hd
  obtain ⟨Ahat, hAe⟩ := hA
  rw [hρ] at hAe
  obtain ⟨hel, hA, hS1, hS2, hs2η, hT0⟩ := hold ρ Kb tr s1 s2 t0 hd Ahat hAe
  have hd' := hd
  simp only [skDecode, Prod.mk.injEq] at hd'
  obtain ⟨-, hKb, -, hs1d, hs2d, ht0d⟩ := hd'
  have hs1l : s1.length = L.val := by rw [← hs1d, hpl.symm]; simp [pieces]
  have hs2l : s2.length = K.val := by rw [← hs2d, hpk.symm]; simp [pieces]
  have ht0l : t0.length = K.val := by rw [← ht0d, hpk.symm]; simp [pieces]
  obtain ⟨hAl0, hAl⟩ := expandA_lengths p b ρ Ahat hAe
  rw [hpk, hpl] at hel hA hS1 hS2 hT0 hAl
  rw [hpk] at hAl0 hs2η
  have hS1' : ∀ m < L.val, nttPoly (expanded.val[K.val * L.val + m]!) = (s1.map fun s => ntt (toRq s))[m]! ∧
      ∀ j < 256, |((expanded.val[K.val * L.val + m]!).val[j]!).val| ≤ 75423752 := fun m hm => by
    rw [list_map_get _ _ _ (by omega)]; exact hS1 m hm
  have hS2' : ∀ i < K.val, nttPoly (expanded.val[K.val * L.val + L.val + i]!) = (s2.map fun s => ntt (toRq s))[i]! ∧
      ∀ j < 256, |((expanded.val[K.val * L.val + L.val + i]!).val[j]!).val| ≤ 75423752 := fun i hi => by
    rw [list_map_get _ _ _ (by omega)]; exact hS2 i hi
  have hs2' : ∀ i < K.val, (s2.map fun s => ntt (toRq s))[i]! = ntt (toRq (s2[i]!)) ∧
      ∀ j < 256, |(s2[i]!)[j]!| ≤ (p.η : ℤ) := fun i hi => ⟨list_map_get _ _ _ (by omega), hs2η i hi⟩
  have hT0' : ∀ i < K.val, nttPoly (expanded.val[K.val * L.val + L.val + K.val + i]!) =
      (t0.map fun s => ntt (toRq s))[i]! ∧
      ∀ j < 256, |((expanded.val[K.val * L.val + L.val + K.val + i]!).val[j]!).val| ≤ 75423752 := fun i hi => by
    rw [list_map_get _ _ _ (by omega)]; exact hT0 i hi
  have hatt : ∀ rho : Std.Array U8 64#usize, AttemptReturns P L expanded mu rho (2 * L.val + 2 * K.val)
      (CT.val + L.val * ZP.val + OM.val + K.val) p b Ahat (s1.map fun s => ntt (toRq s))
      (s2.map fun s => ntt (toRq s)) (t0.map fun s => ntt (toRq s)) :=
    fun rho kappa scratch sig hk hsc hsig => WP.dspec_mono (attempt_returns havx h P K L ZP CT OM W1P TAU G2 G B
        bits hK hL hZ hCT hO hW1P hG2 hT hG hB hbits p b hpk hpl hpγ1 hpγ2 hpτ hpω hpct hγv hbv hZP hGv hBη hBv hLv
        hKv hKW hCTv hTv hOv expanded hel Ahat hAl0 hAl hA _ _ _ s2 (by simp [hs1l]) (by simp [hs2l])
        (by simp [ht0l]) hS1' hS2' hs2' hT0' mu rho kappa hk scratch hsc sig hsig)
      fun _ ⟨h1, h2, h3⟩ => ⟨h1.trans hsc, h2.trans hsig, h3⟩
  obtain ⟨g, hg⟩ := hmcdt
  unfold mid.mldsa.sign_internal
  simp only [hg, bind_ok, lift, mid.mldsa.SEED_LEN]
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hsp⟩
  step as ⟨i, hi⟩
  step as ⟨s, hs, hsl⟩
  step with sponge_absorb_spec h (by decide) sp [] hsp s as ⟨sp1, hsp1⟩
  step with sponge_absorb_spec h (by decide) sp1 _ hsp1 rnd.to_slice as ⟨sp2, hsp2⟩
  step with sponge_absorb_spec h (by decide) sp2 _ hsp2 mu.to_slice as ⟨sp3, hsp3⟩
  step with shake_new_spec (by decide) sp3 _ hsp3 as ⟨xof, hxof⟩
  simp only [Std.Array.to_slice_mut]
  step with shake_read_spec h (by decide) xof _ 0 hxof as ⟨xof1, s5, hs5l, hs5, _⟩
  have hl64 : (Std.Array.repeat 64#usize 0#u8).to_slice.length = 64 := by simp [Slice.length, Std.Array.to_slice]
  have hb5 : ((Std.Array.repeat 64#usize 0#u8).from_slice s5).val = s5.val :=
    Std.Array.from_slice_val _ _ (by rw [show s5.val.length = s5.length from rfl, hs5l, hl64]; rfl)
  have hrho : bv ((Std.Array.repeat 64#usize 0#u8).from_slice s5).val = H (Kb ++ bv rnd.val ++ bv mu.val) 64 := by
    have hsv : bv s.val = Kb := by
      rw [hs, hi, List.slice, ← hKb]
      simp [bv, List.map_take, List.map_drop]
    rw [hb5, hs5, List.drop_zero, Nat.zero_add, hl64, List.nil_append, hsv, Std.Array.val_to_slice,
      Std.Array.val_to_slice, H, vgSha3.shake256_eq_vg]
    rfl
  refine WP.dspec_bind (sign_loop_returns P L hL (by omega) expanded mu _ (2 * L.val + 2 * K.val)
    (CT.val + L.val * ZP.val + OM.val + K.val) p b hpl Ahat _ _ _ (hatt _) scratch sig 0#usize hsc hsig)
    fun r hr => ?_
  obtain ⟨scratch1, sig1, acc⟩ := r
  obtain ⟨hl1, hl2, hacc⟩ := hr
  dsimp only at hl1 hl2 hacc
  cases acc with
  | true =>
    refine (WP.dspec_ok _).mpr ⟨hl1.trans hsc.symm, hl2.trans hsig.symm, fun _ => ?_⟩
    obtain ⟨ball, iters, ct, zs, hh, hloop, hbytes⟩ := hacc rfl
    refine ⟨ball, iters, ?_⟩
    rw [hrho, show (0#usize).val = 0 from rfl] at hloop
    have hloop' := signLoop_mono p { b with ball := ball } { b with ball := ball, sign := iters } le_rfl
      _ _ _ _ _ _ _ _ _ hloop
    simp only [signMu, hd, Option.bind_eq_bind, Option.pure_def]
    rw [show expandA p { b with ball := ball, sign := iters } ρ = expandA p b ρ from rfl, hAe, Option.bind_some]
    rw [hloop', Option.bind_some, hbytes]
  | false =>
    exact (WP.dspec_ok _).mpr ⟨hl1.trans hsc.symm, hl2.trans hsig.symm, fun h' => by cases h'⟩

/-- `sign_internal_returns` from a parameter set's constants. -/
theorem sign_set_returns (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L TAU OM CT : Usize) (ETA G2 G : I32) (bits : U32) (hP : IsSet P K L TAU OM CT ETA G2 bits)
    (hGd : mid.mldsa.Params.GAMMA1.default P = ok G) (hGv : G.val = 2 ^ bits.val)
    (p : Params) (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (hpτ : p.τ = TAU.val) (hpω : p.ω = OM.val)
    (hpct : p.ctildeLen = CT.val) (hpγ1 : p.γ₁ = 2 ^ bits.val) (hpγ2 : (p.γ₂ : ℤ) = G2.val)
    (hpη : (p.η : ℤ) = ETA.val)
    (hbv : bits.val = 17 ∨ bits.val = 19) (hG2v : G2.val = 95232 ∨ G2.val = 261888)
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8)
    (hKW : K.val * (if G2.val = 95232 then 192 else 128) ≤ 1024) (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 64)
    (hOv : OM.val ≤ 100) (hE : 0 ≤ ETA.val ∧ ETA.val ≤ 4)
    (b : Bounds)
    (sk : Slice U8) (hskl : 64 ≤ sk.length) (expanded : Slice Coeffs) (hold : Holds p b (bv sk.val) expanded)
    (mu : Std.Array U8 64#usize) (rnd : Std.Array U8 32#usize)
    (scratch : Slice Coeffs) (hsc : scratch.length = 2 * L.val + 2 * K.val)
    (sig : Slice U8) (hsig : sig.length = p.sigLen)
    (hA : ∃ Ahat, expandA p b ((bv sk.val).take 32) = some Ahat) :
    mid.mldsa.sign_internal P sk expanded mu rnd scratch sig ⦃ r =>
      r.2.1.length = scratch.length ∧ r.2.2.length = sig.length ∧
      (r.1 = .Ok () → ∃ ball iters, signMu p { b with ball := ball, sign := iters } (bv sk.val) (bv mu.val)
        (bv rnd.val) = some (bv r.2.2.val)) ⦄div := by
  obtain ⟨ZP, hZd, hZv⟩ := eq_ok_of_spec (z_packed_default P bits hP.GAMMA1_BITS hbv)
  obtain ⟨W1P, hWd, hWv⟩ := eq_ok_of_spec (w1_packed_default P G2 hP.GAMMA2 hG2v)
  obtain ⟨B, hBd, hBv⟩ := eq_ok_of_spec (beta_default P TAU ETA hP.TAU hP.ETA hTv hE)
  have hγv : (p.γ₂ = 95232 ∧ W1P.val = 192) ∨ (p.γ₂ = 261888 ∧ W1P.val = 128) := by
    rcases hWv with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨by omega, e2⟩
    · exact Or.inr ⟨by omega, e2⟩
  have hKW' : K.val * W1P.val ≤ 1024 := by
    rcases hWv with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e2]; rw [ite_eq_left e1] at hKW; exact hKW
    · rw [e2]; rw [ite_eq_right (by omega)] at hKW; exact hKW
  have hBη : B.val = p.τ * p.η := by
    rw [hBv, hpτ, hpη]
  have hB1 : B.val ≤ 1000 := by
    rw [hBv]
    have : (TAU.val : ℤ) ≤ 64 := by exact_mod_cast hTv
    nlinarith [hE.1, hE.2]
  have hlenZ : 32 * (1 + bitlen (2 ^ bits.val - 1)) = ZP.val := by
    rcases hbv with e | e <;> rw [hZv, e] <;> decide
  have hsigLen : p.sigLen = CT.val + L.val * ZP.val + OM.val + K.val := by
    unfold Params.sigLen
    rw [hpct, hpl, hpγ1, hpω, hpk, ← hlenZ]
    ring
  exact sign_internal_returns havx h hmcdt P K L ZP CT OM W1P TAU G2 G B bits hP.K hP.L (hP.Z_PACKED.trans hZd)
    hP.CTILDE_LEN hP.OMEGA (hP.W1_PACKED.trans hWd) hP.GAMMA2 hP.TAU (hP.GAMMA1.trans hGd)
    (hP.BETA.trans hBd) hP.GAMMA1_BITS p b hpk hpl hpγ1 hpγ2 hpτ hpω hpct hγv hbv hZv hGv hBη hB1 hLv hKv
    hKW' hCTv (by omega) hOv sk hskl expanded hold mu rnd scratch hsc sig (hsig.trans hsigLen) hA

/-- Whenever ML-DSA-44's `sign_internal` returns `Ok`, FIPS 204's `ML-DSA.Sign_internal`
from `μ` on returns its signature within some bounds. -/
theorem sign_mu_44_returns (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (hP : Is44 P)
    (b : Bounds) (sk : Slice U8) (hskl : 64 ≤ sk.length)
    (expanded : Slice Coeffs) (hold : Holds mlDsa44 b (bv sk.val) expanded)
    (hA : ∃ Ahat, expandA mlDsa44 b ((bv sk.val).take 32) = some Ahat)
    (mu : Std.Array U8 64#usize) (rnd : Std.Array U8 32#usize)
    (scratch : Slice Coeffs) (hsc : scratch.length = 16) (sig : Slice U8) (hsig : sig.length = 2420) :
    mid.mldsa.sign_internal P sk expanded mu rnd scratch sig ⦃ r =>
      r.2.1.length = 16 ∧ r.2.2.length = 2420 ∧
      (r.1 = .Ok () → ∃ ball iters, signMu mlDsa44 { b with ball := ball, sign := iters } (bv sk.val) (bv mu.val)
        (bv rnd.val) = some (bv r.2.2.val)) ⦄div := by
  rw [← hsc, ← hsig]
  exact sign_set_returns havx h hmcdt P _ _ _ _ _ _ _ _ _ hP (gamma1_default_17 P hP.GAMMA1_BITS) (by decide)
    mlDsa44 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) b sk hskl expanded hold mu rnd scratch
    hsc sig hsig hA

/-- Whenever ML-DSA-65's `sign_internal` returns `Ok`, FIPS 204's `ML-DSA.Sign_internal`
from `μ` on returns its signature within some bounds. -/
theorem sign_mu_65_returns (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (hP : Is65 P)
    (b : Bounds) (sk : Slice U8) (hskl : 64 ≤ sk.length)
    (expanded : Slice Coeffs) (hold : Holds mlDsa65 b (bv sk.val) expanded)
    (hA : ∃ Ahat, expandA mlDsa65 b ((bv sk.val).take 32) = some Ahat)
    (mu : Std.Array U8 64#usize) (rnd : Std.Array U8 32#usize)
    (scratch : Slice Coeffs) (hsc : scratch.length = 22) (sig : Slice U8) (hsig : sig.length = 3309) :
    mid.mldsa.sign_internal P sk expanded mu rnd scratch sig ⦃ r =>
      r.2.1.length = 22 ∧ r.2.2.length = 3309 ∧
      (r.1 = .Ok () → ∃ ball iters, signMu mlDsa65 { b with ball := ball, sign := iters } (bv sk.val) (bv mu.val)
        (bv rnd.val) = some (bv r.2.2.val)) ⦄div := by
  rw [← hsc, ← hsig]
  exact sign_set_returns havx h hmcdt P _ _ _ _ _ _ _ _ _ hP (gamma1_default_19 P hP.GAMMA1_BITS) (by decide)
    mlDsa65 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) b sk hskl expanded hold mu rnd scratch
    hsc sig hsig hA

/-- Whenever ML-DSA-87's `sign_internal` returns `Ok`, FIPS 204's `ML-DSA.Sign_internal`
from `μ` on returns its signature within some bounds. -/
theorem sign_mu_87_returns (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (hP : Is87 P)
    (b : Bounds) (sk : Slice U8) (hskl : 64 ≤ sk.length)
    (expanded : Slice Coeffs) (hold : Holds mlDsa87 b (bv sk.val) expanded)
    (hA : ∃ Ahat, expandA mlDsa87 b ((bv sk.val).take 32) = some Ahat)
    (mu : Std.Array U8 64#usize) (rnd : Std.Array U8 32#usize)
    (scratch : Slice Coeffs) (hsc : scratch.length = 30) (sig : Slice U8) (hsig : sig.length = 4627) :
    mid.mldsa.sign_internal P sk expanded mu rnd scratch sig ⦃ r =>
      r.2.1.length = 30 ∧ r.2.2.length = 4627 ∧
      (r.1 = .Ok () → ∃ ball iters, signMu mlDsa87 { b with ball := ball, sign := iters } (bv sk.val) (bv mu.val)
        (bv rnd.val) = some (bv r.2.2.val)) ⦄div := by
  rw [← hsc, ← hsig]
  exact sign_set_returns havx h hmcdt P _ _ _ _ _ _ _ _ _ hP (gamma1_default_19 P hP.GAMMA1_BITS) (by decide)
    mlDsa87 rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) b sk hskl expanded hold mu rnd scratch
    hsc sig hsig hA

end MlDsaSignFips

end rind.x86_64
