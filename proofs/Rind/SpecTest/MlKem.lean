module
public import Rind.SpecTest.Keccak
@[expose] public section

/-!
# ML-KEM, with its matrix sampled once

SymCrypt's `K_PKE.KeyGen` and `K_PKE.Encrypt` build `Â` by updating a
`PolyMatrix`, a function, in a loop. Lean's compiler eta-expands a loop or
definition whose value is a function, so each read of an entry runs the
loop again, `SampleNTT` included: an ML-KEM-1024 key generation took 1.9 s,
where sampling its 16 entries once takes 0.3. `sampleTableC` samples each
entry once into a table, `sampleMatrix_eq` proves the loop's matrix is that
table's, and the `C` twins below are the spec over it, each proven equal to
the function it copies. The spec tests (`Rind.SpecTest.Server`) run these.
-/

open scoped Spec.Notations

namespace Spec.MLKEM

open Aeneas.Notations.SRRange

/-- `Â`'s entries, each `SampleNTT(ρ ‖ j ‖ i)` sampled once. A `Vector`, not
a `PolyMatrix`: the compiler eta-expands a definition whose value is a
function, which would sample the table again on each read. -/
def sampleTableC (p : ParameterSet) (ρ : 𝔹 32) : Vector (Vector Polynomial (k p)) (k p) :=
  Vector.ofFn fun i => Vector.ofFn fun j => SampleNTT (ρ ‖ #v[(j.val : Byte)] ‖ #v[(i.val : Byte)])

/-- Updating row `i` at each column of `List.range' a n` sets those entries. -/
theorem row_loop {kk : K} (i : ℕ) (hi : i < kk) (f : ℕ → Polynomial) (a n : ℕ)
    (P : ∀ j, j ∈ List.range' a n → j < kk) (M : PolyMatrix q kk) :
    forIn' (m := Id) (List.range' a n) M
        (fun j hj s => pure (ForInStep.yield (s.update i j (f j) hi (P j hj)))) =
      Matrix.of fun r c => if r.val = i ∧ a ≤ c.val ∧ c.val < a + n then f c.val else M r c := by
  induction n generalizing a M with
  | zero =>
    funext r c
    simp only [List.range'_zero, List.forIn'_nil, Matrix.of_apply, Nat.add_zero]
    rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    simp only [List.range'_succ, List.forIn'_cons, pure_bind]
    rw [ih]
    funext r c
    simp only [Matrix.of_apply, PolyMatrix.update, Matrix.updateRow_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega | (subst_vars; rfl)

/-- Updating each row of `List.range' a n` at every column sets those rows. -/
theorem rows_loop {kk : K} (f : ℕ → ℕ → Polynomial) (a n : ℕ)
    (P : ∀ i, i ∈ List.range' a n → i < kk) (Q : ∀ j, j ∈ List.range' 0 kk → j < kk)
    (M : PolyMatrix q kk) :
    forIn' (m := Id) (List.range' a n) M (fun i hi s => do
        let s ← forIn' (List.range' 0 kk) s
          (fun j hj s => pure (ForInStep.yield (s.update i j (f i j) (P i hi) (Q j hj))))
        pure (ForInStep.yield s)) =
      Matrix.of fun r c => if a ≤ r.val ∧ r.val < a + n then f r.val c.val else M r c := by
  induction n generalizing a M with
  | zero =>
    funext r c
    simp only [List.range'_zero, List.forIn'_nil, Matrix.of_apply, Nat.add_zero]
    rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    simp only [List.range'_succ, List.forIn'_cons]
    erw [row_loop]
    refine (ih (a + 1) (fun i hi => P i (List.mem_cons_of_mem _ hi)) _).trans ?_
    funext r c
    simp only [Matrix.of_apply]
    split_ifs <;> first | rfl | omega | rw [(‹(r : ℕ) = a ∧ _›).1]

theorem sampleMatrix_eq (p : ParameterSet) (ρ : 𝔹 32) (P : ∀ i, i ∈ List.range' 0 (k p) → i < k p)
    (Q : ∀ j, j ∈ List.range' 0 (k p) → j < k p) :
    forIn' (m := Id) (List.range' 0 (k p)) (PolyMatrix.zero q (k p)) (fun i hi s => do
        let s ← forIn' (List.range' 0 (k p)) s (fun j hj s => pure (ForInStep.yield
          (s.update i j (SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)])) (P i hi) (Q j hj))))
        pure (ForInStep.yield s)) =
      Matrix.of fun i j => (sampleTableC p ρ)[i][j] := by
  rw [rows_loop]
  funext r c
  simp only [Matrix.of_apply, sampleTableC, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [ite_eq_left (by omega)]

/-- `K_PKE.KeyGen`, over `sampleTableC`. -/
def K_PKE.KeyGenC (p : ParameterSet) (d : 𝔹 32) : 𝔹 (384 * k p + 32) × 𝔹 (384 * k p) := Id.run do
  let (ρ, σ) := G (d ‖ #v[(k p : Byte)])
  let mut N := 0
  let tbl := sampleTableC p ρ
  let «Â» : PolyMatrix q (k p) := Matrix.of fun i j => tbl[i][j]
  let mut s := PolyVector.zero q (k p)
  for hi: i in [0:k p] do
    s := s.set i (SamplePolyCBD (PRF (η₁ p) σ N))
    N := N + 1
  let mut e := PolyVector.zero q (k p)
  for hi: i in [0:k p] do
    e := e.set i (SamplePolyCBD (PRF (η₁ p) σ N))
    N := N + 1
  let «ŝ» := PolyVector.NTT s
  let «ê» := PolyVector.NTT e
  let «t̂» := «Â» * «ŝ» + «ê»
  let ekPKE := (PolyVector.ByteEncode 12 «t̂» ‖ ρ).cast (by cases p <;> simp)
  let dkPKE := (PolyVector.ByteEncode 12 «ŝ»).cast (by cases p <;> simp)
  pure (ekPKE, dkPKE)

/-- `K_PKE.Encrypt`, over `sampleTableC`. -/
def K_PKE.EncryptC (p : ParameterSet) (ekPKE : 𝔹 (384 * k p + 32)) (m : 𝔹 32) (r : 𝔹 32) :
    𝔹 (32 * (dᵤ p * k p + dᵥ p)) := Id.run do
  let mut N := 0
  let «t̂» := PolyVector.ByteDecode 12 (slice ekPKE 0 (384 * k p))
  let ρ := slice ekPKE (384 * k p) 32
  let tbl := sampleTableC p ρ
  let «Â» : PolyMatrix q (k p) := Matrix.of fun i j => tbl[i][j]
  let mut y := PolyVector.zero q (k p)
  for hi: i in [0:k p] do
    y := y.set i (SamplePolyCBD (PRF (η₁ p) r N))
    N := N + 1
  let mut e₁ := PolyVector.zero q (k p)
  for hi: i in [0:k p] do
    e₁ := e₁.set i (SamplePolyCBD (PRF η₂ r N))
    N := N + 1
  let e₂ := SamplePolyCBD (PRF η₂ r N)
  let «ŷ» := PolyVector.NTT y
  let u := PolyVector.NTTInv (Matrix.transpose «Â» * «ŷ») + e₁
  let μ := Polynomial.Decompress 1 (ByteDecode (m.cast (by grind)))
  let v := NTTInv (PolyVector.innerProductNTT «t̂» «ŷ») + e₂ + μ
  let c₁ := PolyVector.ByteEncode (dᵤ p) (PolyVector.Compress (dᵤ p) u)
  let c₂ := ByteEncode (dᵥ p) (Polynomial.Compress (dᵥ p) v)
  (c₁ ‖ c₂).cast (by cases p <;> simp [dᵤ, dᵥ])

/-- `KeyGen_internal`, over `K_PKE.KeyGenC`. -/
def KeyGen_internalC (p : ParameterSet) (d z : 𝔹 32) : 𝔹 (384 * k p + 32) × 𝔹 (768 * k p + 96) :=
  let (ekPKE, dkPKE) := K_PKE.KeyGenC p d
  let ek := ekPKE
  let dk := dkPKE ‖ ek ‖ H ek ‖ z
  (ek, dk.cast (by grind))

/-- `Encaps_internal`, over `K_PKE.EncryptC`. -/
def Encaps_internalC (p : ParameterSet) (ek : 𝔹 (384 * k p + 32)) (m : 𝔹 32) :
    𝔹 32 × 𝔹 (32 * (dᵤ p * k p + dᵥ p)) :=
  let (K, r) := G (m ‖ H ek)
  let c := K_PKE.EncryptC p ek m r
  (K, c)

/-- `Decaps_internal`, over `K_PKE.EncryptC`. -/
def Decaps_internalC (p : ParameterSet) (dk : 𝔹 (768 * k p + 96)) (c : 𝔹 (32 * (dᵤ p * k p + dᵥ p))) :
    𝔹 32 :=
  let dkPKE := slice dk 0 (384 * k p)
  let ekPKE := slice dk (384 * k p) (384 * k p + 32)
  let h := slice dk (768 * k p + 32) 32
  let z := slice dk (768 * k p + 64) 32
  let m' := K_PKE.Decrypt p dkPKE c
  let (K', r') := G (m' ‖ h)
  let «K̄» := J (z ‖ c)
  let c' := K_PKE.EncryptC p ekPKE m' r'
  if c ≠ c' then «K̄» else K'

/-- `Decaps`, over `Decaps_internalC`. -/
def DecapsC (p : ParameterSet) (dk : 𝔹 (768 * k p + 96)) (c : 𝔹 (32 * (dᵤ p * k p + dᵥ p))) :
    Option (𝔹 32) :=
  if Decaps.KeyCheck p dk then some (Decaps_internalC p dk c) else none

theorem K_PKE.KeyGen_eq (p : ParameterSet) (d : 𝔹 32) : K_PKE.KeyGen p d = K_PKE.KeyGenC p d := by
  unfold K_PKE.KeyGen K_PKE.KeyGenC
  simp only [Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rw [sampleMatrix_eq]
  rfl

theorem K_PKE.Encrypt_eq (p : ParameterSet) (ekPKE : 𝔹 (384 * k p + 32)) (m r : 𝔹 32) :
    K_PKE.Encrypt p ekPKE m r = K_PKE.EncryptC p ekPKE m r := by
  unfold K_PKE.Encrypt K_PKE.EncryptC
  simp only [Aeneas.SRRange.forIn'_eq_forIn'_range', Aeneas.SRRange.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rw [sampleMatrix_eq]
  rfl

theorem KeyGen_internal_eq (p : ParameterSet) (d z : 𝔹 32) :
    KeyGen_internal p d z = KeyGen_internalC p d z := by
  simp only [KeyGen_internal, KeyGen_internalC, K_PKE.KeyGen_eq]

theorem Encaps_internal_eq (p : ParameterSet) (ek : 𝔹 (384 * k p + 32)) (m : 𝔹 32) :
    Encaps_internal p ek m = Encaps_internalC p ek m := by
  simp only [Encaps_internal, Encaps_internalC, K_PKE.Encrypt_eq]

theorem Decaps_internal_eq (p : ParameterSet) (dk : 𝔹 (768 * k p + 96))
    (c : 𝔹 (32 * (dᵤ p * k p + dᵥ p))) : Decaps_internal p dk c = Decaps_internalC p dk c := by
  simp only [Decaps_internal, Decaps_internalC, K_PKE.Encrypt_eq]

theorem Decaps_eq (p : ParameterSet) (dk : 𝔹 (768 * k p + 96)) (c : 𝔹 (32 * (dᵤ p * k p + dᵥ p))) :
    Decaps p dk c = DecapsC p dk c := by
  simp only [Decaps, DecapsC, Decaps_internal_eq]

end Spec.MLKEM
