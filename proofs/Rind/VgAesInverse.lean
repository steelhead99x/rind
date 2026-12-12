module
public import RindIsa.Spec.Cbc
import VerifiedGarbage.Proof.Aes.InvRounds
import VerifiedGarbage.Proof.Aes.KeyExp
@[expose] public section

namespace Rind.Spec.Cbc

open VG VG.Spec.Aes

/-- One middle round of the equivalent inverse cipher. -/
def eqInvRound (s : State) (rk : List Byte) : State :=
  addRoundKey (invMixColumns (invSubBytes (invShiftRows s))) rk

/-- The equivalent inverse cipher reads the transformed keys in increasing order. -/
def eqInvCipher (nr : Nat) (dw : List Byte) (input : State) : State :=
  let state := addRoundKey input (roundKey dw 0)
  let state := (List.range (nr - 1)).foldl
    (fun s j => eqInvRound s (roundKey dw (j + 1))) state
  addRoundKey (invSubBytes (invShiftRows state)) (roundKey dw nr)

private theorem roundKey_flatMap {α : Type} (f : α → List Byte) (xs : List α)
    (hlen : ∀ x ∈ xs, (f x).length = 16) {i : Nat} (hi : i < xs.length) :
    roundKey (xs.flatMap f) i = f xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx := hlen x (by simp)
    cases i with
    | zero =>
      simp only [roundKey, List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
      rw [← hx, List.take_append_length]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simp only [List.getElem_cons_succ, List.flatMap_cons, roundKey]
      rw [show 16 * (i + 1) = (f x).length + 16 * i by omega, List.drop_append]
      simp only [List.drop_eq_nil_of_le (show (f x).length ≤ (f x).length + 16 * i by omega),
        List.nil_append, Nat.add_sub_cancel_left]
      exact ih (fun y hy => hlen y (by simp [hy])) hi'

private theorem invRoundKey (nr : Nat) (w : List Byte) (hw : 16 * (nr + 1) ≤ w.length)
    {j : Nat} (hj : j ≤ nr) :
    roundKey (invExpandKey nr w) j =
      if j = 0 ∨ j = nr then roundKey w (nr - j)
      else (invMixColumns (VG.Proof.Aes.rkState (roundKey w (nr - j)))).toList := by
  unfold invExpandKey
  rw [roundKey_flatMap _ _ (fun r hr => ?_) (by simpa using Nat.lt_succ_of_le hj)]
  · simp [VG.Proof.Aes.rkState]
  · have hlen : (roundKey w (nr - r)).length = 16 := by
      simp [roundKey, List.length_take, List.length_drop]; omega
    split <;> simp [hlen]

private theorem invMixColumns_add (x : State) (k : List Byte) :
    invMixColumns (addRoundKey x k) =
      addRoundKey (invMixColumns x) (invMixColumns (VG.Proof.Aes.rkState k)).toList := by
  apply Vector.ext
  intro i hi
  have hv (v : State) : v.getD i 0 = v[i] := by simp [Vector.getD, Array.getD, hi]
  have hl (v : State) : v.toList.getD i 0 = v[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa)]
    simp
  simpa only [addRoundKey, Vector.getElem_ofFn, hv, hl] using
    (VG.Proof.Aes.invMixColumns_addRoundKey x k hi)

private theorem foldl_rounds {f g : State → Nat → State} (js : List Nat) (s : State)
    (h : ∀ j ∈ js, ∀ t, f t j = g t j) : js.foldl f s = js.foldl g s := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih =>
    simp only [List.foldl_cons, h j (by simp)]
    exact ih _ (fun k hk => h k (by simp [hk]))

/-- Moving InvMixColumns before AddRoundKey gives the inverse cipher when the
middle round keys are transformed by the same linear map. -/
theorem eqInvCipher_invExpandKey (nr : Nat) (w : List Byte) (x : State)
    (hw : 16 * (nr + 1) ≤ w.length) : eqInvCipher nr (invExpandKey nr w) x = invCipher nr w x := by
  unfold eqInvCipher invCipher
  rw [invRoundKey nr w hw (Nat.zero_le _), invRoundKey nr w hw (Nat.le_refl _)]
  simp only [true_or, or_true, ite_true, Nat.sub_zero, Nat.sub_self]
  apply congrArg (fun s => addRoundKey (invSubBytes (invShiftRows s)) (roundKey w 0))
  apply foldl_rounds
  intro j hj s
  have h := List.mem_range.mp hj
  rw [eqInvRound, invRoundKey nr w hw (show j + 1 ≤ nr by omega), ite_eq_right (by omega), invMixColumns_add]
  rw [show nr - (j + 1) = nr - 1 - j by omega]

/-- Applying the equivalent inverse cipher to the transformed schedule of
an AES key computes the inverse cipher in the CBC contract. -/
theorem eqInvCipher_aesInv (key input : List Byte)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    let nr := rounds (key.length / 4)
    (eqInvCipher nr (invExpandKey nr (expandKey key)) (Vector.ofFn fun i => input.getD i 0)).toList =
      VG.Spec.Cbc.aesInv key input := by
  let nk := key.length / 4
  let nr := rounds nk
  have hkey : key.length = 4 * nk := by dsimp [nk]; omega
  have hpos : 0 < nk := by dsimp [nk]; omega
  have hw : (expandKey key).length = 16 * (nr + 1) := by
    unfold expandKey
    change (expandWords key nk (4 * (nr + 1))).flatten.length = _
    rw [← VG.Proof.Aes.flatten_expandWords hkey hpos _
      (fun k => (VG.Proof.Aes.kw key nk (k / 4)).getD (k % 4) 0) (fun _ _ => rfl)]
    simp
    omega
  change (eqInvCipher nr (invExpandKey nr (expandKey key)) _).toList = _
  rw [eqInvCipher_invExpandKey nr _ _ (Nat.le_of_eq hw.symm)]
  rfl

end Rind.Spec.Cbc
