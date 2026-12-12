module
public import Rind.Ed25519
public import Proofs.Curve25519.X25519
public import VerifiedGarbage.Spec.Ed25519
@[expose] public section
open Aeneas Aeneas.Std

/-!
# pyca/verified-garbage's X25519 and Ed25519, as rind's proofs read them

What `Rind.X86_64.VgCurve25519`'s axioms and the proofs over them share:
bytes as VG's specs take them, `bvs`, and RFC 7748's X25519 as VG's spec,
`VG.Spec.X25519.x25519`, states it, read as a function of numbers the way
`Rind.Spec`'s `rfcx25519` is, `vgX25519`. Its byte encodings are VG's own
RFC 8032 ones, `VG.Spec.Ed25519.encodeLE` and `VG.Spec.Ed25519.decodeLE`,
which `Rind.Spec`'s `leNat` agrees with.
-/

namespace rind.spec

/-- Bytes as VG's specs take them. -/
def bvs (l : List U8) : List VG.Byte := l.map (·.bv)

theorem length_bvs (l : List U8) : (bvs l).length = l.length := by simp [bvs]

theorem bvs_inj (a b : List U8) : bvs a = bvs b ↔ a = b := by
  refine ⟨fun h => List.map_injective_iff.mpr (fun x y hxy => ?_) h, fun h => h ▸ rfl⟩
  cases x; cases y; simp_all

/-- RFC 7748's X25519 as VG's spec states it, of a scalar and a u-coordinate
each read as a number: their 32 little-endian bytes in, and the result's out. -/
def vgX25519 (k u : Nat) : Nat :=
  VG.Spec.Ed25519.decodeLE (VG.Spec.X25519.x25519 (VG.Spec.Ed25519.encodeLE 32 k) (VG.Spec.Ed25519.encodeLE 32 u))

theorem decodeLE_bvs (l : List U8) : VG.Spec.Ed25519.decodeLE (bvs l) = leNat l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [bvs, List.map_cons] at ih ⊢
    simp [VG.Spec.Ed25519.decodeLE, ih, leNat, Nat.ofDigits_cons]

theorem encodeLE_succ (n x : Nat) :
    VG.Spec.Ed25519.encodeLE (n + 1) x = BitVec.ofNat 8 x :: VG.Spec.Ed25519.encodeLE n (x / 256) := by
  simp only [VG.Spec.Ed25519.encodeLE, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine List.cons_eq_cons.mpr ⟨by simp, List.map_congr_left fun i _ => ?_⟩
  simp only [Function.comp, Nat.succ_eq_add_one, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  congr 2
  rw [show 8 * (i + 1) = 8 + 8 * i by ring, pow_add]
  norm_num

/-- Encoding then decoding `n` bytes keeps `x` mod 256ⁿ. -/
theorem decodeLE_encodeLE (n x : Nat) :
    VG.Spec.Ed25519.decodeLE (VG.Spec.Ed25519.encodeLE n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [VG.Spec.Ed25519.encodeLE, VG.Spec.Ed25519.decodeLE, Nat.mod_one]
  | succ n ih =>
    rw [encodeLE_succ, VG.Spec.Ed25519.decodeLE, ih, BitVec.toNat_ofNat,
      show (2 : Nat) ^ 8 = 256 from rfl, pow_succ', Nat.mod_mul]

/-- VG's encoding of `n` bytes is `leBytesOf`'s, as VG's specs take bytes. -/
theorem encodeLE_eq (n x : Nat) : VG.Spec.Ed25519.encodeLE n x = bvs (leBytesOf n x) := by
  simp only [VG.Spec.Ed25519.encodeLE, bvs, leBytesOf, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp [Nat.shiftRight_eq_div_pow, pow_mul]

/-- The base point's u-coordinate, 9, as VG's spec encodes it. -/
theorem encodeLE_nine : VG.Spec.Ed25519.encodeLE 32 9 = VG.Spec.X25519.basePoint := by decide

namespace vgX25519Bridge

open MontgomeryModel.XZ VG.Spec

/-! ### Byte decoding and scalar clamping -/

private theorem getElem_encodeLE (n x i : Nat) (hi : i < (Ed25519.encodeLE n x).length) :
    (Ed25519.encodeLE n x)[i] = BitVec.ofNat 8 (x >>> (8 * i)) := by
  simp [Ed25519.encodeLE]

private theorem getLsbD_encodeLE (n x i j : Nat) (hi : i < (Ed25519.encodeLE n x).length) (hj : j < 8) :
    (Ed25519.encodeLE n x)[i].getLsbD j = x.testBit (8 * i + j) := by
  simp only [getElem_encodeLE, BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and,
    Nat.testBit_shiftRight]

private theorem decodeLE_sum (bs : List VG.Byte) :
    ((List.range bs.length).map fun i => (bs.getD i 0).toNat <<< (8 * i)).sum = Ed25519.decodeLE bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.sum_cons, List.getD_cons_zero, Nat.mul_zero, Nat.shiftLeft_zero, Ed25519.decodeLE]
    rw [← ih, ← List.sum_map_mul_left]
    congr 2
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Nat.succ_eq_add_one, List.getD_cons_succ, Nat.shiftLeft_eq]
    rw [Nat.mul_add, pow_add]
    ring

private theorem decodeLittleEndian_encodeLE (x : Nat) :
    X25519.decodeLittleEndian (Ed25519.encodeLE 32 x) = x % 2 ^ 256 := by
  change _ = x % 256 ^ 32
  rw [← decodeLE_encodeLE 32 x]
  unfold X25519.decodeLittleEndian
  have h : (Ed25519.encodeLE 32 x).length = 32 := by simp [Ed25519.encodeLE]
  conv in List.range 32 => rw [← h]
  exact decodeLE_sum _

private theorem clamp_bits (k i : Nat) :
    (curve25519.clamp k).testBit i =
      (decide (254 = i) || (decide (3 ≤ i) && (decide (i < 254) && k.testBit i))) := by
  have h : 8 * (k % 2 ^ 254 / 8) < 2 ^ 254 := by omega
  rw [curve25519.clamp, show 2 ^ 254 + 8 * (k % 2 ^ 254 / 8) =
      2 ^ 254 ||| 8 * (k % 2 ^ 254 / 8) by
    simpa only [Nat.mul_one] using Nat.two_pow_add_eq_or_of_lt h 1]
  simp only [Nat.testBit_or, Nat.testBit_two_pow]
  change (decide (254 = i) || (2 ^ 3 * (k % 2 ^ 254 / 2 ^ 3)).testBit i) = _
  rw [Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow]
  by_cases hi : 3 ≤ i
  · simp only [hi, decide_true, Bool.true_and, show i - 3 + 3 = i by omega, Nat.testBit_mod_two_pow]
  · simp [hi]

private theorem getD_eq_byte (bs : List VG.Byte) (i : Nat) (h : i < bs.length) :
    bs.getD i 0 = bs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem encodeLE_mask (u : Nat) :
    (Ed25519.encodeLE 32 u).set 31 ((Ed25519.encodeLE 32 u).getD 31 0 &&& 127) =
      Ed25519.encodeLE 32 (u % 2 ^ 255) := by
  apply List.ext_getElem (by simp [Ed25519.encodeLE])
  intro i hi _
  simp only [List.length_set, Ed25519.encodeLE, List.length_map, List.length_range] at hi
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases h : i = 31
  · subst i
    rw [List.getElem_set_self, getD_eq_byte _ _ (by simp [Ed25519.encodeLE])]
    simp only [BitVec.getLsbD_and, getLsbD_encodeLE _ _ _ _ _ hj, Nat.testBit_mod_two_pow]
    change (u.testBit (248 + j) && (BitVec.ofNat 8 (2 ^ 7 - 1)).getLsbD j) = _
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hj, show 248 + j < 255 ↔ j < 7 by omega, Bool.and_comm]
  · rw [List.getElem_set_ne (Ne.symm h)]
    have hit : 8 * i + j < 255 := by omega
    simp only [getLsbD_encodeLE _ _ _ _ _ hj, Nat.testBit_mod_two_pow, hit, decide_true, Bool.true_and]

private theorem encodeLE_clamp (k : Nat) :
    let bs := (Ed25519.encodeLE 32 k).set 0 ((Ed25519.encodeLE 32 k).getD 0 0 &&& 248)
    bs.set 31 ((bs.getD 31 0 &&& 127) ||| 64) = Ed25519.encodeLE 32 (curve25519.clamp k) := by
  dsimp only
  apply List.ext_getElem (by simp [Ed25519.encodeLE])
  intro i hi _
  simp only [List.length_set, Ed25519.encodeLE, List.length_map, List.length_range] at hi
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases hlast : i = 31
  · subst i
    rw [List.getElem_set_self, getD_eq_byte _ _ (by simp [Ed25519.encodeLE]),
      List.getElem_set_ne (by decide : 0 ≠ 31)]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, getLsbD_encodeLE _ _ _ _ _ hj, clamp_bits]
    change (k.testBit (248 + j) && (BitVec.ofNat 8 (2 ^ 7 - 1)).getLsbD j ||
      (BitVec.ofNat 8 (2 ^ 6)).getLsbD j) = _
    simp only [BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow]
    have h₁ : 254 = 248 + j ↔ 6 = j := by omega
    have h₂ : 248 + j < 254 ↔ j < 6 := by omega
    have h₃ : 3 ≤ 248 + j := by omega
    rcases lt_trichotomy j 6 with hh | rfl | hh
    · simp [h₁, h₂, h₃, hh, show j < 7 by omega, show 6 ≠ j by omega]
    · simp
    · simp [h₁, h₂, h₃, show ¬j < 6 by omega, show ¬j < 7 by omega,
        show 6 ≠ j by omega]
  · rw [List.getElem_set_ne (Ne.symm hlast)]
    by_cases hfirst : i = 0
    · subst i
      rw [List.getElem_set_self, getD_eq_byte _ _ (by simp [Ed25519.encodeLE])]
      simp only [BitVec.getLsbD_and, getLsbD_encodeLE _ _ _ _ _ hj, Nat.mul_zero, Nat.zero_add, clamp_bits]
      change (k.testBit j && (BitVec.ofNat 8 (2 ^ 3 * (2 ^ 5 - 1))).getLsbD j) = _
      simp only [BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and, Nat.testBit_two_pow_mul,
        Nat.testBit_two_pow_sub_one]
      have h₁ : 254 ≠ j := by omega
      have h₂ : j < 254 := by omega
      have h₃ : j - 3 < 5 := by omega
      simp [h₁, h₂, h₃, Bool.and_comm]
    · rw [List.getElem_set_ne (Ne.symm hfirst)]
      have h₁ : 254 ≠ 8 * i + j := by omega
      have h₂ : 3 ≤ 8 * i + j := by omega
      have h₃ : 8 * i + j < 254 := by omega
      simp only [getLsbD_encodeLE _ _ _ _ _ hj, clamp_bits, h₁, h₂, h₃, decide_true, decide_false,
        Bool.true_and, Bool.false_or]

private theorem decodeUCoordinate_encodeLE (u : Nat) :
    X25519.decodeUCoordinate (Ed25519.encodeLE 32 u) = u % 2 ^ 255 := by
  rw [X25519.decodeUCoordinate, encodeLE_mask, decodeLittleEndian_encodeLE]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide)).trans (by decide))

private theorem decodeScalar25519_encodeLE (k : Nat) :
    X25519.decodeScalar25519 (Ed25519.encodeLE 32 k) = curve25519.clamp k := by
  rw [X25519.decodeScalar25519, encodeLE_clamp, decodeLittleEndian_encodeLE]
  exact Nat.mod_eq_of_lt ((curve25519.clamp_lt k).trans (by decide))

/-! ### Modular arithmetic and the Montgomery ladder -/

private theorem modulus_eq : X25519.P = curve25519.p := by rw [X25519.P, curve25519.p_def]

private def fe (x : X25519.Fe) : ZMod curve25519.p := x.val

private theorem fe_val (x : X25519.Fe) : (fe x).val = x.val := by
  rw [fe, ZMod.val_natCast, Nat.mod_eq_of_lt (modulus_eq ▸ x.isLt)]

private theorem natCast_mod_p (n : Nat) : ((n % X25519.P : Nat) : ZMod curve25519.p) = n := by
  rw [modulus_eq, ZMod.natCast_mod]

private theorem fe_ofNat (n : Nat) : fe (Fin.ofNat X25519.P n) = n := by
  simp only [fe, Fin.val_ofNat, natCast_mod_p]

private theorem fe_add (a b : X25519.Fe) : fe (a + b) = fe a + fe b := by
  simp only [fe, Fin.val_add, natCast_mod_p, Nat.cast_add]

private theorem fe_mul (a b : X25519.Fe) : fe (a * b) = fe a * fe b := by
  simp only [fe, Fin.val_mul, natCast_mod_p, Nat.cast_mul]

private theorem fe_neg (a : X25519.Fe) : fe (-a) = -fe a := by
  simp only [fe, Fin.val_neg', natCast_mod_p]
  have hp : (X25519.P : ZMod curve25519.p) = 0 := by rw [modulus_eq, ZMod.natCast_self]
  rw [Nat.cast_sub a.isLt.le, hp, zero_sub]

private theorem fe_sub (a b : X25519.Fe) : fe (a - b) = fe a - fe b := by
  rw [sub_eq_add_neg a b, fe_add, fe_neg, sub_eq_add_neg]

private theorem fe_zero : fe 0 = 0 := by
  show fe (Fin.ofNat X25519.P 0) = _
  rw [fe_ofNat, Nat.cast_zero]

private theorem fe_one : fe 1 = 1 := by
  show fe (Fin.ofNat X25519.P 1) = _
  rw [fe_ofNat, Nat.cast_one]

private theorem fe_a24 : fe X25519.a24 = curve25519.montgomery.a24 := by
  rw [curve25519.montgomery_a24_eq]
  exact fe_ofNat 121665

private theorem fe_pow (a : X25519.Fe) (e : Nat) : fe (X25519.pow a e) = fe a ^ e := by
  induction e using Nat.strong_induction_on generalizing a with
  | ind e ih =>
    rw [X25519.pow]
    by_cases he : e = 0
    · simp [he, fe_one]
    · simp only [he, ↓reduceIte]
      have hpow := ih (e / 2) (by omega) (a * a)
      rw [fe_mul, ← pow_two (fe a), ← pow_mul] at hpow
      by_cases hh : e % 2 = 0
      · rw [ite_eq_left hh, hpow, show 2 * (e / 2) = e by omega]
      · rw [ite_eq_right hh, fe_mul, hpow, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]

private def state (s : X25519.Ladder) : LadderState (ZMod curve25519.p) :=
  ⟨⟨fe s.x2, fe s.z2⟩, ⟨fe s.x3, fe s.z3⟩, s.swap == 1⟩

private theorem ladderStep_eq (k t : Nat) (u : X25519.Fe) (s : X25519.Ladder) (hs : s.swap ≤ 1) :
    state (X25519.ladderStep k u s t) =
      ladderStep curve25519.montgomery.a24 (fe u) (state s) (k.testBit t) := by
  have hbit : (k >>> t) &&& 1 = (k.testBit t).toNat := by
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ t) with h | h <;> simp [h]
  obtain ⟨x2, z2, x3, z3, sw⟩ := s
  change sw ≤ 1 at hs
  have hsw : sw = 0 ∨ sw = 1 := by omega
  rcases hsw with rfl | rfl <;> cases hkt : k.testBit t <;>
    simp [X25519.ladderStep, hbit, hkt, state, X25519.cswap, ladderStep, cswap, dbl, add,
      fe_mul, fe_add, fe_sub, fe_a24, pow_two]

private theorem fold_eq (k : Nat) (u : X25519.Fe) (ts : List Nat) (s : X25519.Ladder) (hs : s.swap ≤ 1) :
    state (ts.foldl (X25519.ladderStep k u) s) = (ts.map (k.testBit ·)).foldl
      (ladderStep curve25519.montgomery.a24 (fe u)) (state s) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons, List.map_cons]
    have hstep : (X25519.ladderStep k u s t).swap ≤ 1 := by
      unfold X25519.ladderStep X25519.cswap
      simp only [Nat.and_one_is_mod]
      omega
    rw [ih _ hstep, ladderStep_eq _ _ _ _ hs]

private theorem loop_eq (a24 u : ZMod curve25519.p) (k n : Nat)
    (s : LadderState (ZMod curve25519.p)) :
    ((List.range n).reverse.map (k.testBit ·)).foldl (ladderStep a24 u) s =
      ladderLoop a24 u k n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.foldl_cons, ladderLoop, ih]

private theorem output_eq (s : X25519.Ladder) :
    fe ((X25519.cswap s.swap s.x2 s.x3).1 * X25519.pow (X25519.cswap s.swap s.z2 s.z3).1 (X25519.P - 2)) =
      (cswap (state s).swap (state s).R₀ (state s).R₁).1.toU := by
  rw [curve25519.toU_eq_mul_pow_sub_two]
  by_cases h : s.swap = 1 <;> simp [X25519.cswap, cswap, state, h, fe_mul, fe_pow, modulus_eq]

end vgX25519Bridge

open vgX25519Bridge VG.Spec in
/-- VG's byte-oriented X25519 computes the same coordinate as rind's spec,
including for non-canonical coordinates and when the ladder outputs zero. -/
theorem vgX25519_eq_rfcx25519 (k u : Nat) : vgX25519 k u = rfcx25519 k u := by
  unfold vgX25519 X25519.x25519
  rw [decodeUCoordinate_encodeLE, decodeScalar25519_encodeLE]
  let x := Fin.ofNat X25519.P (u % 2 ^ 255)
  let s := (List.range 255).reverse.foldl (X25519.ladderStep (curve25519.clamp k) x)
    { x2 := 1, z2 := 0, x3 := x, z3 := 1, swap := 0 }
  let r := (X25519.cswap s.swap s.x2 s.x3).1 *
    X25519.pow (X25519.cswap s.swap s.z2 s.z3).1 (X25519.P - 2)
  change Ed25519.decodeLE (Ed25519.encodeLE 32 r.val) = _
  have hr : r.val < 256 ^ 32 := r.isLt.trans (by rw [X25519.P]; decide)
  rw [decodeLE_encodeLE, Nat.mod_eq_of_lt hr, ← fe_val]
  unfold r
  rw [output_eq]
  unfold s
  rw [fold_eq _ _ _ _ (by change 0 ≤ 1; decide), loop_eq]
  simp only [state, fe_zero, fe_one]
  unfold x
  rw [fe_ofNat]
  rfl

end rind.spec
