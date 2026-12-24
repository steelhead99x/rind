module
public import Rind.Aarch64.AesGcm8x192Ops
public import Rind.GcmSpec
@[expose] public section

open rind.vale rind.simd rind.s2n Polynomial
open rind.aarch64.gcm8x192 hiding swap_zero

/-!
# One reduction per group of eight blocks

The hash of rind's one-pass AES-GCM on aarch64. Each block of a group is
multiplied by a descending power of H, the first plus the hash of the groups
before it, and the products are added unreduced and reduced once. The first
group is the short one, so the last ends with the lengths block.
`AesGcmShortAsm` proves that the assembly keeps `Agg`'s sums.
-/

local notation "P" => Polynomial (ZMod 2)

namespace rind.aarch64.gcmShort

/-- The power of H the next block is multiplied by, or zero when it starts a
group, and the Karatsuba terms of the products so far. -/
structure Agg where
  power : Nat
  terms : BitVec 128 × BitVec 128 × BitVec 128

/-- The hash of the groups so far, once a group ends. -/
def Agg.reduced (s : Agg) : BitVec 128 := reduceModel s.terms.1 s.terms.2.1 s.terms.2.2

/-- The state before a group's block: the group before it is reduced. -/
def Agg.ready (s : Agg) : Agg := if s.power = 0 then ⟨8, 0, 0, 0⟩ else s

/-- The block `x` as it is multiplied. -/
def Agg.input (s : Agg) (x : BitVec 128) : BitVec 128 := if s.power = 0 then x ^^^ s.reduced else x

/-- The next block `x`, under the powers `p i` of H, from H itself. -/
def Agg.add (p : Nat → BitVec 128) (s : Agg) (x : BitVec 128) : Agg :=
  ⟨s.ready.power - 1, accum s.ready.terms [(s.input x, p (s.ready.power - 1))]⟩

theorem Agg.ready_power (s : Agg) (h : s.power ≤ 8) : 1 ≤ s.ready.power ∧ s.ready.power ≤ 8 := by
  unfold Agg.ready; split <;> simp_all; omega

theorem Agg.add_power (p : Nat → BitVec 128) (s : Agg) (x : BitVec 128) (h : s.power ≤ 8) :
    (s.add p x).power ≤ 7 := by
  have := s.ready_power h; simp only [Agg.add]; omega

/-- The state `m` blocks short of the end, when GHASH's value so far is `Y`:
the products so far sum to `Y` times H to the power, or to `Y` itself at a
group's end. -/
def Agg.Inv (H : P) (s : Agg) (Y : P) (m : Nat) : Prop :=
  s.power ≤ 8 ∧ s.power % 8 = m % 8 ∧ ∃ ps : List (BitVec 128 × BitVec 128),
    s.terms = accum (0, 0, 0) ps ∧
    (ps.map fun q => toPoly (mulModel q.1 q.2)).sum = if s.power = 0 then Y else gf128MulRev Y (gPower H s.power)

theorem reduce_inv (s : Agg) (ps : List (BitVec 128 × BitVec 128)) (hs : s.terms = accum (0, 0, 0) ps) :
    toPoly s.reduced = (ps.map fun q => toPoly (mulModel q.1 q.2)).sum := by
  rw [Agg.reduced, hs]; exact toPoly_reduceAll ps

/-- Key H's powers, as the table keeps them. -/
def powers (H : BitVec 128) (i : Nat) : BitVec 128 := hPower (ghashTwist H) i

theorem Agg.add_inv (H : BitVec 128) (s : Agg) (Y : P) (m : Nat) (hs : s.Inv (toPoly H) Y (m + 1))
    (x : BitVec 128) : (s.add (powers H) x).Inv (toPoly H) (gf128MulRev (Y + toPoly x) (toPoly H)) m := by
  obtain ⟨hle, hmod, ps, hacc, hsum⟩ := hs
  have hH := small_toPoly H
  by_cases h0 : s.power = 0
  · have hY : toPoly s.reduced = Y := by rw [reduce_inv s ps hacc, hsum, ite_eq_left h0]
    refine ⟨by simp [Agg.add, Agg.ready, h0], by simp [Agg.add, Agg.ready, h0]; omega,
      [(x ^^^ s.reduced, powers H 7)], by simp [Agg.add, Agg.ready, Agg.input, h0], ?_⟩
    simp only [Agg.add, Agg.ready, h0, ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, show (8 - 1 : Nat) = 7 from rfl, show (7 : Nat) ≠ 0 by decide, ite_false]
    unfold powers
    rw [mul_data _ _ _ (small_gPower _ hH _) (toPoly_hPower H 7), toPoly_xor, hY,
      mulRev_pow _ _ 7 (by omega), add_comm]
  · obtain ⟨q, hq⟩ : ∃ q, s.power = q + 1 := ⟨s.power - 1, by omega⟩
    refine ⟨by simp [Agg.add, Agg.ready, h0]; omega, by simp [Agg.add, Agg.ready, h0]; omega,
      ps ++ [(x, powers H (s.power - 1))],
      by simp only [Agg.add, Agg.ready, Agg.input, h0, ite_false]; rw [accum_append, ← hacc], ?_⟩
    simp only [Agg.add, Agg.ready, h0, ite_false, List.map_append, List.sum_append, hsum, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold powers
    rw [mul_data _ _ _ (small_gPower _ hH _) (toPoly_hPower H _), hq, show q + 1 - 1 = q by omega,
      ← mulRev_add_left]
    by_cases hq0 : q = 0
    · subst hq0; simp [gPower_one]
    · rw [ite_eq_right hq0, mulRev_pow _ _ q (by omega)]

/-- The blocks `xs` in turn. -/
def Agg.addAll (H : BitVec 128) (s : Agg) (xs : List (BitVec 128)) : Agg := xs.foldl (Agg.add (powers H)) s

theorem Agg.addAll_append (H : BitVec 128) (s : Agg) (xs ys : List (BitVec 128)) :
    s.addAll H (xs ++ ys) = (s.addAll H xs).addAll H ys := List.foldl_append

theorem Agg.addAll_inv (H : BitVec 128) : ∀ (xs : List (BitVec 128)) (s : Agg) (Y : P) (m : Nat),
    s.Inv (toPoly H) Y (m + xs.length) → (s.addAll H xs).Inv (toPoly H) (ghashPoly (toPoly H) Y (xs.map toPoly)) m
  | [], s, Y, m, h => by simpa [ghashPoly_nil, Agg.addAll] using h
  | x :: xs, s, Y, m, h => by
    have := Agg.addAll_inv H xs _ _ m (Agg.add_inv H s Y (m + xs.length)
      (by simpa [List.length_cons, Nat.add_assoc] using h) x)
    simpa [Agg.addAll, ghashPoly_cons] using this

/-- Before the first of `n` blocks. -/
def Agg.init (n : Nat) : Agg := ⟨(n - 1) % 8 + 1, 0, 0, 0⟩

theorem Agg.init_inv (H : P) (n : Nat) (hn : 0 < n) : (Agg.init n).Inv H 0 n :=
  ⟨by simp only [Agg.init]; omega, by simp only [Agg.init]; omega, [], rfl, by simp [Agg.init, mulRev_zero_left]⟩

theorem Agg.addAll_power (H : BitVec 128) (s : Agg) (h : s.power ≤ 8) : ∀ xs, (s.addAll H xs).power ≤ 8 := by
  intro xs
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih _ (by have := s.add_power (powers H) x h; omega)

/-- With every one of the blocks added, the reduced sums are SP 800-38D's
GHASH of them. -/
theorem Agg.finish (H : BitVec 128) (xs : List (BitVec 128)) (hx : xs ≠ []) :
    ((Agg.init xs.length).addAll H xs).reduced = nistGhash H 0 xs := by
  have hl : 0 < xs.length := List.length_pos_iff.2 hx
  have inv := Agg.addAll_inv H xs _ 0 0 (by simpa using Agg.init_inv (toPoly H) xs.length hl)
  obtain ⟨xs, x, rfl⟩ : ∃ ys y, xs = ys ++ [y] := ⟨_, _, (List.dropLast_append_getLast hx).symm⟩
  have h7 := Agg.add_power (powers H) _ x
    (Agg.addAll_power H (Agg.init (xs ++ [x]).length) (by simp only [Agg.init]; omega) xs)
  rw [Agg.addAll_append] at inv ⊢
  obtain ⟨-, hmod, ps, hacc, hsum⟩ := inv
  apply toPoly_inj
  rw [reduce_inv _ ps hacc, hsum, toPoly_nistGhash, ite_eq_left, show toPoly (0 : BitVec 128) = 0 from toPoly_zero']
  change (Agg.add _ _ _).power = 0
  change (Agg.add _ _ _).power % 8 = _ at hmod
  omega

end rind.aarch64.gcmShort
