module
public import Rind.X86_64.Sqr8xShiftBlocks
@[expose] public section

/-! # bn_sqr8x_internal's shift and add, its arithmetic

`a²` as the triangle's products doubled plus the squares, the sums the shift's runs add up, and the stores to `t`
keeping the rest of memory and `a`. -/

open VG VG.X86_64 Rind.X86_64.Mul4x rind.x86_64.asm rind.x86_64.acct rind.x86_64.mul4x rind.x86_64.sqrx8x

set_option exponentiation.threshold 4096

namespace rind.x86_64.sqr8x

/-- `a`'s words from `r` to `k`, the tail of `val a k`. -/
abbrev tail (a : Nat → BitVec 64) (k r : Nat) : Nat := val (fun j => a (r + j)) (k - r)

/-- One word's value. -/
theorem val_single (f : Nat → BitVec 64) : val f 1 = (f 0).toNat := by simp [val, gsum]

/-- A tail is its first word and the tail after it. -/
theorem tail_succ (a : Nat → BitVec 64) (k r : Nat) (h : r < k) :
    tail a k r = (a r).toNat + 2 ^ 64 * tail a k (r + 1) := by
  have e := val_split (fun j => a (r + j)) 1 (k - r - 1)
  rw [show 1 + (k - r - 1) = k - r by omega, val_single, Nat.add_zero] at e
  have e2 : (fun i => a (r + (1 + i))) = (fun j => a (r + 1 + j)) := by funext i; rw [Nat.add_assoc]
  rw [e2] at e
  show val (fun j => a (r + j)) (k - r) = (a r).toNat + 2 ^ 64 * val (fun j => a (r + 1 + j)) (k - (r + 1))
  rw [e, show k - (r + 1) = k - r - 1 by omega]

/-- The squares of `a`'s first `r` words and the first `r` rows of the triangle, doubled, are `a²` but for the
square of the tail from `r`. -/
theorem sq_rows (a : Nat → BitVec 64) (k r : Nat) (h : r ≤ k) :
    val a k * val a k = sqs a r + 2 * crossTo a k r + 2 ^ (128 * r) * (tail a k r * tail a k r) := by
  induction r with
  | zero => simp [sqs, crossTo, tail]
  | succ r ih =>
    rw [ih (by omega), tail_succ a k r (by omega), sqs, crossTo, rowT]
    have e1 : (2 : Nat) ^ (128 * (r + 1)) = 2 ^ (128 * r) * 2 ^ 128 := by rw [← pow_add]; ring_nf
    have e2 : (2 : Nat) ^ (64 * (2 * r + 1)) = 2 ^ (128 * r) * 2 ^ 64 := by rw [← pow_add]; ring_nf
    have e3 : k - r - 1 = k - (r + 1) := by omega
    rw [e1, e2, e3]
    ring

/-- `a²` is the triangle's products doubled plus the squares. -/
theorem sq_cross (a : Nat → BitVec 64) (k : Nat) : 2 * cross a k + sqs a k = val a k * val a k := by
  have := sq_rows a k k le_rfl
  simp only [tail, Nat.sub_self, val, gsum, Nat.mul_zero, Nat.add_zero] at this
  rw [this]; ring

/-- Four more words. -/
theorem val_add4 (f : Nat → BitVec 64) (q : Nat) :
    val f (q + 4) = val f q + 2 ^ (64 * q) * ((f q).toNat + (f (q + 1)).toNat * 2 ^ 64 +
      (f (q + 2)).toNat * 2 ^ 128 + (f (q + 3)).toNat * 2 ^ 192) := by
  simp only [val, gsum, Nat.mul_add, pow_add]; ring

/-- Eight more words. -/
theorem val_add8 (f : Nat → BitVec 64) (q : Nat) :
    val f (q + 8) = val f q + 2 ^ (64 * q) * ((f q).toNat + (f (q + 1)).toNat * 2 ^ 64 +
      (f (q + 2)).toNat * 2 ^ 128 + (f (q + 3)).toNat * 2 ^ 192 + (f (q + 4)).toNat * 2 ^ 256 +
      (f (q + 5)).toNat * 2 ^ 320 + (f (q + 6)).toNat * 2 ^ 384 + (f (q + 7)).toNat * 2 ^ 448) := by
  simp only [val, gsum, Nat.mul_add, pow_add]; ring

/-- Two more squares. -/
theorem sqs_add2 (a : Nat → BitVec 64) (n : Nat) :
    sqs a (n + 2) = sqs a n + 2 ^ (128 * n) * ((a n).toNat * (a n).toNat +
      (a (n + 1)).toNat * (a (n + 1)).toNat * 2 ^ 128) := by
  simp only [sqs, Nat.mul_add, pow_add]; ring

/-- Four more squares. -/
theorem sqs_add4 (a : Nat → BitVec 64) (n : Nat) :
    sqs a (n + 4) = sqs a n + 2 ^ (128 * n) * ((a n).toNat * (a n).toNat +
      (a (n + 1)).toNat * (a (n + 1)).toNat * 2 ^ 128 + (a (n + 2)).toNat * (a (n + 2)).toNat * 2 ^ 256 +
      (a (n + 3)).toNat * (a (n + 3)).toNat * 2 ^ 384) := by
  simp only [sqs, Nat.mul_add, pow_add]; ring

/-- Stores to `t` keep `Keeps` and `a`'s words. -/
theorem keeps_wrs {M₀ M : Mem} {k : Nat} {ap fp : Addr} {a : Nat → BitVec 64} (hK : Keeps M₀ M fp k)
    (hA : ∀ i < k, M.readW (wa ap i) 64 = a i)
    (hk : k < 2 ^ 29) (hap : ap.toNat + 8 * k ≤ 2 ^ 64) (hfp : fp.toNat + 8 * (2 * k + 9) ≤ 2 ^ 64)
    (sepA : ap.toNat + 8 * k ≤ fp.toNat ∨ fp.toNat + 8 * (2 * k + 9) ≤ ap.toNat)
    (q : Nat) (ws : List (BitVec 64)) (hq : q + ws.length ≤ 2 * k + 2) :
    Keeps M₀ (wrs M fp q ws) fp k ∧ ∀ i < k, (wrs M fp q ws).readW (wa ap i) 64 = a i := by
  induction ws generalizing M q with
  | nil => exact ⟨hK, hA⟩
  | cons w ws ih =>
    obtain ⟨K1, A1⟩ := keeps_write hK hA hk hap hfp sepA (q + 7) (by simp at hq; omega) w
    exact ih K1 A1 (q + 1) (by simp at hq; omega)

/-- The `shift` loop's `rbp` before run `j`, plus 32, is zero after the last run. -/
theorem rbp_zero (k j : Nat) (hj : 4 * j + 8 ≤ k) (hk : k < 2 ^ 29) :
    (wa (BitVec.ofNat 64 (2 ^ 64 - 8 * k + 32 + 32 * j)) 4 == 0) = decide (4 * j + 8 = k) := by
  by_cases h : 4 * j + 8 = k
  · rw [decide_eq_true h, beq_iff_eq]; simp only [wa]; bv_omega
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro h'
    simp only [wa] at h'
    apply h
    bv_omega

end rind.x86_64.sqr8x
