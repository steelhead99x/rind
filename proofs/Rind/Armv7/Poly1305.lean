module
public import Rind.S2nChaCha20Poly1305
public import Mathlib.Tactic.Ring
@[expose] public section

namespace rind.armv7.poly1305
open rind.spec

/-- The two accumulators just after consuming a pair of message blocks.
The powers of the clamped key belonging to the pair are still outstanding. -/
def represents (r : Nat) (msg : List (BitVec 8)) (i h₀ h₁ : Nat) : Prop :=
  h₀ * r^2 + h₁ * r ≡ s2n.poly1305Acc r msg (2*i) [MOD poly1305.p]

/-- The little-endian message block with its high one bit, including a short final block. -/
def block (msg : List (BitVec 8)) (j : Nat) : Nat :=
  let b := (msg.drop (16*j)).take 16
  poly1305.leNum b + 2^(8*b.length)

private theorem acc_succ (r : Nat) (msg : List (BitVec 8)) (j : Nat) :
    s2n.poly1305Acc r msg (j+1) =
    (s2n.poly1305Acc r msg j + block msg j) * r % poly1305.p := by
  simp only [s2n.poly1305Acc, block, s2n.numOfBytelist_eq, s2n.p1305, poly1305.p, Nat.add_assoc]

theorem represents_zero (r : Nat) (msg : List (BitVec 8)) : represents r msg 0 0 0 := by
  simp [represents, s2n.poly1305Acc, Nat.ModEq]

/-- Extending the message leaves already absorbed, complete blocks unchanged. -/
private theorem acc_append (r : Nat) (msg extra : List (BitVec 8)) (n : Nat)
    (hn : 16*n ≤ msg.length) :
    s2n.poly1305Acc r (msg ++ extra) n = s2n.poly1305Acc r msg n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [acc_succ, acc_succ, ih (by omega)]
    simp only [block, List.drop_append_of_le_length (show 16*n ≤ msg.length by omega),
      List.take_append_of_le_length (show 16 ≤ (msg.drop (16*n)).length by simp; omega)]

theorem represents_append {r i h₀ h₁ : Nat} {msg : List (BitVec 8)}
    (h : represents r msg i h₀ h₁) (hn : 32*i ≤ msg.length) (extra : List (BitVec 8)) :
    represents r (msg ++ extra) i h₀ h₁ := by
  simpa only [represents, acc_append _ _ _ _ (by omega : 16*(2*i) ≤ msg.length)] using h

/-- Consuming a pair multiplies each old lane by r² before adding that lane's block. -/
theorem represents_pair {r i h₀ h₁ k₀ k₁ : Nat} {msg : List (BitVec 8)}
    (h : represents r msg i h₀ h₁)
    (hk₀ : k₀ ≡ h₀ * r^2 + block msg (2*i) [MOD poly1305.p])
    (hk₁ : k₁ ≡ h₁ * r^2 + block msg (2*i+1) [MOD poly1305.p]) :
    represents r msg (i+1) k₀ k₁ := by
  unfold represents at *
  rw [show 2*(i+1) = (2*i+1)+1 by omega, acc_succ, acc_succ]
  calc
    _ ≡ _ [MOD poly1305.p] := (hk₀.mul_right (r^2)).add (hk₁.mul_right r)
    _ = (((h₀ * r^2 + h₁ * r + block msg (2*i)) * r) + block msg (2*i+1)) * r := by ring
    _ ≡ _ [MOD poly1305.p] := (((h.add_right _).mul_right r).trans
      (Nat.mod_modEq _ _).symm |>.add_right _ |>.mul_right r).trans (Nat.mod_modEq _ _).symm

/-- The 64-byte loop fuses two pair updates with precomputed r⁴ and r². -/
theorem represents_two_pairs {r i h₀ h₁ k₀ k₁ : Nat} {msg : List (BitVec 8)}
    (h : represents r msg i h₀ h₁)
    (hk₀ : k₀ ≡ h₀*r^4 + block msg (2*i)*r^2 + block msg (2*i+2) [MOD poly1305.p])
    (hk₁ : k₁ ≡ h₁*r^4 + block msg (2*i+1)*r^2 + block msg (2*i+3) [MOD poly1305.p]) :
    represents r msg (i+2) k₀ k₁ := by
  have h' := represents_pair h (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  apply represents_pair h'
  · convert hk₀ using 1; ring_nf
  · convert hk₁ using 1; ring_nf


/-- Absorb the pairs starting at i using the two loop bodies' field equations. -/
def absorb (r : Nat) (msg : List (BitVec 8)) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, a, b => (a,b)
  | 1, i, a, b => ((a*r^2 + block msg (2*i)) % poly1305.p,
                     (b*r^2 + block msg (2*i+1)) % poly1305.p)
  | n+2, i, a, b => absorb r msg n (i+2)
      ((a*r^4 + block msg (2*i)*r^2 + block msg (2*i+2)) % poly1305.p)
      ((b*r^4 + block msg (2*i+1)*r^2 + block msg (2*i+3)) % poly1305.p)

theorem absorb_spec (r : Nat) (msg : List (BitVec 8)) :
    ∀ n i a b, represents r msg i a b →
      represents r msg (i+n) (absorb r msg n i a b).1 (absorb r msg n i a b).2
  | 0, i, a, b, h => by simpa [absorb] using h
  | 1, i, a, b, h => represents_pair h (Nat.mod_modEq _ _) (Nat.mod_modEq _ _)
  | n+2, i, a, b, h => by
    simp only [absorb, show i + (n+2) = (i+2)+n by omega]
    exact absorb_spec r msg n _ _ _ (represents_two_pairs h (Nat.mod_modEq _ _) (Nat.mod_modEq _ _))

/-- Starting a call on a slice at a pair boundary reads the same blocks as
starting at that pair in the caller's message. -/
theorem absorb_drop (r : Nat) (msg : List (BitVec 8)) (start n i a b : Nat) :
    absorb r (msg.drop (32*start)) n i a b = absorb r msg n (start+i) a b := by
  have at_block (j : Nat) :
      block (msg.drop (32*start)) j = block msg (2*start+j) := by
    simp only [block, List.drop_drop, show 32*start + 16*j = 16*(2*start+j) by omega]
  induction n using Nat.twoStepInduction generalizing i a b with
  | zero => rfl
  | one => simp only [absorb, at_block, Nat.mul_add, Nat.add_assoc]
  | more n ih _ =>
    simp only [absorb, at_block, Nat.mul_add, Nat.add_assoc, ih]

/-- A nonempty update retains the final 1 to 32 bytes, including a whole
pair when the input ends at a pair boundary. -/
def bufferedPairs (bytes : Nat) := (bytes - 1) / 32

/-- The public trip counts of the 64-byte and 32-byte loops consume exactly
the pairs before the buffered suffix. -/
theorem blocks_consumed (bytes : Nat) :
    let k := (bytes-1)/64
    let t := bytes - 64*k
    let left := if t>32 then t-32 else t
    2*k + (if t>32 then 1 else 0) = bufferedPairs bytes ∧
      32 * bufferedPairs bytes + left = bytes ∧ left ≤ 32 ∧ (left=0 ↔ bytes=0) := by
  dsimp [bufferedPairs]
  split <;> omega

/-- The lane invariant holds across arbitrary splits between calls, including
empty chunks and a carried buffer of exactly 32 bytes. -/
theorem absorb_append (r : Nat) (msg chunk : List (BitVec 8)) (a b : Nat)
    (h : represents r msg (bufferedPairs msg.length) a b) :
    let i := bufferedPairs msg.length
    let j := bufferedPairs (msg ++ chunk).length
    let lanes := absorb r (msg ++ chunk) (j-i) i a b
    represents r (msg ++ chunk) j lanes.1 lanes.2 := by
  intro i j lanes
  have hi : 32*i ≤ msg.length := by dsimp [i, bufferedPairs]; omega
  have hij : i ≤ j := by dsimp [i, j, bufferedPairs]; simp only [List.length_append]; omega
  have res := absorb_spec r (msg ++ chunk) (j-i) i a b (represents_append h hi chunk)
  simpa only [show i+(j-i)=j by omega, lanes] using res

/-- With at most 16 buffered bytes, the final multipliers are r and 1. -/
theorem finish_one {r i h₀ h₁ k₀ k₁ : Nat} {msg : List (BitVec 8)}
    (h : represents r msg i h₀ h₁)
    (hk₀ : k₀ ≡ (h₀*r^2 + block msg (2*i))*r [MOD poly1305.p])
    (hk₁ : k₁ ≡ h₁*r^2 [MOD poly1305.p]) :
    k₀ + k₁ ≡ s2n.poly1305Acc r msg (2*i+1) [MOD poly1305.p] := by
  unfold represents at h
  rw [acc_succ]
  calc
    _ ≡ _ [MOD poly1305.p] := hk₀.add hk₁
    _ = (h₀*r^2 + h₁*r + block msg (2*i))*r := by ring
    _ ≡ _ [MOD poly1305.p] := ((h.add_right _).mul_right r).trans (Nat.mod_modEq _ _).symm

/-- With two buffered blocks, the final multipliers are r² and r. -/
theorem finish_two {r i h₀ h₁ k₀ k₁ : Nat} {msg : List (BitVec 8)}
    (h : represents r msg i h₀ h₁)
    (hk₀ : k₀ ≡ (h₀*r^2 + block msg (2*i))*r^2 [MOD poly1305.p])
    (hk₁ : k₁ ≡ (h₁*r^2 + block msg (2*i+1))*r [MOD poly1305.p]) :
    k₀ + k₁ ≡ s2n.poly1305Acc r msg (2*i+2) [MOD poly1305.p] := by
  have h' := represents_pair h (Nat.ModEq.refl _) (Nat.ModEq.refl _)
  unfold represents at h'
  rw [show 2 * (i + 1) = 2 * i + 2 by omega] at h'
  exact (hk₀.add hk₁).trans h'

/-- Freezing the sum of the lanes and adding the little-endian pad gives the RFC tag. -/
theorem encode_tag (key msg : List (BitVec 8)) (a : Nat)
    (h : a ≡ s2n.poly1305Acc (poly1305.clamp (poly1305.leNum (key.take 16))) msg
      ((msg.length + 15) / 16) [MOD poly1305.p]) :
    (BitVec.ofNat 128 (a % poly1305.p + poly1305.leNum (key.drop 16))).toLEBytes =
    poly1305.mac key msg := by
  have hlt (r n : Nat) : s2n.poly1305Acc r msg n < poly1305.p := by
    cases n with
    | zero => exact (by decide : 0 < poly1305.p)
    | succ n => rw [acc_succ]; exact Nat.mod_lt _ (by decide)
  unfold Nat.ModEq at h
  rw [poly1305.mac, ← s2n.poly1305Acc_eq, h, Nat.mod_eq_of_lt (hlt _ _)]

end rind.armv7.poly1305
