module
public import Rind.Armv7.Funs
public import Rind.Armv7.Poly1305Encoding
public import Rind.Armv7.Poly1305
@[expose] public section

open Aeneas Aeneas.Std Result

namespace rind.armv7.poly1305
open low.arm.poly1305_arm

/-- The ten live words of the aligned field-element pair, five per lane. -/
def lane (h : Fe1305x2) (i : Fin 2) : Limbs :=
  let v := h.v.val
  ⟨v[i.val]!.val, v[i.val+2]!.val, v[i.val+4]!.val, v[i.val+6]!.val, v[i.val+8]!.val⟩

def Limbs.Bounded (n : Nat) (x : Limbs) : Prop :=
  x.a < 2^n ∧ x.b < 2^n ∧ x.c < 2^n ∧ x.d < 2^n ∧ x.e < 2^n

def Limbs.plus (x y : Limbs) : Limbs :=
  ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d, x.e+y.e⟩

theorem Limbs.Bounded.weaken {x : Limbs} {m n : Nat} (h : x.Bounded m) (le : m ≤ n) :
    x.Bounded n := by
  have hpow : 2^m ≤ 2^n := Nat.pow_le_pow_right (by decide) le
  obtain ⟨a,b,c,d,e⟩ := h
  exact ⟨lt_of_lt_of_le a hpow, lt_of_lt_of_le b hpow, lt_of_lt_of_le c hpow,
    lt_of_lt_of_le d hpow, lt_of_lt_of_le e hpow⟩

theorem Limbs.plus_bound {x y : Limbs} (hx : x.Bounded 27) (hy : y.Bounded 27) :
    (x.plus y).Bounded 28 := by
  obtain ⟨a,b,c,d,e⟩ := hx
  obtain ⟨f,g,h,i,j⟩ := hy
  simp only [Limbs.Bounded, Limbs.plus]
  omega

theorem Limbs.plus_value (x y : Limbs) : (x.plus y).value = x.value + y.value := by
  simp only [Limbs.plus, Limbs.value]
  omega

/-!
Both calls instantiate `OPENSSL_POLY1305_NEON2_ADDMULMOD_CORRECT` and
`POLY1305_ADDMUL26` in rind's armv7 HOL Light proof. The aligned references
in the Rust wrappers cover all 40 live bytes and cannot overlap the code.
The HOL theorem permits the first and second inputs to coincide, and the
output to coincide with the first input. The bounds below are the numerical
premises that remain for callers to prove.
-/

/-- Squaring passes x twice, a zero addend, and a separate destination. -/
@[step] axiom square_spec (out x : Fe1305x2) (hx : ∀ i, (lane x i).Bounded 27) :
    square out x ⦃ r => ∀ i, (lane r i).Bounded 27 ∧
      (lane r i).value ≡ (lane x i).value^2 [MOD rind.spec.poly1305.p] ⦄

/-- The in-place accumulator passes itself as both output and first input. -/
@[step] axiom addmulmod_spec (h y c : Fe1305x2)
    (hs : ∀ i, ((lane h i).plus (lane c i)).Bounded 28) (hy : ∀ i, (lane y i).Bounded 27) :
    addmulmod h y c ⦃ r => ∀ i, (lane r i).Bounded 27 ∧
      (lane r i).value ≡ ((lane h i).value + (lane c i).value) * (lane y i).value [MOD rind.spec.poly1305.p] ⦄

/-- The powers of the clamped key at offsets 0 and 48 in the assembly table. -/
def powers (pre : Std.Array Fe1305x2 2#usize) (r : Nat) : Prop :=
  have len : pre.val.length = 2 := pre.property
  ∀ i : Fin 2,
    (lane (pre.val[0]'(by omega)) i).Bounded 27 ∧ (lane (pre.val[1]'(by omega)) i).Bounded 27 ∧
    (lane (pre.val[0]'(by omega)) i).value ≡ r^2 [MOD rind.spec.poly1305.p] ∧
    (lane (pre.val[1]'(by omega)) i).value ≡ r^4 [MOD rind.spec.poly1305.p]

/-- The assembly call on the first `len` bytes of `input`, at most one MiB,
as `blocks` passes it. The HOL length theorem gives the consumed pair count
and the bytes left. `POLY1305_GROUPS_FIELD` and `POLY1305_RUN_FIELD` give the
two lanes of `absorb` for a table containing r² and r⁴. -/
axiom neon2_blocks_spec (h : Fe1305x2) (pre : Std.Array Fe1305x2 2#usize) (input : Slice U8)
    (len : Usize) (r : Nat) (hp : powers pre r) (hh : ∀ i, (lane h i).Bounded 28)
    (hl : 32 < len.val) (hin : len.val ≤ input.val.length) (hcap : len.val ≤ 2^20) :
    neon2_blocks h pre input len ⦃ left out =>
      let count := bufferedPairs len.val
      let z := absorb r (input.val.map U8.bv) count 0 (lane h 0).value (lane h 1).value
      left.val = len.val - 32*count ∧ (∀ i, (lane out i).Bounded 27) ∧
      (lane out 0).value ≡ z.1 [MOD rind.spec.poly1305.p] ∧
      (lane out 1).value ≡ z.2 [MOD rind.spec.poly1305.p] ⦄

/-- `blocks` caps its input at one MiB and returns the bytes the assembly consumed. -/
theorem blocks_spec (h : Fe1305x2) (pre : Std.Array Fe1305x2 2#usize) (input : Slice U8)
    (r : Nat) (hp : powers pre r) (hh : ∀ i, (lane h i).Bounded 28)
    (hl : 32 < input.val.length) :
    blocks h pre input ⦃ used out =>
      let count := bufferedPairs (min input.val.length (2^20))
      let z := absorb r (input.val.map U8.bv) count 0 (lane h 0).value (lane h 1).value
      used.val = 32*count ∧ (∀ i, (lane out i).Bounded 27) ∧
      (lane out 0).value ≡ z.1 [MOD rind.spec.poly1305.p] ∧
      (lane out 1).value ≡ z.2 [MOD rind.spec.poly1305.p] ⦄ := by
  unfold blocks
  step as ⟨cap, hcap⟩
  · rcases System.Platform.numBits_eq with hb | hb <;> simp [hb]
  have hcap' : cap.val = 2^20 := by
    rw [hcap, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  simp only [lift, bind_ok]
  set len := core.cmp.impls.OrdUsize.min input.len cap
  have hlen : len.val = min input.val.length (2^20) := by
    simp only [len, core.cmp.impls.OrdUsize.min_val, hcap']
    scalar_tac
  step with neon2_blocks_spec h pre input len r hp hh (by omega) (by omega) (by omega)
    as ⟨left, out, hleft, hb, h0, h1⟩
  have e : (core.cmp.impls.OrdUsize.min input.len cap).val = min input.val.length (2^20) := hlen
  rw [e] at hleft h0 h1
  have fits : 32 * bufferedPairs (min input.val.length (2^20)) ≤ min input.val.length (2^20) := by
    unfold bufferedPairs; omega
  step as ⟨used, hused⟩
  exact ⟨by omega, hb, h0, h1⟩

end rind.armv7.poly1305
