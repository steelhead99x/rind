module

public import VerifiedGarbage.Proof.Framework.PlainSimp
public import VerifiedGarbage.Proof.Ed25519.AArch64.Step
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Ed25519.Word64
public import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
public import VerifiedGarbage.Proof.Framework.Bswap
import VerifiedGarbage.Proof.Framework.AArch64.Exec

/-! Rows of a four-by-four word product with the words of one
operand in registers (`rowFirst`, `rowAcc`), and the instances the field
multiplication and reduction use. -/

@[expose] public section

namespace VG.Proof.Ed25519.AArch64
variable {large : Bool}

open VG VG.AArch64 Word64

/-- The high word of a product, as `umulh` computes it. -/
abbrev mulHi (a b : Word) : Word := BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)

theorem mul_lo_hi (a b : Word) :
    (a * b).toNat + 2 ^ 64 * (mulHi a b).toNat = a.toNat * b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hp : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  have h1 : (a * b).toNat = a.toNat * b.toNat % 2 ^ 64 := BitVec.toNat_mul _ _
  have h2 : (mulHi a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
    simp only [mulHi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_using [hp])
  rw [h1, h2]
  omega_using []

theorem mul_le (a b : Word) : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
  Nat.mul_le_mul (by have := a.isLt; omega_using []) (by have := b.isLt; omega_using [])

theorem mul_val4 (a b0 b1 b2 b3 : Nat) :
    a * (b0 + 2 ^ 64 * b1 + 2 ^ 128 * b2 + 2 ^ 192 * b3) =
      a * b0 + 2 ^ 64 * (a * b1) + 2 ^ 128 * (a * b2) + 2 ^ 192 * (a * b3) := by
  simp only [Nat.mul_add, Nat.mul_left_comm a]

/-- The carry chains of `rowAcc`, on natural numbers: the low halves `L`
of the products `P` added to `T`, then the high halves `H` one word up. -/
theorem rowAcc_arith {T0 T1 T2 T3 L0 L1 L2 L3 H0 H1 H2 H3 P0 P1 P2 P3
    S0 S1 S2 S3 U R1 R2 R3 R4 C0 C1 C2 C3 C4 D1 D2 D3 D4 : Nat}
    (e0 : S0 + 2 ^ 64 * C0 = T0 + L0 + 0) (e1 : S1 + 2 ^ 64 * C1 = T1 + L1 + C0)
    (e2 : S2 + 2 ^ 64 * C2 = T2 + L2 + C1) (e3 : S3 + 2 ^ 64 * C3 = T3 + L3 + C2)
    (e4 : U + 2 ^ 64 * C4 = 0 + 0 + C3)
    (f1 : R1 + 2 ^ 64 * D1 = S1 + H0 + 0) (f2 : R2 + 2 ^ 64 * D2 = S2 + H1 + D1)
    (f3 : R3 + 2 ^ 64 * D3 = S3 + H2 + D2) (f4 : R4 + 2 ^ 64 * D4 = U + H3 + D3)
    (m0 : L0 + 2 ^ 64 * H0 = P0) (m1 : L1 + 2 ^ 64 * H1 = P1)
    (m2 : L2 + 2 ^ 64 * H2 = P2) (m3 : L3 + 2 ^ 64 * H3 = P3)
    (p0 : P0 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1)) (p1 : P1 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (p2 : P2 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1)) (p3 : P3 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (t0 : T0 < 2 ^ 64) (t1 : T1 < 2 ^ 64) (t2 : T2 < 2 ^ 64) (t3 : T3 < 2 ^ 64) :
    S0 + 2 ^ 64 * R1 + 2 ^ 128 * R2 + 2 ^ 192 * R3 + 2 ^ 256 * R4 =
      T0 + 2 ^ 64 * T1 + 2 ^ 128 * T2 + 2 ^ 192 * T3 +
        (P0 + 2 ^ 64 * P1 + 2 ^ 128 * P2 + 2 ^ 192 * P3) := by
  omega_using [e0, e1, e2, e3, e4, f1, f2, f3, f4, m0, m1, m2, m3, p0, p1, p2, p3, t0, t1, t2, t3]

/-- What `rowAcc` computes, word by word. -/
theorem rowAcc_value (a b0 b1 b2 b3 t0 t1 t2 t3 : Word) :
    let c0 := carryOut t0 (a * b0) false
    let c1 := carryOut t1 (a * b1) c0
    let c2 := carryOut t2 (a * b2) c1
    let c3 := carryOut t3 (a * b3) c2
    let s1 := addCarry t1 (a * b1) c0
    let s2 := addCarry t2 (a * b2) c1
    let s3 := addCarry t3 (a * b3) c2
    let u := addCarry 0 0 c3
    let d1 := carryOut s1 (mulHi a b0) false
    let d2 := carryOut s2 (mulHi a b1) d1
    let d3 := carryOut s3 (mulHi a b2) d2
    val4 (addCarry t0 (a * b0) false) (addCarry s1 (mulHi a b0) false)
        (addCarry s2 (mulHi a b1) d1) (addCarry s3 (mulHi a b2) d2) +
        2 ^ 256 * (addCarry u (mulHi a b3) d3).toNat =
      val4 t0 t1 t2 t3 + a.toNat * val4 b0 b1 b2 b3 := by
  intro c0 c1 c2 c3 s1 s2 s3 u d1 d2 d3
  simp only [val4]
  rw [mul_val4]
  exact rowAcc_arith (addCarry_value t0 (a * b0) false) (addCarry_value t1 (a * b1) c0)
    (addCarry_value t2 (a * b2) c1) (addCarry_value t3 (a * b3) c2) (addCarry_value 0 0 c3)
    (addCarry_value s1 (mulHi a b0) false) (addCarry_value s2 (mulHi a b1) d1)
    (addCarry_value s3 (mulHi a b2) d2) (addCarry_value u (mulHi a b3) d3)
    (mul_lo_hi a b0) (mul_lo_hi a b1) (mul_lo_hi a b2) (mul_lo_hi a b3)
    (mul_le a b0) (mul_le a b1) (mul_le a b2) (mul_le a b3) t0.isLt t1.isLt t2.isLt t3.isLt

/-- The carry chain of `rowFirst`, on natural numbers. -/
theorem rowFirst_arith {L0 L1 L2 L3 H0 H1 H2 H3 P0 P1 P2 P3 R1 R2 R3 R4 D1 D2 D3 D4 : Nat}
    (f1 : R1 + 2 ^ 64 * D1 = L1 + H0 + 0) (f2 : R2 + 2 ^ 64 * D2 = L2 + H1 + D1)
    (f3 : R3 + 2 ^ 64 * D3 = L3 + H2 + D2) (f4 : R4 + 2 ^ 64 * D4 = H3 + 0 + D3)
    (m0 : L0 + 2 ^ 64 * H0 = P0) (m1 : L1 + 2 ^ 64 * H1 = P1)
    (m2 : L2 + 2 ^ 64 * H2 = P2) (m3 : L3 + 2 ^ 64 * H3 = P3)
    (p0 : P0 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1)) (p1 : P1 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (p2 : P2 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1)) (p3 : P3 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1)) :
    L0 + 2 ^ 64 * R1 + 2 ^ 128 * R2 + 2 ^ 192 * R3 + 2 ^ 256 * R4 =
      P0 + 2 ^ 64 * P1 + 2 ^ 128 * P2 + 2 ^ 192 * P3 := by
  omega_using [f1, f2, f3, f4, m0, m1, m2, m3, p0, p1, p2, p3]

/-- What `rowFirst` computes, word by word. -/
theorem rowFirst_value (a b0 b1 b2 b3 : Word) :
    let d1 := carryOut (a * b1) (mulHi a b0) false
    let d2 := carryOut (a * b2) (mulHi a b1) d1
    let d3 := carryOut (a * b3) (mulHi a b2) d2
    val4 (a * b0) (addCarry (a * b1) (mulHi a b0) false)
        (addCarry (a * b2) (mulHi a b1) d1) (addCarry (a * b3) (mulHi a b2) d2) +
        2 ^ 256 * (addCarry (mulHi a b3) 0 d3).toNat =
      a.toNat * val4 b0 b1 b2 b3 := by
  intro d1 d2 d3
  simp only [val4]
  rw [mul_val4]
  exact rowFirst_arith (addCarry_value (a * b1) (mulHi a b0) false)
    (addCarry_value (a * b2) (mulHi a b1) d1) (addCarry_value (a * b3) (mulHi a b2) d2)
    (addCarry_value (mulHi a b3) 0 d3)
    (mul_lo_hi a b0) (mul_lo_hi a b1) (mul_lo_hi a b2) (mul_lo_hi a b3)
    (mul_le a b0) (mul_le a b1) (mul_le a b2) (mul_le a b3)

/-- The registers but those written are kept. -/
macro "reg_keeps" : tactic => `(tactic| plain_simp_names (
                   intro r hr
                   simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                   simp only [RegUpd.gpr_write, RegUpd.gpr_addWithCarry, hr, ite_false]))

/-- The carry chains of `reduceLo`, on natural numbers. -/
theorem reduceLo_arith {T0 T1 T2 T3 L0 L1 L2 L3 H0 H1 H2 H3 W0 W1 W2 W3 A
    S0 S1 S2 S3 U R3 R4 C0 C1 C2 C3 C4 D3 D4 : Nat}
    (e0 : S0 + 2 ^ 64 * C0 = T0 + L0 + 0) (e1 : S1 + 2 ^ 64 * C1 = T1 + L1 + C0)
    (e2 : S2 + 2 ^ 64 * C2 = T2 + L2 + C1) (e3 : S3 + 2 ^ 64 * C3 = T3 + L3 + C2)
    (e4 : U + 2 ^ 64 * C4 = 0 + 0 + C3)
    (f3 : R3 + 2 ^ 64 * D3 = S3 + H2 + 0) (f4 : R4 + 2 ^ 64 * D4 = U + H3 + D3)
    (m0 : L0 + 2 ^ 64 * H0 = A * W0) (m1 : L1 + 2 ^ 64 * H1 = A * W1)
    (m2 : L2 + 2 ^ 64 * H2 = A * W2) (m3 : L3 + 2 ^ 64 * H3 = A * W3)
    (ha : A ≤ 38) (w3 : W3 < 2 ^ 64) (c3 : C3 ≤ 1) (d3 : D3 ≤ 1) :
    S0 + 2 ^ 64 * S1 + 2 ^ 128 * S2 + 2 ^ 192 * R3 + 2 ^ 256 * R4 + 2 ^ 64 * H0 + 2 ^ 128 * H1 =
      T0 + 2 ^ 64 * T1 + 2 ^ 128 * T2 + 2 ^ 192 * T3 +
        (A * W0 + 2 ^ 64 * (A * W1) + 2 ^ 128 * (A * W2) + 2 ^ 192 * (A * W3)) := by
  have hw : A * W3 ≤ 38 * (2 ^ 64 - 1) := Nat.mul_le_mul ha (by omega_using [w3])
  omega_using [e0, e1, e2, e3, e4, f3, f4, m0, m1, m2, m3, ha, w3, c3, d3, hw]

theorem reduceLo_value (a b0 b1 b2 b3 t0 t1 t2 t3 : Word) (ha : a.toNat ≤ 38) :
    let c0 := carryOut t0 (a * b0) false
    let c1 := carryOut t1 (a * b1) c0
    let c2 := carryOut t2 (a * b2) c1
    let c3 := carryOut t3 (a * b3) c2
    let s3 := addCarry t3 (a * b3) c2
    let u := addCarry 0 0 c3
    let d3 := carryOut s3 (mulHi a b2) false
    val4 (addCarry t0 (a * b0) false) (addCarry t1 (a * b1) c0) (addCarry t2 (a * b2) c1)
        (addCarry s3 (mulHi a b2) false) + 2 ^ 256 * (addCarry u (mulHi a b3) d3).toNat +
        2 ^ 64 * (mulHi a b0).toNat + 2 ^ 128 * (mulHi a b1).toNat =
      val4 t0 t1 t2 t3 + a.toNat * val4 b0 b1 b2 b3 := by
  intro c0 c1 c2 c3 s3 u d3
  simp only [val4]
  rw [mul_val4]
  exact reduceLo_arith (addCarry_value t0 (a * b0) false) (addCarry_value t1 (a * b1) c0)
    (addCarry_value t2 (a * b2) c1) (addCarry_value t3 (a * b3) c2) (addCarry_value 0 0 c3)
    (addCarry_value s3 (mulHi a b2) false) (addCarry_value u (mulHi a b3) d3)
    (mul_lo_hi a b0) (mul_lo_hi a b1) (mul_lo_hi a b2) (mul_lo_hi a b3)
    ha b3.isLt (Bool.toNat_le c3) (Bool.toNat_le d3)

end VG.Proof.Ed25519.AArch64
