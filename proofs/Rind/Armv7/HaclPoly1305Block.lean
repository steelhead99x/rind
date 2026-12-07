module
public import Rind.Armv7.Funs
public import Rind.Armv7.Poly1305Asm
public import Rind.Armv7.Poly1305Bytes
public import Rind.Armv7.HaclPoly1305Buffer
public import Rind.VgChaCha20Glue
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# HACL*'s Poly1305 blocks, `low::portable::mac_poly1305`

armv7 without NEON runs rind's copy of HACL*'s 32-bit Poly1305, which keeps
the accumulator and `r` in five 26-bit limbs held in 64-bit words. Its block
state holds the accumulator at words 0 to 4, `r` at 5 to 9 and `5r` at 10 to
14 (and copies of both that this scalar path never reads). The theorems
here prove `poly1305_init`, `poly1305_update`, and `poly1305_finish` against
RFC 8439 with the limb arithmetic of `Rind.Armv7.Poly1305Encoding`.
-/

namespace rind.armv7.hacl
open rind.armv7.poly1305 (Limbs)
open low.portable.mac_poly1305

/-! ## Words as numbers -/

theorem shr_val (x : U64) (s : U32) (h : s.val < 64) :
    (core.num.U64.wrapping_shr x s).val = x.val / 2 ^ s.val := by
  have hb := core.num.U64.wrapping_shr_bv_eq x s
  rw [Nat.mod_eq_of_lt h] at hb
  rw [← UScalar.bv_toNat]
  simp only [hb]
  show (x.bv >>> s.val).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, UScalar.bv_toNat]

theorem shl_val (x : U64) (s : U32) (h : s.val < 64) :
    (core.num.U64.wrapping_shl x s).val = x.val * 2 ^ s.val % 2 ^ 64 := by
  have hb := core.num.U64.wrapping_shl_bv_eq x s
  rw [Nat.mod_eq_of_lt h] at hb
  rw [← UScalar.bv_toNat]
  simp only [hb]
  show (x.bv <<< s.val).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, UScalar.bv_toNat]

theorem mask_val (x : U64) : (x &&& 67108863#u64).val = x.val % 2 ^ 26 := by
  rw [UScalar.val_and, show (67108863#u64 : U64).val = 2 ^ 26 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem mask14_val (x : U64) : (x &&& 16383#u64).val = x.val % 2 ^ 14 := by
  rw [UScalar.val_and, show (16383#u64 : U64).val = 2 ^ 14 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- `a ||| b` adds when `b` lies wholly below the lowest set bit of `a`. -/
theorem or_val (a b : U64) (k : Nat) (hb : b.val < 2 ^ k) (ha : a.val % 2 ^ k = 0) :
    (a ||| b).val = a.val + b.val := by
  rw [UScalar.val_or]
  obtain ⟨c, hc⟩ : 2 ^ k ∣ a.val := Nat.dvd_of_mod_eq_zero ha
  rw [hc, Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb]

theorem add_val (x y : U64) (h : x.val + y.val < 2 ^ 64) :
    (core.num.U64.wrapping_add x y).val = x.val + y.val := by
  simp only [core.num.U64.wrapping_add_val_eq, UScalar.size, UScalarTy.numBits]; exact Nat.mod_eq_of_lt h

theorem mul_val (x y : U64) (h : x.val * y.val < 2 ^ 64) :
    (core.num.U64.wrapping_mul x y).val = x.val * y.val := by
  simp only [core.num.U64.wrapping_mul_val_eq, UScalar.size, UScalarTy.numBits]; exact Nat.mod_eq_of_lt h

/-- HACL*'s split of a 16-byte block, read as two words, into five 26-bit limbs. -/
theorem decode (lo hi : U64) :
    let f0 := lo &&& 67108863#u64
    let f1 := core.num.U64.wrapping_shr lo 26#u32 &&& 67108863#u64
    let f2 := core.num.U64.wrapping_shr lo 52#u32 ||| core.num.U64.wrapping_shl (hi &&& 16383#u64) 12#u32
    let f3 := core.num.U64.wrapping_shr hi 14#u32 &&& 67108863#u64
    let f4 := core.num.U64.wrapping_shr hi 40#u32
    f0.val < 2^26 ∧ f1.val < 2^26 ∧ f2.val < 2^26 ∧ f3.val < 2^26 ∧ f4.val < 2^24 ∧
      f0.val + 2^26*f1.val + 2^52*f2.val + 2^78*f3.val + 2^104*f4.val = lo.val + 2^64*hi.val := by
  intro f0 f1 f2 f3 f4
  have hlo := lo.hBounds
  have hhi := hi.hBounds
  have e0 : f0.val = lo.val % 2^26 := mask_val lo
  have e1 : f1.val = lo.val / 2^26 % 2^26 := by
    simp only [f1, mask_val, shr_val _ _ (by decide : (26#u32 : U32).val < 64)]; rfl
  have e4 : f4.val = hi.val / 2^40 := shr_val _ _ (by decide)
  have e3 : f3.val = hi.val / 2^14 % 2^26 := by
    simp only [f3, mask_val, shr_val _ _ (by decide : (14#u32 : U32).val < 64)]; rfl
  have ea : (core.num.U64.wrapping_shr lo 52#u32).val = lo.val / 2^52 := shr_val _ _ (by decide)
  have eb : (core.num.U64.wrapping_shl (hi &&& 16383#u64) 12#u32).val = hi.val % 2^14 * 2^12 := by
    rw [shl_val _ _ (by decide), mask14_val]
    apply Nat.mod_eq_of_lt
    show hi.val % 2^14 * 2^12 < 2^64
    omega
  have e2 : f2.val = lo.val / 2^52 + hi.val % 2^14 * 2^12 := by
    simp only [f2]
    rw [show ∀ a b : U64, (a ||| b) = (b ||| a) from fun a b => by
      apply UScalar.eq_of_val_eq; simp [Nat.lor_comm]]
    rw [or_val _ _ 12 (by rw [ea]; scalar_tac) (by rw [eb]; simp), ea, eb]; omega
  simp only [UScalarTy.numBits] at hlo hhi
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩


theorem mul_small (x y : U64) (hx : x.val < 2^29) (hy : y.val < 2^28) :
    (core.num.U64.wrapping_mul x y).val = x.val * y.val ∧ x.val * y.val < 2^57 := by
  have : x.val * y.val < 2^29 * 2^28 := Nat.mul_lt_mul'' hx hy
  exact ⟨mul_val _ _ (by omega), by omega⟩

/-- The numbers behind one multiplication by `r`: the five column sums `t`,
then HACL*'s carry chain. -/
theorem carry_identity (t0 t1 t2 t3 t4 : Nat) (h0 : t0 < 2^60) (h1 : t1 < 2^60) (h2 : t2 < 2^60)
    (h3 : t3 < 2^60) (h4 : t4 < 2^60) :
    let x1 := t1 + t0 / 2^26
    let x4 := t4 + t3 / 2^26
    let z11 := x4 / 2^26
    let x2 := t2 + x1 / 2^26
    let x01 := t0 % 2^26 + 5 * z11
    let x31 := t3 % 2^26 + x2 / 2^26
    let o0 := x01 % 2^26
    let o1 := x1 % 2^26 + x01 / 2^26
    let o2 := x2 % 2^26
    let o3 := x31 % 2^26
    let o4 := x4 % 2^26 + x31 / 2^26
    o0 < 2^26 ∧ o1 < 2^27 ∧ o2 < 2^26 ∧ o3 < 2^26 ∧ o4 < 2^27 ∧
    o0 + 2^26*o1 + 2^52*o2 + 2^78*o3 + 2^104*o4 + rind.spec.poly1305.p * z11 =
      t0 + 2^26*t1 + 2^52*t2 + 2^78*t3 + 2^104*t4 := by
  intro x1 x4 z11 x2 x01 x31 o0 o1 o2 o3 o4
  unfold rind.spec.poly1305.p
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem mul_identity (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 : Nat) :
    let t0 := r0*a0 + 5*r4*a1 + 5*r3*a2 + 5*r2*a3 + 5*r1*a4
    let t1 := r1*a0 + r0*a1 + 5*r4*a2 + 5*r3*a3 + 5*r2*a4
    let t2 := r2*a0 + r1*a1 + r0*a2 + 5*r4*a3 + 5*r3*a4
    let t3 := r3*a0 + r2*a1 + r1*a2 + r0*a3 + 5*r4*a4
    let t4 := r4*a0 + r3*a1 + r2*a2 + r1*a3 + r0*a4
    t0 + 2^26*t1 + 2^52*t2 + 2^78*t3 + 2^104*t4 ≡
      (a0 + 2^26*a1 + 2^52*a2 + 2^78*a3 + 2^104*a4) * (r0 + 2^26*r1 + 2^52*r2 + 2^78*r3 + 2^104*r4)
      [MOD rind.spec.poly1305.p] := by
  intro t0 t1 t2 t3 t4
  let q := r4*a1 + r3*a2 + r2*a3 + r1*a4 + 2^26*(r4*a2 + r3*a3 + r2*a4) +
    2^52*(r4*a3 + r3*a4) + 2^78*(r4*a4)
  have e : (a0 + 2^26*a1 + 2^52*a2 + 2^78*a3 + 2^104*a4) * (r0 + 2^26*r1 + 2^52*r2 + 2^78*r3 + 2^104*r4) =
      (t0 + 2^26*t1 + 2^52*t2 + 2^78*t3 + 2^104*t4) + rind.spec.poly1305.p * q := by
    have e5 : (a0 + 2^26*a1 + 2^52*a2 + 2^78*a3 + 2^104*a4) * (r0 + 2^26*r1 + 2^52*r2 + 2^78*r3 + 2^104*r4) + 5 * q =
        (t0 + 2^26*t1 + 2^52*t2 + 2^78*t3 + 2^104*t4) + 2^130 * q := by
      simp only [t0, t1, t2, t3, t4, q]; ring
    unfold rind.spec.poly1305.p
    have hp : 2^130 * q = (2^130 - 5) * q + 5 * q := by
      rw [← Nat.add_mul]; congr 1
    omega
  rw [e]
  exact (Nat.add_mul_mod_self_left _ _ _).symm


local notation "W" => core.num.U64.wrapping_add
local notation "M" => core.num.U64.wrapping_mul
local notation "SR" => core.num.U64.wrapping_shr

/-- One block's multiplication by `r` and carry, as HACL*'s `poly1305_update`
inlines it twice: accumulator limbs below 2^27, block limbs below 2^26, and
`r`'s limbs below 2^26 with their multiples by five. -/
theorem block_mul (a0 a1 a2 a3 a4 f0 f1 f2 f3 f4 r0 r1 r2 r3 r4 r51 r52 r53 r54 : U64)
    (ha : (Limbs.mk a0.val a1.val a2.val a3.val a4.val).Bounded 27)
    (hf : (Limbs.mk f0.val f1.val f2.val f3.val f4.val).Bounded 26)
    (hr : (Limbs.mk r0.val r1.val r2.val r3.val r4.val).Bounded 26)
    (h51 : r51.val = 5 * r1.val) (h52 : r52.val = 5 * r2.val) (h53 : r53.val = 5 * r3.val)
    (h54 : r54.val = 5 * r4.val) :
    let a01 := W a0 f0
    let a11 := W a1 f1
    let a21 := W a2 f2
    let a31 := W a3 f3
    let a41 := W a4 f4
    let a06 := W (W (W (W (M r0 a01) (M r54 a11)) (M r53 a21)) (M r52 a31)) (M r51 a41)
    let a16 := W (W (W (W (M r1 a01) (M r0 a11)) (M r54 a21)) (M r53 a31)) (M r52 a41)
    let a26 := W (W (W (W (M r2 a01) (M r1 a11)) (M r0 a21)) (M r54 a31)) (M r53 a41)
    let a36 := W (W (W (W (M r3 a01) (M r2 a11)) (M r1 a21)) (M r0 a31)) (M r54 a41)
    let a46 := W (W (W (W (M r4 a01) (M r3 a11)) (M r2 a21)) (M r1 a31)) (M r0 a41)
    let z0 := SR a06 26#u32
    let z1 := SR a36 26#u32
    let x0 := a06 &&& 67108863#u64
    let x3 := a36 &&& 67108863#u64
    let x1 := W a16 z0
    let x4 := W a46 z1
    let z01 := SR x1 26#u32
    let z11 := SR x4 26#u32
    let z12 := W z11 (core.num.U64.wrapping_shl z11 2#u32)
    let x11 := x1 &&& 67108863#u64
    let x41 := x4 &&& 67108863#u64
    let x2 := W a26 z01
    let x01 := W x0 z12
    let z02 := SR x2 26#u32
    let z13 := SR x01 26#u32
    let x21 := x2 &&& 67108863#u64
    let x02 := x01 &&& 67108863#u64
    let x31 := W x3 z02
    let x12 := W x11 z13
    let z03 := SR x31 26#u32
    let x32 := x31 &&& 67108863#u64
    let x42 := W x41 z03
    (Limbs.mk x02.val x12.val x21.val x32.val x42.val).Bounded 27 ∧
    (Limbs.mk x02.val x12.val x21.val x32.val x42.val).value ≡
      ((Limbs.mk a0.val a1.val a2.val a3.val a4.val).value +
        (Limbs.mk f0.val f1.val f2.val f3.val f4.val).value) *
        (Limbs.mk r0.val r1.val r2.val r3.val r4.val).value [MOD rind.spec.poly1305.p] := by
  intro a01 a11 a21 a31 a41 a06 a16 a26 a36 a46 z0 z1 x0 x3 x1 x4 z01 z11 z12 x11 x41 x2 x01
    z02 z13 x21 x02 x31 x12 z03 x32 x42
  obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := ha
  obtain ⟨hf0, hf1, hf2, hf3, hf4⟩ := hf
  obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ := hr
  simp only at ha0 ha1 ha2 ha3 ha4 hf0 hf1 hf2 hf3 hf4 hr0 hr1 hr2 hr3 hr4
  have e0 : a01.val = a0.val + f0.val := add_val _ _ (by omega)
  have e1 : a11.val = a1.val + f1.val := add_val _ _ (by omega)
  have e2 : a21.val = a2.val + f2.val := add_val _ _ (by omega)
  have e3 : a31.val = a3.val + f3.val := add_val _ _ (by omega)
  have e4 : a41.val = a4.val + f4.val := add_val _ _ (by omega)
  -- Every product is below 2^57, so no column sum of five wraps.
  have m (x y : U64) (hx : x.val < 2^29) (hy : y.val < 2^28) := mul_small x y hx hy
  obtain ⟨p00, q00⟩ := m r0 a01 (by omega) (by omega)
  obtain ⟨p01, q01⟩ := m r1 a01 (by omega) (by omega)
  obtain ⟨p02, q02⟩ := m r2 a01 (by omega) (by omega)
  obtain ⟨p03, q03⟩ := m r3 a01 (by omega) (by omega)
  obtain ⟨p04, q04⟩ := m r4 a01 (by omega) (by omega)
  obtain ⟨p10, q10⟩ := m r54 a11 (by omega) (by omega)
  obtain ⟨p11, q11⟩ := m r0 a11 (by omega) (by omega)
  obtain ⟨p12, q12⟩ := m r1 a11 (by omega) (by omega)
  obtain ⟨p13, q13⟩ := m r2 a11 (by omega) (by omega)
  obtain ⟨p14, q14⟩ := m r3 a11 (by omega) (by omega)
  obtain ⟨p20, q20⟩ := m r53 a21 (by omega) (by omega)
  obtain ⟨p21, q21⟩ := m r54 a21 (by omega) (by omega)
  obtain ⟨p22, q22⟩ := m r0 a21 (by omega) (by omega)
  obtain ⟨p23, q23⟩ := m r1 a21 (by omega) (by omega)
  obtain ⟨p24, q24⟩ := m r2 a21 (by omega) (by omega)
  obtain ⟨p30, q30⟩ := m r52 a31 (by omega) (by omega)
  obtain ⟨p31, q31⟩ := m r53 a31 (by omega) (by omega)
  obtain ⟨p32, q32⟩ := m r54 a31 (by omega) (by omega)
  obtain ⟨p33, q33⟩ := m r0 a31 (by omega) (by omega)
  obtain ⟨p34, q34⟩ := m r1 a31 (by omega) (by omega)
  obtain ⟨p40, q40⟩ := m r51 a41 (by omega) (by omega)
  obtain ⟨p41, q41⟩ := m r52 a41 (by omega) (by omega)
  obtain ⟨p42, q42⟩ := m r53 a41 (by omega) (by omega)
  obtain ⟨p43, q43⟩ := m r54 a41 (by omega) (by omega)
  obtain ⟨p44, q44⟩ := m r0 a41 (by omega) (by omega)
  have sum (a b c d e : U64) (ha : a.val < 2^57) (hb : b.val < 2^57) (hc : c.val < 2^57)
      (hd : d.val < 2^57) (he : e.val < 2^57) :
      (W (W (W (W a b) c) d) e).val = a.val + b.val + c.val + d.val + e.val := by
    have s1 : (W a b).val = a.val + b.val := add_val _ _ (by omega)
    have s2 : (W (W a b) c).val = a.val + b.val + c.val := by rw [add_val _ _ (by omega), s1]
    have s3 : (W (W (W a b) c) d).val = a.val + b.val + c.val + d.val := by
      rw [add_val _ _ (by omega), s2]
    rw [add_val _ _ (by omega), s3]
  have t0 : a06.val = r0.val * a01.val + r54.val * a11.val + r53.val * a21.val + r52.val * a31.val +
      r51.val * a41.val := by
    simp only [a06]; rw [sum _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; omega
  have t1 : a16.val = r1.val * a01.val + r0.val * a11.val + r54.val * a21.val + r53.val * a31.val +
      r52.val * a41.val := by
    simp only [a16]; rw [sum _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; omega
  have t2 : a26.val = r2.val * a01.val + r1.val * a11.val + r0.val * a21.val + r54.val * a31.val +
      r53.val * a41.val := by
    simp only [a26]; rw [sum _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; omega
  have t3 : a36.val = r3.val * a01.val + r2.val * a11.val + r1.val * a21.val + r0.val * a31.val +
      r54.val * a41.val := by
    simp only [a36]; rw [sum _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; omega
  have t4 : a46.val = r4.val * a01.val + r3.val * a11.val + r2.val * a21.val + r1.val * a31.val +
      r0.val * a41.val := by
    simp only [a46]; rw [sum _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; omega
  have bt0 : a06.val < 2^60 := by omega
  have bt1 : a16.val < 2^60 := by omega
  have bt2 : a26.val < 2^60 := by omega
  have bt3 : a36.val < 2^60 := by omega
  have bt4 : a46.val < 2^60 := by omega
  have k26 : (26#u32 : U32).val < 64 := by decide
  have ez0 : z0.val = a06.val / 2^26 := shr_val _ _ k26
  have ez1 : z1.val = a36.val / 2^26 := shr_val _ _ k26
  have ex0 : x0.val = a06.val % 2^26 := mask_val _
  have ex3 : x3.val = a36.val % 2^26 := mask_val _
  have ex1 : x1.val = a16.val + a06.val / 2^26 := by rw [add_val _ _ (by omega), ez0]
  have ex4 : x4.val = a46.val + a36.val / 2^26 := by rw [add_val _ _ (by omega), ez1]
  have ez01 : z01.val = x1.val / 2^26 := shr_val _ _ k26
  have ez11 : z11.val = x4.val / 2^26 := shr_val _ _ k26
  have ez12 : z12.val = 5 * z11.val := by
    have hs : (core.num.U64.wrapping_shl z11 2#u32).val = z11.val * 4 := by
      rw [shl_val _ _ (by decide)]; exact Nat.mod_eq_of_lt (by simp; omega)
    rw [add_val _ _ (by rw [hs]; omega), hs]; omega
  have ex11 : x11.val = x1.val % 2^26 := mask_val _
  have ex41 : x41.val = x4.val % 2^26 := mask_val _
  have ex2 : x2.val = a26.val + x1.val / 2^26 := by rw [add_val _ _ (by omega), ez01]
  have ex01 : x01.val = a06.val % 2^26 + 5 * z11.val := by rw [add_val _ _ (by omega), ez12, ex0]
  have ez02 : z02.val = x2.val / 2^26 := shr_val _ _ k26
  have ez13 : z13.val = x01.val / 2^26 := shr_val _ _ k26
  have ex21 : x21.val = x2.val % 2^26 := mask_val _
  have ex02 : x02.val = x01.val % 2^26 := mask_val _
  have ex31 : x31.val = a36.val % 2^26 + x2.val / 2^26 := by rw [add_val _ _ (by omega), ez02, ex3]
  have ex12 : x12.val = x1.val % 2^26 + x01.val / 2^26 := by rw [add_val _ _ (by omega), ez13, ex11]
  have ez03 : z03.val = x31.val / 2^26 := shr_val _ _ k26
  have ex32 : x32.val = x31.val % 2^26 := mask_val _
  have ex42 : x42.val = x4.val % 2^26 + x31.val / 2^26 := by rw [add_val _ _ (by omega), ez03, ex41]
  obtain ⟨b0, b1, b2, b3, b4, hc⟩ := carry_identity _ _ _ _ _ bt0 bt1 bt2 bt3 bt4
  refine ⟨⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega,
    by simp only; omega⟩, ?_⟩
  have hm := mul_identity a01.val a11.val a21.val a31.val a41.val r0.val r1.val r2.val r3.val r4.val
  simp only at hm hc
  have hO : x02.val + 2^26*x12.val + 2^52*x21.val + 2^78*x32.val + 2^104*x42.val +
      rind.spec.poly1305.p * z11.val =
      a06.val + 2^26*a16.val + 2^52*a26.val + 2^78*a36.val + 2^104*a46.val := by
    rw [ex02, ex12, ex21, ex32, ex42, ex31, ex01, ez11, ex2, ex1, ex4]
    exact hc
  have hT : a06.val + 2^26*a16.val + 2^52*a26.val + 2^78*a36.val + 2^104*a46.val ≡
      (a01.val + 2^26*a11.val + 2^52*a21.val + 2^78*a31.val + 2^104*a41.val) *
        (r0.val + 2^26*r1.val + 2^52*r2.val + 2^78*r3.val + 2^104*r4.val) [MOD rind.spec.poly1305.p] := by
    rw [t0, t1, t2, t3, t4, h51, h52, h53, h54]; exact hm
  have hA : a01.val + 2^26*a11.val + 2^52*a21.val + 2^78*a31.val + 2^104*a41.val =
      (a0.val + 2^26*a1.val + 2^52*a2.val + 2^78*a3.val + 2^104*a4.val) +
        (f0.val + 2^26*f1.val + 2^52*f2.val + 2^78*f3.val + 2^104*f4.val) := by
    rw [e0, e1, e2, e3, e4]; ring
  rw [hA] at hT
  simp only [Limbs.value]
  refine Nat.ModEq.trans ?_ hT
  rw [← hO]
  exact (Nat.add_mul_mod_self_left _ _ _).symm


/-! ## Loads -/

theorem load64_le_spec (s : Slice U8) (h : 8 ≤ s.length) :
    libcrux_hacl_rs.lowstar.endianness.load64_le s ⦃ x =>
      x.val = rind.spec.poly1305.leNum ((s.val.take 8).map U8.bv) ⦄ := by
  unfold libcrux_hacl_rs.lowstar.endianness.load64_le
  step as ⟨t, ht, hl⟩
  step as ⟨r, hr⟩
  cases r with
  | Err e => simp only [Slice.length] at hr hl; simp at hr; omega
  | Ok a =>
    obtain ⟨ha, -⟩ := hr
    simp only [core.result.Result.unwrap, bind_ok, WP.spec_ok]
    simp only [core.num.U64.from_le_bytes, UScalar.val, BitVec.toNat_cast,
      rind.spec.toNat_fromLEBytes, rind.spec.poly1305.leNum]
    rw [ha, ht, List.slice, List.drop_zero, Nat.sub_zero]


/-! ## Blocks -/

/-- Five limbs from word `o` on. -/
def limbs (s : List U64) (o : Nat) : Limbs :=
  ⟨s[o]!.val, s[o+1]!.val, s[o+2]!.val, s[o+3]!.val, s[o+4]!.val⟩

/-- The words `poly1305_update` reads past the accumulator: `r`, clamped, in
words 0 to 4 and five times its upper four limbs in words 6 to 9. -/
structure Keyed (pre : List U64) (r : Nat) : Prop where
  len : pre.length = 20
  bounded : (limbs pre 0).Bounded 26
  value : (limbs pre 0).value = r
  five1 : pre[6]!.val = 5 * pre[1]!.val
  five2 : pre[7]!.val = 5 * pre[2]!.val
  five3 : pre[8]!.val = 5 * pre[3]!.val
  five4 : pre[9]!.val = 5 * pre[4]!.val

theorem limbs_set (acc : Slice U64) (h : acc.length = 5) (x0 x1 x2 x3 x4 : U64) :
    limbs (((((acc.set 0#usize x0).set 1#usize x1).set 2#usize x2).set 3#usize x3).set 4#usize x4).val 0 =
      ⟨x0.val, x1.val, x2.val, x3.val, x4.val⟩ := by
  have h' : acc.val.length = 5 := h
  simp [limbs, Slice.set_val_eq, h']

theorem or_high (b : U64) (hb : b.val < 2^24) : (b ||| 16777216#u64).val = b.val + 2^24 := by
  rw [UScalar.val_or, Nat.lor_comm, show (16777216#u64 : U64).val = 1 <<< 24 from rfl,
    ← Nat.shiftLeft_add_eq_or_of_lt hb]
  simp [Nat.shiftLeft_eq]; omega

theorem idx_take (l : List U64) (i n : Nat) (h : i < n) : (List.take n l)[i]! = l[i]! := by
  simp [getElem!_def, h]

theorem idx_drop (l : List U64) (i n : Nat) : (List.drop n l)[i]! = l[n + i]! := by
  simp [getElem!_def, List.getElem?_drop]

theorem getElem_eq {α : Type} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) : l[i] = l[i]! := by
  simp [getElem!_pos l i h]

/-- A 16-byte block is its two little-endian words. -/
theorem leNum_words (b : List (BitVec 8)) (h : 16 ≤ b.length) :
    rind.spec.poly1305.leNum (b.take 16) =
      rind.spec.poly1305.leNum (b.take 8) + 2^64 * rind.spec.poly1305.leNum ((b.drop 8).take 8) := by
  rw [show 16 = 8 + 8 from rfl, List.take_add, rind.spec.poly1305.leNum_append]
  simp only [List.length_take, min_eq_left (by omega : 8 ≤ b.length)]
  norm_num

set_option maxRecDepth 4000 in
theorem update_block_spec (text : Slice U8) (pre acc : Slice U64) (iter : core.ops.range.Range U32) (r : Nat)
    (hlt : iter.start.val < iter.end.val) (hk : Keyed pre.val r)
    (hacc : acc.length = 5) (ht : 16 * iter.end.val ≤ text.length) (hend : iter.end.val < 2^28)
    (hb : (limbs acc.val 0).Bounded 27) :
    poly1305_update_loop.body text pre iter acc ⦃ res => ∃ it acc', res = .cont (it, acc') ∧
      it.start.val = iter.start.val + 1 ∧ it.end = iter.end ∧ acc'.length = 5 ∧
      (limbs acc'.val 0).Bounded 27 ∧
      (limbs acc'.val 0).value ≡ ((limbs acc.val 0).value +
        rind.spec.poly1305.leNum (((text.val.map U8.bv).drop (16 * iter.start.val)).take 16) + 2^128) * r
        [MOD rind.spec.poly1305.p] ⦄ := by
  unfold poly1305_update_loop.body
  step with core.iter.range.IteratorRange.next_U32_some_spec as ⟨o, it', ho, hst, hen⟩
  subst ho
  simp only
  have hi16 : (core.num.U32.wrapping_mul iter.start 16#u32).val = 16 * iter.start.val := by
    rw [core.num.U32.wrapping_mul_val_eq]; simp only [UScalar.size, UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (by scalar_tac)]; simp; ring
  simp only [lift, bind_ok]
  have hlen : 16 * iter.start.val + 16 ≤ text.length := by omega
  have hc : (UScalar.cast UScalarTy.Usize (core.num.U32.wrapping_mul iter.start 16#u32)).val =
      16 * iter.start.val := by
    rw [UScalar.cast_val_eq, hi16]; apply Nat.mod_eq_of_lt; scalar_tac
  step as ⟨s1, s2, hs1l, hs2l, hs1, hs2⟩
  rw [hc] at hs2l hs2
  step as ⟨s3, hs3, hs3l⟩
  step with load64_le_spec s3 (by rw [hs3l, hs2l]; omega) as ⟨u, hu⟩
  step as ⟨s4, hs4, hs4l⟩
  step with load64_le_spec s4 (by rw [hs4l, hs2l]; omega) as ⟨u0, hu0⟩
  have hp : pre.val.length = 20 := hk.len
  have hacc' : acc.val.length = 5 := hacc
  step*
  all_goals try (subst_vars; simp [Slice.set_val_eq, Slice.length, hacc']; done)
  refine ⟨it', _, rfl, hst, hen, by subst_vars; simp [Slice.set_val_eq, Slice.length, hacc'], ?_⟩
  have ef : f10 = u &&& 67108863#u64 ∧ f111 = (core.num.U64.wrapping_shr u 26#u32 &&& 67108863#u64) ∧
      f12 = (core.num.U64.wrapping_shr u 52#u32 ||| core.num.U64.wrapping_shl (u0 &&& 16383#u64) 12#u32) ∧
      f13 = (core.num.U64.wrapping_shr u0 14#u32 &&& 67108863#u64) ∧
      f14 = (core.num.U64.wrapping_shr u0 40#u32 ||| 16777216#u64) := by
    subst_vars; simp [Array.set_val_eq]
  obtain ⟨ef0, ef1, ef2, ef3, ef4⟩ := ef
  have hpre : ∀ i < 20, pre.val[i]! = pre.val[i]! := fun _ _ => rfl
  have er : r0 = pre.val[0]! ∧ r1 = pre.val[1]! ∧ r2 = pre.val[2]! ∧ r3 = pre.val[3]! ∧ r4 = pre.val[4]! ∧
      r51 = pre.val[6]! ∧ r52 = pre.val[7]! ∧ r53 = pre.val[8]! ∧ r54 = pre.val[9]! := by
    simp only [r0_post, r1_post, r2_post, r3_post, r4_post, r51_post, r52_post, r53_post, r54_post,
      getElem_eq, s6_post2, s6_post3, __post3, idx_take _ _ _ (by decide : 0 < 5), idx_take _ _ _ (by decide : 1 < 5),
      idx_take _ _ _ (by decide : 2 < 5), idx_take _ _ _ (by decide : 3 < 5), idx_take _ _ _ (by decide : 4 < 5),
      idx_drop, List.drop_zero]
    simp
  have ea : a0 = acc.val[0]! ∧ a1 = acc.val[1]! ∧ a2 = acc.val[2]! ∧ a3 = acc.val[3]! ∧ a4 = acc.val[4]! := by
    simp only [a0_post, a1_post, a2_post, a3_post, a4_post, getElem_eq]; simp
  obtain ⟨er0, er1, er2, er3, er4, er51, er52, er53, er54⟩ := er
  obtain ⟨ea0, ea1, ea2, ea3, ea4⟩ := ea
  obtain ⟨d0, d1, d2, d3, d4, dv⟩ := decode u u0
  have hf : (Limbs.mk f10.val f111.val f12.val f13.val f14.val).Bounded 26 := by
    rw [ef0, ef1, ef2, ef3, ef4, or_high _ d4]; exact ⟨d0, d1, d2, d3, by simp only; omega⟩
  have hfv : (Limbs.mk f10.val f111.val f12.val f13.val f14.val).value = u.val + 2^64 * u0.val + 2^128 := by
    simp only [Limbs.value]; rw [ef0, ef1, ef2, ef3, ef4, or_high _ d4]; omega
  have hr : (Limbs.mk r0.val r1.val r2.val r3.val r4.val).Bounded 26 := by
    rw [er0, er1, er2, er3, er4]; exact hk.bounded
  have hrv : (Limbs.mk r0.val r1.val r2.val r3.val r4.val).value = r := by
    rw [er0, er1, er2, er3, er4]; exact hk.value
  have ha : (Limbs.mk a0.val a1.val a2.val a3.val a4.val).Bounded 27 := by
    rw [ea0, ea1, ea2, ea3, ea4]; exact hb
  have hav : (Limbs.mk a0.val a1.val a2.val a3.val a4.val).value = (limbs acc.val 0).value := by
    rw [ea0, ea1, ea2, ea3, ea4]; rfl
  have hm := block_mul a0 a1 a2 a3 a4 f10 f111 f12 f13 f14 r0 r1 r2 r3 r4 r51 r52 r53 r54 ha hf hr
    (by rw [er51, er1]; exact hk.five1) (by rw [er52, er2]; exact hk.five2)
    (by rw [er53, er3]; exact hk.five3) (by rw [er54, er4]; exact hk.five4)
  rw [s12_post, s11_post, s10_post, s9_post, s8_post, limbs_set acc hacc]
  refine ⟨hm.1, hm.2.trans ?_⟩
  have hblock : rind.spec.poly1305.leNum (((text.val.map U8.bv).drop (16 * iter.start.val)).take 16) =
      u.val + 2^64 * u0.val := by
    have hlen' : 16 * iter.start.val + 16 ≤ text.val.length := hlen
    rw [leNum_words _ (by simp only [List.length_drop, List.length_map]; omega), hu, hu0, hs3, hs4, hs2]
    simp [List.map_take, List.map_drop]
  rw [hav, hfv, hrv, hblock, Nat.add_assoc ((limbs acc.val 0).value)]

set_option maxRecDepth 4000 in
theorem update_loop_spec (text : Slice U8) (pre acc : Slice U64) (nb : U32) (r : Nat)
    (hk : Keyed pre.val r) (hacc : acc.length = 5) (hb : (limbs acc.val 0).Bounded 27)
    (ht : 16 * nb.val ≤ text.length) (hn : nb.val < 2^28) :
    poly1305_update_loop { start := 0#u32, «end» := nb } text pre acc ⦃ acc' =>
      acc'.length = 5 ∧ (limbs acc'.val 0).Bounded 27 ∧
      (limbs acc'.val 0).value ≡ accumulate r (limbs acc.val 0).value
        ((text.val.map U8.bv).take (16 * nb.val)) [MOD rind.spec.poly1305.p] ⦄ := by
  unfold poly1305_update_loop
  apply loop.spec_decr_nat (fun x => nb.val - x.1.start.val)
    (fun x => x.1.start.val ≤ nb.val ∧ x.1.end = nb ∧ x.2.length = 5 ∧ (limbs x.2.val 0).Bounded 27 ∧
      (limbs x.2.val 0).value ≡ accumulate r (limbs acc.val 0).value
        ((text.val.map U8.bv).take (16 * x.1.start.val)) [MOD rind.spec.poly1305.p])
  · rintro ⟨it, a⟩ ⟨h1, h2, h3, h4, h5⟩
    simp only at h1 h2 h3 h4 h5 ⊢
    by_cases hlt : it.start.val < it.end.val
    · have hlt' : it.start.val < nb.val := by rw [h2] at hlt; exact hlt
      apply WP.spec_mono (update_block_spec text pre a it r hlt hk h3 (by rw [h2]; omega) (by rw [h2]; omega) h4)
      rintro res ⟨it', a', rfl, hs, he, hl, hbd, hv⟩
      dsimp only
      refine ⟨⟨by omega, by rw [he, h2], hl, hbd, ?_⟩, by omega⟩
      have ht' : 16 * nb.val ≤ text.val.length := ht
      rw [hs, accumulate_take_succ _ _ _ _ (by simp only [List.length_map]; omega)]
      exact (hv.trans (((h5.add_right _).add_right _).mul_right _)).trans (Nat.mod_modEq _ _).symm
    · unfold poly1305_update_loop.body
      step with core.iter.range.IteratorRange.next_U32_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      have e : it.start.val = nb.val := by rw [h2] at hlt; omega
      rw [e] at h5
      simp only [WP.spec_ok]
      exact ⟨h3, h4, h5⟩
  · exact ⟨by simp, rfl, hacc, hb, by
    rw [show (0#u32 : U32).val = 0 from rfl, Nat.mul_zero, List.take_zero, accumulate_nil]⟩

theorem or_bit (x b : U64) (j : Nat) (hx : x.val < 2^j) (hb : b.val = 2^j) : (x ||| b).val = x.val + 2^j := by
  rw [UScalar.val_or, hb, Nat.lor_comm, show 2^j = 1 <<< j by simp [Nat.shiftLeft_eq],
    ← Nat.shiftLeft_add_eq_or_of_lt hx]
  simp [Nat.shiftLeft_eq]; omega

/-- The one bit after a partial block of `rem` bytes, set in limb `8 rem / 26`. -/
theorem set_bit (l : List U64) (hl : l.length = 5) (rem : Nat) (h1 : 1 ≤ rem) (h2 : rem < 16)
    (hb : (limbs l 0).Bounded 26) (hv : (limbs l 0).value < 2^(8*rem)) (b : U64)
    (hbv : b.val = 2^(8*rem % 26)) :
    (limbs (l.set (8*rem/26) (l[8*rem/26]! ||| b)) 0).Bounded 26 ∧
      (limbs (l.set (8*rem/26) (l[8*rem/26]! ||| b)) 0).value = (limbs l 0).value + 2^(8*rem) := by
  obtain ⟨f0, f1, f2, f3, f4, rfl⟩ : ∃ f0 f1 f2 f3 f4, l = [f0, f1, f2, f3, f4] := by
    match l, hl with
    | [f0, f1, f2, f3, f4], _ => exact ⟨f0, f1, f2, f3, f4, rfl⟩
  obtain ⟨b0, b1, b2, b3, b4⟩ := hb
  simp only [limbs, Limbs.value, Limbs.Bounded] at b0 b1 b2 b3 b4 hv ⊢
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.zero_add] at b0 b1 b2 b3 b4 hv ⊢
  interval_cases rem <;> simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, List.set_cons_zero,
    List.set_cons_succ, List.getElem!_cons_zero, List.getElem!_cons_succ] at hbv ⊢ <;>
    first
    | (rw [or_bit _ _ _ (by omega) hbv]; omega)

theorem limbs_append (a b : List U64) (h : a.length = 5) : limbs (a ++ b) 0 = limbs a 0 := by
  simp [limbs, getElem!_def, List.getElem?_append_left, h]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem poly1305_update_spec (ctx : Slice U64) (len : U32) (text : Slice U8) (r : Nat)
    (hctx : ctx.length = 25) (hk : Keyed (ctx.val.drop 5) r) (hb : (limbs ctx.val 0).Bounded 27)
    (hlen : len.val ≤ text.length) :
    poly1305_update ctx len text ⦃ ctx' => ctx'.length = 25 ∧ ctx'.val.drop 5 = ctx.val.drop 5 ∧
      (limbs ctx'.val 0).Bounded 27 ∧
      (limbs ctx'.val 0).value ≡ accumulate r (limbs ctx.val 0).value
        ((text.val.map U8.bv).take len.val) [MOD rind.spec.poly1305.p] ⦄ := by
  unfold poly1305_update
  simp only [core.num.U32.wrapping_div, core.num.U32.wrapping_rem]
  step as ⟨s, s1, back, hsl, hs1l, hsv, hs1v, hback⟩
  step as ⟨s2, s3, back1, hs2l, hs3l, hs2v, hs3v, hback1⟩
  step as ⟨nb, hnb⟩
  step as ⟨rem, hrem⟩
  have hctx' : ctx.val.length = 25 := hctx
  have hlen' : len.val ≤ text.val.length := hlen
  have hk1 : Keyed s1.val r := by rw [hs1v]; exact hk
  have hl3 : limbs s3.val 0 = limbs ctx.val 0 := by
    simp only [hs3v, hsv, List.drop_zero, limbs]; simp [getElem!_def]
  have hnb' : nb.val = len.val / 16 := by rw [hnb]
  have hrem' : rem.val = len.val % 16 := by rw [hrem]
  have hl3l : s3.length = 5 := by rw [hs3l, hsl]
  step with update_loop_spec text s1 s3 nb r hk1 hl3l (by rw [hl3]; exact hb) (by omega) (by scalar_tac)
    as ⟨s4, h4l, h4b, h4v⟩
  rw [hl3] at h4v
  split
  · rename_i hr
    have hr1 : 0 < rem.val := by scalar_tac
    have hr16 : rem.val < 16 := by omega
    have hn16 : (UScalar.cast UScalarTy.Usize (core.num.U32.wrapping_mul nb 16#u32)).val = 16 * nb.val := by
      rw [UScalar.cast_val_eq, core.num.U32.wrapping_mul_val_eq]
      simp only [UScalar.size, UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (by scalar_tac), Nat.mod_eq_of_lt (by scalar_tac)]; simp; ring
    have hrc : (UScalar.cast UScalarTy.Usize rem).val = rem.val := by
      rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; scalar_tac
    simp only [lift, bind_ok]
    step as ⟨s0, s5, hs0l, hs5l, hs0v, hs5v⟩
    rw [hn16] at hs5l hs5v
    step as ⟨s6, back6, hs6v, hs6l, hback6⟩
    step as ⟨s7, hs7v, hs7l⟩
    · show (UScalar.cast UScalarTy.Usize rem).val ≤ s5.length
      rw [hrc, hs5l]; omega
    step as ⟨s8, hs8⟩
    have htmp : (back6 s8).val = s5.val.take rem.val ++ List.replicate (16 - rem.val) 0#u8 := by
      rw [hback6, hs8, hs7v, hrc]
      have hl : (List.slice 0 rem.val s5.val).length = rem.val := by
        simp [List.slice, Slice.length] at hs5l ⊢; omega
      rw [rind.spec.vg.setSlice!_split _ _ _ (by simp; omega), hl]
      simp only [Array.repeat_val, List.take_zero, List.nil_append, List.drop_replicate, Nat.zero_add,
        List.slice, List.drop_zero, Nat.sub_zero]
      rfl
    have htl : (back6 s8).to_slice.length = 16 := by simp [Array.to_slice, Slice.length]
    step as ⟨s9, hs9v, hs9l⟩
    step with load64_le_spec s9 (by rw [hs9l, htl]; decide) as ⟨u, hu⟩
    step as ⟨s10, hs10v, hs10l⟩
    step with load64_le_spec s10 (by rw [hs10l, htl]) as ⟨u0, hu0⟩
    have hq : (core.num.U32.wrapping_mul rem 8#u32).val = 8 * rem.val := by
      rw [core.num.U32.wrapping_mul_val_eq]; simp only [UScalar.size, UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (by scalar_tac)]; simp; ring
    have h4l' : s4.val.length = 5 := h4l
    step*
    all_goals try (subst_vars; simp [Slice.set_val_eq, Slice.length, h4l']; done)
    -- The tail block, zero-padded, as two words.
    have hm8 : ((s5.val.take rem.val).map U8.bv).length = rem.val := by
      simp only [List.length_map, List.length_take]; rw [Slice.length] at hs5l; omega
    have hV : u.val + 2^64 * u0.val = rind.spec.poly1305.leNum ((s5.val.take rem.val).map U8.bv) := by
      have ht16 : ((back6 s8).val.map U8.bv).length = 16 := by simp
      rw [hu, hu0, hs9v, hs10v, Array.val_to_slice, List.drop_zero]
      simp only [List.map_take, List.map_drop]
      rw [← leNum_words _ (by rw [ht16]), List.take_of_length_le (by rw [ht16]),
        htmp, List.map_append, rind.spec.poly1305.leNum_append]
      simp [rind.spec.poly1305.leNum, Nat.ofDigits_replicate_zero]
    have hVlt : u.val + 2^64 * u0.val < 2^(8 * rem.val) := by
      have := rind.spec.poly1305.leNum_lt ((s5.val.take rem.val).map U8.bv)
      rw [hm8, show (256 : Nat) = 2^8 from rfl, ← pow_mul] at this
      omega
    obtain ⟨d0, d1, d2, d3, d4, dv⟩ := decode u u0
    have he5 : e5.val = [u &&& 67108863#u64, core.num.U64.wrapping_shr u 26#u32 &&& 67108863#u64,
        core.num.U64.wrapping_shr u 52#u32 ||| core.num.U64.wrapping_shl (u0 &&& 16383#u64) 12#u32,
        core.num.U64.wrapping_shr u0 14#u32 &&& 67108863#u64, core.num.U64.wrapping_shr u0 40#u32] := by
      rw [e5_post, e4_post, e3_post, e2_post, e1_post]; simp [Array.set_val_eq]
    have hk15 : (UScalar.cast UScalarTy.Usize i15).val = 8 * rem.val / 26 := by
      rw [UScalar.cast_val_eq, i15_post, hq]; apply Nat.mod_eq_of_lt; scalar_tac
    have hk12 : (UScalar.cast UScalarTy.Usize i12).val = 8 * rem.val / 26 := by
      rw [UScalar.cast_val_eq, i12_post, hq]; apply Nat.mod_eq_of_lt; scalar_tac
    have hbv : (core.num.U64.wrapping_shl 1#u64 i10).val = 2^(8 * rem.val % 26) := by
      have hi10 : i10.val = 8 * rem.val % 26 := by rw [i10_post, hq]
      rw [shl_val _ _ (by omega), hi10]
      simp only [show (1#u64 : U64).val = 1 from rfl, Nat.one_mul]
      apply Nat.mod_eq_of_lt
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have he6 : e6.val = e5.val.set (8 * rem.val / 26)
        (e5.val[8 * rem.val / 26]! ||| core.num.U64.wrapping_shl 1#u64 i10) := by
      rw [e6_post, Array.set_val_eq, hk15, fi_post, getElem_eq, hk12]
    have hl5 : e5.val.length = 5 := by simp
    have hle5 : limbs e5.val 0 = ⟨(u &&& 67108863#u64).val,
        (core.num.U64.wrapping_shr u 26#u32 &&& 67108863#u64).val,
        (core.num.U64.wrapping_shr u 52#u32 ||| core.num.U64.wrapping_shl (u0 &&& 16383#u64) 12#u32).val,
        (core.num.U64.wrapping_shr u0 14#u32 &&& 67108863#u64).val,
        (core.num.U64.wrapping_shr u0 40#u32).val⟩ := by rw [he5]; rfl
    obtain ⟨hfb, hfv⟩ := set_bit e5.val hl5 rem.val hr1 hr16
      (by rw [hle5]; exact ⟨d0, d1, d2, d3, by simp only; omega⟩)
      (by rw [hle5]; simp only [Limbs.value]; omega) _ hbv
    rw [← he6] at hfb hfv
    have ef : f10 = e6.val[0]! ∧ f111 = e6.val[1]! ∧ f12 = e6.val[2]! ∧ f13 = e6.val[3]! ∧ f14 = e6.val[4]! := by
      simp only [f10_post, f111_post, f12_post, f13_post, f14_post, getElem_eq]; simp
    obtain ⟨ef0, ef1, ef2, ef3, ef4⟩ := ef
    have er : r0 = (s1.val)[0]! ∧ r1 = (s1.val)[1]! ∧ r2 = (s1.val)[2]! ∧ r3 = (s1.val)[3]! ∧
        r4 = (s1.val)[4]! ∧ r51 = (s1.val)[6]! ∧ r52 = (s1.val)[7]! ∧ r53 = (s1.val)[8]! ∧ r54 = (s1.val)[9]! := by
      simp only [r0_post, r1_post, r2_post, r3_post, r4_post, r51_post, r52_post, r53_post, r54_post,
        getElem_eq, s12_post2, s12_post3, __post3, idx_take _ _ _ (by decide : 0 < 5),
        idx_take _ _ _ (by decide : 1 < 5), idx_take _ _ _ (by decide : 2 < 5),
        idx_take _ _ _ (by decide : 3 < 5), idx_take _ _ _ (by decide : 4 < 5), idx_drop, List.drop_zero]
      simp
    obtain ⟨er0, er1, er2, er3, er4, er51, er52, er53, er54⟩ := er
    have ea : a0 = s4.val[0]! ∧ a1 = s4.val[1]! ∧ a2 = s4.val[2]! ∧ a3 = s4.val[3]! ∧ a4 = s4.val[4]! := by
      simp only [a0_post, a1_post, a2_post, a3_post, a4_post, getElem_eq]; simp
    obtain ⟨ea0, ea1, ea2, ea3, ea4⟩ := ea
    have hf : (Limbs.mk f10.val f111.val f12.val f13.val f14.val).Bounded 26 := by
      rw [ef0, ef1, ef2, ef3, ef4]; exact hfb
    have hfv' : (Limbs.mk f10.val f111.val f12.val f13.val f14.val).value =
        u.val + 2^64 * u0.val + 2^(8 * rem.val) := by
      rw [ef0, ef1, ef2, ef3, ef4]
      refine hfv.trans ?_
      rw [hle5]; simp only [Limbs.value]; omega
    have hr : (Limbs.mk r0.val r1.val r2.val r3.val r4.val).Bounded 26 := by
      rw [er0, er1, er2, er3, er4]; exact hk1.bounded
    have hrv : (Limbs.mk r0.val r1.val r2.val r3.val r4.val).value = r := by
      rw [er0, er1, er2, er3, er4]; exact hk1.value
    have ha : (Limbs.mk a0.val a1.val a2.val a3.val a4.val).Bounded 27 := by
      rw [ea0, ea1, ea2, ea3, ea4]; exact h4b
    have hav : (Limbs.mk a0.val a1.val a2.val a3.val a4.val).value = (limbs s4.val 0).value := by
      rw [ea0, ea1, ea2, ea3, ea4]; rfl
    have hm := block_mul a0 a1 a2 a3 a4 f10 f111 f12 f13 f14 r0 r1 r2 r3 r4 r51 r52 r53 r54 ha hf hr
      (by rw [er51, er1]; exact hk1.five1) (by rw [er52, er2]; exact hk1.five2)
      (by rw [er53, er3]; exact hk1.five3) (by rw [er54, er4]; exact hk1.five4)
    -- Reassemble the context.
    obtain ⟨hv1, hl1⟩ := hback1 s2 s18 hs2l (by simp [s18_post, s17_post, s16_post, s15_post, s14_post,
      Slice.length, Slice.set_val_eq, h4l', hsl])
    obtain ⟨hv0, hl0⟩ := hback (back1 (s2, s18)) s1 (by rw [hl1, hsl]) hs1l
    have hval : (back (back1 (s2, s18), s1)).val = s18.val ++ ctx.val.drop 5 := by
      rw [hv0, hv1, hs2v, hs1v]; simp
    have h18 : s18.val.length = 5 := by
      simp [s18_post, s17_post, s16_post, s15_post, s14_post, Slice.set_val_eq, h4l']
    refine ⟨by rw [hl0]; exact hctx, by rw [hval]; simp [h18], ?_, ?_⟩
    · rw [hval, limbs_append _ _ h18, s18_post, s17_post, s16_post, s15_post, s14_post, limbs_set s4 h4l]
      exact hm.1
    · rw [hval, limbs_append _ _ h18, s18_post, s17_post, s16_post, s15_post, s14_post, limbs_set s4 h4l]
      refine hm.2.trans ?_
      rw [hav, hfv', hrv, hV]
      -- `len` bytes are the whole blocks, then the `rem`-byte tail.
      have hsplit : (text.val.map U8.bv).take len.val = (text.val.map U8.bv).take (16 * nb.val) ++
          ((text.val.map U8.bv).drop (16 * nb.val)).take rem.val := by
        rw [← List.take_add]; congr 1; omega
      rw [hsplit, accumulate_append _ _ _ _ (by simp; omega),
        accumulate_block _ _ _ (by simp; omega) (by simp; omega)]
      have hblk : ((text.val.map U8.bv).drop (16 * nb.val)).take rem.val = (s5.val.take rem.val).map U8.bv := by
        rw [hs5v, List.map_take, List.map_drop]
      rw [hblk, hm8, ← Nat.add_assoc]
      exact ((((h4v.add_right _).add_right _).mul_right _).trans (Nat.mod_modEq _ _).symm)
  · rename_i hr
    have hr0 : rem.val = 0 := by scalar_tac
    simp only [WP.spec_ok]
    obtain ⟨hv1, hl1⟩ := hback1 s2 s4 hs2l (by rw [h4l, hsl])
    obtain ⟨hv0, hl0⟩ := hback (back1 (s2, s4)) s1 (by rw [hl1, hsl]) hs1l
    have h4l' : s4.val.length = 5 := h4l
    have hval : (back (back1 (s2, s4), s1)).val = s4.val ++ ctx.val.drop 5 := by
      rw [hv0, hv1, hs2v, hs1v]; simp
    refine ⟨by rw [hl0]; exact hctx, by rw [hval]; simp [h4l'], ?_, ?_⟩
    · rw [hval, limbs_append _ _ h4l']; exact h4b
    · rw [hval, limbs_append _ _ h4l', show len.val = 16 * nb.val by omega]; exact h4v

/-! ## Key setup -/

/-- `Slice.update_spec`, plus the length, so that `scalar_tac` can bound
each later index in a chain of updates. -/
theorem update_len_spec {α : Type} (v : Slice α) (i : Usize) (x : α) (hbound : i.val < v.length) :
    v.update i x ⦃ nv => nv = v.set i x ∧ nv.length = v.length ⦄ := by
  apply WP.spec_mono (Slice.update_spec v i x hbound)
  rintro nv rfl
  exact ⟨rfl, by simp [Slice.length, Slice.set_val_eq]⟩

attribute [local step] load64_le_spec update_len_spec

/-- Five updates of a five-word slice give exactly those words. -/
theorem slice_set5 {α : Type} (s : Slice α) (h : s.length = 5) (x0 x1 x2 x3 x4 : α) :
    (((((s.set 0#usize x0).set 1#usize x1).set 2#usize x2).set 3#usize x3).set 4#usize x4).val =
      [x0, x1, x2, x3, x4] := by
  have h' : s.val.length = 5 := h
  simp only [Slice.set_val_eq]
  match s.val, h' with
  | [_, _, _, _, _], _ => rfl

/-- The masks in `poly1305_init` clamp `r` as RFC 8439 does. -/
theorem clamp_words (lo hi : U64) :
    (lo &&& 1152921487695413247#u64).val + 2^64 * (hi &&& 1152921487695413244#u64).val =
      rind.spec.poly1305.clamp (lo.val + 2^64 * hi.val) := by
  have hlo := lo.hBounds
  simp only [UScalarTy.numBits] at hlo
  unfold rind.spec.poly1305.clamp
  generalize hz : (lo.val + 2^64 * hi.val) &&& 0x0ffffffc0ffffffc0ffffffc0fffffff = z
  have hm : z % 2^64 = (lo &&& 1152921487695413247#u64).val := by
    rw [← hz, Nat.and_mod_two_pow, UScalar.val_and]
    congr 1
    · omega
  have hd : z / 2^64 = (hi &&& 1152921487695413244#u64).val := by
    rw [← hz, Nat.and_div_two_pow, UScalar.val_and]
    congr 1
    · omega
  omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- `poly1305_init` zeroes the accumulator and stores clamped `r` with its
multiples by five. -/
theorem poly1305_init_spec (ctx : Slice U64) (key : Slice U8) (hctx : ctx.length = 25)
    (hkey : 16 ≤ key.length) :
    poly1305_init ctx key ⦃ ctx' => ctx'.length = 25 ∧ limbs ctx'.val 0 = ⟨0, 0, 0, 0, 0⟩ ∧
      Keyed (ctx'.val.drop 5)
        (rind.spec.poly1305.clamp (rind.spec.poly1305.leNum ((key.val.take 16).map U8.bv))) ⦄ := by
  unfold poly1305_init
  simp only [lift, bind_ok]
  have hctx' : ctx.val.length = 25 := hctx
  have hkey' : 16 ≤ key.val.length := hkey
  step*
  have v9 : s9.val = [0#u64, 0#u64, 0#u64, 0#u64, 0#u64] := by
    rw [s9_post, s8_post, s7_post, s6_post, s5_post, slice_set5 _ s2_post]
  have v24 := s24_post
  rw [s23_post, s22_post, s21_post, s20_post] at v24
  have v24' := congrArg (fun x : Slice U64 => x.val) v24
  rw [slice_set5 _ s14_post] at v24'
  have v29 := s29_post
  rw [s28_post, s27_post, s26_post, s25_post] at v29
  have v29' := congrArg (fun x : Slice U64 => x.val) v29
  rw [slice_set5 _ s16_post] at v29'
  have v34 := s34_post
  rw [s33_post, s32_post, s31_post, s30_post] at v34
  have v34' := congrArg (fun x : Slice U64 => x.val) v34
  rw [slice_set5 _ s18_post] at v34'
  have l39 : s39.length = 5 := by scalar_tac
  obtain ⟨b5, n5⟩ := s18_post4 s34 s39 (by scalar_tac) (by scalar_tac)
  obtain ⟨b4, n4⟩ := s16_post4 s29 _ (by scalar_tac) (by rw [n5]; scalar_tac)
  obtain ⟨b3, n3⟩ := s14_post4 s24 _ (by scalar_tac) (by rw [n4]; scalar_tac)
  obtain ⟨b2, n2⟩ := s12_post4 s12 _ (by scalar_tac) (by rw [n3]; scalar_tac)
  obtain ⟨b1, n1⟩ := s2_post4 s9 _ (by scalar_tac) (by rw [n2]; scalar_tac)
  obtain ⟨b0, n0⟩ := s_post4 s _ (by scalar_tac) (by rw [n1]; scalar_tac)
  have l39' : s39.val.length = 5 := l39
  obtain ⟨y0, y1, y2, y3, y4, hy⟩ : ∃ y0 y1 y2 y3 y4, s39.val = [y0, y1, y2, y3, y4] := by
    match s39.val, l39' with
    | [y0, y1, y2, y3, y4], _ => exact ⟨y0, y1, y2, y3, y4, rfl⟩
  refine ⟨by rw [n0]; scalar_tac, ?_, ?_⟩
  · rw [b0, b1, s_post2, v9]; rfl
  rw [b0, b1, b2, b3, b4, b5, s_post2, s12_post2, v9, v24', v29', v34', hy]
  simp only [List.take_zero, List.nil_append, List.cons_append, List.drop_succ_cons, List.drop_zero]
  obtain ⟨d0, d1, d2, d3, d4, dv⟩ := decode (u &&& 1152921487695413247#u64) (u0 &&& 1152921487695413244#u64)
  have e200 : f200 = u &&& 1152921487695413247#u64 &&& 67108863#u64 := by
    rw [f200_post]; simp [v24']
  have e21 : f21 = core.num.U64.wrapping_shr (u &&& 1152921487695413247#u64) 26#u32 &&& 67108863#u64 := by
    rw [f21_post]; simp [v24']
  have e22 : f22 = (core.num.U64.wrapping_shr (u &&& 1152921487695413247#u64) 52#u32 |||
      core.num.U64.wrapping_shl (u0 &&& 1152921487695413244#u64 &&& 16383#u64) 12#u32) := by
    rw [f22_post]; simp [v24']
  have e23 : f23 = core.num.U64.wrapping_shr (u0 &&& 1152921487695413244#u64) 14#u32 &&& 67108863#u64 := by
    rw [f23_post]; simp [v24']
  have e24 : f24 = core.num.U64.wrapping_shr (u0 &&& 1152921487695413244#u64) 40#u32 := by
    rw [f24_post]; simp [v24']
  have five (x : U64) (hx : x.val < 2^26) : (core.num.U64.wrapping_mul x 5#u64).val = 5 * x.val := by
    rw [mul_val _ _ (by simp only [show (5#u64 : U64).val = 5 from rfl]; omega)]
    simp only [show (5#u64 : U64).val = 5 from rfl]; ring
  have hkv : u.val + 2^64 * u0.val = rind.spec.poly1305.leNum ((key.val.take 16).map U8.bv) := by
    rw [u_post, u0_post, s10_post, s11_post, __post3, List.drop_zero, List.drop_zero]
    simp only [List.map_take, List.map_drop]
    rw [leNum_words _ (by simp; omega)]
  refine ⟨rfl, ⟨d0, d1, d2, d3, by simp only [limbs]; simp; omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [limbs, Limbs.value]; simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
    rw [dv, clamp_words, hkv]
  · simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]; rw [e21]; exact five _ d1
  · simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]; rw [e22]; exact five _ d2
  · simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]; rw [e23]; exact five _ d3
  · simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]; rw [e24]; exact five _ (by omega)

/-! ## Finish -/

local notation "SL" => core.num.U64.wrapping_shl

/-- A 26-bit shift as division. -/
theorem shr26 (x : U64) : (SR x 26#u32).val = x.val / 2^26 := by
  rw [shr_val _ _ (by decide)]; rfl

/-- One pass of the carry chain in `poly1305_finish`. -/
theorem carry_pass (f0 f1 f2 f3 f4 : U64)
    (h : (Limbs.mk f0.val f1.val f2.val f3.val f4.val).Bounded 27) :
    let l := W f0 0#u64
    let tmp0 := l &&& 67108863#u64
    let c0 := SR l 26#u32
    let l0 := W f1 c0
    let tmp1 := l0 &&& 67108863#u64
    let c1 := SR l0 26#u32
    let l1 := W f2 c1
    let tmp2 := l1 &&& 67108863#u64
    let c2 := SR l1 26#u32
    let l2 := W f3 c2
    let tmp3 := l2 &&& 67108863#u64
    let c3 := SR l2 26#u32
    let l3 := W f4 c3
    let tmp4 := l3 &&& 67108863#u64
    let c4 := SR l3 26#u32
    let f01 := W tmp0 (M c4 5#u64)
    Limbs.mk f01.val tmp1.val tmp2.val tmp3.val tmp4.val =
      (Limbs.mk f0.val f1.val f2.val f3.val f4.val).carry := by
  intro l tmp0 c0 l0 tmp1 c1 l1 tmp2 c2 l2 tmp3 c3 l3 tmp4 c4 f01
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  dsimp only at h0 h1 h2 h3 h4
  have el : l.val = f0.val := by
    simp only [l]; rw [add_val _ _ (by simp only [show (0#u64 : U64).val = 0 from rfl]; omega)]; rfl
  have ec0 : c0.val = f0.val / 2^26 := by simp only [c0]; rw [shr26, el]
  have el0 : l0.val = f1.val + f0.val / 2^26 := by
    simp only [l0]; rw [add_val _ _ (by omega), ec0]
  have ec1 : c1.val = l0.val / 2^26 := shr26 _
  have el1 : l1.val = f2.val + l0.val / 2^26 := by
    simp only [l1]; rw [add_val _ _ (by omega), ec1]
  have ec2 : c2.val = l1.val / 2^26 := shr26 _
  have el2 : l2.val = f3.val + l1.val / 2^26 := by
    simp only [l2]; rw [add_val _ _ (by omega), ec2]
  have ec3 : c3.val = l2.val / 2^26 := shr26 _
  have el3 : l3.val = f4.val + l2.val / 2^26 := by
    simp only [l3]; rw [add_val _ _ (by omega), ec3]
  have ec4 : c4.val = l3.val / 2^26 := shr26 _
  have e5 : (M c4 5#u64).val = 5 * (l3.val / 2^26) := by
    rw [mul_val _ _ (by simp only [show (5#u64 : U64).val = 5 from rfl]; omega), ec4]
    simp only [show (5#u64 : U64).val = 5 from rfl]; ring
  have ef : f01.val = tmp0.val + 5 * (l3.val / 2^26) := by
    simp only [f01]
    rw [add_val _ _ (by simp only [tmp0, mask_val, e5]; omega), e5]
  simp only [Limbs.carry, Limbs.mk.injEq]
  simp only [tmp1, tmp2, tmp3, tmp4, mask_val, ef, tmp0, el, el0, el1, el2, el3]
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- Two carry passes bring limbs below 2^27 under the radix. -/
theorem carry_two (x : Limbs) (h : x.Bounded 27) : x.carry.Bounded 27 ∧ x.carry.carry.Bounded 26 := by
  obtain ⟨a, b, c, d, e⟩ := x
  obtain ⟨ha, hb, hc, hd, he⟩ := h
  simp only [Limbs.Bounded, Limbs.carry] at *
  omega

/-- The AND of two all-or-nothing masks. -/
theorem and_mask (x y : U64) (P Q : Prop) [Decidable P] [Decidable Q]
    (hx : x.val = if P then 2^64 - 1 else 0) (hy : y.val = if Q then 2^64 - 1 else 0) :
    (x &&& y).val = if P ∧ Q then 2^64 - 1 else 0 := by
  rw [UScalar.val_and, hx, hy]
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

/-- An all-or-nothing mask selects a constant or zero. -/
theorem mask_const (m k : U64) (P : Prop) [Decidable P] (hm : m.val = if P then 2^64 - 1 else 0) :
    (m &&& k).val = if P then k.val else 0 := by
  rw [UScalar.val_and, hm]
  have hk := k.hBounds
  simp only [UScalarTy.numBits] at hk
  by_cases hp : P
  · simp only [hp, ite_true]
    rw [Nat.land_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hk]
  · simp [hp]

/-- A word's double complement. -/
theorem not_not_u64 (x : U64) : ~~~ ~~~ x = x := by
  rw [UScalar.eq_equiv_bv_eq, UScalar.bv_not, UScalar.bv_not, BitVec.not_not]

/-- Subtraction that does not wrap. -/
theorem sub_val (x y : U64) (h : y.val ≤ x.val) : (core.num.U64.wrapping_sub x y).val = x.val - y.val := by
  rw [← UScalar.bv_toNat]
  simp only [core.num.U64.wrapping_sub_bv_eq, BitVec.toNat_sub, UScalar.bv_toNat, UScalarTy.numBits]
  have := x.hBounds
  simp only [UScalarTy.numBits] at this
  omega

/-- The constant-time conditional subtraction of `p` in `poly1305_finish` reduces
normalized limbs modulo `p`. -/
theorem finish_select (a b c d e mask i2 i3 i4 i5 : U64)
    (h : (Limbs.mk a.val b.val c.val d.val e.val).Bounded 26)
    (hm : mask.val = if e.val = (67108863#u64 : U64).val then 2^64 - 1 else 0)
    (h2 : i2.val = if d.val = (67108863#u64 : U64).val then 2^64 - 1 else 0)
    (h3 : i3.val = if c.val = (67108863#u64 : U64).val then 2^64 - 1 else 0)
    (h4 : i4.val = if b.val = (67108863#u64 : U64).val then 2^64 - 1 else 0)
    (h5 : i5.val = if (67108859#u64 : U64).val ≤ a.val then 2^64 - 1 else 0) :
    let mask1 := mask &&& i2
    let mask2 := mask1 &&& i3
    let mask3 := mask2 &&& i4
    let i6 := ~~~ i5
    let i7 := ~~~ i6
    let mask4 := mask3 &&& i7
    let ph := mask4 &&& 67108863#u64
    let pl := mask4 &&& 67108859#u64
    let o0 := core.num.U64.wrapping_sub a pl
    let o1 := core.num.U64.wrapping_sub b ph
    let o2 := core.num.U64.wrapping_sub c ph
    let o3 := core.num.U64.wrapping_sub d ph
    let o4 := core.num.U64.wrapping_sub e ph
    (Limbs.mk o0.val o1.val o2.val o3.val o4.val).Bounded 26 ∧
      (Limbs.mk o0.val o1.val o2.val o3.val o4.val).value =
        (Limbs.mk a.val b.val c.val d.val e.val).value % rind.spec.poly1305.p := by
  intro mask1 mask2 mask3 i6 i7 mask4 ph pl o0 o1 o2 o3 o4
  obtain ⟨ha, hb, hc, hd, he⟩ := h
  dsimp only at ha hb hc hd he
  simp only [show (67108863#u64 : U64).val = 67108863 from rfl,
    show (67108859#u64 : U64).val = 67108859 from rfl] at hm h2 h3 h4 h5
  have hm4 : mask4.val = if (((e.val = 67108863 ∧ d.val = 67108863) ∧ c.val = 67108863) ∧
      b.val = 67108863) ∧ 67108859 ≤ a.val then 2^64 - 1 else 0 := by
    simp only [mask4, i7, i6, not_not_u64]
    exact and_mask _ _ _ _ (and_mask _ _ _ _ (and_mask _ _ _ _ (and_mask _ _ _ _ hm h2) h3) h4) h5
  have hph : ph.val = _ := mask_const mask4 67108863#u64 _ hm4
  have hpl : pl.val = _ := mask_const mask4 67108859#u64 _ hm4
  simp only [show (67108863#u64 : U64).val = 67108863 from rfl,
    show (67108859#u64 : U64).val = 67108859 from rfl] at hph hpl
  simp only [Limbs.Bounded, Limbs.value, rind.spec.poly1305.p]
  split_ifs at hph hpl with hcond
  · obtain ⟨⟨⟨⟨q4, q3⟩, q2⟩, q1⟩, q0⟩ := hcond
    simp only [o0, o1, o2, o3, o4]
    rw [sub_val _ _ (by omega), sub_val _ _ (by omega), sub_val _ _ (by omega), sub_val _ _ (by omega),
      sub_val _ _ (by omega), hph, hpl]
    omega
  · simp only [o0, o1, o2, o3, o4]
    rw [sub_val _ _ (by omega), sub_val _ _ (by omega), sub_val _ _ (by omega), sub_val _ _ (by omega),
      sub_val _ _ (by omega), hph, hpl]
    simp only [Nat.sub_zero]
    refine ⟨⟨ha, hb, hc, hd, he⟩, ?_⟩
    omega

/-- `or_val` with the low operand first. -/
theorem or_val' (a b : U64) (k : Nat) (ha : a.val < 2 ^ k) (hb : b.val % 2 ^ k = 0) :
    (a ||| b).val = a.val + b.val := by
  rw [UScalar.val_or, Nat.lor_comm, ← UScalar.val_or, or_val b a k ha hb, Nat.add_comm]

/-- Normalized limbs repacked into two words hold the low 128 bits of their value. -/
theorem recombine (f00 f10 f20 f30 f40 : U64)
    (h : (Limbs.mk f00.val f10.val f20.val f30.val f40.val).Bounded 26) :
    let i8 := SL f10 26#u32
    let i9 := f00 ||| i8
    let i10 := SL f20 52#u32
    let lo := i9 ||| i10
    let i11 := SR f20 12#u32
    let i12 := SL f30 14#u32
    let i13 := i11 ||| i12
    let i14 := SL f40 40#u32
    let hi := i13 ||| i14
    lo.val + 2^64 * hi.val = (Limbs.mk f00.val f10.val f20.val f30.val f40.val).value % 2^128 := by
  intro i8 i9 i10 lo i11 i12 i13 i14 hi
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  dsimp only at h0 h1 h2 h3 h4
  have e8 : i8.val = f10.val * 2^26 := by
    simp only [i8]; rw [shl_val _ _ (by decide)]; simp only [show (26#u32 : U32).val = 26 from rfl]; omega
  have e9 : i9.val = f00.val + f10.val * 2^26 := by
    simp only [i9]; rw [or_val' _ _ 26 h0 (by rw [e8]; omega), e8]
  have e10 : i10.val = f20.val % 2^12 * 2^52 := by
    simp only [i10]; rw [shl_val _ _ (by decide)]; simp only [show (52#u32 : U32).val = 52 from rfl]; omega
  have elo : lo.val = f00.val + f10.val * 2^26 + f20.val % 2^12 * 2^52 := by
    simp only [lo]; rw [or_val' _ _ 52 (by rw [e9]; omega) (by rw [e10]; omega), e9, e10]
  have e11 : i11.val = f20.val / 2^12 := by
    simp only [i11]; rw [shr_val _ _ (by decide)]; rfl
  have e12 : i12.val = f30.val * 2^14 := by
    simp only [i12]; rw [shl_val _ _ (by decide)]; simp only [show (14#u32 : U32).val = 14 from rfl]; omega
  have e13 : i13.val = f20.val / 2^12 + f30.val * 2^14 := by
    simp only [i13]; rw [or_val' _ _ 14 (by rw [e11]; omega) (by rw [e12]; omega), e11, e12]
  have e14 : i14.val = f40.val % 2^24 * 2^40 := by
    simp only [i14]; rw [shl_val _ _ (by decide)]; simp only [show (40#u32 : U32).val = 40 from rfl]; omega
  have ehi : hi.val = f20.val / 2^12 + f30.val * 2^14 + f40.val % 2^24 * 2^40 := by
    simp only [hi]; rw [or_val' _ _ 40 (by rw [e13]; omega) (by rw [e14]; omega), e13, e14]
  simp only [Limbs.value]
  rw [elo, ehi]
  omega

/-- The constant-time carry out of a 64-bit addition. -/
theorem carry_bv (x y : BitVec 64) :
    ((x + y) ^^^ ((x + y) ^^^ y ||| (x + y - y) ^^^ y)).ushiftRight 63 =
      ((x.setWidth 65 + y.setWidth 65) >>> 64).setWidth 64 := by
  bv_decide

/-- Adding `s` word by word, with the constant-time carry, is 128-bit addition. -/
theorem add_key (lo hi u u0 : U64) :
    let r0 := W lo u
    let r1 := W hi u0
    let i15 := r0 ^^^ u
    let i16 := core.num.U64.wrapping_sub r0 u
    let i17 := i16 ^^^ u
    let i18 := i15 ||| i17
    let i19 := r0 ^^^ i18
    let c := SR i19 63#u32
    let r11 := W r1 c
    r0.val + 2^64 * r11.val = (lo.val + 2^64 * hi.val + (u.val + 2^64 * u0.val)) % 2^128 := by
  intro r0 r1 i15 i16 i17 i18 i19 c r11
  have blo := lo.hBounds
  have bhi := hi.hBounds
  have bu := u.hBounds
  have bu0 := u0.hBounds
  simp only [UScalarTy.numBits] at blo bhi bu bu0
  have hc : c.val = (lo.val + u.val) / 2^64 := by
    rw [← UScalar.bv_toNat]
    simp only [c, i19, i18, i17, i16, i15, r0, core.num.U64.wrapping_shr_bv_eq,
      core.num.U64.wrapping_sub_bv_eq, core.num.U64.wrapping_add_bv_eq, UScalar.bv_xor, UScalar.bv_or]
    rw [show ∀ h, (U32.ofNat 63 h).val % 64 = 63 from fun _ => rfl, carry_bv lo.bv u.bv]
    show (BitVec.setWidth 64 ((BitVec.setWidth 65 lo.bv + BitVec.setWidth 65 u.bv) >>> 64)).toNat =
      (lo.val + u.val) / 2^64
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add, UScalar.bv_toNat,
      Nat.shiftRight_eq_div_pow]
    omega
  have e0 : r0.val = (lo.val + u.val) % 2^64 := by
    simp only [r0, core.num.U64.wrapping_add_val_eq, UScalar.size, UScalarTy.numBits]
  have e1 : r1.val = (hi.val + u0.val) % 2^64 := by
    simp only [r1, core.num.U64.wrapping_add_val_eq, UScalar.size, UScalarTy.numBits]
  have e11 : r11.val = (r1.val + c.val) % 2^64 := by
    simp only [r11, core.num.U64.wrapping_add_val_eq, UScalar.size, UScalarTy.numBits]
  rw [e0, e11, e1, hc]
  omega

/-- `store64_le` writes a word's little-endian bytes over a slice's first eight. -/
theorem store64_le_spec (s : Slice U8) (x : U64) (h : 8 ≤ s.length) :
    libcrux_hacl_rs.lowstar.endianness.store64_le s x ⦃ s' =>
      s'.val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) ++ s.val.drop 8 ⦄ := by
  unfold libcrux_hacl_rs.lowstar.endianness.store64_le
  step*
  have hl : (List.map (@UScalar.mk UScalarTy.U8) x.bv.toLEBytes).length = 8 := by
    simp [BitVec.toLEBytes_length]
  rw [s_post2, s2_post, s1_post, Array.val_to_slice, a_post, Slice.setSlice!_val, rind.spec.setSlice!_zero _ _ (by
    rw [hl]; exact h), hl]


/-- HACL*'s `eq_mask` on bit vectors. -/
theorem eq_mask_bv (x y : BitVec 64) :
    (x ^^^ y ||| ~~~(x ^^^ y) + 1#64).ushiftRight 63 - 1#64 = if x = y then BitVec.allOnes 64 else 0 := by
  by_cases h : x = y
  · subst h; simp only [ite_true]; bv_decide
  · simp only [h, ite_false]; bv_decide

/-- HACL*'s `gte_mask` on bit vectors. -/
theorem gte_mask_bv (x y : BitVec 64) :
    (x ^^^ (x ^^^ y ||| (x - y) ^^^ y)).ushiftRight 63 - 1#64 = if y ≤ x then BitVec.allOnes 64 else 0 := by
  by_cases h : y ≤ x
  · simp only [h, ite_true]; bv_decide
  · simp only [h, ite_false]; bv_decide

/-- `eq_mask` is all ones exactly when its arguments are equal. -/
theorem eq_mask_spec (a b : U64) :
    libcrux_hacl_rs.fstar.uint64.eq_mask a b ⦃ m => m.val = if a.val = b.val then 2^64 - 1 else 0 ⦄ := by
  unfold libcrux_hacl_rs.fstar.uint64.eq_mask
  simp only [lift, bind_ok, WP.spec_ok]
  rw [← UScalar.bv_toNat]
  simp only [core.num.U64.wrapping_sub_bv_eq, core.num.U64.wrapping_shr_bv_eq, core.num.U64.wrapping_add_bv_eq,
    UScalar.bv_xor, UScalar.bv_or, UScalar.bv_not]
  have e := eq_mask_bv a.bv b.bv
  rw [show ∀ h, U64.bv (U64.ofNat 1 h) = 1#64 from fun _ => rfl,
    show ∀ h, (U32.ofNat 63 h).val % 64 = 63 from fun _ => rfl, e]
  have hiff : a.bv = b.bv ↔ a.val = b.val := by
    rw [← UScalar.eq_equiv_bv_eq]
    exact ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
  simp only [hiff]
  split <;> simp

/-- `gte_mask a b` is all ones exactly when `b ≤ a`. -/
theorem gte_mask_spec (a b : U64) :
    libcrux_hacl_rs.fstar.uint64.gte_mask a b ⦃ m => m.val = if b.val ≤ a.val then 2^64 - 1 else 0 ⦄ := by
  unfold libcrux_hacl_rs.fstar.uint64.gte_mask
  simp only [lift, bind_ok, WP.spec_ok]
  rw [← UScalar.bv_toNat]
  simp only [core.num.U64.wrapping_sub_bv_eq, core.num.U64.wrapping_shr_bv_eq,
    UScalar.bv_xor, UScalar.bv_or]
  have e := gte_mask_bv a.bv b.bv
  rw [show ∀ h, U64.bv (U64.ofNat 1 h) = 1#64 from fun _ => rfl,
    show ∀ h, (U32.ofNat 63 h).val % 64 = 63 from fun _ => rfl, e]
  have hiff : b.bv ≤ a.bv ↔ b.val ≤ a.val := by
    rw [BitVec.le_def, UScalar.bv_toNat, UScalar.bv_toNat]
  simp only [hiff]
  split <;> simp


/-- Five updates of a slice's first five words. -/
theorem set5_val (s : Slice U64) (h : 5 ≤ s.length) (x0 x1 x2 x3 x4 : U64) :
    (((((s.set 0#usize x0).set 1#usize x1).set 2#usize x2).set 3#usize x3).set 4#usize x4).val =
      [x0, x1, x2, x3, x4] ++ s.val.drop 5 := by
  have h' : 5 ≤ s.val.length := h
  simp only [Slice.set_val_eq]
  obtain ⟨y0, y1, y2, y3, y4, rest, hr⟩ : ∃ y0 y1 y2 y3 y4 rest, s.val = y0 :: y1 :: y2 :: y3 :: y4 :: rest := by
    match s.val, h' with
    | y0 :: y1 :: y2 :: y3 :: y4 :: rest, _ => exact ⟨y0, y1, y2, y3, y4, rest, rfl⟩
  rw [hr]
  rfl

attribute [local step] store64_le_spec eq_mask_spec gte_mask_spec

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- `poly1305_finish` writes RFC 8439's tag: the accumulator modulo `p` plus
`s`, modulo 2^128. -/
theorem poly1305_finish_spec (tag key : Slice U8) (ctx : Slice U64) (htag : tag.length = 16)
    (hkey : key.length = 32) (hctx : 5 ≤ ctx.length) (hb : (limbs ctx.val 0).Bounded 27) :
    poly1305_finish tag key ctx ⦃ res => res.1.length = 16 ∧ res.1.val.map U8.bv =
      (BitVec.ofNat 128 ((limbs ctx.val 0).value % rind.spec.poly1305.p +
        rind.spec.poly1305.leNum ((key.val.drop 16).map U8.bv))).toLEBytes ⦄ := by
  unfold poly1305_finish
  simp only [lift, bind_ok]
  have hctx' : 5 ≤ ctx.val.length := hctx
  have hkey' : key.val.length = 32 := hkey
  have htag' : tag.val.length = 16 := htag
  step as ⟨s, s1, back, _, hs1l, _, hs1, hback⟩
  step as ⟨k0, s2, _, hs2l, _, hs2⟩
  step as ⟨f0, hf0⟩
  step as ⟨f1, hf1⟩
  step as ⟨f2, hf2⟩
  step as ⟨f3, hf3⟩
  step as ⟨f4, hf4⟩
  have hx : limbs ctx.val 0 = Limbs.mk f0.val f1.val f2.val f3.val f4.val := by
    simp only [limbs, hf0, hf1, hf2, hf3, hf4, hs1, List.drop_zero, getElem_eq]
  rw [hx] at hb ⊢
  have p1 := carry_pass f0 f1 f2 f3 f4 hb
  dsimp only at p1
  have hb1 := (carry_two _ hb).1
  rw [← p1] at hb1
  have p2 := carry_pass _ _ _ _ _ hb1
  dsimp only at p2
  rw [p1] at p2
  have hb2 := (carry_two _ hb).2
  rw [← p2] at hb2
  step*
  · show 8 ≤ (index_mut_back s11).val.length
    rw [s10_post2]; simp [htag']
  · rw [s12_post1]
    show 8 ≤ (index_mut_back s11).val.length - 8
    rw [s10_post2]; simp [htag']
  have hs1len : 5 ≤ s1.length := by rw [hs1l]; omega
  simp only [getElem_eq, s7_post, s6_post, s5_post, s4_post, s3_post, set5_val _ hs1len, List.cons_append,
    List.getElem!_cons_zero, List.getElem!_cons_succ] at f00_post f10_post f20_post f30_post f40_post
  have sel := finish_select _ _ _ _ _ mask i2 i3 i4 i5 hb2 mask_post i2_post i3_post i4_post i5_post
  dsimp only at sel
  rw [← f00_post, ← f10_post, ← f20_post, ← f30_post, ← f40_post, p2] at sel
  have rc := recombine f00 f10 f20 f30 f40 sel.1
  dsimp only at rc
  have hadd := add_key (f00 ||| SL f10 26#u32 ||| SL f20 52#u32) (SR f20 12#u32 ||| SL f30 14#u32 ||| SL f40 40#u32)
    u u0
  dsimp only at hadd
  have hcarry : (Limbs.mk f0.val f1.val f2.val f3.val f4.val).carry.carry.value % rind.spec.poly1305.p =
      (Limbs.mk f0.val f1.val f2.val f3.val f4.val).value % rind.spec.poly1305.p :=
    (Limbs.carry_mod _).trans (Limbs.carry_mod _)
  rw [hcarry] at sel
  have hu : u.val + 2^64 * u0.val = rind.spec.poly1305.leNum ((key.val.drop 16).map U8.bv) := by
    have hl : 16 ≤ ((key.val.drop 16).map U8.bv).length := by simp; omega
    have e : (key.val.drop 16).map U8.bv = ((key.val.drop 16).map U8.bv).take 16 :=
      (List.take_of_length_le (by simp; omega)).symm
    conv_rhs => rw [e]
    rw [leNum_words _ hl, u_post, u0_post, s8_post, s9_post, hs2]
    simp only [List.map_take, List.map_drop, List.drop_zero]
  generalize hR0 : W (f00 ||| SL f10 26#u32 ||| SL f20 52#u32) u = R0 at hadd s11_post s13_post
  generalize hR11 : W (W (SR f20 12#u32 ||| SL f30 14#u32 ||| SL f40 40#u32) u0)
    (SR (R0 ^^^ (R0 ^^^ u ||| core.num.U64.wrapping_sub R0 u ^^^ u)) 63#u32) = R11 at hadd s13_post
  have hlen8 (x : U64) : (List.map (@UScalar.mk UScalarTy.U8) x.bv.toLEBytes).length = 8 := by
    simp [BitVec.toLEBytes_length]
  have ht1 : (index_mut_back s11).val = List.map (@UScalar.mk UScalarTy.U8) R0.bv.toLEBytes ++ tag.val.drop 8 := by
    rw [s10_post2, s11_post, s10_post, List.drop_zero, rind.spec.setSlice!_zero _ _ (by simp [hlen8]; omega)]
    simp [hlen8, htag']
  have hs13 : s13.val = List.map (@UScalar.mk UScalarTy.U8) R11.bv.toLEBytes := by
    rw [s13_post, s12_post, ht1]
    simp [hlen8, htag']
  have hfin : (index_mut_back1 s13).val =
      List.map (@UScalar.mk UScalarTy.U8) R0.bv.toLEBytes ++ List.map (@UScalar.mk UScalarTy.U8) R11.bv.toLEBytes := by
    rw [s12_post2, hs13, ht1, rind.spec.vg.setSlice!_split _ _ _ (by simp [hlen8]; omega)]
    simp [hlen8, htag']
  refine ⟨by simp only [Slice.length, hfin, List.length_append, hlen8], ?_⟩
  rw [hfin, List.map_append, List.map_map, List.map_map]
  simp only [Function.comp_def, show ∀ x : BitVec 8, U8.bv (UScalar.mk x) = x from fun _ => rfl, List.map_id']
  apply rind.spec.s2n.eq_of_leNum_eq
  · simp [BitVec.toLEBytes_length]
  · simp only [rind.spec.poly1305.leNum_append, BitVec.toLEBytes_length]
    simp only [rind.spec.poly1305.leNum, rind.spec.ofDigits_toLEBytes, BitVec.toNat_ofNat]
    simp only [UScalar.bv_toNat]
    simp only [rind.spec.poly1305.leNum] at hu
    rw [show (256 : Nat) ^ (64 / 8) = 2^64 by norm_num, hadd, rc, sel.2, ← hu]
    omega

end rind.armv7.hacl
