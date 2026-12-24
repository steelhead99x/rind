module

import VerifiedGarbage.Proof.Framework.AArch64.Call

public import VerifiedGarbage.Proof.Framework.Covers

import VerifiedGarbage.Proof.Framework.Block

public import VerifiedGarbage.Impl.Gcm.AArch64.Fn
public meta import VerifiedGarbage.Impl.Gcm.AArch64.Fn
public import VerifiedGarbage.Proof.Gcm.AArch64.Pmull.Groups
public import VerifiedGarbage.Proof.Gcm.Clmul.Arith
public import VerifiedGarbage.Proof.Gcm.AArch64.Pmull.PrepKey
import VerifiedGarbage.Proof.Gcm.Powers
public import VerifiedGarbage.Proof.Gcm.AArch64.Ghash
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.AArch64.Inline
import all Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Gcm.AArch64.Pmull.Groups
meta import VerifiedGarbage.Proof.Gcm.Clmul.Arith
meta import VerifiedGarbage.Proof.Gcm.AArch64.Pmull.PrepKey
meta import VerifiedGarbage.Proof.Gcm.Powers
meta import VerifiedGarbage.Proof.Gcm.AArch64.Ghash
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.AArch64.Inline
meta import Init.Data.Nat.Bitwise.Basic
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Impl.Scrub.AArch64
meta import VerifiedGarbage.Impl.Scrub.AArch64
public import VerifiedGarbage.TCB.AArch64.Residue
meta import VerifiedGarbage.TCB.AArch64.Residue
import VerifiedGarbage.Proof.Framework.AArch64.Clears
import VerifiedGarbage.Proof.Framework.AArch64.ResidueTaint
meta import VerifiedGarbage.Proof.Framework.AArch64.ResidueTaint
import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
public import VerifiedGarbage.Proof.Gcm.Powers8

@[expose] public section

/-! The shared carry-less arithmetic, under the names of this file. -/

namespace VG.Proof.Gcm.AArch64.Pmull

export VG.Proof.Gcm.Clmul (gp_shl clSteps gp_clSteps gp_lsb gp_polyMul polyMul_comm ψ φ_polyMul ψ_xor φ_append φ_v ρ ρ_xor φ_ext8 ρ_ext8_self ψ_poly φ_ext8_self ρ_add_polyMul φ_fold ρ_reduce gp_xInv2 x2_φ_xInv2 gp_shl1 gp_ushr63 ψ_ushr63 ψ_shl1 gp_one64 ushr63 ρ_polyMul_bit twist_ρ twistV_ρ)

namespace Prod
export VG.Proof.Gcm.Clmul.Prod (val val_zero val_acc)
end Prod

end VG.Proof.Gcm.AArch64.Pmull

local notation "vdword" => VG.Proof.Gcm.Clmul.vdword
local notation "ofVDwords" => VG.Proof.Gcm.Clmul.ofVDwords

section

/-!
# GHASH with PMULL: the instruction groups in `Q`

What a load and a store of a block are in `Q`, and what `mul` computes
(`Groups.lean`, as bits): `x · a · t`, so that `mul` by `vg_ghash_aes`'s key
multiplies by the hash subkey (`mulV_keyV`).
-/

namespace VG.Proof.Gcm.AArch64.Pmull

open VG VG.AArch64 VG.Proof.Gcm.Poly
open VG.Impl.Gcm.AArch64.Pmull (LO MID HI A T C Y tReg sReg poly)

/-- A block, loaded and `rev64`ed. -/
theorem ρ_load (m : Mem) (p : Addr) :
    ρ (VRevOp.eval .rev64b (m.read p 16)) = φ (Spec.Gcm.blockAt m p) := by
  rw [ρ, vdword_rev64b _ (by decide), vdword_rev64b _ (by decide), vdword_read16 m p (by decide),
    vdword_read16 m p (by decide), ← blockAt_rev, φ_append]

/-- A block as loaded, `rev64`ed and stored. -/
theorem φ_store (m : Mem) (p : Addr) (v : BitVec 128) :
    φ (Spec.Gcm.blockAt (m.write p 16 (VRevOp.eval .rev64b v)) p) = ρ v := by
  rw [← ρ_load, read_write16, rev64b_rev64b]

/-- A 16-byte load at `[n, #off]`, and `rev64`. -/
theorem ldrev_ok (d : VReg) (n : Reg) (off : Nat) (s : State) (ho : off % 16 = 0)
    (ho' : off < 4096 * 16) (hin : InRegions (s.rd ++ s.wr) (s.gpr n + BitVec.ofNat 64 off) 16) :
    WP isa (.block (Impl.Gcm.AArch64.Pmull.loadRev d n off)) s fun s' =>
      ρ (s'.v d) = φ (Spec.Gcm.blockAt s.mem (s.gpr n + BitVec.ofNat 64 off)) ∧ VOnly [d] s s' :=
  WP.mono (loadRev_ok d n off s ho ho' hin) fun _ ⟨h, o⟩ => ⟨by rw [h, ρ_load], o⟩

/-- `ρ` determines a value. -/
theorem ρ_inj {a b : BitVec 128} (h : ρ a = ρ b) : a = b := by
  rw [← φ_ext8_self, ← φ_ext8_self] at h
  rw [← ext8_ext8 a, φ_inj h, ext8_ext8]

/-- `mul` by `vg_ghash_aes`'s key of `H` multiplies by `H`. -/
theorem mulV_keyV : MulKey := fun b H => by
  obtain hu : ρ (mulV (ext8 H H) xInv2) = x * φ H * φ xInv2 := by
    rw [mulV, ρ_reduce, Prod.val_acc, Prod.val_zero, zero_add, ρ_ext8_self]
  apply ρ_inj
  rw [mulV, ρ_reduce, Prod.val_acc, Prod.val_zero, zero_add, ρ_ext8_self, ρ_ext8_self, keyV,
    φ_ext8_self, hu, φ_mul]
  linear_combination φ b * φ H * x2_φ_xInv2

/-! ## The prepared powers

`Spec.Gcm.preparedPower v` is `v · x⁻¹` in `Q` (`x_φ_preparedPower`), so
`mul` of prepared powers is the prepared power of their product (`prepPow`,
the `PrepPow` that `Pmull/PrepKey.lean` states without the algebra).
-/

section
open Polynomial

/-- `x⁻¹` (`1 + x + x⁶ + x¹²⁷`), the constant `preparedPower` adds. -/
def xInvB : BitVec 128 := 0xc2000000000000000000000000000001#128

theorem gp_xInvB : gp xInvB = 1 + X + X ^ 6 + X ^ 127 := by
  obtain hb : ∀ d < 128, xInvB.getMsbD d = (d = 0 || d = 1 || d = 6 || d = 127) := by decide +kernel
  ext d
  rw [coeff_gp]
  simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  by_cases hd : d < 128
  · rw [hb d hd]
    rcases (by omega_using [] : d = 0 ∨ d = 1 ∨ d = 6 ∨ d = 127 ∨ (d ≠ 0 ∧ d ≠ 1 ∧ d ≠ 6 ∧ d ≠ 127)) with
      rfl | rfl | rfl | rfl | ⟨h0, h1, h6, h7⟩
    · decide
    · decide
    · decide
    · decide
    · simp only [bit, h0, decide_false, h1, Bool.or_self, h6, h7, Bool.false_eq_true, ↓reduceIte,
        show (1 : Nat) ≠ d from fun h => h1 h.symm, add_zero]
  · have e : xInvB.getMsbD d = false := by
      simp only [BitVec.getMsbD, Nat.add_one_sub_one, Bool.and_eq_false_imp, decide_eq_true_eq]; omega_using [hd]
    rw [e]
    simp only [bit, Bool.false_eq_true, ↓reduceIte, show d ≠ 0 by omega_using [hd], show (1 : Nat) ≠ d by omega_using [hd],
      add_zero, show d ≠ 6 by omega_using [hd], show d ≠ 127 by omega_using [hd]]

theorem x_φ_xInvB : x * φ xInvB = 1 := by
  simp only [φ, gp_xInvB, map_add, map_one, map_pow, AdjoinRoot.mk_X]
  linear_combination x128 + (x + x ^ 2 + x ^ 7) * two_Q

theorem gp_shl1' (h : BitVec 128) : X * gp (h <<< 1) + C (bit (h.getMsbD 0)) = gp h := by
  ext d
  rw [coeff_add, coeff_C, coeff_gp]
  rcases d with _ | d
  · simp only [mul_coeff_zero, coeff_X_zero, zero_mul, ↓reduceIte, zero_add]
  · rw [coeff_X_mul, coeff_gp, BitVec.getMsbD_shiftLeft]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]

/-- `preparedPower v` is `v · x⁻¹`. -/
theorem x_φ_preparedPower (h : Spec.Gcm.Block) : x * φ (Spec.Gcm.preparedPower h) = φ h := by
  obtain e := congrArg (AdjoinRoot.mk g) (gp_shl1' h)
  simp only [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at e
  rw [Spec.Gcm.preparedPower, φ_xor, mul_add]
  change x * AdjoinRoot.mk g (gp (h <<< 1)) + _ = AdjoinRoot.mk g (gp h)
  rw [← e]
  split_ifs with hb
  · rw [show (0xc2000000000000000000000000000001 : BitVec 128) = xInvB from rfl, x_φ_xInvB, hb]
    simp only [bit, ↓reduceIte, map_one]
  · rw [φ_zero, Bool.not_eq_true] at *; rw [hb]
    simp only [mul_zero, add_zero, bit, Bool.false_eq_true, ↓reduceIte, map_zero]

/-- The prepared power of `Hᵏ` is `Hᵏ · x⁻¹`. -/
theorem x_φ_preparedPower_hpow (H : Spec.Gcm.Block) (k : Nat) :
    x * φ (Spec.Gcm.preparedPower (Spec.Gcm.hpow H k)) = φ H ^ k := by
  rw [x_φ_preparedPower, φ_hpow]

end

/-- `x` cancels. -/
theorem x_cancel {a b : Q} (h : x * a = x * b) : a = b := by
  linear_combination (x * φ xInv2) * h - (a - b) * x2_φ_xInv2

theorem x_φ_pp (H : Spec.Gcm.Block) (k : Nat) : x * φ (pp H k) = φ H ^ k :=
  x_φ_preparedPower_hpow H k

theorem prepPow : PrepPow where
  key H := by
    apply φ_inj
    apply x_cancel
    rw [keyV, φ_ext8_self, mulV, ρ_reduce, Prod.val_acc, Prod.val_zero, zero_add, ρ_ext8_self, x_φ_pp,
      pow_one]
    linear_combination φ H * x2_φ_xInv2
  mul H a b := by
    apply ρ_inj
    rw [mulV, ρ_reduce, Prod.val_acc, Prod.val_zero, zero_add, ρ_ext8_self, ρ_ext8_self]
    apply x_cancel
    obtain hab : x * φ (pp H (a + b)) = φ H ^ a * φ H ^ b := by rw [x_φ_pp, pow_add]
    linear_combination (x * φ (pp H b)) * x_φ_pp H a + φ H ^ a * x_φ_pp H b - hab

end VG.Proof.Gcm.AArch64.Pmull

end

/-!
# GHASH with PMULL: the whole function

`ghash_correct` and `ghash_ct` prove `Impl.Gcm.AArch64.Pmull.ghash` against
`Proof.Gcm.ghashAArch64` (the contract of `vg_ghash`,
`Proof/Gcm/AArch64/Ghash.lean`).

The registers `tReg k` hold `Tₖ` with `x · Tₖ = Hᵏ` (`k = 1 …`, up to 8
once the powers are computed), so that `mul(a, Tₖ) = a · Hᵏ`, `sReg k` the
same with its halves swapped, and `v0` holds `Y` after `i` blocks, as
loaded; the memory is not written until the epilogue stores `Y`.
-/

namespace VG.Proof.Gcm.AArch64.Pmull

open VG VG.AArch64 VG.Proof.Gcm VG.Proof.Gcm.Poly
open VG.Impl.Gcm.AArch64.Pmull (LO MID HI A T C Y tReg sReg poly)
open VG.Spec.Gcm (Block blockAt blocksAt ghashFrom mul)

/-! ## `Y` and the blocks -/

/-- `Y` after `i` blocks. -/
abbrev Ys (s₀ : State) (i : Nat) : Block :=
  ghashFrom (H₀ s₀) (Y₀ s₀) (blocksAt s₀.mem (dp s₀) i)

theorem φ_Ys_succ (s₀ : State) (i : Nat) :
    φ (Ys s₀ (i + 1)) = (φ (Ys s₀ i) + φ (blockAt s₀.mem (blkAddr s₀ i))) * φ (H₀ s₀) := by
  rw [Ys, ghashFrom_blocksAt_succ, φ_mul, φ_xor]

/-- What the loops need of the regions: `H` readable, the data readable,
`Y` writable, and `Y` apart from the data (`Pre`, or that of
`vg_ghash_prepared`, whose `H` is followed by its powers). -/
structure Pm (s₀ : State) : Prop where
  h_in : InRegions (s₀.rd ++ s₀.wr) (hA s₀ + BitVec.ofNat 64 0) 16
  d_in : dR s₀ ∈ s₀.rd
  y_in : yR s₀ ∈ s₀.wr
  y_d : (yR s₀).Disjoint (dR s₀)

/-- The blocks fit in the address space (or they could not be disjoint from `y`). -/
theorem Pm.nb_lt {s₀ : State} (h : Pm s₀) : 16 * nb s₀ < 2 ^ 64 := by
  by_contra hn
  refine h.y_d (yp s₀) (by simp [Region.Contains]) ?_
  simp only [Region.Contains]
  have := (yp s₀ - dp s₀).isLt
  omega_using [hn]

theorem Pre.pm {s₀ : State} (hp : Pre s₀) : Pm s₀ :=
  ⟨⟨hR s₀, by simp [hp.rd], contains_offset (by decide) (by decide)⟩, by simp [hp.rd], by simp [hp.wr],
    hp.y_d⟩

/-- Block `i + j` is in the data. -/
theorem in_blk16 {s₀ : State} (hp : Pm s₀) {i j : Nat} (h : i + j < nb s₀) :
    InRegions (s₀.rd ++ s₀.wr) (blkAddr s₀ i + BitVec.ofNat 64 (16 * j)) 16 := by
  have := hp.nb_lt
  refine ⟨dR s₀, List.mem_append_left _ hp.d_in, ?_⟩
  rw [blkAddr, Offset.add_add, ← Nat.mul_add]
  exact contains_offset (by omega_using [h]) (by omega_using [h, this])

theorem add_ofNat_zero (p : Addr) : p + BitVec.ofNat 64 0 = p := BitVec.add_zero p

theorem shr3_toNat {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n >>> 3).toNat = n / 8 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]

theorem shr3_beq {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n >>> 3 == 0) = decide (n < 8) := by
  by_cases h : n < 8
  · have e : BitVec.ofNat 64 n >>> 3 = 0 :=
      BitVec.eq_of_toNat_eq (by rw [shr3_toNat hn]; show n / 8 = 0; omega_using [h])
    rw [e, decide_eq_true h]; rfl
  · have e : BitVec.ofNat 64 n >>> 3 ≠ 0 := fun e => by
      obtain h' := congrArg BitVec.toNat e
      rw [shr3_toNat hn] at h'
      have : n / 8 = 0 := h'
      omega_using [h, this]
    rw [beq_eq_false_iff_ne.mpr e, decide_eq_false h]

theorem shr_beq {n : Nat} (s : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> s == 0) = decide (n < 2 ^ s) := by
  obtain h : (BitVec.ofNat 64 n >>> s).toNat = n / 2 ^ s := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]
  by_cases hlt : n < 2 ^ s
  · have e : BitVec.ofNat 64 n >>> s = 0 :=
      BitVec.eq_of_toNat_eq (by rw [h]; exact Nat.div_eq_of_lt hlt)
    rw [e, decide_eq_true hlt]; rfl
  · have e : BitVec.ofNat 64 n >>> s ≠ 0 := fun e => by
      obtain h' := congrArg BitVec.toNat e
      rw [h] at h'
      have h0 : n / 2 ^ s = 0 := h'
      have := Nat.div_pos (Nat.le_of_not_lt hlt) (Nat.two_pow_pos s)
      omega_using [h0, this]
    rw [beq_eq_false_iff_ne.mpr e, decide_eq_false hlt]

theorem shr3_bne {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n >>> 3 != 0) = decide (8 ≤ n) := by
  rw [bne, shr3_beq hn]
  by_cases h : n < 8
  · rw [decide_eq_true h, decide_eq_false (by omega_using [h])]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega_using [h])]; rfl

theorem ofNat_beq {k : Nat} (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k == 0) = decide (k = 0) := by
  by_cases h : k = 0
  · subst h; rfl
  · have : BitVec.ofNat 64 k ≠ 0 := fun e => h (by
      have := congrArg BitVec.toNat e; rwa [toNat_ofNat_lt hk] at this)
    rw [beq_eq_false_iff_ne.mpr this]; simp only [h, decide_false]

theorem ofNat_bne {k : Nat} (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k != 0) = decide (k ≠ 0) := by
  rw [bne, ofNat_beq hk]
  by_cases h : k = 0
  · rw [decide_eq_true h, decide_eq_false (by omega_using [h])]; rfl
  · rw [decide_eq_false h, decide_eq_true h]; rfl

/-! ## The invariant -/

/-- What holds after `i` blocks, with the powers up to `K`. -/
structure Inv (s₀ : State) (K i : Nat) (s : State) : Prop where
  le : i ≤ nb s₀
  c : s.v C = ofVDwords poly poly
  t : ∀ k, 1 ≤ k → k ≤ K → x * φ (s.v (tReg k)) = φ (H₀ s₀) ^ k
  sw : ∀ k, 1 ≤ k → k ≤ K → s.v (sReg k) = ext8 (s.v (tReg k)) (s.v (tReg k))
  y : ρ (s.v Y) = φ (Ys s₀ i)
  x0 : s.gpr .x0 = hA s₀
  x1 : s.gpr .x1 = yp s₀
  x2 : s.gpr .x2 = blkAddr s₀ i
  x3 : s.gpr .x3 = BitVec.ofNat 64 (nb s₀ - i)
  x5 : s.gpr .x5 = s.gpr .x3 >>> 3
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

/-- Advancing over a prefix whose GHASH leaves the accumulator unchanged
preserves the group invariant without evaluating its products. -/
theorem advanceLeading {s₀ s : State} {K k : Nat} (hk : k ≤ nb s₀) (sz : 16 * k < 4096)
    (zero : Ys s₀ 0 = Ys s₀ k) (I : Inv s₀ K 0 s) :
    WP isa (.block (Impl.Gcm.AArch64.Pmull.advance k)) s (Inv s₀ K k) := by
  refine (advance_ok k sz s).mono ?_
  rintro t ⟨f2,f3,f5,reg,v,mem,rd,wr⟩
  refine ⟨hk,by rw [v,I.c],fun m lo hi => by rw [v,I.t m lo hi],
    fun m lo hi => by rw [v,I.sw m lo hi], by rw [v,I.y,zero],
    (reg .x0 (by decide) (by decide) (by decide)).trans I.x0,
    (reg .x1 (by decide) (by decide) (by decide)).trans I.x1,?_,?_,f5,
    mem.trans I.mem,rd.trans I.rd,wr.trans I.wr⟩
  · rw [f2,I.x2,blkAddr,blkAddr,Nat.mul_zero,add_ofNat_zero]
  · rw [f3,I.x3,Nat.sub_zero,Offset.ofNat_sub_ofNat hk]
/-- The invariant does not depend on `x6`. -/
theorem Inv.of_x6 {s₀ : State} {K i : Nat} {s s' : State} (hI : Inv s₀ K i s)
    (hg : ∀ r, r ≠ .x6 → s'.gpr r = s.gpr r) (hv : s'.v = s.v) (hm : s'.mem = s.mem)
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) : Inv s₀ K i s' where
  le := hI.le
  c := by rw [hv, hI.c]
  t k hk hkK := by rw [hv, hI.t k hk hkK]
  sw k hk hkK := by rw [hv, hI.sw k hk hkK]
  y := by rw [hv, hI.y]
  x0 := by rw [hg .x0 (by decide), hI.x0]
  x1 := by rw [hg .x1 (by decide), hI.x1]
  x2 := by rw [hg .x2 (by decide), hI.x2]
  x3 := by rw [hg .x3 (by decide), hI.x3]
  x5 := by rw [hg .x5 (by decide), hg .x3 (by decide), hI.x5]
  mem := by rw [hm, hI.mem]
  rd := by rw [hrd, hI.rd]
  wr := by rw [hwr, hI.wr]

/-! ## The powers -/

theorem nmem_pow {r a b : VReg} (h1 : r ∉ [LO, MID, HI, T]) (h2 : r ≠ a) (h3 : r ≠ b) :
    r ∉ [LO, MID, HI, T, a] ++ [b] := by
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or] at h1 ⊢
  exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2⟩, h3⟩

theorem tReg_ne {i j : Nat} (hi : 1 ≤ i) (hi' : i ≤ 8) (hj : 1 ≤ j) (hj' : j ≤ 8) (h : i ≠ j) :
    tReg i ≠ tReg j := fun e => h (tReg_inj i (by omega_using [hi']) j (by omega_using [hj']) hi hj e)

theorem sReg_ne {i j : Nat} (hi : 1 ≤ i) (hi' : i ≤ 8) (hj : 1 ≤ j) (hj' : j ≤ 8) (h : i ≠ j) :
    sReg i ≠ sReg j := fun e => h (sReg_inj i (by omega_using [hi']) j (by omega_using [hj']) hi hj e)

/-- `H'ᴷ⁺¹ = mul(H'ⁱ, H'ʲ)`, from code `m` that computes the product into `sReg (K + 1)`. -/
theorem powWith_ok (m : List Instr) {s₀ : State} {K i j n : Nat} (hi : 1 ≤ i) (hiK : i ≤ K)
    (hj : 1 ≤ j) (hjK : j ≤ K) (hij : i + j = K + 1) (hK : K + 1 ≤ 8) {s : State} (hI : Inv s₀ K n s)
    (hm : WP isa (.block m) s fun s' =>
      ρ (s'.v (sReg (K + 1))) = x * ρ (s.v (sReg i)) * φ (s.v (tReg j)) ∧
        VOnly [LO, MID, HI, T, sReg (K + 1)] s s') :
    WP isa (.block (m ++ ([.vop (.ext (tReg (K + 1)) (sReg (K + 1)) (sReg (K + 1)) 8)] : List Instr)))
      s (Inv s₀ (K + 1) n) := by
  rw [WP.block_append_iff]
  refine WP.mono hm fun s₁ ⟨m₁, o₁⟩ => ?_
  refine WP.mono (swap_ok (tReg (K + 1)) (sReg (K + 1)) s₁) fun s' ⟨w, o₂⟩ => ?_
  obtain O := o₁.trans o₂
  obtain kv : ∀ r, r ∉ [LO, MID, HI, T] → r ≠ tReg (K + 1) → r ≠ sReg (K + 1) → s'.v r = s.v r :=
    fun r h1 h2 h3 => O.v r (nmem_pow h1 h3 h2)
  obtain ks : s'.v (sReg (K + 1)) = s₁.v (sReg (K + 1)) := o₂.v _ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun e => tReg_ne_sReg _ _ e.symm)
  obtain told : ∀ k, 1 ≤ k → k ≤ K → s'.v (tReg k) = s.v (tReg k) := fun k hk hkK =>
    kv _ (tReg_nmem' k) (tReg_ne hk (by omega_using [hK, hkK]) (by omega_using []) hK (by omega_using [hkK])) (tReg_ne_sReg _ _)
  obtain sold : ∀ k, 1 ≤ k → k ≤ K → s'.v (sReg k) = s.v (sReg k) := fun k hk hkK =>
    kv _ (sReg_nmem' k) (fun e => tReg_ne_sReg _ _ e.symm) (sReg_ne hk (by omega_using [hK, hkK]) (by omega_using []) hK (by omega_using [hkK]))
  refine ⟨hI.le, by rw [kv C (by decide) (ne_tReg _) (ne_sReg _), hI.c],
    fun k hk hkK => ?_, fun k hk hkK => ?_,
    by rw [kv Y (by decide) (ne_tReg _) (ne_sReg _), hI.y], by rw [O.gpr, hI.x0],
    by rw [O.gpr, hI.x1], by rw [O.gpr, hI.x2], by rw [O.gpr, hI.x3], by rw [O.gpr, hI.x5],
    by rw [O.mem, hI.mem], by rw [O.rd, hI.rd], by rw [O.wr, hI.wr]⟩
  · rcases (by omega_using [hkK] : k = K + 1 ∨ k ≤ K) with rfl | hkK'
    · rw [w, φ_ext8_self, m₁, hI.sw i hi hiK, ρ_ext8_self, ← hij, pow_add, ← hI.t i hi hiK,
        ← hI.t j hj hjK]
      ring
    · rw [told k hk hkK', hI.t k hk hkK']
  · rcases (by omega_using [hkK] : k = K + 1 ∨ k ≤ K) with rfl | hkK'
    · rw [ks, w, ext8_ext8]
    · rw [told k hk hkK', sold k hk hkK', hI.sw k hk hkK']

/-- The square `sqr` computes is the product `mulV` would: its middle products cancel. -/
theorem sqr_mulV (a t : BitVec 128) (h : a = ext8 t t) :
    reduce ⟨polyMul (vdword a 1) (vdword a 1), 0, polyMul (vdword a 0) (vdword a 0)⟩ = mulV a t := by
  obtain hm : polyMul (vdword a 0) (vdword t 0) ^^^ polyMul (vdword a 1) (vdword t 1) = 0 := by
    rw [h, vdword_ext8_0, vdword_ext8_1, polyMul_comm (vdword t 0), BitVec.xor_self]; rfl
  obtain zx : ∀ x : BitVec 128, 0 ^^^ x = x := fun x => by simp
  rw [mulV, ← h]
  simp only [Prod.acc, Prod.zero, zx, hm]

/-- `H'ᴷ⁺¹ = mul(H'ⁱ, H'ʲ)`, by `powS`. -/
theorem powS_ok {s₀ : State} {K i j n : Nat} (hi : 1 ≤ i) (hiK : i ≤ K) (hj : 1 ≤ j) (hjK : j ≤ K)
    (hij : i + j = K + 1) (hK : K + 1 ≤ 8) {s : State} (hI : Inv s₀ K n s) :
    WP isa (.block (Impl.Gcm.AArch64.Pmull.powS (K + 1) i j)) s (Inv s₀ (K + 1) n) := by
  rw [Impl.Gcm.AArch64.Pmull.powS]
  refine powWith_ok _ hi hiK hj hjK hij hK hI ?_
  split
  · next he =>
    subst he
    refine WP.mono (sqr_ok (sReg (K + 1)) (sReg i) s (sReg_free _) hI.c) fun _ ⟨h, o⟩ => ⟨?_, o⟩
    rw [h, sqr_mulV _ _ (hI.sw i hi hiK), mulV, ρ_reduce, Prod.val_acc, Prod.val_zero, zero_add]
  · refine WP.mono (mulD_ok (sReg (K + 1)) (sReg i) (sReg j) (tReg j) s (sReg_free _) (sReg_free _)
      (tReg_free _) (hI.sw j hj hjK) hI.c) fun _ ⟨h, o⟩ => ⟨?_, o⟩
    rw [h, mulV, ρ_reduce, Prod.val_acc, Prod.val_zero, zero_add]

theorem powersS_ok {s₀ : State} {n : Nat} {s : State} (hI : Inv s₀ 1 n s) :
    WP isa (.block Impl.Gcm.AArch64.Pmull.powersS) s (Inv s₀ 8 n) := by
  simp only [Impl.Gcm.AArch64.Pmull.powersS, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (powS_ok (K := 1) (i := 1) (j := 1) le_rfl le_rfl le_rfl le_rfl rfl (by decide) hI)
    fun s₂ h₂ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (powS_ok (K := 2) (i := 2) (j := 1) (by decide) le_rfl le_rfl (by decide) rfl
    (by decide) h₂) fun s₃ h₃ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (powS_ok (K := 3) (i := 2) (j := 2) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) h₃) fun s₄ h₄ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (powS_ok (K := 4) (i := 3) (j := 2) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) h₄) fun s₅ h₅ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (powS_ok (K := 5) (i := 3) (j := 3) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) h₅) fun s₆ h₆ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (powS_ok (K := 6) (i := 4) (j := 3) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) h₆) fun s₇ h₇ => ?_
  exact powS_ok (K := 7) (i := 4) (j := 4) (by decide) (by decide) (by decide) (by decide) rfl
    (by decide) h₇

/-! ## The blocks -/

/-- After `j` blocks of `k` from the second on, from `sB`: with the first
block's product, which is added last, the product is `Y` after `j + 1` blocks
times `Hᵏ⁻¹⁻ʲ`. -/
def BI (s₀ sB : State) (k i j : Nat) (s : State) : Prop :=
  (prod s).val + (φ (Ys s₀ i) + φ (blockAt s₀.mem (blkAddr s₀ i))) * φ (H₀ s₀) ^ k =
      φ (Ys s₀ (i + 1 + j)) * φ (H₀ s₀) ^ (k - 1 - j) ∧
    VOnly [LO, MID, HI, A, T] sB s

theorem blk_ok {s₀ : State} (hp : Pm s₀) {K k i j : Nat} (hkK : k ≤ K) (hK : K ≤ 8)
    (hj : j + 1 < k) (hi : i + k ≤ nb s₀) {sB s : State} (hI : Inv s₀ K i sB)
    (hB : BI s₀ sB k i j s) :
    WP isa (.block (Impl.Gcm.AArch64.Pmull.blk k j)) s (BI s₀ sB k i (j + 1)) := by
  obtain ⟨hv, o⟩ := hB
  rw [Impl.Gcm.AArch64.Pmull.blk, WP.block_append_iff]
  refine WP.mono (ldrev_ok A .x2 (16 * (j + 1)) s (Nat.mul_mod_right 16 _) (by omega_using [hkK, hK, hj])
    (by rw [o.rd, o.wr, o.gpr, hI.rd, hI.wr, hI.x2]; exact in_blk16 hp (by omega_using [hj, hi])))
    fun s₁ ⟨l₁, o₁⟩ => ?_
  refine WP.mono (acc_ok A (sReg (k - 1 - j)) (tReg (k - 1 - j)) s₁ free_A (sReg_free _)
    (tReg_free _)) fun s₂ ⟨p₂, o₂⟩ => ⟨?_, (o.trans (o₁.trans o₂)).weaken⟩
  obtain o₀₁ := o.trans o₁
  obtain hs : s₁.v (sReg (k - 1 - j)) = ext8 (s₁.v (tReg (k - 1 - j))) (s₁.v (tReg (k - 1 - j))) := by
    rw [o₀₁.v _ (sReg_nmem' _), o₀₁.v _ (tReg_nmem' _), hI.sw _ (by omega_using [hj]) (by omega_using [hkK])]
  obtain ht : x * φ (s₁.v (tReg (k - 1 - j))) = φ (H₀ s₀) ^ (k - 1 - j) := by
    rw [o₀₁.v _ (tReg_nmem' _), hI.t _ (by omega_using [hj]) (by omega_using [hkK])]
  obtain ha : blockAt s.mem (s.gpr .x2 + BitVec.ofNat 64 (16 * (j + 1))) =
      blockAt s₀.mem (blkAddr s₀ (i + 1 + j)) := by
    rw [o.mem, o.gpr, hI.mem, hI.x2, blkAddr, blkAddr, Offset.add_add, ← Nat.mul_add,
      show i + (j + 1) = i + 1 + j by omega_using []]
  obtain e : φ (H₀ s₀) ^ (k - 1 - j) = φ (H₀ s₀) ^ (k - 1 - (j + 1)) * φ (H₀ s₀) := by
    rw [← pow_succ]; exact congrArg _ (by omega_using [hj])
  rw [p₂, hs, Prod.val_acc, o₁.prod (by decide) (by decide) (by decide), l₁, ha,
    show i + 1 + (j + 1) = (i + 1 + j) + 1 by omega_using [], φ_Ys_succ]
  linear_combination hv + (φ (Ys s₀ (i + 1 + j)) + φ (blockAt s₀.mem (blkAddr s₀ (i + 1 + j)))) * e +
    φ (blockAt s₀.mem (blkAddr s₀ (i + 1 + j))) * ht

theorem body_ok {s₀ : State} (hp : Pm s₀) {K k i : Nat} (hk : 1 ≤ k) (hkK : k ≤ K) (hK : K ≤ 8)
    (hi : i + k ≤ nb s₀) {s : State} (hI : Inv s₀ K i s) :
    WP isa (.block (Impl.Gcm.AArch64.Pmull.body k)) s (Inv s₀ K (i + k)) := by
  have hn := hp.nb_lt
  simp only [Impl.Gcm.AArch64.Pmull.body, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (zero_ok s) fun s₁ ⟨p₁, o₁⟩ => ?_
  obtain b₀ : BI s₀ s k i 0 s₁ := by
    refine ⟨?_, o₁.weaken⟩
    obtain e : φ (H₀ s₀) ^ k = φ (H₀ s₀) ^ (k - 1 - 0) * φ (H₀ s₀) := by
      rw [← pow_succ]; exact congrArg _ (by omega_using [hk])
    rw [p₁, Prod.val_zero, zero_add, Nat.add_zero, φ_Ys_succ]
    linear_combination (φ (Ys s₀ i) + φ (blockAt s₀.mem (blkAddr s₀ i))) * e
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (N := k - 1) (BI s₀ s k i)
    (fun j s' hj hB => blk_ok hp hkK hK (by omega_using [hj]) hi hI hB) (k - 1) (Nat.le_refl _) s₁ b₀)
    fun s₂ ⟨p₂, o₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (ldrev_ok A .x2 (16 * 0) s₂ rfl (by decide)
    (by rw [o₂.rd, o₂.wr, o₂.gpr, hI.rd, hI.wr, hI.x2]; exact in_blk16 hp (by omega_using [hk, hi])))
    fun s₃ ⟨l₃, o₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (eor_ok A A Y s₃) fun s₄ ⟨e₄, o₄⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (acc_ok A (sReg k) (tReg k) s₄ free_A (sReg_free _) (tReg_free _))
    fun s₅ ⟨p₅, o₅⟩ => ?_
  obtain o₂₄ := o₂.trans (o₃.trans o₄)
  obtain hv : (prod s₅).val = φ (Ys s₀ (i + k)) := by
    obtain hs : s₄.v (sReg k) = ext8 (s₄.v (tReg k)) (s₄.v (tReg k)) := by
      rw [o₂₄.v _ (sReg_nmem' _), o₂₄.v _ (tReg_nmem' _), hI.sw _ hk hkK]
    obtain ht : x * φ (s₄.v (tReg k)) = φ (H₀ s₀) ^ k := by
      rw [o₂₄.v _ (tReg_nmem' _), hI.t _ hk hkK]
    obtain hy : ρ (s₃.v Y) = φ (Ys s₀ i) := by
      rw [(o₂.trans o₃).v Y (by decide), hI.y]
    obtain ha : blockAt s₂.mem (s₂.gpr .x2 + BitVec.ofNat 64 (16 * 0)) =
        blockAt s₀.mem (blkAddr s₀ i) := by
      rw [o₂.mem, o₂.gpr, hI.mem, hI.x2, Nat.mul_zero, add_ofNat_zero]
    rw [p₅, hs, Prod.val_acc, (o₃.trans o₄).prod (by decide) (by decide) (by decide), e₄, ρ_xor,
      l₃, hy, ha]
    have e := p₂
    rw [show i + 1 + (k - 1) = i + k by omega_using [hk], show k - 1 - (k - 1) = 0 by omega_using [], pow_zero,
      mul_one] at e
    linear_combination e + (φ (blockAt s₀.mem (blkAddr s₀ i)) + φ (Ys s₀ i)) * ht
  rw [WP.block_append_iff]
  refine WP.mono (reduce_ok Y s₅ (by rw [(o₂₄.trans o₅).v C (by decide), hI.c]))
    fun s₆ ⟨r₆, o₆⟩ => ?_
  refine WP.mono (advance_ok k (by omega_using [hkK, hK]) s₆)
    fun s' ⟨f2, f3, f5, fg, fv, fm, frd, fwr⟩ => ?_
  obtain O : VOnly [LO, MID, HI, A, T, Y] s s₆ :=
    (o₂.trans ((o₃.trans (o₄.trans o₅)).trans o₆)).weaken
  obtain kv : ∀ r, r ∉ [LO, MID, HI, A, T, Y] → s'.v r = s.v r := fun r h => by rw [fv, O.v r h]
  obtain kg : ∀ r, r ≠ .x2 → r ≠ .x3 → r ≠ .x5 → s'.gpr r = s.gpr r := fun r h2 h3 h5 => by
    rw [fg r h2 h3 h5, O.gpr]
  refine ⟨by omega_using [hi], by rw [kv C (by decide), hI.c],
    fun m hm hmK => by rw [kv _ (tReg_nmem' _), hI.t m hm hmK],
    fun m hm hmK => by rw [kv _ (sReg_nmem' _), kv _ (tReg_nmem' _), hI.sw m hm hmK], ?_,
    by rw [kg .x0 (by decide) (by decide) (by decide), hI.x0],
    by rw [kg .x1 (by decide) (by decide) (by decide), hI.x1], ?_, ?_, f5,
    by rw [fm, O.mem, hI.mem], by rw [frd, O.rd, hI.rd], by rw [fwr, O.wr, hI.wr]⟩
  · rw [fv, r₆, ρ_reduce, hv]
  · rw [f2, O.gpr, hI.x2, blkAddr, blkAddr, Offset.add_add, ← Nat.mul_add]
  · rw [f3, O.gpr, hI.x3, Offset.ofNat_sub_ofNat (by omega_using [hi]), Nat.sub_sub]

/-! ## The prologue and the epilogue -/

/-- `prologue`, with `H'` by `twist`. -/
theorem prologueT_ok {s₀ : State} (hp : Pm s₀) :
    WP isa (.block Impl.Gcm.AArch64.Pmull.prologueT) s₀ (Inv s₀ 1 0) := by
  simp only [Impl.Gcm.AArch64.Pmull.prologueT, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (ldrev_ok A .x0 0 s₀ rfl (by decide)
    hp.h_in) fun s₁ ⟨l₁, o₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (constC_ok s₁) fun s₂ ⟨c₂, kv₂, kg₂, m₂, rd₂, wr₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (twist_ok (sReg 1) s₂ c₂) fun s₃ ⟨m₃, o₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (swap_ok (tReg 1) (sReg 1) s₃) fun s₄ ⟨w₄, o₄⟩ => ?_
  obtain g₄ : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s₄.gpr r = s₀.gpr r := fun r h5 h6 h7 => by
    rw [o₄.gpr, o₃.gpr, kg₂ r h5, o₁.gpr]
  obtain mem₄ : s₄.mem = s₀.mem := by rw [o₄.mem, o₃.mem, m₂, o₁.mem]
  rw [WP.block_append_iff]
  refine WP.mono (ldrev_ok Y .x1 0 s₄ rfl (by decide)
    (by rw [o₄.rd, o₄.wr, o₃.rd, o₃.wr, rd₂, wr₂, o₁.rd, o₁.wr,
      g₄ .x1 (by decide) (by decide) (by decide)]
        exact ⟨yR s₀, List.mem_append_right _ hp.y_in, contains_offset (by decide) (by decide)⟩))
    fun s₅ ⟨l₅, o₅⟩ => ?_
  refine WP.mono (lsr_ok .x5 .x3 3 (by decide) s₅) fun s' ⟨f5, fg, fv, fm, frd, fwr⟩ => ?_
  obtain g : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s'.gpr r = s₀.gpr r := fun r h5 h6 h7 => by
    rw [fg r h5, o₅.gpr, g₄ r h5 h6 h7]
  obtain O : VOnly ([tReg 1] ++ [Y]) s₃ s₅ := o₄.trans o₅
  obtain t₁ : s'.v (tReg 1) = ext8 (s₃.v (sReg 1)) (s₃.v (sReg 1)) := by
    rw [fv, o₅.v _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact (ne_tReg (r := Y) 1).symm), w₄]
  obtain s₁' : s'.v (sReg 1) = s₃.v (sReg 1) := by
    rw [fv, O.v _ (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun e => tReg_ne_sReg _ _ e.symm, (ne_sReg (r := Y) 1).symm⟩)]
  obtain hA₂ : s₂.v A = s₁.v A := kv₂ A (by decide)
  refine ⟨Nat.zero_le _, ?_, fun k hk hk1 => ?_, fun k hk hk1 => ?_, ?_,
    by rw [g .x0 (by decide) (by decide) (by decide)],
    by rw [g .x1 (by decide) (by decide) (by decide)],
    by rw [g .x2 (by decide) (by decide) (by decide)]; simp [blkAddr],
    by rw [g .x3 (by decide) (by decide) (by decide)]; simp [nb],
    by rw [f5, fg .x3 (by decide)], by rw [fm, o₅.mem, mem₄],
    by rw [frd, o₅.rd, o₄.rd, o₃.rd, rd₂, o₁.rd], by rw [fwr, o₅.wr, o₄.wr, o₃.wr, wr₂, o₁.wr]⟩
  · have h : C ∉ [LO, MID, HI, T, sReg 1] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨by decide, by decide, by decide, by decide, ne_sReg 1⟩
    obtain h' : C ∉ [tReg 1] ++ [Y] := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨ne_tReg 1, by decide⟩
    rw [fv, O.v C h', o₃.v C h, c₂]
  · obtain rfl : k = 1 := by omega_using [hk, hk1]
    rw [t₁, φ_ext8_self, m₃, twistV_ρ, hA₂, l₁, add_ofNat_zero, pow_one]
  · obtain rfl : k = 1 := by omega_using [hk, hk1]
    rw [t₁, s₁', ext8_ext8]
  · rw [fv, l₅, mem₄, g₄ .x1 (by decide) (by decide) (by decide), add_ofNat_zero]
    exact congrArg φ (ghashFrom_blocksAt_zero _ _ _ _).symm

theorem epilogue_ok {s₀ : State} (hp : Pm s₀) {K : Nat} {s : State} (hI : Inv s₀ K (nb s₀) s) :
    WP isa (.block Impl.Gcm.AArch64.Pmull.epilogue) s fun s' => Proof.Gcm.ghashAArch64.post s₀ s' := by
  obtain hout : InRegions s.wr (s.gpr .x1 + BitVec.ofNat 64 0) 16 := by
    rw [hI.wr, hI.x1]
    exact ⟨yR s₀, hp.y_in, contains_offset (by decide) (by decide)⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_rev64b Y Y s, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, exec_strq (s := s.setV Y _) (by decide) (by decide) hout,
    WP.block_nil ?_⟩
  show blockAt ((s.setV Y _).mem.write ((s.setV Y _).gpr .x1 + BitVec.ofNat 64 0) 16
    ((s.setV Y _).v Y)) (yp s₀) = Ys s₀ (nb s₀)
  apply φ_inj
  simp only [mem_setV, gpr_setV, v_setV, ↓reduceIte, hI.x1, add_ofNat_zero, φ_store, hI.y]

/-! ## The whole function -/

theorem WP.seq_assoc {a b c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa (.seq a b) s fun s' => WP isa c s' Q) : WP isa (.seq a (.seq b c)) s Q := by
  rw [WP.seq_iff] at h
  exact WP.seq (WP.mono h fun _ h' => WP.seq h')

/-- The remaining blocks, one at a time. -/
theorem ones_ok {s₀ : State} (hp : Pm s₀) {K i : Nat} (hK1 : 1 ≤ K) (hK8 : K ≤ 8) {s : State}
    (hI : Inv s₀ K i s) :
    WP isa (.ite (.zero .x .x3) (.block [])
      (.loop (.block (Impl.Gcm.AArch64.Pmull.body 1)) (.nonzero .x .x3))) s (Inv s₀ K (nb s₀)) := by
  have hn := hp.nb_lt
  obtain hev : eval (.zero .x .x3) s = some (decide (nb s₀ - i = 0)) := by
    simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, hI.x3,
      ofNat_beq (show nb s₀ - i < 2 ^ 64 by omega_using [hn])]
  refine WP.ite _ hev (fun h => ?_) (fun h => ?_)
  · have : i = nb s₀ := by have := hI.le; simp only [decide_eq_true_eq] at h; omega_using [this, h]
    exact WP.block_nil (this ▸ hI)
  · let Inv1 : Nat → State → Prop := fun m s => ∃ i, m = nb s₀ - i ∧ i < nb s₀ ∧ Inv s₀ K i s
    obtain hstep : ∀ m s, Inv1 m s → WP isa (.block (Impl.Gcm.AArch64.Pmull.body 1)) s (fun s' =>
        (eval (.nonzero .x .x3) s' = some false ∧ Inv s₀ K (nb s₀) s') ∨
        (eval (.nonzero .x .x3) s' = some true ∧ ∃ m' < m, Inv1 m' s')) := by
      rintro m s ⟨i, rfl, hi, hI⟩
      refine WP.mono (body_ok hp le_rfl hK1 hK8 (by omega_using [hi]) hI) fun s' hI' => ?_
      obtain hev : eval (.nonzero .x .x3) s' = some (decide (nb s₀ - (i + 1) ≠ 0)) := by
        simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, hI'.x3,
          ofNat_bne (show nb s₀ - (i + 1) < 2 ^ 64 by omega_using [hn])]
      by_cases hlast : nb s₀ - (i + 1) = 0
      · have : i + 1 = nb s₀ := by omega_using [hi, hlast]
        exact .inl ⟨by rw [hev, decide_eq_false (Classical.not_not.mpr hlast)], this ▸ hI'⟩
      · exact .inr ⟨by rw [hev, decide_eq_true hlast], nb s₀ - (i + 1), by omega_using [hi], i + 1, rfl,
          by omega_using [hlast], hI'⟩
    obtain hlt : i < nb s₀ := by have := hI.le; simp only [decide_eq_false_iff_not] at h; omega_using [h]
    exact WP.loop (M := isa) Inv1 hstep (nb s₀ - i) s ⟨i, rfl, hlt, hI⟩

/-- `k` blocks if bit `sh` of the remaining count (less than `2 ^ (sh + 1)`) is
set, with `k = 2 ^ sh`. -/
theorem bit_ok {s₀ : State} (hp : Pm s₀) {i : Nat} (sh k : Nat) (hk : k = 2 ^ sh) (hk1 : 1 ≤ k)
    (hk8 : k ≤ 8) (hsh : sh < 64) (hi : nb s₀ - i < 2 * k) {s : State} (hI : Inv s₀ 8 i s) :
    WP isa (.seq (.block [.lsr .x .x6 .x3 sh])
      (.ite (.zero .x .x6) (.block []) (.block (Impl.Gcm.AArch64.Pmull.body k)))) s
      (fun s' => ∃ i', nb s₀ - i' < k ∧ Inv s₀ 8 i' s') := by
  have hn := hp.nb_lt
  refine WP.seq (WP.mono (lsr_ok .x6 .x3 sh hsh s) fun s₁ ⟨f6, fg, fv, fm, frd, fwr⟩ => ?_)
  obtain hI₁ := hI.of_x6 fg fv fm frd fwr
  obtain hev : eval (.zero .x .x6) s₁ = some (decide (nb s₀ - i < k)) := by
    simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, f6, hI.x3,
      shr_beq sh (show nb s₀ - i < 2 ^ 64 by omega_using [hn]), hk]
  refine WP.ite _ hev (fun h => WP.block_nil ⟨i, by simpa using h, hI₁⟩) (fun h => ?_)
  simp only [decide_eq_false_iff_not, Nat.not_lt] at h
  exact WP.mono (body_ok hp hk1 hk8 le_rfl (by omega_using [hk1, h]) hI₁) fun s' h' => ⟨i + k, by omega_using [hi], h'⟩

/-- The last `n mod 8` blocks, once the powers are computed. -/
theorem tail_ok {s₀ : State} (hp : Pm s₀) {i : Nat} (hi : nb s₀ - i < 8) {s : State}
    (hI : Inv s₀ 8 i s) :
    WP isa Impl.Gcm.AArch64.Pmull.tail s (Inv s₀ 8 (nb s₀)) := by
  have hn := hp.nb_lt
  unfold Impl.Gcm.AArch64.Pmull.tail
  refine WP.seq_assoc (WP.mono (bit_ok hp 2 4 rfl (by decide) (by decide) (by decide) (by omega_using [hi]) hI)
    fun s₁ ⟨i₁, hi₁, hI₁⟩ => ?_)
  refine WP.seq_assoc (WP.mono (bit_ok hp 1 2 rfl (by decide) (by decide) (by decide) (by omega_using [hi₁])
    hI₁) fun s₂ ⟨i₂, hi₂, hI₂⟩ => ?_)
  obtain hev : eval (.zero .x .x3) s₂ = some (decide (nb s₀ - i₂ = 0)) := by
    simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, hI₂.x3,
      ofNat_beq (show nb s₀ - i₂ < 2 ^ 64 by omega_using [hn])]
  refine WP.ite _ hev (fun h => ?_) (fun h => ?_)
  · have : i₂ = nb s₀ := by have := hI₂.le; simp only [decide_eq_true_eq] at h; omega_using [this, h]
    exact WP.block_nil (this ▸ hI₂)
  · simp only [decide_eq_false_iff_not] at h
    have : i₂ + 1 = nb s₀ := by omega_using [hi₂, h]
    exact this ▸ body_ok hp le_rfl (by decide) le_rfl (by omega_using [h]) hI₂

/-- GHASH from a prologue that sets up `H'` and powers that set up `H'²` to
`H'⁸` (`Inv`). -/
theorem loopsWith_ok {s₀ : State} (hp : Pm s₀) {pro pow : List Instr}
    (hpro : WP isa (.block pro) s₀ (Inv s₀ 1 0))
    (hpow : ∀ n s, Inv s₀ 1 n s → WP isa (.block pow) s (Inv s₀ 8 n)) :
    WP isa (Impl.Gcm.AArch64.Pmull.ghashWith pro pow) s₀ fun s' => Proof.Gcm.ghashAArch64.post s₀ s' := by
  have hn := hp.nb_lt
  refine WP.seq (WP.mono hpro fun s₁ hI₁ => ?_)
  refine WP.seq (WP.mono (Q := fun s => ∃ K, Inv s₀ K (nb s₀) s) ?_
    fun s₂ ⟨K, hI₂⟩ => epilogue_ok hp hI₂)
  obtain hev : eval (.zero .x .x5) s₁ = some (decide (nb s₀ < 8)) := by
    simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, hI₁.x5, hI₁.x3, Nat.sub_zero,
      shr3_beq (show nb s₀ < 2 ^ 64 by omega_using [hn])]
  refine WP.ite _ hev (fun _ => WP.mono (ones_ok hp le_rfl (by decide) hI₁) fun s h => ⟨1, h⟩)
    (fun h => ?_)
  simp only [decide_eq_false_iff_not, Nat.not_lt] at h
  refine WP.seq (WP.mono (hpow _ _ hI₁) fun s₃ hI₃ => ?_)
  refine WP.seq (WP.mono (Q := fun s => ∃ i, nb s₀ - i < 8 ∧ Inv s₀ 8 i s) ?_
    fun s₄ ⟨i, hi, hI₄⟩ => WP.mono (tail_ok hp hi hI₄) fun s h => ⟨8, h⟩)
  let Inv8 : Nat → State → Prop := fun m s => ∃ i, m = nb s₀ - i ∧ i + 8 ≤ nb s₀ ∧ Inv s₀ 8 i s
  obtain hstep : ∀ m s, Inv8 m s → WP isa (.block (Impl.Gcm.AArch64.Pmull.body 8)) s (fun s' =>
      (eval (.nonzero .x .x5) s' = some false ∧ ∃ i, nb s₀ - i < 8 ∧ Inv s₀ 8 i s') ∨
      (eval (.nonzero .x .x5) s' = some true ∧ ∃ m' < m, Inv8 m' s')) := by
    rintro m s ⟨i, rfl, hi, hI⟩
    refine WP.mono (body_ok hp (by decide) le_rfl le_rfl hi hI) fun s' hI' => ?_
    obtain hev : eval (.nonzero .x .x5) s' = some (decide (8 ≤ nb s₀ - (i + 8))) := by
      simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, hI'.x5, hI'.x3,
        shr3_bne (show nb s₀ - (i + 8) < 2 ^ 64 by omega_using [hn])]
    by_cases h8 : 8 ≤ nb s₀ - (i + 8)
    · exact .inr ⟨by rw [hev, decide_eq_true h8], nb s₀ - (i + 8), by omega_using [hi], i + 8, rfl,
        by omega_using [h8], hI'⟩
    · exact .inl ⟨by rw [hev, decide_eq_false h8], i + 8, by omega_using [h8], hI'⟩
  exact WP.loop (M := isa) Inv8 hstep (nb s₀) s₃ ⟨0, rfl, by omega_using [h], hI₃⟩

theorem loops_ok {s₀ : State} (hp : Pm s₀) :
    WP isa Impl.Gcm.AArch64.Pmull.ghash s₀ fun s' => Proof.Gcm.ghashAArch64.post s₀ s' :=
  loopsWith_ok hp (prologueT_ok hp) fun _ _ h => powersS_ok h

/-- Whether a register is not one of `preserved`, as one `match`: the
kernel evaluates `(dsts i).all notPres` on every instruction several times
faster than `preserved.all fun r => !clobbers i r`. -/
private def notPres : Reg → Bool
  | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 | .x28 | .x30 => false
  | _ => true

private theorem keeps_pres {c : Prog isa} (h : c.allInstrs (fun i => (dsts i).all notPres) = true) :
    c.allInstrs (fun i => preserved.all fun r => !clobbers i r) = true := by
  rw [Code.allInstrs_eq] at h ⊢
  refine List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun r hr => ?_
  obtain hn : notPres r = false := by revert r; decide
  simp only [clobbers_eq_false_of_all (List.all_eq_true.mp h i hi) hn, Bool.not_false]

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa Impl.Gcm.AArch64.Pmull.ghash s₀ fun s' =>
      (∀ r ∈ preserved, s'.gpr r = s₀.gpr r) ∧ Proof.Gcm.ghashAArch64.post s₀ s' :=
  WP.mono (WP.gprs (rs := preserved) (loops_ok (Pre.pm hp)) (keeps_pres (by decide +kernel))
    (by decide +kernel))
    fun _ ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩

theorem ghash_correct (s : State) (hs : Proof.Gcm.ghashAArch64.pre s) :
    ∃ t s', Exec isa Impl.Gcm.AArch64.Pmull.ghash s t s' ∧ abiPreserved s s' ∧
      Proof.Gcm.ghashAArch64.post s s' := by
  obtain ⟨t, s', he, h₁, h₂⟩ := correct (pre_of s hs)
  exact ⟨t, s', he, ⟨h₁, Exec.sp he, Exec.preservedV he (by lit_decide)⟩, h₂⟩

theorem ghash_ct : ConstantTime isa Proof.Gcm.ghashAArch64.pre Proof.Gcm.ghashAArch64.pub
    Impl.Gcm.AArch64.Pmull.ghash := by
  refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4]) ?_
    (by taint_decide)
  intro s₁ s₂ _ _ ⟨h1, h2, h3, h4, h5, hsp⟩
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [VG.AArch64.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-! ## With the prepared powers

`vg_ghash_prepared_aes` loads `H'ᵏ = pp H k` from the context
(`Impl.Gcm.AArch64.Pmull.powOff`), where `x · pp H k = Hᵏ`
(`x_φ_preparedPower_hpow`), instead of computing it; the loops are
`ghash`'s (`loopsWith_ok`). -/

theorem pm_of_prepared {s₀ : State} (h : Proof.Gcm.ghashPreparedAArch64.pre s₀) : Pm s₀ := by
  obtain ⟨hrd, hwr, -, -, hyd, -, -, -⟩ := h
  exact ⟨⟨⟨hA s₀, 144⟩, by simp [hrd], contains_offset (by decide) (by decide)⟩, by simp [hrd],
    by simp [hwr], hyd⟩

theorem sub240_add (a : Addr) {d : Nat} (hd : 240 ≤ d) :
    a - 240 + BitVec.ofNat 64 d = a + BitVec.ofNat 64 (d - 240) := by
  obtain e : BitVec.ofNat 64 d = BitVec.ofNat 64 240 + BitVec.ofNat 64 (d - 240) := by
    rw [BitVec.ofNat_add_ofNat, Nat.add_sub_cancel' hd]
  rw [e, ← BitVec.add_assoc]
  exact congrArg (· + BitVec.ofNat 64 (d - 240)) (BitVec.sub_add_cancel a _)

/-- The power `H'ᵏ` at `h + powOff k`, as `tReg k` holds it. -/
theorem read_powOff {s₀ : State} (h : Proof.Gcm.ghashPreparedAArch64.pre s₀) {k : Nat} (hk1 : 1 ≤ k)
    (hk : k ≤ 8) :
    x * φ (s₀.mem.read (hA s₀ + BitVec.ofNat 64 (Impl.Gcm.AArch64.Pmull.powOff k)) 16) =
      φ (H₀ s₀) ^ k := by
  have hr := h.2.2.2.2.2.2.2
  obtain hH : Spec.Gcm.ctxH s₀.mem (hA s₀ - 240) = H₀ s₀ := by
    show blockAt s₀.mem (hA s₀ - 240 + 240) = _
    rw [BitVec.sub_add_cancel]
  obtain e : ∀ d, 240 ≤ d → s₀.mem.readW (hA s₀ - 240 + BitVec.ofNat 64 d) 128 =
      s₀.mem.read (hA s₀ + BitVec.ofNat 64 (d - 240)) 16 := fun d hd => by
    rw [sub240_add _ hd, Mem.readW]; rfl
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · obtain ⟨hv, -⟩ := hr (j - 1) (by omega_using [hk])
    rw [e _ (by omega_using []), show 256 + 32 * (j - 1) - 240 = Impl.Gcm.AArch64.Pmull.powOff (2 * j) by
      simp only [Impl.Gcm.AArch64.Pmull.powOff, Nat.mul_mod_right, ↓reduceIte]; omega_using [hk1]] at hv
    rw [hv, hH, show 2 * (j - 1) + 2 = 2 * j by omega_using [hk1], x_φ_preparedPower_hpow]
  · obtain ⟨-, hv⟩ := hr j (by omega_using [hk])
    rw [e _ (by omega_using []), show 272 + 32 * j - 240 = Impl.Gcm.AArch64.Pmull.powOff (2 * j + 1) by
      simp only [Impl.Gcm.AArch64.Pmull.powOff, show (2 * j + 1) % 2 = 1 by omega_using [], Nat.one_ne_zero,
        ↓reduceIte]; omega_using []] at hv
    rw [hv, hH, x_φ_preparedPower_hpow]

theorem loadPow_ok (k : Nat) (s : State) (hin : InRegions (s.rd ++ s.wr)
    (s.gpr .x0 + BitVec.ofNat 64 (Impl.Gcm.AArch64.Pmull.powOff k)) 16) (hk : k ≤ 48) :
    WP isa (.block (Impl.Gcm.AArch64.Pmull.loadPow k)) s fun s' =>
      s'.v (tReg k) = s.mem.read (s.gpr .x0 + BitVec.ofNat 64 (Impl.Gcm.AArch64.Pmull.powOff k)) 16 ∧
      s'.v (sReg k) = ext8 (s'.v (tReg k)) (s'.v (tReg k)) ∧ VOnly [tReg k, sReg k] s s' := by
  obtain ho : Impl.Gcm.AArch64.Pmull.powOff k % 16 = 0 := by
    unfold Impl.Gcm.AArch64.Pmull.powOff; split <;> omega_using []
  obtain ho' : Impl.Gcm.AArch64.Pmull.powOff k < 4096 * 16 := by
    unfold Impl.Gcm.AArch64.Pmull.powOff; split <;> omega_using [hk]
  refine WP.block_cons_iff.mpr ⟨_, exec_ldrq ho ho' hin, ?_⟩
  refine WP.mono (swap_ok (sReg k) (tReg k) _) fun s' ⟨w, o⟩ => ?_
  obtain ts : tReg k ∉ [sReg k] := by
    simp only [List.mem_singleton]; exact tReg_ne_sReg _ _
  refine ⟨by rw [o.v _ ts]; simp only [v_setV, ite_true], by rw [w, o.v _ ts], ⟨fun r hr => ?_, o.gpr, o.mem,
    o.rd, o.wr, o.sp⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  rw [o.v r (by simp only [List.mem_singleton]; exact hr.2)]
  simp only [v_setV, hr.1, ite_false]

theorem prologueP_ok {s₀ : State} (h : Proof.Gcm.ghashPreparedAArch64.pre s₀) :
    WP isa (.block Impl.Gcm.AArch64.Pmull.prologueP) s₀ (Inv s₀ 1 0) := by
  obtain hp := pm_of_prepared h
  have hrd := h.1
  simp only [Impl.Gcm.AArch64.Pmull.prologueP, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (loadPow_ok 1 s₀ ⟨⟨hA s₀, 144⟩, by simp [hrd], contains_offset (by decide) (by decide)⟩
    (by decide)) fun s₁ ⟨t₁, w₁, o₁⟩ => ?_
  rw [WP.block_append_iff]
  obtain hcb : WP isa (.block ([.movz .x .x5 0xc200 3, .vop (.dup .d2 C .x5)] : List Instr)) s₁ fun s₂ =>
      s₂.v C = ofVDwords poly poly ∧ (∀ r, r ≠ C → s₂.v r = s₁.v r) ∧
      (∀ r, r ≠ .x5 → s₂.gpr r = s₁.gpr r) ∧ s₂.mem = s₁.mem ∧ s₂.rd = s₁.rd ∧ s₂.wr = s₁.wr := by
    refine WP.of_runBlock ⟨_, by
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec_movz_x (show 16 * 3 < 64 by decide),
        exec_dup_d2]; rfl, ?_⟩
    refine ⟨by simp only [v_setV, ite_true, gpr_write_x]; decide, fun r hr => by simp only [v_setV, hr, ite_false,
      v_write], fun r hr => by simp only [gpr_setV, gpr_write_x, hr, ite_false], rfl, rfl, rfl⟩
  refine WP.mono hcb fun s₂ ⟨c₂, v₂, g₂, m₂, rd₂, wr₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (ldrev_ok Y .x1 0 s₂ rfl (by decide)
    (by rw [rd₂, wr₂, o₁.rd, o₁.wr, g₂ .x1 (by decide), o₁.gpr]
        exact ⟨yR s₀, List.mem_append_right _ hp.y_in, contains_offset (by decide) (by decide)⟩))
    fun s₃ ⟨l₃, o₃⟩ => ?_
  refine WP.mono (lsr_ok .x5 .x3 3 (by decide) s₃) fun s' ⟨f5, fg, fv, fm, frd, fwr⟩ => ?_
  obtain g : ∀ r, r ≠ .x5 → s'.gpr r = s₀.gpr r := fun r h5 => by
    rw [fg r h5, o₃.gpr, g₂ r h5, o₁.gpr]
  obtain mem₂ : s₂.mem = s₀.mem := by rw [m₂, o₁.mem]
  obtain t' : s'.v (tReg 1) = s₁.v (tReg 1) := by
    rw [fv, o₃.v _ (by simp only [List.mem_singleton]; exact (ne_tReg (r := Y) 1).symm),
      v₂ _ (ne_tReg (r := C) 1).symm]
  obtain s' : s'.v (sReg 1) = s₁.v (sReg 1) := by
    rw [fv, o₃.v _ (by simp only [List.mem_singleton]; exact (ne_sReg (r := Y) 1).symm),
      v₂ _ (ne_sReg (r := C) 1).symm]
  refine ⟨Nat.zero_le _, by rw [fv, o₃.v C (by decide), c₂], fun k hk hk1 => ?_, fun k hk hk1 => ?_, ?_,
    by rw [g .x0 (by decide)], by rw [g .x1 (by decide)],
    by rw [g .x2 (by decide)]; simp [blkAddr], by rw [g .x3 (by decide)]; simp [nb],
    by rw [f5, fg .x3 (by decide)], by rw [fm, o₃.mem, mem₂],
    by rw [frd, o₃.rd, rd₂, o₁.rd], by rw [fwr, o₃.wr, wr₂, o₁.wr]⟩
  · obtain rfl : k = 1 := by omega_using [hk, hk1]
    rw [t', t₁]
    exact read_powOff h (by decide) (by decide)
  · obtain rfl : k = 1 := by omega_using [hk, hk1]
    rw [t', s', w₁]
  · rw [fv, l₃, mem₂, g₂ .x1 (by decide), o₁.gpr, add_ofNat_zero]
    exact congrArg φ (ghashFrom_blocksAt_zero _ _ _ _).symm

/-- `H'ᴷ⁺¹` loaded. -/
theorem loadPowI_ok {s₀ : State} (h : Proof.Gcm.ghashPreparedAArch64.pre s₀) {K n : Nat} (hK : 1 ≤ K)
    (hK8 : K + 1 ≤ 8) {s : State} (hI : Inv s₀ K n s) :
    WP isa (.block (Impl.Gcm.AArch64.Pmull.loadPow (K + 1))) s (Inv s₀ (K + 1) n) := by
  obtain hin : InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 (Impl.Gcm.AArch64.Pmull.powOff (K + 1))) 16 := by
    rw [hI.rd, hI.wr, hI.x0]
    refine ⟨⟨hA s₀, 144⟩, by simp [h.1], contains_offset ?_ ?_⟩ <;>
      (unfold Impl.Gcm.AArch64.Pmull.powOff; split <;> omega_arith)
  refine WP.mono (loadPow_ok (K + 1) s hin (by omega_using [hK8])) fun s' ⟨t, w, o⟩ => ?_
  obtain kv : ∀ r, r ≠ tReg (K + 1) → r ≠ sReg (K + 1) → s'.v r = s.v r := fun r h1 h2 =>
    o.v r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h1, h2⟩)
  obtain told : ∀ k, 1 ≤ k → k ≤ K → s'.v (tReg k) = s.v (tReg k) := fun k hk hkK =>
    kv _ (tReg_ne hk (by omega_using [hK8, hkK]) (by omega_using []) hK8 (by omega_using [hkK])) (tReg_ne_sReg _ _)
  obtain sold : ∀ k, 1 ≤ k → k ≤ K → s'.v (sReg k) = s.v (sReg k) := fun k hk hkK =>
    kv _ (fun e => tReg_ne_sReg _ _ e.symm) (sReg_ne hk (by omega_using [hK8, hkK]) (by omega_using []) hK8 (by omega_using [hkK]))
  refine ⟨hI.le, by rw [kv C (ne_tReg _) (ne_sReg _), hI.c], fun k hk hkK => ?_, fun k hk hkK => ?_,
    by rw [kv Y (ne_tReg _) (ne_sReg _), hI.y], by rw [o.gpr, hI.x0],
    by rw [o.gpr, hI.x1], by rw [o.gpr, hI.x2], by rw [o.gpr, hI.x3], by rw [o.gpr, hI.x5],
    by rw [o.mem, hI.mem], by rw [o.rd, hI.rd], by rw [o.wr, hI.wr]⟩
  · rcases (by omega_using [hkK] : k = K + 1 ∨ k ≤ K) with rfl | hkK'
    · rw [t, hI.x0, hI.mem]; exact read_powOff h hk (by omega_using [hK8])
    · rw [told k hk hkK', hI.t k hk hkK']
  · rcases (by omega_using [hkK] : k = K + 1 ∨ k ≤ K) with rfl | hkK'
    · exact w
    · rw [told k hk hkK', sold k hk hkK', hI.sw k hk hkK']

theorem powersP_ok {s₀ : State} (h : Proof.Gcm.ghashPreparedAArch64.pre s₀) {n : Nat} {s : State}
    (hI : Inv s₀ 1 n s) : WP isa (.block Impl.Gcm.AArch64.Pmull.powersP) s (Inv s₀ 8 n) := by
  simp only [Impl.Gcm.AArch64.Pmull.powersP, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (loadPowI_ok h (K := 1) le_rfl (by decide) hI) fun s₂ h₂ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (loadPowI_ok h (K := 2) (by decide) (by decide) h₂) fun s₃ h₃ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (loadPowI_ok h (K := 3) (by decide) (by decide) h₃) fun s₄ h₄ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (loadPowI_ok h (K := 4) (by decide) (by decide) h₄) fun s₅ h₅ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (loadPowI_ok h (K := 5) (by decide) (by decide) h₅) fun s₆ h₆ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (loadPowI_ok h (K := 6) (by decide) (by decide) h₆) fun s₇ h₇ => ?_
  exact loadPowI_ok h (K := 7) (by decide) (by decide) h₇

theorem correctP {s₀ : State} (hs : Proof.Gcm.ghashPreparedAArch64.pre s₀) :
    WP isa Impl.Gcm.AArch64.Pmull.ghashP s₀ fun s' =>
      (∀ r ∈ preserved, s'.gpr r = s₀.gpr r) ∧ Proof.Gcm.ghashAArch64.post s₀ s' :=
  WP.mono (WP.gprs (rs := preserved)
    (loopsWith_ok (pm_of_prepared hs) (prologueP_ok hs) fun _ _ hI => powersP_ok hs hI)
    (keeps_pres (by decide +kernel)) (by decide +kernel)) fun _ ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩

theorem ghashP_correct (s : State) (hs : Proof.Gcm.ghashPreparedAArch64.pre s) :
    ∃ t s', Exec isa Impl.Gcm.AArch64.Pmull.ghashP s t s' ∧ abiPreserved s s' ∧
      Proof.Gcm.ghashPreparedAArch64.post s s' := by
  obtain ⟨t, s', he, h₁, h₂⟩ := correctP hs
  exact ⟨t, s', he, ⟨h₁, Exec.sp he, Exec.preservedV he (by lit_decide)⟩, h₂⟩

theorem ghashP_ct : ConstantTime isa Proof.Gcm.ghashPreparedAArch64.pre Proof.Gcm.ghashPreparedAArch64.pub
    Impl.Gcm.AArch64.Pmull.ghashP := by
  refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4]) ?_
    (by taint_decide)
  intro s₁ s₂ _ _ ⟨h1, h2, h3, h4, h5, hsp⟩
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [VG.AArch64.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

end VG.Proof.Gcm.AArch64.Pmull

/-!
# GHASH with PMULL and the powers in their own buffer

`ghashW_correct` and `ghashW_ct` prove `Impl.Gcm.AArch64.Pmull.ghashW`
(`vg_ghash_with_powers_aes`) against its AArch64 contract,
`Proof.Gcm.ghashWithAArch64`. It sets up all eight powers before the loops
(`Inv s₀ 8 0`, `loopsPart_ok`), loading them from `pw`, where
`x · H'ᵏ = Hᵏ` (`read_pwOff`).
-/

namespace VG.Proof.Gcm.AArch64.Pmull

open VG VG.AArch64 VG.Proof.Gcm VG.Proof.Gcm.Poly
open VG.Impl.Gcm.AArch64.Pmull (LO MID HI A T C Y tReg sReg poly pwOff)
open VG.Spec.Gcm (Block blockAt blocksAt ghashFrom mul)

/-! ## The loops, from all eight powers -/

/-- The loops of `ghashAll`, from all eight powers. -/
theorem loopsPart_ok {s₀ : State} (hp : Pm s₀) {s₁ : State} (hI₁ : Inv s₀ 8 0 s₁) :
    WP isa (.ite (.zero .x .x5) Impl.Gcm.AArch64.Pmull.tail
        (.seq (.loop (.block (Impl.Gcm.AArch64.Pmull.body 8)) (.nonzero .x .x5))
          Impl.Gcm.AArch64.Pmull.tail)) s₁ (Inv s₀ 8 (nb s₀)) := by
  have hn := hp.nb_lt
  obtain hev : eval (.zero .x .x5) s₁ = some (decide (nb s₀ < 8)) := by
    simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, hI₁.x5, hI₁.x3, Nat.sub_zero,
      shr3_beq (show nb s₀ < 2 ^ 64 by omega_using [hn])]
  refine WP.ite _ hev (fun h => tail_ok hp (by simpa using h) hI₁) (fun h => ?_)
  simp only [decide_eq_false_iff_not, Nat.not_lt] at h
  refine WP.seq (WP.mono (Q := fun s => ∃ i, nb s₀ - i < 8 ∧ Inv s₀ 8 i s) ?_
    fun s₄ ⟨i, hi, hI₄⟩ => tail_ok hp hi hI₄)
  let Inv8 : Nat → State → Prop := fun m s => ∃ i, m = nb s₀ - i ∧ i + 8 ≤ nb s₀ ∧ Inv s₀ 8 i s
  obtain hstep : ∀ m s, Inv8 m s → WP isa (.block (Impl.Gcm.AArch64.Pmull.body 8)) s (fun s' =>
      (eval (.nonzero .x .x5) s' = some false ∧ ∃ i, nb s₀ - i < 8 ∧ Inv s₀ 8 i s') ∨
      (eval (.nonzero .x .x5) s' = some true ∧ ∃ m' < m, Inv8 m' s')) := by
    rintro m s ⟨i, rfl, hi, hI⟩
    refine WP.mono (body_ok hp (by decide) le_rfl le_rfl hi hI) fun s' hI' => ?_
    obtain hev : eval (.nonzero .x .x5) s' = some (decide (8 ≤ nb s₀ - (i + 8))) := by
      simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, hI'.x5, hI'.x3,
        shr3_bne (show nb s₀ - (i + 8) < 2 ^ 64 by omega_using [hn])]
    by_cases h8 : 8 ≤ nb s₀ - (i + 8)
    · exact .inr ⟨by rw [hev, decide_eq_true h8], nb s₀ - (i + 8), by omega_using [hi], i + 8, rfl,
        by omega_using [h8], hI'⟩
    · exact .inl ⟨by rw [hev, decide_eq_false h8], i + 8, by omega_using [h8], hI'⟩
  exact WP.loop (M := isa) Inv8 hstep (nb s₀) s₁ ⟨0, rfl, by omega_using [h], hI₁⟩

/-- `ghashAll pro []`, from a prologue that sets up all eight powers. -/
theorem loopsAll_ok {s₀ : State} (hp : Pm s₀) {pro : List Instr}
    (hpro : WP isa (.block pro) s₀ (Inv s₀ 8 0)) :
    WP isa (Impl.Gcm.AArch64.Pmull.ghashAll pro []) s₀ fun s' =>
      Proof.Gcm.ghashAArch64.post s₀ s' := by
  refine WP.seq (WP.mono hpro fun s₁ hI₁ => ?_)
  refine WP.seq (WP.mono (loopsPart_ok hp hI₁) fun s₂ hI₂ => ?_)
  rw [List.append_nil]
  exact epilogue_ok hp hI₂

/-! ## Reading the powers -/

theorem pm_of_with {s₀ : State} (h : Proof.Gcm.ghashWithAArch64.pre s₀) : Pm s₀ := by
  obtain ⟨hrd, hwr, -, -, hyd, -⟩ := h
  exact ⟨⟨hR s₀, by simp [hrd], contains_offset (by decide) (by decide)⟩, by simp [hrd],
    by simp [hwr], hyd⟩

theorem pwOff_mod (k : Nat) : pwOff k % 16 = 0 := by
  unfold pwOff; split <;> omega_using []

/-- The power `H'ᵏ` at `pw + pwOff k`, as `tReg k` holds it. -/
theorem read_pwOff {s₀ : State} (hr : Proof.Gcm.Powers8Repr s₀.mem (s₀.gpr .x5) (H₀ s₀)) {k : Nat} (hk1 : 1 ≤ k)
    (hk : k ≤ 8) :
    x * φ (s₀.mem.read (s₀.gpr .x5 + BitVec.ofNat 64 (pwOff k)) 16) = φ (H₀ s₀) ^ k := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · obtain ⟨hv, -⟩ := hr (j - 1) (by omega_using [hk])
    obtain h1 : pwOff (2 * j) = 32 * (j - 1) := by
      simp only [pwOff, Nat.mul_mod_right, ↓reduceIte]; omega_using []
    obtain h2 : 2 * j = 2 * (j - 1) + 2 := by omega_using [hk1]
    obtain hv' : s₀.mem.read (s₀.gpr .x5 + BitVec.ofNat 64 (pwOff (2 * j))) 16 =
        Spec.Gcm.preparedPower (Spec.Gcm.hpow (H₀ s₀) (2 * j)) :=
      calc _ = s₀.mem.readW (s₀.gpr .x5 + BitVec.ofNat 64 (32 * (j - 1))) 128 := by
              rw [h1, Mem.readW]; rfl
        _ = _ := hv
        _ = _ := by rw [← h2]
    rw [hv', x_φ_preparedPower_hpow]
  · obtain ⟨-, hv⟩ := hr j (by omega_using [hk])
    obtain h1 : pwOff (2 * j + 1) = 16 + 32 * j := by
      simp only [pwOff, show (2 * j + 1) % 2 = 1 by omega_using [], Nat.one_ne_zero, ↓reduceIte]; omega_using []
    obtain hv' : s₀.mem.read (s₀.gpr .x5 + BitVec.ofNat 64 (pwOff (2 * j + 1))) 16 =
        Spec.Gcm.preparedPower (Spec.Gcm.hpow (H₀ s₀) (2 * j + 1)) :=
      calc _ = s₀.mem.readW (s₀.gpr .x5 + BitVec.ofNat 64 (16 + 32 * j)) 128 := by
              rw [h1, Mem.readW]; rfl
        _ = _ := hv
    rw [hv', x_φ_preparedPower_hpow]

theorem loadPw_ok (k : Nat) (s : State) (hin : InRegions (s.rd ++ s.wr)
    (s.gpr .x5 + BitVec.ofNat 64 (pwOff k)) 16) (hk : k ≤ 8) :
    WP isa (.block (Impl.Gcm.AArch64.Pmull.loadPw k)) s fun s' =>
      s'.v (tReg k) = s.mem.read (s.gpr .x5 + BitVec.ofNat 64 (pwOff k)) 16 ∧
      s'.v (sReg k) = ext8 (s'.v (tReg k)) (s'.v (tReg k)) ∧ VOnly [tReg k, sReg k] s s' := by
  obtain ho' : pwOff k < 4096 * 16 := by unfold pwOff; split <;> omega_using [hk]
  refine WP.block_cons_iff.mpr ⟨_, exec_ldrq (pwOff_mod k) ho' hin, ?_⟩
  refine WP.mono (swap_ok (sReg k) (tReg k) _) fun s' ⟨w, o⟩ => ?_
  obtain ts : tReg k ∉ [sReg k] := by
    simp only [List.mem_singleton]; exact tReg_ne_sReg _ _
  refine ⟨by rw [o.v _ ts]; simp only [v_setV, ite_true], by rw [w, o.v _ ts], ⟨fun r hr => ?_, o.gpr, o.mem,
    o.rd, o.wr, o.sp⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  rw [o.v r (by simp only [List.mem_singleton]; exact hr.2)]
  simp only [v_setV, hr.1, ite_false]

/-- The powers below `K` loaded, nothing else changed. -/
structure PW (s₀ : State) (K : Nat) (s : State) : Prop where
  t : ∀ k, 1 ≤ k → k ≤ K → x * φ (s.v (tReg k)) = φ (H₀ s₀) ^ k
  sw : ∀ k, 1 ≤ k → k ≤ K → s.v (sReg k) = ext8 (s.v (tReg k)) (s.v (tReg k))
  gpr : s.gpr = s₀.gpr
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

/-- `H'ᴷ⁺¹` loaded. -/
theorem loadPwI_ok {s₀ : State} (table : (⟨s₀.gpr .x5,128⟩ : Region) ∈ s₀.rd)
    (repr : Proof.Gcm.Powers8Repr s₀.mem (s₀.gpr .x5) (H₀ s₀)) {K : Nat} (hK8 : K + 1 ≤ 8)
    {s : State} (hP : PW s₀ K s) :
    WP isa (.block (Impl.Gcm.AArch64.Pmull.loadPw (K + 1))) s (PW s₀ (K + 1)) := by
  obtain hin : InRegions (s.rd ++ s.wr) (s.gpr .x5 + BitVec.ofNat 64 (pwOff (K + 1))) 16 := by
    rw [hP.rd, hP.wr, hP.gpr]
    refine ⟨⟨s₀.gpr .x5, 128⟩, List.mem_append_left _ table, contains_offset ?_ ?_⟩ <;>
      (unfold pwOff; split <;> omega_arith)
  refine WP.mono (loadPw_ok (K + 1) s hin hK8) fun s' ⟨t, w, o⟩ => ?_
  obtain kv : ∀ r, r ≠ tReg (K + 1) → r ≠ sReg (K + 1) → s'.v r = s.v r := fun r h1 h2 =>
    o.v r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h1, h2⟩)
  refine ⟨fun k hk hkK => ?_, fun k hk hkK => ?_, by rw [o.gpr, hP.gpr], by rw [o.mem, hP.mem],
    by rw [o.rd, hP.rd], by rw [o.wr, hP.wr]⟩
  · rcases (by omega_using [hkK] : k = K + 1 ∨ k ≤ K) with rfl | hkK'
    · rw [t, hP.gpr, hP.mem]; exact read_pwOff repr hk (by omega_using [hK8])
    · rw [kv _ (tReg_ne hk (by omega_using [hK8, hkK]) (by omega_using []) hK8 (by omega_using [hkK'])) (tReg_ne_sReg _ _),
        hP.t k hk hkK']
  · rcases (by omega_using [hkK] : k = K + 1 ∨ k ≤ K) with rfl | hkK'
    · exact w
    · rw [kv _ (tReg_ne hk (by omega_using [hK8, hkK]) (by omega_using []) hK8 (by omega_using [hkK'])) (tReg_ne_sReg _ _),
        kv _ (fun e => tReg_ne_sReg _ _ e.symm) (sReg_ne hk (by omega_using [hK8, hkK]) (by omega_using []) hK8 (by omega_using [hkK'])),
        hP.sw k hk hkK']

theorem prologueW_at {s₀ : State} (hp : Pm s₀) (table : (⟨s₀.gpr .x5,128⟩ : Region) ∈ s₀.rd)
    (repr : Proof.Gcm.Powers8Repr s₀.mem (s₀.gpr .x5) (H₀ s₀)) :
    WP isa (.block Impl.Gcm.AArch64.Pmull.prologueW) s₀ (Inv s₀ 8 0) := by
  simp only [Impl.Gcm.AArch64.Pmull.prologueW, List.append_assoc]
  obtain h₀ : PW s₀ 0 s₀ := ⟨fun _ _ h => absurd h (by omega_arith), fun _ _ h => absurd h (by omega_arith),
    rfl, rfl, rfl, rfl⟩
  rw [WP.block_append_iff]
  refine WP.mono (loadPwI_ok table repr (K := 0) (by decide) h₀) fun s₁ h₁ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (loadPwI_ok table repr (K := 1) (by decide) h₁) fun s₂ h₂ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (loadPwI_ok table repr (K := 2) (by decide) h₂) fun s₃ h₃ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (loadPwI_ok table repr (K := 3) (by decide) h₃) fun s₄ h₄ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (loadPwI_ok table repr (K := 4) (by decide) h₄) fun s₅ h₅ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (loadPwI_ok table repr (K := 5) (by decide) h₅) fun s₆ h₆ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (loadPwI_ok table repr (K := 6) (by decide) h₆) fun s₇ h₇ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (loadPwI_ok table repr (K := 7) (by decide) h₇) fun s₈ h₈ => ?_
  rw [WP.block_append_iff]
  obtain hcb : WP isa (.block ([.movz .x .x5 0xc200 3, .vop (.dup .d2 C .x5)] : List Instr)) s₈ fun s₉ =>
      s₉.v C = ofVDwords poly poly ∧ (∀ r, r ≠ C → s₉.v r = s₈.v r) ∧
      (∀ r, r ≠ .x5 → s₉.gpr r = s₈.gpr r) ∧ s₉.mem = s₈.mem ∧ s₉.rd = s₈.rd ∧ s₉.wr = s₈.wr := by
    refine WP.of_runBlock ⟨_, by
      simp only [runBlock_cons, runStep_some, runBlock_nil, exec_movz_x (show 16 * 3 < 64 by decide),
        exec_dup_d2]; rfl, ?_⟩
    refine ⟨by simp only [v_setV, ite_true, gpr_write_x]; decide, fun r hr => by simp only [v_setV, hr, ite_false,
      v_write], fun r hr => by simp only [gpr_setV, gpr_write_x, hr, ite_false], rfl, rfl, rfl⟩
  refine WP.mono hcb fun s₉ ⟨c₉, v₉, g₉, m₉, rd₉, wr₉⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (ldrev_ok Y .x1 0 s₉ rfl (by decide)
    (by rw [rd₉, wr₉, h₈.rd, h₈.wr, g₉ .x1 (by decide), h₈.gpr]
        exact ⟨yR s₀, List.mem_append_right _ hp.y_in, contains_offset (by decide) (by decide)⟩))
    fun s₁₀ ⟨l₁₀, o₁₀⟩ => ?_
  refine WP.mono (lsr_ok .x5 .x3 3 (by decide) s₁₀) fun s' ⟨f5, fg, fv, fm, frd, fwr⟩ => ?_
  obtain g : ∀ r, r ≠ .x5 → s'.gpr r = s₀.gpr r := fun r h5 => by
    rw [fg r h5, o₁₀.gpr, g₉ r h5, h₈.gpr]
  obtain kv : ∀ r, r ≠ C → r ≠ Y → s'.v r = s₈.v r := fun r hc hy => by
    rw [fv, o₁₀.v _ (by simp only [List.mem_singleton]; exact hy), v₉ _ hc]
  refine ⟨Nat.zero_le _, by rw [fv, o₁₀.v C (by decide), c₉], fun k hk hk8 => ?_, fun k hk hk8 => ?_, ?_,
    by rw [g .x0 (by decide)], by rw [g .x1 (by decide)],
    by rw [g .x2 (by decide)]; simp [blkAddr], by rw [g .x3 (by decide)]; simp [nb],
    by rw [f5, fg .x3 (by decide)], by rw [fm, o₁₀.mem, m₉, h₈.mem],
    by rw [frd, o₁₀.rd, rd₉, h₈.rd], by rw [fwr, o₁₀.wr, wr₉, h₈.wr]⟩
  · rw [kv _ (ne_tReg (r := C) k).symm (ne_tReg (r := Y) k).symm]; exact h₈.t k hk hk8
  · rw [kv _ (ne_sReg (r := C) k).symm (ne_sReg (r := Y) k).symm,
      kv _ (ne_tReg (r := C) k).symm (ne_tReg (r := Y) k).symm]
    exact h₈.sw k hk hk8
  · rw [fv, l₁₀, m₉, h₈.mem, g₉ .x1 (by decide), h₈.gpr, add_ofNat_zero]
    exact congrArg φ (ghashFrom_blocksAt_zero _ _ _ _).symm

theorem prologueW_ok {s₀ : State} (h : Proof.Gcm.ghashWithAArch64.pre s₀) :
    WP isa (.block Impl.Gcm.AArch64.Pmull.prologueW) s₀ (Inv s₀ 8 0) :=
  prologueW_at (pm_of_with h) (by simp [h.1]) h.2.2.2.2.2.2.2.2.2

theorem correctW {s₀ : State} (hs : Proof.Gcm.ghashWithAArch64.pre s₀) :
    WP isa Impl.Gcm.AArch64.Pmull.ghashW s₀ fun s' =>
      (∀ r ∈ preserved, s'.gpr r = s₀.gpr r) ∧ Proof.Gcm.ghashAArch64.post s₀ s' :=
  WP.mono (WP.gprs (rs := preserved) (loopsAll_ok (pm_of_with hs) (prologueW_ok hs))
    (keeps_pres (by decide +kernel)) (by decide +kernel)) fun _ ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩

theorem ghashW_correct (s : State) (hs : Proof.Gcm.ghashWithAArch64.pre s) :
    ∃ t s', Exec isa Impl.Gcm.AArch64.Pmull.ghashW s t s' ∧ abiPreserved s s' ∧
      Proof.Gcm.ghashWithAArch64.post s s' := by
  obtain ⟨t, s', he, h₁, h₂⟩ := correctW hs
  exact ⟨t, s', he, ⟨h₁, Exec.sp he, Exec.preservedV he (by lit_decide)⟩, h₂⟩

theorem ghashW_ct : ConstantTime isa Proof.Gcm.ghashWithAArch64.pre Proof.Gcm.ghashWithAArch64.pub
    Impl.Gcm.AArch64.Pmull.ghashW := by
  refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4, .x5]) ?_
    (by taint_decide)
  intro s₁ s₂ _ _ ⟨⟨h1, h2, h3, h4, h5, hsp⟩, h6⟩
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [VG.AArch64.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-! ## The offsets of the powers in their own buffer -/

/-- The offsets of distinct powers are 16 bytes apart at least. -/
theorem pwOff_sep : ∀ k < 9, ∀ j < 9, 1 ≤ k → 1 ≤ j → k ≠ j →
    pwOff k + 16 ≤ pwOff j ∨ pwOff j + 16 ≤ pwOff k := by
  intro k hk j hj h1 h2 hne
  unfold Impl.Gcm.AArch64.Pmull.pwOff
  split <;> split <;> omega_arith

theorem pwOff_le : ∀ k < 9, pwOff k + 16 ≤ 128 := by
  intro k hk
  unfold Impl.Gcm.AArch64.Pmull.pwOff
  split <;> omega_arith

end VG.Proof.Gcm.AArch64.Pmull

/-!
# The powers of the hash subkey from a key context, with PMULL

`keyPowers_verified` proves `Impl.Gcm.AArch64.Pmull.keyPowers`
(`vg_aes_gcm_store_powers_aes`) against `Proof.Gcm.storePowersContract`: it
loads `H` from byte 240 of the key context, and computes its powers as
`vg_ghash_aes` does and stores them at `pwOff`, keeping them, as `Inv` does, in `tReg k` with `x · Tₖ = Hᵏ` and in `sReg k` with
their halves swapped (`KP`).
-/

namespace VG.Proof.Gcm.AArch64.Pmull

open VG VG.AArch64 VG.Proof.Gcm VG.Proof.Gcm.Poly
open VG.Impl.Gcm.AArch64.Pmull (LO MID HI A T C Y tReg sReg poly pwOff)
open VG.Spec.Gcm (Block blockAt)

/-- `vg_aes_gcm_store_powers(ctx = x0, pw = x1)` on AArch64: the 256-byte
key context readable, the 128-byte powers' buffer writable and apart from
it; the powers of `ctxH` at `pw`. -/
def keyPowersAArch64 : Contract AArch64.isa where
  pre s :=
    let ctx : Region := ⟨s.gpr .x0, 256⟩
    let pw : Region := ⟨s.gpr .x1, 128⟩
    s.rd = [ctx] ∧ s.wr = [pw] ∧ ctx.Disjoint pw
  post s s' := Proof.Gcm.Powers8Repr s'.mem (s.gpr .x1) (Spec.Gcm.ctxH s.mem (s.gpr .x0))
  pub s₁ s₂ := s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.sp = s₂.sp

/-! ## The powers -/

/-- The powers of `H` up to `K`, as `Inv` holds them. -/
structure KP (H : Block) (K : Nat) (s : State) : Prop where
  c : s.v C = ofVDwords poly poly
  t : ∀ k, 1 ≤ k → k ≤ K → x * φ (s.v (tReg k)) = φ H ^ k
  sw : ∀ k, 1 ≤ k → k ≤ K → s.v (sReg k) = ext8 (s.v (tReg k)) (s.v (tReg k))

/-- `s'` has the general-purpose registers, memory and regions of `s`. -/
structure Same (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr

theorem Same.trans {s s' s'' : State} (h : Same s s') (h' : Same s' s'') : Same s s'' :=
  ⟨h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr⟩

theorem VOnly.same {rs : List VReg} {s s' : State} (h : VOnly rs s s') : Same s s' :=
  ⟨h.gpr, h.mem, h.rd, h.wr⟩

/-- `H'ᴷ⁺¹ = mul(H'ⁱ, H'ʲ)`, from code `m` that computes the product into
`sReg (K + 1)` (`powWith_ok`, for `KP`). -/
theorem powWithKP_ok (m : List Instr) {H : Block} {K i j : Nat} (hi : 1 ≤ i) (hiK : i ≤ K)
    (hj : 1 ≤ j) (hjK : j ≤ K) (hij : i + j = K + 1) (hK : K + 1 ≤ 8) {s : State} (hI : KP H K s)
    (hm : WP isa (.block m) s fun s' =>
      ρ (s'.v (sReg (K + 1))) = x * ρ (s.v (sReg i)) * φ (s.v (tReg j)) ∧
        VOnly [LO, MID, HI, T, sReg (K + 1)] s s') :
    WP isa (.block (m ++ ([.vop (.ext (tReg (K + 1)) (sReg (K + 1)) (sReg (K + 1)) 8)] : List Instr)))
      s fun s' => KP H (K + 1) s' ∧ Same s s' := by
  rw [WP.block_append_iff]
  refine WP.mono hm fun s₁ ⟨m₁, o₁⟩ => ?_
  refine WP.mono (swap_ok (tReg (K + 1)) (sReg (K + 1)) s₁) fun s' ⟨w, o₂⟩ => ?_
  obtain O := o₁.trans o₂
  obtain kv : ∀ r, r ∉ [LO, MID, HI, T] → r ≠ tReg (K + 1) → r ≠ sReg (K + 1) → s'.v r = s.v r :=
    fun r h1 h2 h3 => O.v r (nmem_pow h1 h3 h2)
  obtain ks : s'.v (sReg (K + 1)) = s₁.v (sReg (K + 1)) := o₂.v _ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun e => tReg_ne_sReg _ _ e.symm)
  obtain told : ∀ k, 1 ≤ k → k ≤ K → s'.v (tReg k) = s.v (tReg k) := fun k hk hkK =>
    kv _ (tReg_nmem' k) (tReg_ne hk (by omega_using [hK, hkK]) (by omega_using []) hK (by omega_using [hkK])) (tReg_ne_sReg _ _)
  obtain sold : ∀ k, 1 ≤ k → k ≤ K → s'.v (sReg k) = s.v (sReg k) := fun k hk hkK =>
    kv _ (sReg_nmem' k) (fun e => tReg_ne_sReg _ _ e.symm) (sReg_ne hk (by omega_using [hK, hkK]) (by omega_using []) hK (by omega_using [hkK]))
  refine ⟨⟨by rw [kv C (by decide) (ne_tReg _) (ne_sReg _), hI.c], fun k hk hkK => ?_,
    fun k hk hkK => ?_⟩, O.same⟩
  · rcases (by omega_using [hkK] : k = K + 1 ∨ k ≤ K) with rfl | hkK'
    · rw [w, φ_ext8_self, m₁, hI.sw i hi hiK, ρ_ext8_self, ← hij, pow_add, ← hI.t i hi hiK,
        ← hI.t j hj hjK]
      ring
    · rw [told k hk hkK', hI.t k hk hkK']
  · rcases (by omega_using [hkK] : k = K + 1 ∨ k ≤ K) with rfl | hkK'
    · rw [ks, w, ext8_ext8]
    · rw [told k hk hkK', sold k hk hkK', hI.sw k hk hkK']

/-- `H'ᴷ⁺¹ = mul(H'ⁱ, H'ʲ)`, by `powS` (`powS_ok`, for `KP`). -/
theorem powSKP_ok {H : Block} {K i j : Nat} (hi : 1 ≤ i) (hiK : i ≤ K) (hj : 1 ≤ j) (hjK : j ≤ K)
    (hij : i + j = K + 1) (hK : K + 1 ≤ 8) {s : State} (hI : KP H K s) :
    WP isa (.block (Impl.Gcm.AArch64.Pmull.powS (K + 1) i j)) s fun s' =>
      KP H (K + 1) s' ∧ Same s s' := by
  rw [Impl.Gcm.AArch64.Pmull.powS]
  refine powWithKP_ok _ hi hiK hj hjK hij hK hI ?_
  split
  · next he =>
    subst he
    refine WP.mono (sqr_ok (sReg (K + 1)) (sReg i) s (sReg_free _) hI.c) fun _ ⟨h, o⟩ => ⟨?_, o⟩
    rw [h, sqr_mulV _ _ (hI.sw i hi hiK), mulV, ρ_reduce, Prod.val_acc, Prod.val_zero, zero_add]
  · refine WP.mono (mulD_ok (sReg (K + 1)) (sReg i) (sReg j) (tReg j) s (sReg_free _) (sReg_free _)
      (tReg_free _) (hI.sw j hj hjK) hI.c) fun _ ⟨h, o⟩ => ⟨?_, o⟩
    rw [h, mulV, ρ_reduce, Prod.val_acc, Prod.val_zero, zero_add]

/-- One step of `powersS`, composed after the steps before it. -/
theorem powSKP_then {H : Block} {K i j : Nat} (hi : 1 ≤ i) (hiK : i ≤ K) (hj : 1 ≤ j) (hjK : j ≤ K)
    (hij : i + j = K + 1) (hK : K + 1 ≤ 8) {rest : List Instr} {s₀ s : State} (hI : KP H K s)
    (h₀ : Same s₀ s) {Q : State → Prop}
    (hr : ∀ s', KP H (K + 1) s' → Same s₀ s' → WP isa (.block rest) s' Q) :
    WP isa (.block (Impl.Gcm.AArch64.Pmull.powS (K + 1) i j ++ rest)) s Q := by
  rw [WP.block_append_iff]
  exact WP.mono (powSKP_ok hi hiK hj hjK hij hK hI) fun s' ⟨h, o⟩ => hr s' h (h₀.trans o)

theorem powersSKP_ok {H : Block} {s : State} (hI : KP H 1 s) :
    WP isa (.block Impl.Gcm.AArch64.Pmull.powersS) s fun s' => KP H 8 s' ∧ Same s s' := by
  simp only [Impl.Gcm.AArch64.Pmull.powersS, List.append_assoc]
  refine powSKP_then (K := 1) (i := 1) (j := 1) le_rfl le_rfl le_rfl le_rfl rfl (by decide) hI
    ⟨rfl, rfl, rfl, rfl⟩ fun s₂ h₂ o₂ => ?_
  refine powSKP_then (K := 2) (i := 2) (j := 1) (by decide) le_rfl le_rfl (by decide) rfl
    (by decide) h₂ o₂ fun s₃ h₃ o₃ => ?_
  refine powSKP_then (K := 3) (i := 2) (j := 2) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) h₃ o₃ fun s₄ h₄ o₄ => ?_
  refine powSKP_then (K := 4) (i := 3) (j := 2) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) h₄ o₄ fun s₅ h₅ o₅ => ?_
  refine powSKP_then (K := 5) (i := 3) (j := 3) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) h₅ o₅ fun s₆ h₆ o₆ => ?_
  refine powSKP_then (K := 6) (i := 4) (j := 3) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) h₆ o₆ fun s₇ h₇ o₇ => ?_
  exact WP.mono (powSKP_ok (K := 7) (i := 4) (j := 4) (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) h₇) fun s' ⟨h, o⟩ => ⟨h, o₇.trans o⟩

/-! ## The prologue -/

/-- `H` loaded from byte 240 of the key context, and `H'`. -/
theorem keyPrologue_read_ok {s₀ : State}
    (hin : InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .x0 + BitVec.ofNat 64 240) 16) :
    WP isa (.block Impl.Gcm.AArch64.Pmull.keyPrologue) s₀ fun s =>
      KP (Spec.Gcm.ctxH s₀.mem (s₀.gpr .x0)) 1 s ∧
        (∀ r, r ≠ .x5 → s.gpr r = s₀.gpr r) ∧ s.mem = s₀.mem ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr := by
  simp only [Impl.Gcm.AArch64.Pmull.keyPrologue, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (ldrev_ok A .x0 240 s₀ rfl (by decide) hin)
    fun s₁ ⟨l₁, o₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (constC_ok s₁) fun s₂ ⟨c₂, kv₂, kg₂, m₂, rd₂, wr₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (twist_ok (sReg 1) s₂ c₂) fun s₃ ⟨m₃, o₃⟩ => ?_
  refine WP.mono (swap_ok (tReg 1) (sReg 1) s₃) fun s' ⟨w₄, o₄⟩ => ?_
  obtain hA₂ : s₂.v A = s₁.v A := kv₂ A (by decide)
  obtain s₁' : s'.v (sReg 1) = s₃.v (sReg 1) :=
    o₄.v _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun e => tReg_ne_sReg _ _ e.symm)
  refine ⟨⟨?_, fun k hk hk1 => ?_, fun k hk hk1 => ?_⟩, fun r h5 => by
      rw [o₄.gpr, o₃.gpr, kg₂ r h5, o₁.gpr],
    by rw [o₄.mem, o₃.mem, m₂, o₁.mem], by rw [o₄.rd, o₃.rd, rd₂, o₁.rd],
    by rw [o₄.wr, o₃.wr, wr₂, o₁.wr]⟩
  · have h : C ∉ [LO, MID, HI, T, sReg 1] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨by decide, by decide, by decide, by decide, ne_sReg 1⟩
    rw [o₄.v C (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ne_tReg 1),
      o₃.v C h, c₂]
  · obtain rfl : k = 1 := by omega_using [hk, hk1]
    rw [w₄, φ_ext8_self, m₃, twistV_ρ, hA₂, l₁, pow_one]
    rfl
  · obtain rfl : k = 1 := by omega_using [hk, hk1]
    rw [w₄, s₁', ext8_ext8]

/-- `H` loaded from byte 240 of the key context, and `H'`. -/
theorem keyPrologue_ok {s₀ : State} (hp : keyPowersAArch64.pre s₀) :
    WP isa (.block Impl.Gcm.AArch64.Pmull.keyPrologue) s₀ fun s =>
      KP (Spec.Gcm.ctxH s₀.mem (s₀.gpr .x0)) 1 s ∧
        (∀ r, r ≠ .x5 → s.gpr r = s₀.gpr r) ∧ s.mem = s₀.mem ∧ s.rd = s₀.rd ∧ s.wr = s₀.wr := by
  obtain ⟨hrd, -, -⟩ := hp
  exact keyPrologue_read_ok ⟨⟨s₀.gpr .x0, 256⟩, by simp [hrd], contains_offset (by decide) (by decide)⟩

/-! ## The stores -/

/-- The powers below `K` stored at `pw`. -/
structure KS (s₀ : State) (H : Block) (K : Nat) (s : State) : Prop where
  x1 : s.gpr .x1 = s₀.gpr .x1
  wr : s.wr = s₀.wr
  t : ∀ k, 1 ≤ k → k ≤ 8 → s.v (tReg k) = pp H k
  pw : ∀ k, 1 ≤ k → k ≤ K → s.mem.read (s₀.gpr .x1 + BitVec.ofNat 64 (pwOff k)) 16 = pp H k

/-- `H'ᴷ⁺¹` stored. -/
theorem storeKey_ok {s₀ : State} (hp : keyPowersAArch64.pre s₀) {H : Block} {K : Nat}
    (hK : K + 1 ≤ 8) {s : State} (hS : KS s₀ H K s) :
    WP isa (.block (Impl.Gcm.AArch64.Pmull.storeKeyPw (K + 1))) s (KS s₀ H (K + 1)) := by
  obtain ⟨-, hwr, -⟩ := hp
  obtain hc : ∀ k, k ≤ 8 → Region.Contains ⟨s₀.gpr .x1, 128⟩ (s₀.gpr .x1 + BitVec.ofNat 64 (pwOff k)) 16 :=
    fun k hk => contains_offset (by have := pwOff_le k (by omega_using [hk]); omega_using [this])
      (by have := pwOff_le k (by omega_using [hk]); omega_using [this])
  obtain hout : InRegions s.wr (s.gpr .x1 + BitVec.ofNat 64 (pwOff (K + 1))) 16 := by
    rw [hS.wr, hwr, hS.x1]; exact ⟨⟨s₀.gpr .x1, 128⟩, by simp, hc (K + 1) hK⟩
  obtain ho' : pwOff (K + 1) < 4096 * 16 := by have := pwOff_le (K + 1) (by omega_using [hK]); omega_using [this]
  refine WP.block_cons_iff.mpr ⟨_, exec_strq (pwOff_mod (K + 1)) ho' hout, WP.block_nil ?_⟩
  refine ⟨hS.x1, hS.wr, hS.t, fun k hk hkK => ?_⟩
  show (s.mem.write (s.gpr .x1 + BitVec.ofNat 64 (pwOff (K + 1))) 16 (s.v (tReg (K + 1)))).read _ 16 = _
  rw [hS.x1]
  rcases (by omega_using [hkK] : k = K + 1 ∨ k ≤ K) with rfl | hkK'
  · rw [read_write16, hS.t _ hk hK]
  · rw [Mem.read_write_sep (Offset.sep _ (pwOff_sep k (by omega_using [hK, hkK]) (K + 1) (by omega_using [hK]) hk (by omega_using [])
        (by omega_using [hkK'])) (by have := pwOff_le k (by omega_using [hK, hkK]); omega_using [this])
        (by have := pwOff_le (K + 1) (by omega_using [hK]); omega_using [ho'])) (by decide),
      hS.pw k hk hkK']

/-- The eight powers stored: `Powers8Repr`. -/
theorem keyStores_ok {s₀ : State} (hp : keyPowersAArch64.pre s₀) {H : Block} {s : State}
    (hS : KS s₀ H 0 s) :
    WP isa (.block Impl.Gcm.AArch64.Pmull.keyStores) s fun s' =>
      Proof.Gcm.Powers8Repr s'.mem (s₀.gpr .x1) H := by
  simp only [Impl.Gcm.AArch64.Pmull.keyStores, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (storeKey_ok hp (K := 0) (by decide) hS) fun s₁ h₁ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (storeKey_ok hp (K := 1) (by decide) h₁) fun s₂ h₂ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (storeKey_ok hp (K := 2) (by decide) h₂) fun s₃ h₃ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (storeKey_ok hp (K := 3) (by decide) h₃) fun s₄ h₄ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (storeKey_ok hp (K := 4) (by decide) h₄) fun s₅ h₅ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (storeKey_ok hp (K := 5) (by decide) h₅) fun s₆ h₆ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (storeKey_ok hp (K := 6) (by decide) h₆) fun s₇ h₇ => ?_
  refine WP.mono (storeKey_ok hp (K := 7) (by decide) h₇) fun s' h' => ?_
  intro j hj
  obtain e : ∀ k, 1 ≤ k → k ≤ 8 → s'.mem.readW (s₀.gpr .x1 + BitVec.ofNat 64 (pwOff k)) 128 =
      pp H k := fun k hk1 hk8 => by rw [Mem.readW, ← h'.pw k hk1 hk8]; rfl
  refine ⟨?_, ?_⟩
  · have := e (2 * j + 2) (by omega_using []) (by omega_using [hj])
    rw [show pwOff (2 * j + 2) = 32 * j by
      simp only [pwOff, show (2 * j + 2) % 2 = 0 by omega_using [], ↓reduceIte]; omega_using []] at this
    exact this
  · have := e (2 * j + 1) (by omega_using []) (by omega_using [hj])
    rw [show pwOff (2 * j + 1) = 16 + 32 * j by
      simp only [pwOff, show (2 * j + 1) % 2 = 1 by omega_using [], Nat.one_ne_zero, ↓reduceIte]; omega_using []] at this
    exact this

/-! ## The whole function -/

theorem keyPowers_post {s₀ : State} (hp : keyPowersAArch64.pre s₀) :
    WP isa Impl.Gcm.AArch64.Pmull.keyPowers s₀ (keyPowersAArch64.post s₀) := by
  simp only [Impl.Gcm.AArch64.Pmull.keyPowers, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (keyPrologue_ok hp) fun s₁ ⟨k₁, g₁, m₁, rd₁, wr₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (powersSKP_ok k₁) fun s₂ ⟨k₂, o₂⟩ => ?_
  refine keyStores_ok hp ⟨by rw [o₂.gpr, g₁ .x1 (by decide)], by rw [o₂.wr, wr₁],
    fun k hk1 hk8 => φ_inj (x_cancel (by rw [k₂.t k hk1 hk8, x_φ_pp])),
    fun _ _ h => absurd h (by omega_arith)⟩

theorem keyPowers_correct (s : State) (hs : keyPowersAArch64.pre s) :
    ∃ t s', Exec isa Impl.Gcm.AArch64.Pmull.keyPowers s t s' ∧ abiPreserved s s' ∧
      keyPowersAArch64.post s s' := by
  obtain ⟨t, s', he, h₁, h₂⟩ := WP.gprs (rs := preserved) (keyPowers_post hs) (by decide) (by decide)
  exact ⟨t, s', he, ⟨h₂, Exec.sp he, Exec.preservedV he (by lit_decide)⟩, h₁⟩

theorem keyPowers_ct : ConstantTime isa keyPowersAArch64.pre keyPowersAArch64.pub
    Impl.Gcm.AArch64.Pmull.keyPowers := by
  refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x0, .x1]) ?_ (by taint_decide)
  intro s₁ s₂ _ _ ⟨h1, h2, hsp⟩
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [VG.AArch64.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact h1
  · exact h2

/-- A state satisfying `keyPowersAArch64`'s precondition, with zero memory. -/
def satStateK : State :=
  { Proof.Gcm.AArch64.satState with
    gpr := fun r => if r = .x0 then 0x1000 else if r = .x1 then 0x2000 else 0
    rd := [⟨0x1000, 256⟩]
    wr := [⟨0x2000, 128⟩] }

theorem keyPowers_verified :
    Verified AArch64.target Impl.Gcm.AArch64.Pmull.keyPowers (Proof.Gcm.storePowersContract AArch64.abi) :=
  Verified.of_correct keyPowers_correct keyPowers_ct (by
    sig_implies [Proof.Gcm.storePowersContract, Proof.Gcm.storePowersSig, Proof.Gcm.storePowersParam,
      Proof.Gcm.storePowersPost, keyPowersAArch64, AArch64.abi, AArch64.argRegs]
      [satStateK, Proof.Gcm.AArch64.satState] using satStateK)

/-- `keyPowers`, then the powers of the hash key it leaves in `v3`–`v7` and
`v16`–`v31` cleared. -/
abbrev keyPowersCleared : Prog isa := Impl.Gcm.AArch64.Fn.keyPowers

theorem keyPowersCleared_verified :
    Verified AArch64.target keyPowersCleared (Proof.Gcm.storePowersContract AArch64.abi) :=
  Clears.Verified.withClears keyPowers_verified (by decide)

theorem keyPowersCleared_noResidue (k : Contract isa) : NoResidue keyPowersCleared k 0 :=
  RTaint.noResidue_of_check ⟨_, by taint_decide⟩ k

end VG.Proof.Gcm.AArch64.Pmull

/-! The fixed eight-block batch used by direct gather sealing. -/
namespace VG.Proof.Gcm.AArch64.Pmull

open VG VG.AArch64 VG.Proof.Gcm.AArch64
open VG.Impl.Gcm.AArch64.Pmull (prologueT powersS body)

private theorem hashEight_ok (s : State) (hp : Pm s) (hn : nb s = 8) :
    WP isa (.block (prologueT ++ powersS ++ body 8)) s (Inv s 8 8) := by
  rw [List.append_assoc]
  rw [WP.block_append_iff]
  refine (prologueT_ok hp).mono fun _ h => ?_
  rw [WP.block_append_iff]
  refine (powersS_ok h).mono fun _ h' => ?_
  exact body_ok hp (k := 8) (by decide) (by decide) (by decide) (by simp [hn]) h'

private theorem fixedHash_at {code : List Instr} {n : Nat} (s : State)
    (hc : Covers ([hR s,dR s]++[yR s]) (s.rd++s.wr)) (hw : Covers [yR s] s.wr)
    (hd : (yR s).Disjoint (dR s)) (keep : ((.block code : Prog isa).allInstrs
      (fun i => [Reg.x19].all (fun r => !clobbers i r))) = true)
    (go : ∀ u, Pm u → nb u = nb s → WP isa (.block code) u (Inv u 8 n)) :
    WP isa (.block code) s fun t => t.v .v0 = ext8 (Ys s n) (Ys s n) ∧ t.mem = s.mem ∧
      t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.gpr .x19 = s.gpr .x19 := by
  let u := s.withRegions [hR s, dR s] [yR s]
  have hp : Pm u := {
    h_in := ⟨hR s, by simp [u], by
      change (hR s).Contains (s.gpr .x0 + 0#64) 16
      rw [BitVec.add_zero]; exact Region.contains_self _ _⟩
    d_in := by change dR s ∈ [hR s, dR s]; simp
    y_in := List.mem_singleton_self _
    y_d := hd }
  refine WP.narrow (WP.gprs (go u hp rfl) (rs := [.x19]) keep rfl) hc hw ?_ rfl
  intro t hrd hwr hsp _ hi
  obtain ⟨inv, keep⟩ := hi
  refine ⟨ρ_inj (by rw [ρ_ext8_self]; exact inv.y), inv.mem, hsp, hrd, hwr, keep _ (by simp)⟩

/-- The batch in its caller's permissions. Its hash register is the eight-block
GHASH in the byte order used by the tag, and all memory stays intact. -/
theorem hashEight_at (s : State) (hn : nb s = 8)
    (hc : Covers ([hR s, dR s] ++ [yR s]) (s.rd ++ s.wr))
    (hw : Covers [yR s] s.wr) (hd : (yR s).Disjoint (dR s)) :
    WP isa (.block (prologueT ++ powersS ++ body 8)) s fun t =>
      t.v .v0 = ext8 (Ys s 8) (Ys s 8) ∧ t.mem = s.mem ∧
      t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.gpr .x19 = s.gpr .x19 := by
  exact fixedHash_at s hc hw hd (by lit_decide) (fun u hp eqn => hashEight_ok u hp (eqn.trans hn))

/-- One fixed eight-block fold using a caller's read-only cached powers. -/
theorem hashEightWith_at (s : State) (hn : nb s = 8)
    (hc : Covers ([hR s,dR s,⟨s.gpr .x5,128⟩] ++ [yR s]) (s.rd ++ s.wr))
    (hw : Covers [yR s] s.wr) (hd : (yR s).Disjoint (dR s))
    (repr : Proof.Gcm.Powers8Repr s.mem (s.gpr .x5) (H₀ s)) :
    WP isa (.block (Impl.Gcm.AArch64.Pmull.prologueW ++ body 8)) s fun t =>
      t.v .v0 = ext8 (Ys s 8) (Ys s 8) ∧ t.mem = s.mem ∧
      t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.gpr .x19 = s.gpr .x19 := by
  let u := s.withRegions [hR s,dR s,⟨s.gpr .x5,128⟩] [yR s]
  have hp : Pm u := {
    h_in := ⟨hR s, by simp [u], by
      change (hR s).Contains (s.gpr .x0 + 0#64) 16
      rw [BitVec.add_zero]; exact Region.contains_self _ _⟩
    d_in := by change dR s ∈ [hR s,dR s,⟨s.gpr .x5,128⟩]; simp
    y_in := List.mem_singleton_self _
    y_d := hd }
  have go : WP isa (.block (Impl.Gcm.AArch64.Pmull.prologueW ++ body 8)) u (Inv u 8 8) := by
    rw [WP.block_append_iff]
    refine (prologueW_at hp (by simp [u]) repr).mono fun _ h => ?_
    exact body_ok hp (k := 8) (by decide) (by decide) (by decide) (by change 0+8 ≤ nb s; omega) h
  refine WP.narrow (WP.gprs go (rs := [.x19]) (by lit_decide) rfl) hc hw ?_ rfl
  intro t hrd hwr hsp _ hi
  obtain ⟨inv,keep⟩ := hi
  exact ⟨ρ_inj (by rw [ρ_ext8_self]; exact inv.y), inv.mem, hsp, hrd, hwr, keep _ (by simp)⟩

/-- Two successive eight-block batches use the same precomputed powers.
The final reversal exposes the hash in memory byte order for the tag XOR. -/
theorem hash16_at (s : State) (hn : nb s = 16)
    (hc : Covers ([hR s,dR s]++[yR s]) (s.rd++s.wr)) (hw : Covers [yR s] s.wr)
    (hd : (yR s).Disjoint (dR s)) :
    WP isa (.block ((prologueT ++ powersS ++ body 8 ++ body 8) ++
      ([.vop (.rev .rev64b .v16 .v0)] : List Instr))) s fun t =>
      t.v .v16 = VRevOp.eval .rev64b (ext8 (Ys s 16) (Ys s 16)) ∧ t.mem = s.mem ∧
      t.sp = s.sp ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.gpr .x19 = s.gpr .x19 := by
  rw [WP.block_append_iff]
  refine (fixedHash_at (n := 16) s hc hw hd (by lit_decide) (fun u hp eqn => ?_)).mono ?_
  · simp only [List.append_assoc]
    rw [WP.block_append_iff]
    refine (prologueT_ok hp).mono fun _ h => ?_
    rw [WP.block_append_iff]
    refine (powersS_ok h).mono fun _ hi => ?_
    rw [WP.block_append_iff]
    refine (body_ok hp (k := 8) (by decide) (by decide) (by decide) (by rw [eqn,hn]; decide) hi).mono fun _ h8 => ?_
    exact body_ok hp (k := 8) (by decide) (by decide) (by decide) (by rw [eqn,hn]) h8
  · rintro u ⟨hash,mem,sp,rd,wr,x19⟩
    refine WP.block_cons_iff.mpr ⟨_,exec_rev64b _ _ _,WP.block_nil ?_⟩
    exact ⟨congrArg (VRevOp.eval .rev64b) hash,mem,sp,rd,wr,x19⟩

end VG.Proof.Gcm.AArch64.Pmull
