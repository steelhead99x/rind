module

public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Impl.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Weierstrass.X86_64.SpillUnch
import VerifiedGarbage.Proof.P384.Comb7
import VerifiedGarbage.Proof.P384.Comb7Shape
import VerifiedGarbage.Proof.P384.Point
import VerifiedGarbage.Proof.P384.Order
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.P384.Prime
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Proof.P384.Prime
meta import VerifiedGarbage.Proof.P384.Point
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase

/-!
# ECDSA over P-384 on x86-64 with AVX512_IFMA: `Verified`

The signature's proof (`sign_okP`) takes any program that computes `[k]G`
(`GMul`): here the comb in vectors, between saving and restoring the
callee-saved registers.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P384

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Fe48.X86_64.P384 (Cv)
open VG.Impl.Fe48.X86_64.P384 (rInv)
open VG.Proof.Fe48.X86_64.Comb (words_eq)
open VG.Proof.Weierstrass.OddComb (Hyp)
open VG.Proof.Fe48.X86_64.P384.Comb (MP tm Tab fW rho rho_mul)
open VG.Spec.P384 (p)

attribute [local irreducible] VG.Spec.P384.p

/-- The tables' entries. -/
def xy (j e : Nat) : Fin p × Fin p := (Fin.ofNat p (combAt Impl.P384.p384Comb7 j e).1, Fin.ofNat p (combAt Impl.P384.p384Comb7 j e).2)

theorem tbl_at {m : Mem} {T : Addr} (a b : Nat) : wordsVal m (T + BitVec.ofNat 64 a) b 6 = wordsVal m T (a + b) 6 :=
  words_eq 6 b (a + b) fun i _ => by
    unfold Mont.word off
    rw [Offset.add_add, Nat.add_assoc]

theorem mont_xy {R : Nat} (hR : UnitMod p R) (hi : rInv * R % p = 1 % p) (hp : 0 < p) {a b X Y : Nat} (ex : X = a * R % p) (ey : Y = b * R % p) :
    (X < p ∧ Y < p) ∧ (Fin.ofNat p a, Fin.ofNat p b) = (Fin.ofNat p X * rho, Fin.ofNat p Y * rho) := by
  subst ex ey
  rw [← rho_mul hR hi, ← rho_mul hR hi, toM_mont hR, toM_mont hR]
  exact ⟨⟨Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩, rfl⟩

theorem tab_of {base T : Addr} {s : State} (hs : s.syms "VG_P384_COMB" = T) (hp : p % 2 = 1) (hl : p < 2 ^ (64 * 6)) (hT : TblMem s T (tcombWords 6 (2 ^ (64 * 6)) p Impl.P384.p384Comb7))
    (hlen : (tcombWords 6 (2 ^ (64 * 6)) p Impl.P384.p384Comb7).length = 42240)
    (hout : ∀ i < (tcombWords 6 (2 ^ (64 * 6)) p Impl.P384.p384Comb7).length, ∀ b < 8, 8192 ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) : Tab base T xy s := by
  rw [hlen] at hout
  refine ⟨hs, by have := hT.rd; rw [hlen] at this; exact this, fun i hi => ?_, fun j hj e he => ?_⟩
  · have := hout (i / 8) (by omega) (i % 8) (by omega)
    rw [Offset.add_add, Nat.div_add_mod] at this
    exact this
  · have hx : ∀ x, x * 2 ^ (64 * 6) % p < p := fun x => Nat.mod_lt _ (by omega_using [hp])
    obtain ⟨ex, ey⟩ := tbl_entry hT p384_tbl_len p384_tbl_lenH hj he (Nat.lt_trans (hx _) hl) (Nat.lt_trans (hx _) hl)
    rw [tbl_at, show j * (16 * 6 * 64) + 16 * 6 * e = 6144 * j + 96 * e by omega_using []] at ex
    rw [tbl_at, show j * (16 * 6 * 64) + (16 * 6 * e + 8 * 6) = 6144 * j + 96 * e + 48 by omega_using []] at ey
    have hR := unitMod_pow_two hp (64 * 6)
    have hi : rInv * 2 ^ (64 * 6) % p = 1 % p := by decide +kernel
    have h0 : 0 < p := by omega_using [hp]
    clear hx hl
    generalize 2 ^ (64 * 6) = R at ex ey hR hi ⊢
    exact (mont_xy hR hi h0 ex ey).2

theorem booth_384 (hL : Law Cv) : BoothOk Cv 7 55 (2 ^ (64 * 6)) := Proof.P384.booth (J := 55) (k := 6) hL rfl rfl

theorem hyp_of (hL : Law Cv) (hT : CombOkW Cv 7 55 Impl.P384.p384Comb7 Impl.P384.p384Comb7Start) (ha : AM3 Cv) {k : Nat} (h : k % 2 = 1) (hk : k < 2 ^ (64 * 6)) :
    Hyp Cv 55 (2 ^ (64 * 6)) xy k where
  law := hL
  am3 := ha
  gen := Proof.P384.onCurve_G
  booth := booth_384 hL
  ord := ⟨383, by decide, by decide +kernel⟩
  odd := h
  lt := hk
  rep j hj e he := by
    rw [combPtW]
    have := hT.entry j hj e he
    rw [this]
    exact rep_affine' hL _ _

/-- What `vg_p384_mul_base_ifma` writes: the comb's, and where it keeps the callee-saved registers. -/
abbrev mbW : List (Nat × Nat) := (1456, 48) :: fW

theorem fixed_mbW : FixedOk p384x mbW := by unfold FixedOk; decide

theorem p_lt6 {n m : Nat} (hn : n = 6) (hm : m = p) (h : m < 2 ^ (64 * n)) : p < 2 ^ (64 * 6) := by
  subst hn hm; exact h

theorem words6 {c : Cfg} (hn : c.n = 6) (hp : c.C.p = p) (d : CombData) : c.combWords d = tcombWords 6 (2 ^ (64 * 6)) p d.tbl := by
  unfold Cfg.combWords Cfg.R
  rw [hn, hp]

theorem n6 : p384x.n = 6 := rfl
theorem cp : p384x.C.p = p := rfl

theorem tm6 {n : Nat} (hn : n = 6) {base : Addr} {s : State} {x : Nat} : tmv Cv n base s x = tm base s.mem x := by
  subst hn; rfl

theorem saved_at : ∀ q ∈ p384x.mulBaseSaved, 1456 ≤ q.2 ∧ q.2 + 8 ≤ 1504 := by decide

end VG.Proof.Ecdsa.X86_64.P384

