module

public import VerifiedGarbage.Proof.Fe48.X86_64.Pts
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Code
public import VerifiedGarbage.Spec.P384
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Window
public import VerifiedGarbage.Proof.Mont.X86_64.Csub
public import VerifiedGarbage.Proof.Weierstrass.Unch
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacOddState
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacOddWin
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.JacCoZ
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.JacAdd
import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Framework.X86_64.VecKeep
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep

/-!
# P-384 on x86-64 with AVX512_IFMA or AVX2: the blocks' checks, and points
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384
open VG.Spec.P384 (p)

/-- The constants at `r10`. -/
def kwLit : List Nat := [4611756387171549184, 4611756387171549184, 4611756387171549184, 4611756387171549184, 4611686018427371520, 4611686018427371520, 4611686018427371520, 4611686018427371520, 4611615649683177472, 4611615649683177472, 4611615649683177472, 4611615649683177472, 281474976710655, 281474976710655, 281474976710655, 281474976710655, 0, 0, 18446744073709551615, 0, 0, 0, 18446744073709551615, 18446744073709551615, 0, 0, 9259401935541272704, 9259410765994033280, 9259401935541272704, 9259410765994033280]

theorem kwLit_eq : kwLit = kwords := by decide +kernel

/-- AVX2's. -/
def kwLit2 : List Nat := [281474976710655, 281474976710655, 281474976710655, 281474976710655, 16777215, 16777215, 16777215, 16777215, 4611756387171549184, 4611756387171549184, 4611756387171549184, 4611756387171549184, 4611686018427371520, 4611686018427371520, 4611686018427371520, 4611686018427371520, 4611615649683177472, 4611615649683177472, 4611615649683177472, 4611615649683177472, 4611686018427387904, 4611686018427387904, 4611686018427387904, 4611686018427387904, 70368744177664, 70368744177664, 70368744177664, 70368744177664]

theorem kwLit2_eq : kwLit2 = kw .avx2 := by decide +kernel

/-- The constants of each. -/
def cst (A : Vec := .ifma) : List Nat := match A with | .ifma => kwLit | .avx2 => kwLit2

/-- The parts of the working space with the products' own slots, and those of them that are apart from the other slots. -/
def pz (A : Vec := .ifma) : List (Nat × Nat) := match A with | .ifma => [(3264, 32)] | .avx2 => Avx2.zones
def xz (A : Vec := .ifma) : List (Nat × Nat) :=
  match A with | .ifma => [] | .avx2 => [(640, 96), (832, 704), (1792, 96), (1952, 32), (2048, 64), (3968, 64), (7936, 256)]

theorem xz_at {A : Vec} : ∀ w ∈ xz A, w.1 + w.2 ≤ 2240 ∨ 3536 ≤ w.1 := by cases A <;> decide

/-- How much of the working space the vectors' code needs. -/
def wz (A : Vec := .ifma) : Nat := match A with | .ifma => 3536 | .avx2 => 8192

/-- The slots are from `2240` of the working space, the first, which the blocks only read, before `2496`, and the products' own from `3264`
and for AVX2 in other parts too. -/
def par (A : Vec := .ifma) : Par := ⟨.r10, cst A, fun _ => 0, match A with | .ifma => 3296 | .avx2 => 8192, (2496, 800) :: xz A, 0⟩

theorem fld : FldOk par p 8 [(3264, 32)] carI car2I sqrI mulI :=
  ⟨by decide, by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The places of a product's halves: `x`'s and `y`'s. -/
def xp : List Nat := List.range 8 ++ (List.range 8).map fun i => 32 + Avx2.slots.getD (16 + i) 0
def yp : List Nat := (List.range 16).map fun i => 32 + Avx2.slots.getD i 0

theorem half : HalfOk (par .avx2) p 8 992 Avx2.zones xp xp yp Avx2.sqrSplit Avx2.sqrTiles Avx2.mulSplit Avx2.mulTiles :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩

/-! ## The blocks between the products -/

/-- The blocks' parameters where the entry's slot is written too. -/
def par0 (A : Vec := .ifma) : Par := { par A with zs := (2240, 1056) :: xz A }

def base : Nat := 2240

/-- The elements known at the programs' ends (`Pts.lean`). -/
abbrev accK : List Ent := Fe48.X86_64.accK 8 102
abbrev accS : List Ent := Fe48.X86_64.accS 8 102
abbrev entK : List Ent := Fe48.X86_64.entK 8 102
abbrev loadO : List Out := Fe48.X86_64.loadO 8 102

/-- The products' code. -/
def sqC (A : Vec := .ifma) : List Instr := match A with | .ifma => carI ++ sqrI | .avx2 => Avx2.sqrSplit ++ Avx2.sqrTiles
def mlC (A : Vec := .ifma) : List Instr := match A with | .ifma => car2I ++ mulI | .avx2 => Avx2.mulSplit ++ Avx2.mulTiles

variable {A : Vec}

theorem prods : Prods (par A) p 8 (A.yp 8) (pz A) (sqC A) (mlC A) := by
  cases A
  · exact fld.prods
  · exact half.prods

theorem prods0 : Prods (par0 A) p 8 (A.yp 8) (pz A) (sqC A) (mlC A) := by
  cases A
  · exact (⟨by decide, by decide, by decide, by decide, fld.car, fld.car2a, fld.car2b, fld.sqr, fld.mul⟩ : FldOk par0 p 8 [(3264, 32)] carI car2I sqrI mulI).prods
  · exact (⟨by decide, by decide, by decide, by decide, by decide, by decide, half.sqr, half.mul⟩ :
      HalfOk (par0 .avx2) p 8 992 Avx2.zones xp xp yp Avx2.sqrSplit Avx2.sqrTiles Avx2.mulSplit Avx2.mulTiles).prods

theorem pts : PtOk (par A) (par0 A) p 8 (pz A) 102 base (sqC A) (mlC A) A where
  fld := prods
  fld0 := prods0
  hal := by cases A <;> decide
  dbl := by cases A <;> decide +kernel
  add := by cases A <;> decide +kernel
  load := by cases A <;> decide +kernel
  tdbl := by cases A <;> decide +kernel
  tadd := by cases A <;> decide +kernel
  set := by cases A <;> decide +kernel
  aff := by cases A <;> decide +kernel

theorem load_chk : linChk (par A) 8 accS loadO (load 8 base) = some () := pts.load.ok.1

/-- A doubling, with its products in place. -/
def dblC (A : Vec := .ifma) : Prog isa := seqC (sqC A) (mlC A) (dblB 8 102 base A)

/-- An addition, with its products in place. -/
def addC (A : Vec := .ifma) : Prog isa := seqC (sqC A) (mlC A) (addB 8 102 base A)

theorem cst4 : 4 ≤ (par A).cst.length := by cases A <;> decide

theorem dbl_ok {s₀ : State} (hc : Ctx (par A) s₀) {X Y Z : Fin p} (hH : Holds 0 8 s₀ accK (accX X Y Z)) {X' Y' Z' : Fin p}
    (h1 : X' = 6 * (X * X - Z * Z * (Z * Z)) * (6 * (X * X - Z * Z * (Z * Z))) - 32 * X * Y * Y)
    (h2 : Y' = 6 * (X * X - Z * Z * (Z * Z)) * (16 * X * Y * Y - X') - 64 * Y * Y * Y * Y) (h3 : Z' = 4 * Y * Z) :
    WP isa (dblC A) s₀ fun s => Vs (par A) s₀ s ∧ Holds 0 8 s accK (accX X' Y' Z') :=
  WP.mono (pts.dbl_ok hc hH h1 h2 h3) fun _ ⟨v, _, h⟩ => ⟨v, h⟩

theorem add_ok {s₀ : State} (hc : Ctx (par A) s₀) {X Y Z x y : Fin p} (hH : Holds 0 8 s₀ entK (addX X Y Z x y)) {X' Y' Z' h r : Fin p}
    (hh : h = x * (Z * Z) - X) (hr : r = 2 * (y * Z * (Z * Z)) - 2 * Y)
    (h1 : X' = r * r - 4 * h * h * h - 8 * X * h * h) (h2 : Y' = r * (4 * X * h * h - X') - 8 * Y * h * h * h) (h3 : Z' = 2 * Z * h) :
    WP isa (addC A) s₀ fun s => Vs (par A) s₀ s ∧ Holds 0 8 s accK (accX X' Y' Z') :=
  WP.mono (pts.add_ok hc hH hh hr h1 h2 h3) fun _ ⟨v, _, h⟩ => ⟨v, h⟩

end VG.Proof.Fe48.X86_64.P384

/-!
# P-384 on x86-64 with AVX512_IFMA or AVX2: field elements between words and the vectors' slots
-/

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Spec.P384 (p)
open VG.Proof.Mont VG.Proof.Mont.X86_64 VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Proof.MlKem.X86_64 (WP.keep)

variable {A : Vec}

/-- Elements in slots of the vectors' part of the working space, the entry's not. -/
def InSlots (K : List Ent) : Prop := ∀ a ∈ K, 110 ≤ a.b ∧ a.b ≤ 126 ∧ a.k < 4

instance (K : List Ent) : Decidable (InSlots K) := inferInstanceAs (Decidable (∀ a ∈ K, 110 ≤ a.b ∧ a.b ≤ 126 ∧ a.k < 4))

theorem holds_unch {s t : State} {base : Addr} {W : List (Nat × Nat)} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base)
    (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, 3264 ≤ w.1 ∨ w.1 + w.2 ≤ 2496) {K : List Ent} (hK : InSlots K) {x : Nat → Fin p}
    (h : Holds 0 8 s K x) : Holds 0 8 t K x := fun i hi => by
  have ha : K.getD i .zero ∈ K := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
  obtain ⟨h1, h2, h3⟩ := hK _ ha
  exact hd_unch hs ht hU ⟨by omega, by omega, h3⟩ (fun w hw j hj => by have := hW w hw; omega) (h i hi)

/-- The blocks' constants. -/
def KOk (base : Addr) (m : Mem) (A : Vec := .ifma) : Prop := ∀ i < (cst A).length, word m base (3296 + 8 * i) = BitVec.ofNat 64 ((cst A).getD i 0)

theorem cst_len : (cst A).length ≤ 30 := by cases A <;> decide

theorem KOk.unch {base : Addr} {m m' : Mem} (h : KOk base m A) {W : List (Nat × Nat)} (hU : Unch base W m m')
    (hW : ∀ w ∈ W, 3536 ≤ w.1 ∨ w.1 + w.2 ≤ 3296) : KOk base m' A := fun i hi => by
  have := cst_len (A := A)
  rw [hU.word (fun w hw => by have := hW w hw; omega) (by omega), h i hi]

theorem ctxG_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {cst : List Nat} (hz : 3296 + 8 * cst.length ≤ size)
    (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) (hk : ∀ i < cst.length, word s.mem base (3296 + 8 * i) = BitVec.ofNat 64 (cst.getD i 0))
    (hw : (par0 A).win ≤ size) (hx : ∀ w ∈ xz A, w.1 + w.2 ≤ size ∧ (w.1 + w.2 ≤ 3296 ∨ 3296 + 8 * cst.length ≤ w.1)) : Ctx { par0 A with cst } s := by
  have hn := hs.nowrap
  have hin : ∀ d n, d + n ≤ size → 0 < n → InRegions s.wr (base + BitVec.ofNat 64 d) n := fun d n hd h0 =>
    ⟨⟨base, size⟩, hs.wr, Offset.contains_base base hd (by omega)⟩
  refine ⟨fun d hd => ?_, (by cases A <;> decide : (par0 A).win < 2 ^ 62), fun b d _ _ hd => absurd (show d + 32 ≤ 0 from hd) (by omega),
    fun b d _ _ hd => absurd (show d + 32 ≤ 0 from hd) (by omega), fun d hd => ?_, fun d hd z hz' => ?_, fun i hi => ?_, (by decide : Reg.r10 ≠ .rdi)⟩
  · rw [hs.rdi]; exact hin _ _ (Nat.le_trans hd hw) (by decide)
  · dsimp only at hd
    show InRegions _ (s.gpr .r10 + _) 32
    rw [h10, Offset.add_add]
    obtain ⟨r, hr, hc⟩ := hin (3296 + d) 32 (by omega) (by decide)
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  · dsimp only at hd
    show Mem.Sep (s.gpr .r10 + _) 32 (s.gpr .rdi + BitVec.ofNat 64 z.1) z.2
    rw [h10, hs.rdi, Offset.add_add]
    rcases List.mem_cons.1 (show z ∈ (2240, 1056) :: xz A from hz') with rfl | h
    · exact Offset.sep base (Or.inr (by omega)) (by omega) (by omega)
    · have := hx z h
      exact Offset.sep base (by omega) (by omega) (by omega)
  · show s.mem.readW (s.gpr .r10 + _) 64 = _
    rw [h10, Offset.add_add]; exact hk i hi

theorem win_le : (par0 A).win ≤ wz A := by cases A <;> decide

theorem wz_le : 3536 ≤ wz A := by cases A <;> decide

theorem ctx0_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hz : wz A ≤ size)
    (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) (hk : KOk base s.mem A) : Ctx (par0 A) s :=
  ctxG_ok hs (cst := cst A) (by have := cst_len (A := A); have := wz_le (A := A); omega) h10 hk (Nat.le_trans win_le hz) (fun w hw => by
    have := cst_len (A := A)
    have h := xz_at w hw
    have : w.1 + w.2 ≤ wz A := (by cases A <;> decide : ∀ w ∈ xz A, w.1 + w.2 ≤ wz A) w hw
    omega)

theorem ctx_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hz : wz A ≤ size)
    (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) (hk : KOk base s.mem A) : Ctx (par A) s :=
  (ctx0_ok hs hz h10 hk).zs (by cases A <;> decide) (by cases A <;> decide)

/-- The constants, as a number. -/
theorem kok_of {base : Addr} {m : Mem} (h : wordsVal m base 3296 (kw A).length = knum A) : KOk base m A := by
  have e : (cst A).length = (kw A).length := by cases A <;> decide
  intro i hi
  rw [e] at hi
  apply BitVec.eq_of_toNat_eq
  rw [← wordsVal_word (o := 3296) hi, h, BitVec.toNat_ofNat]
  have : ∀ i < (kw A).length, knum A / 2 ^ (64 * i) % 2 ^ 64 = (cst A).getD i 0 % 2 ^ 64 := by cases A <;> decide +kernel
  exact this i hi

/-! ## Words into limbs -/

/-- The limbs of three words. -/
def l3 (a b c : BitVec 64) (i : Nat) : BitVec 64 :=
  match i with
  | 0 => a &&& BitVec.ofNat 64 (2 ^ 48 - 1)
  | 1 => (a >>> 48 ||| b <<< 16) &&& BitVec.ofNat 64 (2 ^ 48 - 1)
  | 2 => (b >>> 32 ||| c <<< 32) &&& BitVec.ofNat 64 (2 ^ 48 - 1)
  | _ => c >>> 16

theorem and48 (x : BitVec 64) : (x &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat = x.toNat % 2 ^ 48 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), Nat.and_two_pow_sub_one_eq_mod]

theorem l3_lt (a b c : BitVec 64) (i : Nat) : (l3 a b c i).toNat < 2 ^ 48 := by
  unfold l3
  split
  · rw [and48]; omega
  · rw [and48]; omega
  · rw [and48]; omega
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := c.isLt; omega

theorem l3_val (a b c : BitVec 64) : (l3 a b c 0).toNat + 2 ^ 48 * ((l3 a b c 1).toNat + 2 ^ 48 * ((l3 a b c 2).toNat +
    2 ^ 48 * (l3 a b c 3).toNat)) = a.toNat + 2 ^ 64 * (b.toNat + 2 ^ 64 * c.toNat) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  simp only [l3]
  rw [and48, and48, and48, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft]
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [show b.toNat * 2 ^ 16 % 2 ^ 64 = b.toNat % 2 ^ 48 * 2 ^ 16 by omega, show c.toNat * 2 ^ 32 % 2 ^ 64 = c.toNat % 2 ^ 32 * 2 ^ 32 by omega,
    shl_or (by omega), shl_or (by omega)]
  omega

/-- What four stores 32 bytes apart may write. -/
def w4 (o : Nat) : List (Nat × Nat) := [(o, 8), (o + 32, 8), (o + 64, 8), (o + 96, 8)]

/-- Four stores, 32 bytes apart. -/
theorem w4_mem {base : Addr} {size o : Nat} (hn : base.toNat + size ≤ 2 ^ 64) (ho : o + 104 ≤ size) (m : Mem) (v : Nat → BitVec 64) :
    (∀ i < 4, word ((((m.writeW (base + BitVec.ofNat 64 o) (v 0)).writeW (base + BitVec.ofNat 64 (o + 32)) (v 1)).writeW
      (base + BitVec.ofNat 64 (o + 64)) (v 2)).writeW (base + BitVec.ofNat 64 (o + 96)) (v 3)) base (o + 32 * i) = v i) ∧
    Unch base (w4 o) m ((((m.writeW (base + BitVec.ofNat 64 o) (v 0)).writeW (base + BitVec.ofNat 64 (o + 32)) (v 1)).writeW
      (base + BitVec.ofNat 64 (o + 64)) (v 2)).writeW (base + BitVec.ofNat 64 (o + 96)) (v 3)) := by
  have u (m : Mem) (d : Nat) (x : BitVec 64) (hd : d + 8 ≤ size) : Outside base d 8 m (m.writeW (base + BitVec.ofNat 64 d) x) :=
    writeW_outside m base x (by omega)
  have u1 := u m o (v 0) (by omega)
  have u2 := u (m.writeW (base + BitVec.ofNat 64 o) (v 0)) (o + 32) (v 1) (by omega)
  have u3 := u ((m.writeW (base + BitVec.ofNat 64 o) (v 0)).writeW (base + BitVec.ofNat 64 (o + 32)) (v 1)) (o + 64) (v 2) (by omega)
  have u4 := u (((m.writeW (base + BitVec.ofNat 64 o) (v 0)).writeW (base + BitVec.ofNat 64 (o + 32)) (v 1)).writeW
      (base + BitVec.ofNat 64 (o + 64)) (v 2)) (o + 96) (v 3) (by omega)
  refine ⟨fun i hi => ?_, ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [u4.word (by omega) (by omega), u3.word (by omega) (by omega), u2.word (by omega) (by omega)]
      exact word_writeW_self ..
    · rw [u4.word (by omega) (by omega), u3.word (by omega) (by omega)]
      exact word_writeW_self ..
    · rw [u4.word (by omega) (by omega)]
      exact word_writeW_self ..
    · exact word_writeW_self ..
  · exact (((u1.unch.trans u2.unch).trans u3.unch).trans u4.unch).mono (by simp [w4])

theorem split3_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {a o : Nat} (ha : a + 24 ≤ size) (ho : o + 104 ≤ size)
    (h9 : s.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1)) :
    WP isa (.block (split3 a o)) s fun t =>
      (∀ i < 4, word t.mem base (o + 32 * i) = l3 (word s.mem base a) (word s.mem base (a + 8)) (word s.mem base (a + 16)) i) ∧
        Unch base (w4 o) s.mem t.mem ∧ t.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1) := by
  have hdi := hs.rdi
  have hn := hs.nowrap
  have e (t : State) (d : Nat) : t.ea (sc d) = t.gpr .rdi + BitVec.ofNat 64 d := ea_sc t d
  have w (d : Nat) (hd : d + 8 ≤ size) : InRegions s.wr (base + BitVec.ofNat 64 d) 8 :=
    ⟨_, hs.wr, Offset.contains_base base hd (by omega)⟩
  have r (d : Nat) (hd : d + 8 ≤ size) : InRegions (s.rd ++ s.wr) (base + BitVec.ofNat 64 d) 8 :=
    let ⟨r, h, c⟩ := w d hd; ⟨r, List.mem_append_right _ h, c⟩
  obtain r0 := r a (by omega); obtain r1 := r (a + 8) (by omega); obtain r2 := r (a + 16) (by omega)
  obtain w0 := w o (by omega); obtain w1 := w (o + 32) (by omega); obtain w2 := w (o + 64) (by omega); obtain w3 := w (o + 96) (by omega)
  rw [split3]
  xrun [e, hdi, h9, r0, r1, r2, w0, w1, w2, w3]
  exact (w4_mem hs.nowrap ho s.mem (l3 (word s.mem base a) (word s.mem base (a + 8)) (word s.mem base (a + 16))))

/-- The limbs of six words as an element. -/
theorem hd_ent {t : State} {base : Addr} (hdi : t.gpr .rdi = base) {l : Nat} {m : Mem} {a : Nat}
    (h0 : ∀ i < 4, word t.mem base (2240 + 8 * l + 32 * i) = l3 (word m base a) (word m base (a + 8)) (word m base (a + 16)) i)
    (h1 : ∀ i < 4, word t.mem base (2368 + 8 * l + 32 * i) =
      l3 (word m base (a + 24)) (word m base (a + 32)) (word m base (a + 40)) i) :
    Hd 0 8 t ⟨102, l, 1⟩ (Fin.ofNat p (wordsVal m base a 6)) := by
  have ti (x : BitVec 64) (h : x.toNat < 2 ^ 48) : x.toInt = (x.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have e0 (j : Nat) (hj : j < 4) : pl 0 t (102 + j) l = ((l3 (word m base a) (word m base (a + 8)) (word m base (a + 16)) j).toNat : Int) := by
    rw [pl_slot hdi (by omega), show 32 * (102 + j - 32) + 8 * l = 2240 + 8 * l + 32 * j by omega, h0 j hj, ti _ (l3_lt _ _ _ _)]
  have e1 (j : Nat) (hj : j < 4) : pl 0 t (102 + (4 + j)) l =
      ((l3 (word m base (a + 24)) (word m base (a + 32)) (word m base (a + 40)) j).toNat : Int) := by
    rw [pl_slot hdi (by omega), show 32 * (102 + (4 + j) - 32) + 8 * l = 2368 + 8 * l + 32 * j by omega, h1 j hj, ti _ (l3_lt _ _ _ _)]
  have v0 := l3_val (word m base a) (word m base (a + 8)) (word m base (a + 16))
  have v1 := l3_val (word m base (a + 24)) (word m base (a + 32)) (word m base (a + 40))
  have b0 := l3_lt (word m base a) (word m base (a + 8)) (word m base (a + 16))
  have b1 := l3_lt (word m base (a + 24)) (word m base (a + 32)) (word m base (a + 40))
  refine ⟨fun j hj => ?_, ?_⟩
  · show _ ≤ pl 0 t (102 + j) l ∧ pl 0 t (102 + j) l ≤ _
    by_cases h : j < 4
    · rw [e0 j h]; have := b0 j; have := le_un 8; dsimp only; omega
    · obtain ⟨i, rfl⟩ : ∃ i, j = 4 + i := ⟨j - 4, by omega⟩
      rw [e1 i (by omega)]; have := b1 i; have := le_un 8; dsimp only; omega
  · have ev : numL (fun j => pl 0 t (102 + j) l) 8 = ((wordsVal m base a 6 : Nat) : Int) := by
      show pl 0 t (102 + 0) l + 2 ^ 48 * (pl 0 t (102 + 1) l + 2 ^ 48 * (pl 0 t (102 + 2) l + 2 ^ 48 * (pl 0 t (102 + 3) l +
        2 ^ 48 * (pl 0 t (102 + (4 + 0)) l + 2 ^ 48 * (pl 0 t (102 + (4 + 1)) l + 2 ^ 48 * (pl 0 t (102 + (4 + 2)) l +
        2 ^ 48 * (pl 0 t (102 + (4 + 3)) l + 2 ^ 48 * 0))))))) = _
      rw [e0 0 (by decide), e0 1 (by decide), e0 2 (by decide), e0 3 (by decide), e1 0 (by decide), e1 1 (by decide), e1 2 (by decide), e1 3 (by decide)]
      simp only [wordsVal, Nat.add_assoc, Nat.reduceAdd]
      clear e0 e1 h0 h1 b0 b1
      generalize (l3 _ _ _ 0).toNat = x0 at *
      omega
    show ofI p (numL (fun j => pl 0 t (102 + j) l) 8) = _
    rw [ev, ofI_natCast]

/-- What `entry` writes. -/
def eW : List (Nat × Nat) := w4 2240 ++ w4 2368 ++ w4 2248 ++ w4 2376

theorem entry_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hz : 3536 ≤ size) {a : Nat} (ha : a + 96 ≤ size)
    (ha' : a + 96 ≤ 2240 ∨ 3296 ≤ a) :
    WP isa (.block (entry a)) s fun t => (Hd 0 8 t ⟨102, 0, 1⟩ (Fin.ofNat p (wordsVal s.mem base a 6)) ∧
      Hd 0 8 t ⟨102, 1, 1⟩ (Fin.ofNat p (wordsVal s.mem base (a + 48) 6)) ∧ Unch base eW s.mem t.mem) ∧
      KeepRegs [.rax, .rcx, .rdx, .r8, .r9] s t := by
  have hn := hs.nowrap
  refine wpk _ ?_ rfl
  have sp {t : State} (ht : Scr t base size) (h9 : t.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1)) (b o : Nat) (hb : b + 24 ≤ size)
      (ho : o + 104 ≤ size) := WP.mono (wpk [.rax, .rcx, .rdx, .r8] (split3_ok ht hb ho h9) rfl) fun u ⟨⟨h, hu, h9⟩, k⟩ =>
        show (∀ i < 4, word u.mem base (o + 32 * i) = l3 (word t.mem base b) (word t.mem base (b + 8)) (word t.mem base (b + 16)) i) ∧
          Unch base (w4 o) t.mem u.mem ∧ u.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1) ∧ Scr u base size from
        ⟨h, hu, h9, ht.of_keepRegs k (by decide)⟩
  have kw {m m' : Mem} {W : List (Nat × Nat)} (h : Unch base W m m') (hW : ∀ w ∈ W, 2240 ≤ w.1 ∧ w.1 + w.2 ≤ 3296) (d : Nat) (hd : a ≤ d ∧ d + 8 ≤ a + 96) :
      word m' base d = word m base d := h.word (fun w hw => by have := hW w hw; omega) (by omega)
  have kl {m m' : Mem} {o : Nat} (h : Unch base (w4 o) m m') (d : Nat) (hd : d + 8 ≤ size)
      (hW : ∀ w ∈ w4 o, d + 8 ≤ w.1 ∨ w.1 + w.2 ≤ d) : word m' base d = word m base d := h.word hW (by omega)
  have e0 : entry a = [.mov .r9 (.imm (-1)), .shift .shr .r9 16] ++ (split3 a 2240 ++ (split3 (a + 24) 2368 ++ (split3 (a + 48) 2248 ++ split3 (a + 72) 2376))) := rfl
  rw [e0, WP.block_append_iff]
  have hd : WP isa (.block [.mov .r9 (.imm (-1)), .shift .shr .r9 16]) s fun t =>
      (t.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1) ∧ t.mem = s.mem) ∧ KeepRegs [.r9] s t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono hd fun t₀ ⟨⟨h9, hm⟩, k₀⟩ => ?_
  have h0 := hs.of_keepRegs k₀ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (sp h0 h9 a 2240 (by omega) (by omega)) fun t₁ ⟨l1, u1, h9, h1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sp h1 h9 (a + 24) 2368 (by omega) (by omega)) fun t₂ ⟨l2, u2, h9, h2⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sp h2 h9 (a + 48) 2248 (by omega) (by omega)) fun t₃ ⟨l3, u3, h9, h3⟩ => ?_
  refine WP.mono (sp h3 h9 (a + 72) 2376 (by omega) (by omega)) fun t₄ ⟨l4, u4, h9, h4⟩ => ?_
  have U1 := u1; have U2 := u1.trans u2; have U3 := U2.trans u3
  rw [hm] at U1 U2 U3 l1
  refine ⟨hd_ent h4.rdi (fun i hi => ?_) (fun i hi => ?_), hd_ent h4.rdi (fun i hi => ?_) (fun i hi => ?_), ?_⟩
  · rw [kl u4 _ (by omega) (by simp [w4]; omega), kl u3 _ (by omega) (by simp [w4]; omega), kl u2 _ (by omega) (by simp [w4]; omega)]
    exact l1 i hi
  · rw [kl u4 _ (by omega) (by simp [w4]; omega), kl u3 _ (by omega) (by simp [w4]; omega), l2 i hi,
      kw U1 (by simp [w4]) _ (by omega), kw U1 (by simp [w4]) _ (by omega), kw U1 (by simp [w4]) _ (by omega)]
  · rw [kl u4 _ (by omega) (by simp [w4]; omega), l3 i hi,
      kw U2 (by simp [w4]) _ (by omega), kw U2 (by simp [w4]) _ (by omega), kw U2 (by simp [w4]) _ (by omega)]
  · rw [l4 i hi, kw U3 (by simp [w4]) _ (by omega), kw U3 (by simp [w4]) _ (by omega), kw U3 (by simp [w4]) _ (by omega)]
  · exact (U3.trans u4).mono (by simp [eW, w4])

end VG.Proof.Fe48.X86_64.P384

/-!
# P-384 on x86-64 with AVX512_IFMA or AVX2: the points of the window method
-/

namespace VG.Proof.Fe48.X86_64.P384

open Spec.Weierstrass VG.Proof.Weierstrass

variable {C : Curve}

/-- The loop's addition of digit `j`'s point to `[32 S_{j+1}]P`, `j + 1 < J`, for an odd scalar between `2 n` and `3 n`:
the accumulator is not `O`, and the points differ. -/
theorem loop_noexc2 (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true)
    (hP0 : P ≠ .infinity) (hn2 : C.n % 2 = 1) (hn64 : 3 * C.n % 64 < 33) (hnb : 128 ≤ C.n)
    {J k j : Nat} (hk : k % 2 = 1) (hk2 : 2 * C.n < k) (hk3 : k < 3 * C.n) (hj : j + 1 < J) :
    mul (32 * OddWin.oS J k (j + 1)) P ≠ .infinity ∧ mul (32 * OddWin.oS J k (j + 1)) P ≠ OddWin.oddPt C P J k j := by
  have hs := OddWin.oS_step (J := J) (j := j) hk (by omega)
  have h1 := OddWin.oS_pos (J := J) (j := j + 1) hk hj
  have h0 := OddWin.oS_pos (J := J) (j := j) hk (by omega)
  have he := OddWin.oe_lt J k j
  -- no multiple of `n` is near `k` with the right parity
  have key : ∀ d : Nat, C.n ∣ d → 2 * C.n < d + 64 → d < 3 * C.n + 64 → d = 2 * C.n ∨ d = 3 * C.n := by
    rintro _ ⟨c, rfl⟩ h2 h3
    rcases Nat.lt_or_ge c 2 with h | h
    · have := Nat.mul_le_mul_left C.n (show c ≤ 1 by omega); omega
    · rcases Nat.lt_or_ge c 4 with h' | h'
      · rcases (by omega : c = 2 ∨ c = 3) with rfl | rfl
        · exact Or.inl (Nat.mul_comm _ _)
        · exact Or.inr (Nat.mul_comm _ _)
      · have := Nat.mul_le_mul_left C.n h'; omega
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [OddWin.oS_zero (J := J) hk (by omega)] at hs
    have h2 := OddWin.two_oq (J := J) hk (by omega)
    have hp : 32 ^ J = 64 * (32 ^ (J - 2) * 16) := by
      rw [show J = J - 2 + 2 by omega, Nat.pow_add, Nat.add_sub_cancel]; omega
    have hoe : OddWin.oe J k 0 = OddWin.oq J k % 32 := by simp [OddWin.oe]
    generalize OddWin.oS J k (0 + 1) = s1 at hs h1 ⊢
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hd := hO P hP hP0 _ h
      rcases key _ hd (by omega) (by omega) with h | h <;> omega
    · rw [OddWin.oddPt_zmul, ← zmul_natCast] at h
      have hd := Window5.zmul_dvd hC hO hP hP0 h
      have hd' : C.n ∣ 32 * s1 + 31 - 2 * OddWin.oe J k 0 := by
        refine Int.natCast_dvd_natCast.mp (?_ : (C.n : Int) ∣ _)
        rw [show ((32 * s1 + 31 - 2 * OddWin.oe J k 0 : Nat) : Int) = ((32 * s1 : Nat) : Int) - (2 * (OddWin.oe J k 0 : Int) - 31) by omega]
        exact hd
      rcases key _ hd' (by omega) (by omega) with h | h <;> omega
  · have hS := OddWin.oS_le_32 (J := J) (j := j) hk (by omega) hj1
    generalize OddWin.oS J k (j + 1) = s1 at hs h1 ⊢
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := OddWin.eq_of_dvd_lt (n := C.n) (x := ((32 * s1 : Nat) : Int)) (Int.natCast_dvd_natCast.mpr (hO P hP hP0 _ h))
        (by omega) (by omega)
      omega
    · rw [OddWin.oddPt_zmul, ← zmul_natCast] at h
      have := OddWin.eq_of_dvd_lt (Window5.zmul_dvd hC hO hP hP0 h) (by omega) (by omega)
      omega

/-- The sum of digit `j`'s point, with affine coordinates `(x, y)`, for an odd scalar between `2 n` and `3 n`. -/
theorem add_pt (hC : Law C) (ha : AM3 C) (hO : PrimeOrder C) (h2 : (2 : Fe C) ≠ 0) {P : Point C} (hP : onCurve C P = true)
    (hP0 : P ≠ .infinity) (hn2 : C.n % 2 = 1) (hn64 : 3 * C.n % 64 < 33) (hnb : 128 ≤ C.n)
    {J k j : Nat} (hk : k % 2 = 1) (hk2 : 2 * C.n < k) (hk3 : k < 3 * C.n) (hj : j + 1 < J) {X Y Z x y X' Y' Z' h r : Fe C}
    (hA : InvJ C X Y Z (mul (32 * OddWin.oS J k (j + 1)) P)) (hE : InvJ C x y 1 (OddWin.oddPt C P J k j))
    (hh : h = x * (Z * Z) - X) (hr : r = 2 * (y * Z * (Z * Z)) - 2 * Y)
    (h1 : X' = r * r - 4 * h * h * h - 8 * X * h * h) (h2' : Y' = r * (4 * X * h * h - X') - 8 * Y * h * h * h) (h3 : Z' = 2 * Z * h) :
    InvJ C X' Y' Z' (mul (OddWin.oS J k j) P) := by
  obtain ⟨n0, n1⟩ := loop_noexc2 hC hO hP hP0 hn2 hn64 hnb hk hk2 hk3 hj
  rw [← OddWin.win_add hC hP hk (by omega)]
  exact Fe48.X86_64.add_pt hC ha h2 (hC.onCurve_mul hP _) (OddWin.onCurve_oddPt hC hP J k j) n0 n1 hA hE hh hr h1 h2' h3

end VG.Proof.Fe48.X86_64.P384

/-!
# P-384 on x86-64 with AVX512_IFMA or AVX2: the window method's loop in vectors
-/

namespace VG.Proof.Fe48.X86_64.P384

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64
open VG.Proof.P256.X86_64.Ifma (Ctx)
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384
open VG.Impl.Mont.X86_64 (sc)
open VG.Spec.P384 (p)
open VG.Proof.Mont VG.Proof.Mont.X86_64

-- `Fin p` and `Fe Cv` are compared without evaluating `p`
attribute [local irreducible] VG.Spec.P384.p

abbrev Cv : Curve := Spec.P384.curve

variable {A : Vec}

/-- The vectors' part of the working space, `[2240, 3536)`, is apart from the window method's, and the products' other
parts from what they must keep. -/
structure VLay (K : JacWinCfg) (size : Nat) (A : Vec := .ifma) : Prop where
  lay : JacWinLay K size
  n6 : K.M.n = 6
  sz : 3536 ≤ size
  sl : ∀ x ∈ jwSlots K, x + 48 ≤ 2240 ∨ 3536 ≤ x
  tmp : K.M.tmp + 48 ≤ 2240 ∨ 3536 ≤ K.M.tmp
  mo : K.M.mo + 48 ≤ 2240 ∨ 3536 ≤ K.M.mo
  bits : K.bits + 5 * K.J ≤ 2240 ∨ 3536 ≤ K.bits
  ry : K.R.y = K.R.x + 48
  dy : K.D.y = K.D.x + 48
  imm : K.tbl + 240 < 2 ^ 31
  tv : K.tbl + 3840 ≤ 2240 ∨ 3536 ≤ K.tbl
  tt : K.M.tmp + 48 ≤ K.tbl ∨ K.tbl + 3840 ≤ K.M.tmp
  mt : K.M.mo + 48 ≤ K.tbl ∨ K.tbl + 3840 ≤ K.M.mo
  wz : wz A ≤ size
  xmo : ∀ w ∈ xz A, K.M.mo + 48 ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo
  xro : ∀ w ∈ xz A, ∀ x ∈ jwRo K, x + 48 ≤ w.1 ∨ w.1 + w.2 ≤ x
  xbits : ∀ w ∈ xz A, K.bits + 5 * K.J ≤ w.1 ∨ w.1 + w.2 ≤ K.bits
  xtbl : ∀ w ∈ xz A, K.tbl + 3840 ≤ w.1 ∨ w.1 + w.2 ≤ K.tbl
  xr : ∀ w ∈ xz A, K.R.x + 96 ≤ w.1 ∨ w.1 + w.2 ≤ K.R.x

/-- What the vectors' code writes is in `V`. -/
def VV (V : List (Nat × Nat)) (A : Vec := .ifma) : Prop := (2240, 1296) ∈ V ∧ ∀ w ∈ xz A, w ∈ V

theorem VLay.loopW {K : JacWinCfg} {size : Nat} (h : VLay K size A) : ∀ w ∈ jwLoopW K, w.1 + w.2 ≤ 2240 ∨ 3536 ≤ w.1 := by
  intro w hw
  have hw := jwLoopW_sub K w hw
  simp only [jwW, List.mem_append, List.mem_map, List.mem_singleton] at hw
  rcases hw with ⟨x, hx, rfl⟩ | rfl
  · rw [h.n6]; exact h.sl x (ws_mem hx)
  · rw [h.n6]; exact h.tmp

/-- The table of odd multiples, in affine coordinates and not in Montgomery's form. -/
def TblA (K : JacWinCfg) (base : Addr) (P : Point Cv) (m : Mem) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 16 → wordsVal m base (entS K i 0) 6 < p ∧ wordsVal m base (entS K i 1) 6 < p ∧
    InvJ Cv (Fin.ofNat p (wordsVal m base (entS K i 0) 6)) (Fin.ofNat p (wordsVal m base (entS K i 1) 6)) 1 (mul (2 * i - 1) P)

/-- What holds before the loop, since the state `s₀`. -/
structure VPr (K : JacWinCfg) (base : Addr) (size : Nat) (V : List (Nat × Nat)) (P : Point Cv) (k : Nat) (s₀ t : State) : Prop where
  scr : Scr t base size
  mod : ModOkW K.M size Cv.p t.mem base
  fix : JacWinFixedO K Cv base t P k
  tbl : TblA K base P t.mem
  keep : KeepRegs (powClob 6) s₀ t
  unch : Unch base (jwW K ++ V) s₀.mem t.mem

/-- What holds between the loop's steps, since the state `s₀`. -/
structure VFr (K : JacWinCfg) (base : Addr) (size : Nat) (V : List (Nat × Nat)) (P : Point Cv) (k : Nat) (s₀ t : State) (A : Vec := .ifma) : Prop
    extends VPr K base size V P k s₀ t where
  kok : KOk base t.mem A

theorem VPr.next {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ s t : State}
    (hL : VLay K size A) (hV : VV V A) (h : VPr K base size V P k s₀ s) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hk : KeepRegs (powClob 6) s t) (hW : ∀ w ∈ W, w ∈ jwLoopW K ∨ 2240 ≤ w.1 ∧ w.1 + w.2 ≤ 3536 ∨ w ∈ xz A) : VPr K base size V P k s₀ t := by
  have hs := h.scr.of_keepRegs hk (by decide)
  have hn := hs.nowrap
  have hz := hL.sz
  have hJ := hL.lay
  refine ⟨hs, ?_, ?_, ?_, h.keep.trans hk, ?_⟩
  · refine h.mod.unch hU (fun w hw => ?_) hn
    rcases hW w hw with h' | h' | h'
    · exact hJ.w_mo h.mod w (jwLoopW_sub K w h')
    · have := hL.mo; rw [hL.n6]; omega
    · have := hL.xmo w h'; rw [hL.n6]; omega
  · refine fixedO_unch hJ h.fix hU hn (fun x hx w hw => ?_) (fun w hw => ?_)
    · rcases hW w hw with h' | h' | h'
      · exact hJ.ro_w hx w (jwLoopW_sub K w h')
      · have := hL.sl x (ro_mem hx); rw [hL.n6]; omega
      · have := hL.xro w h' x hx; rw [hL.n6]; omega
    · rcases hW w hw with h' | h' | h'
      · exact hJ.bits_w w (jwLoopW_sub K w h')
      · have := hL.bits; omega
      · have := hL.xbits w h'; omega
  · intro i h1 h16
    have e (c : Nat) (hc : c < 5) : wordsVal t.mem base (entS K i c) 6 = wordsVal s.mem base (entS K i c) 6 := by
      have hg : 5 * (i - 1) + c < 80 := by omega
      have := jgWord_unch hJ hU hn (i := 5 * (i - 1) + c) (by omega) (fun w hw => by
        rcases hW w hw with h' | h' | h'
        · exact loopW_apart hJ hg w h'
        · have := hL.sl _ (jg_mem (K := K) (i := 5 * (i - 1) + c) (by omega)); rw [hL.n6]; omega
        · have := hL.xtbl w h'; unfold jg; rw [hL.n6]; omega)
      rw [hL.n6] at this; exact this
    rw [e 0 (by decide), e 1 (by decide)]
    exact h.tbl i h1 h16
  · refine (h.unch.trans hU).cover fun w hw => ?_
    rcases List.mem_append.1 hw with h' | h'
    · exact ⟨w, h', Nat.le_refl _, Nat.le_refl _⟩
    · rcases hW w h' with h' | h' | h'
      · exact ⟨w, List.mem_append_left _ (jwLoopW_sub K w h'), Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, List.mem_append_right _ hV.1, by simpa using h'.1, by dsimp only; omega⟩
      · exact ⟨w, List.mem_append_right _ (hV.2 w h'), Nat.le_refl _, Nat.le_refl _⟩

theorem VFr.next {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ s t : State}
    (hL : VLay K size A) (hV : VV V A) (h : VFr K base size V P k s₀ s A) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hk : KeepRegs (powClob 6) s t) (hW : ∀ w ∈ W, w ∈ jwLoopW K ∨ 2240 ≤ w.1 ∧ w.1 + w.2 ≤ 3296 ∨ w ∈ xz A) : VFr K base size V P k s₀ t A :=
  ⟨h.toVPr.next hL hV hU hk fun w hw => (hW w hw).imp id fun h => h.imp (fun h => ⟨h.1, by omega⟩) id, h.kok.unch hU fun w hw => by
    rcases hW w hw with h' | h' | h'
    · have := hL.loopW w h'; omega
    · omega
    · have := xz_at w h'; omega⟩

open VG.Proof.X25519.X86_64 (Keeps)

theorem scalClob : ∀ r ∈ [Reg.rax, .rcx, .rdx, .r8, .rbx, .r9, .r10, .r11], r ∈ powClob 6 := by decide

theorem ofNat_neg {y : Nat} (hy : y < p) : (Fin.ofNat p ((0 + p - y) % p) : Fin p) = -Fin.ofNat p y := by
  apply Fin.ext
  simp only [Fin.ofNat, Fin.neg_def, Nat.zero_add, Nat.mod_eq_of_lt hy, Nat.mod_mod]

/-- Digit `j`'s entry, in affine coordinates, and whether it is negated. -/
theorem vent_ok {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ s : State} {j : Nat}
    (hL : VLay K size A) (hV : VV V A) (h : VFr K base size V P k s₀ s A) (hone : K.one < 2 ^ (64 * K.M.n)) (hj1 : 1 ≤ j) (hj : j - 1 < K.J)
    (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.seq (.block (([.alu .sub .rbx (.imm 1)] : List Instr) ++ K.digitO ++ K.selectA)) (.block K.tc.negY)) s fun t =>
      VFr K base size V P k s₀ t A ∧ t.gpr .rbx = BitVec.ofNat 64 (j - 1) ∧
        Unch base (jwLoopW K) s.mem t.mem ∧
        InvJ Cv (Fin.ofNat p (wordsVal t.mem base K.E.x 6)) (Fin.ofNat p (wordsVal t.mem base (K.E.x + 48) 6)) 1 (OddWin.oddPt Cv P K.J k (j - 1)) := by
  have hJ := hL.lay
  have hJ4 := hJ.J
  have hn := h.scr.nowrap
  have hbl := hJ.bits
  obtain ⟨tx, ty, -, -, -⟩ := hJ.TS_eq
  rw [List.append_assoc]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (decRbx_ok s hj1 (by omega) hb) fun a ⟨ab, ka⟩ => ?_
  have Fa := h.next hL hV (W := []) (t := a) (by rw [ka.2.1]; exact Unch.refl _ _ _) ((Keeps.regs ka).mono (by decide)) (by simp)
  rw [WP.block_append_iff]
  have ha16 := magO_pos (Window5.nib_lt (OddWin.oq K.J k) (j - 1))
  refine WP.mono (digitO_ok K Fa.scr (k := OddWin.oq K.J k) (j := j - 1) (N := 5 * K.J) (by omega) hbl ab Fa.fix.bits) fun b ⟨_, r8, kb⟩ => ?_
  have Fb := Fa.next hL hV (W := []) (t := b) (by rw [kb.2.1]; exact Unch.refl _ _ _) ((Keeps.regs kb).mono (by decide)) (by simp)
  refine WP.mono (jselectA_ok hJ Fb.scr r8 ha16.2 hone) fun c ⟨ec, _, kc, Oc⟩ => ?_
  have Uc : Unch base (jwLoopW K) b.mem c.mem := (outside_grid5 (b := 80) Oc).mono fun w hw => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw; exact T_loopW K (List.mem_range.mp hc)
  have Fc := Fb.next hL hV Uc (kc.mono (by decide)) (fun w hw => Or.inl hw)
  have cb : c.gpr .rbx = BitVec.ofNat 64 (j - 1) := by rw [kc.gpr _ (by decide), kb.1 _ (by decide), ab]
  have e0 := ec 0 (by decide)
  have e1 := ec 1 (by decide)
  rw [ite_eq_left_of_eq_true _ _ (eq_true ha16.1)] at e0 e1
  obtain ⟨l0, l1, I⟩ := Fb.tbl _ ha16.1 ha16.2
  rw [hL.n6] at e0 e1
  have cy : wordsVal c.mem base K.E.y K.M.n < Cv.p := by rw [← ty, hL.n6]; exact e1 ▸ l1
  refine WP.mono (jnegYO_ok hJ Fc.fix (by omega) (JFrame.refl Fc.scr Fc.mod) cb cy) fun t ⟨_, Ut, kt, keepT, keepY⟩ => ?_
  have Ut' : Unch base (jwLoopW K) c.mem t.mem := Ut.mono fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact other_loopW (by jw_mem)
    · exact tmp_loopW
    · exact T_loopW K (c := 1) (by decide)
  have Ft := Fc.next hL hV Ut' (kt.mono (by rw [hL.n6]; decide)) (fun w hw => Or.inl hw)
  refine ⟨Ft, by rw [kt.gpr _ (by rw [hL.n6]; decide)]; exact cb, ?_, ?_⟩
  · have := (Uc.trans Ut').mono (W' := jwLoopW K) (by simp)
    rwa [kb.2.1, ka.2.1] at this
  · obtain t0 := keepT 0 (by decide) (by decide)
    rw [← tx, show TS K 0 + 48 = TS K 1 by show jg K 80 + 48 = jg K 81; unfold jg; rw [hL.n6]]
    rw [hL.n6] at t0 keepY
    rw [← ty] at keepY
    replace keepY : wordsVal t.mem base (TS K 1) 6 = if decide (Window5.nib (OddWin.oq K.J k) (j - 1) < 16) = true then
        (0 + p - wordsVal c.mem base (TS K 1) 6) % p else wordsVal c.mem base (TS K 1) 6 := keepY
    have e0' : wordsVal c.mem base (TS K 0) 6 = _ := e0
    have e1' : wordsVal c.mem base (TS K 1) 6 = _ := e1
    rw [t0, keepY, e0', e1', OddWin.oddPt, show OddWin.oe K.J k (j - 1) = Window5.nib (OddWin.oq K.J k) (j - 1) from rfl]
    have hlt := Window5.nib_lt (OddWin.oq K.J k) (j - 1)
    generalize Window5.nib (OddWin.oq K.J k) (j - 1) = v at *
    by_cases hv : v < 16
    · have hm : magO v = 16 - v := by unfold magO; exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ 16 ≤ v)), show 31 - 2 * v = 2 * magO v - 1 by omega]
      simp only [decide_eq_true hv, ↓reduceIte]
      rw [ofNat_neg (show _ < p from l1)]
      exact I.negY
    · have hm : magO v = v - 15 := by unfold magO; exact ite_eq_left_of_eq_true _ _ (eq_true (by omega))
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : 16 ≤ v)), show 2 * v - 31 = 2 * magO v - 1 by omega]
      simp only [decide_eq_false hv, Bool.false_eq_true, ↓reduceIte]
      exact I

/-! ## The accumulator -/

open VG.Proof.P256.X86_64.Ifma (envOf)
open VG.Proof.Fe48.X86_64 (Holds Hd pl leafP pl_reg)

/-- What is known of the scalar at the end: odd, between `2 n` and `3 n`. -/
def KIn (k : Nat) : Prop := k % 2 = 1 ∧ 2 * Cv.n < k ∧ k < 3 * Cv.n

theorem VFr.ctx {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ s : State} (hL : VLay K size A)
    (h : VFr K base size V P k s₀ s A) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) : Ctx (par A) s := ctx_ok h.scr hL.wz h10 h.kok

/-- What the vectors' blocks keep. -/
theorem VFr.vs {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ s t : State} (hL : VLay K size A)
    (hV : VV V A) (h : VFr K base size V P k s₀ s A) (v : Vs (par A) s t) : VFr K base size V P k s₀ t A :=
  h.next hL hV (W := (2496, 800) :: xz A) (by have := v.mem; rw [h.scr.rdi] at this; exact this)
    ⟨fun r _ => by rw [v.gpr], v.rd, v.wr⟩ fun w hw => by
      rcases List.mem_cons.1 hw with rfl | h
      · exact .inr (.inl (by decide))
      · exact .inr (.inr h)

/-- The entry's slot: a point and zeros. -/
def e4 (x y : Fin p) (i : Nat) : Fin p :=
  match i with
  | 0 => x
  | 1 => y
  | _ => 0

def E4 (x y : Fin p) (s : State) : Prop := Holds 0 8 s [⟨102, 0, 1⟩, ⟨102, 1, 1⟩, ⟨102, 2, 1⟩, ⟨102, 3, 1⟩] (e4 x y)

def Z23 (s : State) : Prop := ∃ x y, E4 x y s

/-- The accumulator in the registers and slots, as a doubling takes it: `[e]P` where `v` holds. -/
def Acc (K : List Ent) (o : Nat) (Q : Point Cv) (v : Prop) (t : State) : Prop :=
  ∃ X Y Z : Fin p, Holds 0 8 t K (fun i => accX X Y Z (i + o)) ∧ (v → InvJ Cv X Y Z Q)

/-- The entry is kept where only the blocks' slots change. -/
theorem E4.unch {s t : State} {base : Addr} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)}
    (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 2240 ∨ 2496 ≤ w.1) {x y : Fin p} (h : E4 x y s) : E4 x y t := by
  have key (l : Nat) (hl : l < 4) {z : Fin p} (h : Hd 0 8 s ⟨102, l, 1⟩ z) : Hd 0 8 t ⟨102, l, 1⟩ z :=
    hd_unch hs ht hU ⟨(by decide : 32 ≤ 102), (by decide : 102 + 8 ≤ 2 ^ 20), hl⟩ (fun w hw j hj => by have := hW w hw; dsimp only; omega) h
  exact lt4 (key 0 (by decide) (h 0 (by decide))) (key 1 (by decide) (h 1 (by decide))) (key 2 (by decide) (h 2 (by decide)))
    (key 3 (by decide) (h 3 (by decide)))

/-- An entry over another. -/
theorem E4.entry {s t : State} {base : Addr} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) (hU : Unch base eW s.mem t.mem)
    (h : Z23 s) {x y : Fin p} (hx : Hd 0 8 t ⟨102, 0, 1⟩ x) (hy : Hd 0 8 t ⟨102, 1, 1⟩ y) : E4 x y t := by
  obtain ⟨x', y', h⟩ := h
  have key (l : Nat) (hl : l < 4) (h2 : 2 ≤ l) {z : Fin p} (h : Hd 0 8 s ⟨102, l, 1⟩ z) : Hd 0 8 t ⟨102, l, 1⟩ z :=
    hd_unch hs ht hU ⟨(by decide : 32 ≤ 102), (by decide : 102 + 8 ≤ 2 ^ 20), hl⟩ (fun w hw j hj => by
      simp only [eW, w4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      dsimp only
      rcases hw with (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl) <;>
        dsimp only <;> omega) h
  exact lt4 hx hy (key 2 (by decide) (by decide) (h 2 (by decide))) (key 3 (by decide) (by decide) (h 3 (by decide)))

section
variable {K : JacWinCfg} {base : Addr} {size : Nat} {V : List (Nat × Nat)} {P : Point Cv} {k : Nat} {s₀ : State}

theorem E4.vs {s t : State} (hs : s.gpr .rdi = base) (v : Vs (par A) s t) {x y : Fin p} (h : E4 x y s) : E4 x y t :=
  h.unch hs (by rw [v.gpr]; exact hs) (W := (2496, 800) :: xz A) (by have := v.mem; rw [hs] at this; exact this) fun w hw => by
    rcases List.mem_cons.1 hw with rfl | h
    · exact .inr (by decide)
    · have := xz_at w h; omega

/-- Five doublings. -/
theorem vdbls_ok (hL : VLay K size A) (hV : VV V A) (hC : Law Cv) (ha : AM3 Cv) (h2 : (2 : Fe Cv) ≠ 0)
    (hP : onCurve Cv P = true) {v : Prop} {e : Nat} {s : State} (h : VFr K base size V P k s₀ s A) {x y : Fin p} (hz : E4 x y s)
    (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) (h11 : s.gpr .r11 = BitVec.ofNat 64 5) (hA : Acc accK 0 (mul e P) v s) :
    WP isa (.loop (.seq (dblC A) (.block [.alu .sub .r11 (.imm 1)])) .ne) s fun t => VFr K base size V P k s₀ t A ∧ E4 x y t ∧
      t.gpr .r10 = base + BitVec.ofNat 64 3296 ∧ t.gpr .rbx = s.gpr .rbx ∧ Acc accK 0 (mul (32 * e) P) v t := by
  refine countLoop_ok (n := 5) (Inv := fun i t => VFr K base size V P k s₀ t A ∧ E4 x y t ∧ t.gpr .r10 = base + BitVec.ofNat 64 3296 ∧
    t.gpr .rbx = s.gpr .rbx ∧ t.gpr .r11 = BitVec.ofNat 64 i ∧ Acc accK 0 (mul (2 ^ (5 - i) * e) P) v t)
    (fun i a h1 h5 ⟨Fa, za, a10, ab, a11, X, Y, Z, hX, hQ⟩ => ?_)
    (fun t ⟨Ft, zt, t10, tb, _, h⟩ => ⟨Ft, zt, t10, tb, h⟩) (by decide)
    ⟨h, hz, h10, rfl, h11, by rw [show 2 ^ (5 - 5) * e = e by omega]; exact hA⟩
  refine WP.seq (WP.mono (dbl_ok (Fa.ctx hL a10) hX rfl rfl rfl) fun b ⟨vb, hb⟩ => ?_)
  have Fb := Fa.vs hL hV vb
  refine WP.mono (vk rfl (dec11_ok b h1 h5 (by rw [vb.gpr]; exact a11))) fun t ⟨⟨⟨t11, tz, tm⟩, kt⟩, tv⟩ => ?_
  have Ft := Fb.next hL hV (W := []) (t := t) (by rw [tm]; exact Unch.refl _ _ _) (kt.mono (by decide)) (by simp)
  refine ⟨⟨Ft, ?_, by rw [kt.gpr _ (by decide), vb.gpr]; exact a10, by rw [kt.gpr _ (by decide), vb.gpr]; exact ab, t11, _, _, _,
    holds_vk tv tm (kt.gpr _ (by decide)) hb, fun hv => ?_⟩, tz⟩
  · exact holds_vk tv tm (kt.gpr _ (by decide)) (za.vs Fa.scr.rdi vb)
  · have := dbl_pt hC ha h2 (hC.onCurve_mul hP (2 ^ (5 - i) * e)) (hQ hv) rfl rfl rfl
    rwa [hC.add_mul_mul hP, show 2 ^ (5 - i) * e + 2 ^ (5 - i) * e = 2 ^ (5 - (i - 1)) * e by
      rw [show 5 - (i - 1) = 5 - i + 1 by omega, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_two]] at this

theorem ptr_ok (s : State) (l : List Instr) (Q : State → Prop)
    (h : ∀ t, t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 3296 → t.mem = s.mem → KeepRegs [.r10] s t →
      (∀ r k, (envOf t).v r k = (envOf s).v r k) → WP isa (.block l) t Q) : WP isa (.block (ptr ++ l)) s Q := by
  rw [WP.block_append_iff]
  have : WP isa (.block ptr) s fun t => (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 3296 ∧ t.mem = s.mem) ∧ KeepRegs [.r10] s t := by
    refine wpk _ ?_ rfl
    unfold ptr
    have e : (BitVec.ofNat 32 KB).signExtend 64 = BitVec.ofNat 64 3296 := by decide
    xrun [e]
  exact WP.mono (vk rfl this) fun t ⟨⟨⟨a, b⟩, c⟩, d⟩ => h t a b c d

theorem r11_ok (s : State) : WP isa (.block [.mov32 .r11 (.imm 5)]) s fun t =>
    (t.gpr .r11 = BitVec.ofNat 64 5 ∧ t.mem = s.mem) ∧ KeepRegs [.r11] s t := by
  refine wpk _ ?_ rfl
  xrun []

/-- The loop's invariant at `rbx = j`. -/
structure VInv (K : JacWinCfg) (base : Addr) (size : Nat) (V : List (Nat × Nat)) (P : Point Cv) (k : Nat) (s₀ : State) (j : Nat) (t : State)
    (A : Vec := .ifma) : Prop where
  fr : VFr K base size V P k s₀ t A
  z : Z23 t
  rbx : t.gpr .rbx = BitVec.ofNat 64 j
  ptr : t.gpr .r10 = base + BitVec.ofNat 64 3296
  acc : Acc accS 4 (mul (OddWin.oS K.J k j) P) (KIn k) t

theorem vstep_ok (hL : VLay K size A) (hV : VV V A) (hC : Law Cv) (ha : AM3 Cv) (hO : PrimeOrder Cv) (h2 : (2 : Fe Cv) ≠ 0)
    (hP : onCurve Cv P = true) (hP0 : P ≠ .infinity) (hone : K.one < 2 ^ (64 * K.M.n)) {j : Nat} (hj1 : 1 ≤ j) (hjJ : j < K.J)
    {s : State} (h : VInv K base size V P k s₀ j s A) :
    WP isa (step K A).inline s fun t => VInv K base size V P k s₀ (j - 1) t A ∧ t.zf = some (decide (j - 1 = 0)) := by
  obtain ⟨X, Y, Z, hX, hQ⟩ := h.acc
  have hJ := hL.lay
  have hz := hL.sz
  have e0 : (step K A).inline = .seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.digitO ++ K.selectA)) (.seq (.block K.tc.negY)
    (.seq (.block (entry K.E.x ++ ptr ++ load 8 SLOTS ++ [.mov32 .r11 (.imm 5)])) (.seq (.loop (.seq (dblC A) (.block [.alu .sub .r11 (.imm 1)])) .ne)
      (.seq (addC A) (.block [.alu .test .rbx (.reg .rbx)]))))) := by cases A <;> rfl
  rw [e0, WP.seq_iff]
  have hj4 := hJ.J
  have hV1 := WP.seq_iff.1 (vent_ok hL hV h.fr hone hj1 (by omega) h.rbx)
  refine WP.mono hV1 fun a ha' => WP.seq (WP.mono ha' ?_)
  clear ha' a
  intro a ⟨Fa, ab, Ua, hE⟩
  have hdi := h.fr.scr.rdi
  have adi := Fa.scr.rdi
  have hlw := hL.loopW
  have Ka : Holds 0 8 a accS fun i => accX X Y Z (i + 4) := holds_unch hdi adi Ua (fun w hw => by have := hlw w hw; omega) (by decide) hX
  obtain ⟨xa, ya, za⟩ := h.z
  have Za := za.unch hdi adi Ua fun w hw => by have := hlw w hw; omega
  -- the entry into its slot, and the accumulator into the registers
  have hT := hJ.T_mem
  have sx := hL.sl _ hT.1
  have sy := hL.sl _ hT.2.1
  have ey : K.E.y = K.E.x + 48 := by show K.T + 8 * K.M.n = K.T + 48; rw [hL.n6]
  have lx := hJ.le hT.2.1
  rw [hL.n6, ey] at lx
  rw [ey] at sy
  apply WP.seq
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (entry_ok Fa.scr hz (a := K.E.x) (by omega) (by omega)) fun b ⟨⟨bx, bY, Ub⟩, kb⟩ => ?_
  have Fb := Fa.next hL hV Ub (kb.mono (by decide)) (by simp [eW, w4])
  have bdi := Fb.scr.rdi
  have Eb := E4.entry adi bdi Ub ⟨xa, ya, Za⟩ bx bY
  have Kb : Holds 0 8 b accS fun i => accX X Y Z (i + 4) :=
    holds_unch adi bdi Ub (by simp [eW, w4]) (by decide) Ka
  refine ptr_ok b _ _ fun c c10 cm kc cv => ?_
  have Fc := Fb.next hL hV (W := []) (t := c) (by rw [cm]; exact Unch.refl _ _ _) (kc.mono (by decide)) (by simp)
  rw [bdi] at c10
  have Ec : E4 _ _ c := holds_vk cv cm (kc.gpr _ (by decide)) Eb
  have Kc := holds_vk cv cm (kc.gpr _ (by decide)) Kb
  rw [WP.block_append_iff]
  refine WP.mono (lin_ok (show (0 : Nat) < 32 by decide) (Fc.ctx hL c10) Kc load_chk) fun d ⟨⟨_, rd⟩, Kd⟩ => ?_
  have vd := rd.vs (Fc.ctx hL c10).small
  have Fd := Fc.vs hL hV vd
  have Ed := Ec.vs Fc.scr.rdi vd
  refine WP.mono (vk rfl (r11_ok d)) fun e ⟨⟨⟨e11, em⟩, ke⟩, ev⟩ => ?_
  have Fe := Fd.next hL hV (W := []) (t := e) (by rw [em]; exact Unch.refl _ _ _) (ke.mono (by decide)) (by simp)
  have Ee : E4 _ _ e := holds_vk ev em (ke.gpr _ (by decide)) Ed
  have Ke := holds_vk ev em (ke.gpr _ (by decide)) Kd
  have Ke' : Holds 0 8 e accK (accX X Y Z) := holds_le Ke (by decide) (loadX 8 102 X Y Z)
  apply WP.seq
  refine WP.mono (vdbls_ok hL hV hC ha h2 hP Fe Ee (by rw [ke.gpr _ (by decide), vd.gpr]; exact c10) e11 ⟨X, Y, Z, Ke', hQ⟩)
    fun f ⟨Ff, Ef, f10, fb, X1, Y1, Z1, Kf, Qf⟩ => ?_
  -- the addition
  have Kf' : Holds 0 8 f entK (addX X1 Y1 Z1 (Fin.ofNat p (wordsVal a.mem base K.E.x 6)) (Fin.ofNat p (wordsVal a.mem base (K.E.x + 48) 6))) := by
    intro i hi
    rcases lt11 (show i < 11 from hi) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Kf 4 (by decide)
    · exact Kf 5 (by decide)
    · exact Kf 6 (by decide)
    · exact Kf 7 (by decide)
    · exact Kf 8 (by decide)
    · exact Kf 9 (by decide)
    · exact Kf 10 (by decide)
    · exact Ef 0 (by decide)
    · exact Ef 1 (by decide)
    · exact Ef 2 (by decide)
    · exact Ef 3 (by decide)
  apply WP.seq
  refine WP.mono (add_ok (Ff.ctx hL f10) Kf' rfl rfl rfl rfl rfl) fun g ⟨vg, Kg⟩ => ?_
  have Fg := Ff.vs hL hV vg
  have Eg := Ef.vs Ff.scr.rdi vg
  have gb : g.gpr .rbx = BitVec.ofNat 64 (j - 1) := by
    rw [vg.gpr, fb, ke.gpr _ (by decide), vd.gpr, kc.gpr _ (by decide), kb.gpr _ (by decide)]; exact ab
  refine WP.mono (vk rfl (testRbx_ok g (by omega) gb)) fun t ⟨⟨tz, kt⟩, tv⟩ => ?_
  have Ft := Fg.next hL hV (W := []) (t := t) (by rw [kt.2.1]; exact Unch.refl _ _ _) ((Keeps.regs kt).mono (by decide)) (by simp)
  have Et : E4 _ _ t := holds_vk tv kt.2.1 (kt.1 _ (by decide)) Eg
  have Kt := holds_vk tv kt.2.1 (kt.1 _ (by decide)) Kg
  have Kt' : Holds 0 8 t accS fun i => accX _ _ _ (i + 4) := fun i hi => by
    have hi : i < 7 := hi
    have := Kt (i + 4) (show i + 4 < 11 by omega)
    rwa [show accK.getD (i + 4) .zero = accS.getD i .zero from rfl] at this
  have hb : t.gpr .rbx = BitVec.ofNat 64 (j - 1) := (kt.1 _ (by decide)).trans gb
  have h10 : t.gpr .r10 = base + BitVec.ofNat 64 3296 := by rw [kt.1 _ (by decide), vg.gpr]; exact f10
  refine ⟨⟨Ft, ⟨_, _, Et⟩, hb, h10, ⟨_, _, _, Kt', fun hv => ?_⟩⟩, tz⟩
  exact add_pt hC ha hO h2 hP hP0 (by decide +kernel) (by decide +kernel) (by decide +kernel) hv.1 hv.2.1 hv.2.2 (by omega)
      (by rw [show j - 1 + 1 = j by omega]; exact Qf hv) hE rfl rfl rfl rfl rfl

end

end VG.Proof.Fe48.X86_64.P384
