module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Joint
public import VerifiedGarbage.Proof.Fe48.X86_64.Comb
public import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Comb
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
public import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Mont.WordsCanonical
public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJ
import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd

-- separate module: the comb for any working space, proved without the code of ECDSA

/-!
# P-384 on x86-64 with AVX512_IFMA: `[k]G` by the comb
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.Comb

open VG VG.X86_64
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P384 VG.Impl.Fe48.X86_64.P384.Comb
open VG.Impl.Mont.X86_64 (sc)
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.Fe48.X86_64.P384 VG.Proof.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P384 (p)
open VG.Impl.Weierstrass.X86_64 (setConst fprogB)

attribute [local irreducible] VG.Spec.P384.p

/-- `R⁻¹`. -/
def rho : Fin p := Fin.ofNat p rInv

theorem mok : MaddOk par0 p 8 [(3264, 32)] 102 SLOTS (carI ++ sqrI) (car2I ++ mulI) where
  fld := pts.fld0
  len := rfl
  al := rfl
  run := by decide +kernel
  a4 k := by cases k <;> decide +kernel
  le k := by cases k <;> decide +kernel

section
variable {base : Addr}

/-- A part of the entry that the low bit chooses. -/
theorem sel1_ok {s : State} (hs : Scr s base 8192) {e c : Nat} (hc : c ≤ 32) (hd : s.gpr .rdx = base + BitVec.ofNat 64 3776) (hM : Msk 10 6 e s) :
    WP isa (.block (tree 96 10 1 c 0 ++ ([.vmovdqu32Store (sc (EN + c)) .xmm0] : List Instr))) s fun t => (KeepRegs [] s t ∧ Unch base [(3648 + c, 64)] s.mem t.mem ∧ Msk 10 6 e t) ∧
      ∀ k < 8, word t.mem base (3648 + c + 8 * k) = word s.mem base (3776 + (e % 2 * 96 + c + 8 * k)) :=
  WP.mono (treeSt_ok hs (d := 3648 + c) (e := e) (A := base + BitVec.ofNat 64 3776) (by decide) (by decide) (by omega)
    (by rw [ea_sc, hs.rdi]; rfl) hd (hM.lo (a := 1) (by decide)) fun i hi => by rw [Offset.add_add]; exact in_rd hs (by omega) (by decide)) fun t ⟨⟨k, u, z⟩, w⟩ =>
    ⟨⟨k, u, hM.keep (a := 0) (b := 2) (fun r hr hb i hi => z r hr (by omega) i hi) (by decide) (by decide)⟩, fun k hk => by
      rw [w k hk, Offset.add_add]
      show _ = s.mem.readW (base + BitVec.ofNat 64 _) 64
      congr 3; omega⟩

theorem select_ok {s : State} (hs : Scr s base 8192) {T : Addr} {e : Nat} (he : e < 64) (h8 : Ix (s.gpr .r8) e) (hd : s.gpr .rdx = T)
    (hr : InRegions (s.rd ++ s.wr) T 6144) (hT : Far base T 6144) :
    WP isa select s fun t => KeepRegs [.rax, .rcx, .rdx, .r11] s t ∧ Unch base [(3648, 96), (3776, 192)] s.mem t.mem ∧
      ∀ i < 12, word t.mem base (3648 + 8 * i) = s.mem.readW (T + BitVec.ofNat 64 (96 * e + 8 * i)) 64 := by
  unfold select
  refine WP.seq (WP.mono (rows_ok (a := 1) (c := 3) (d := 3776) (by decide) (by decide) (by decide) hs he h8 hd hr hT) fun t ⟨kt, ut, mt, vt⟩ => ?_)
  have ht := hs.of_keepRegs kt (by decide)
  have h3 : WP isa (.block [.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 E2))]) t fun u =>
      (u.gpr .rdx = t.gpr .rdi + BitVec.ofNat 64 3776 ∧ u.mem = t.mem) ∧ KeepRegs [.rdx] t u := by
    refine wpk _ ?_ rfl
    have i1 : (BitVec.ofNat 32 E2).signExtend 64 = BitVec.ofNat 64 3776 := by decide
    xrun [i1]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (zvk rfl h3) fun u ⟨⟨⟨ud, um⟩, ku⟩, zu⟩ => ?_
  have hu := ht.of_keepRegs ku (by decide)
  have mu : Msk 10 6 e u := mt.keep (a := 0) (b := 0) (fun r _ _ i _ => zu _ _) (by decide) (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel1_ok hu (c := 32) (by decide) (by rw [ud, ht.rdi]) mu) fun v ⟨⟨kv, uv, mv⟩, wv⟩ => ?_
  have hv := hu.of_keepRegs kv (by decide)
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel1_ok hv (c := 0) (by decide) (by rw [kv.gpr _ (by decide), ud, ht.rdi]) mv) fun x ⟨⟨kx, ux, _⟩, wx⟩ => ?_
  refine WP.mono (vz_ok x) fun y ⟨ym, ky⟩ => ?_
  have nw := hs.nowrap
  refine ⟨(((kt.trans (ku.mono (by decide))).trans (kv.mono (by decide))).trans (kx.mono (by decide))).trans (ky.mono (by decide)), ?_, fun i hi => ?_⟩
  · rw [ym]
    refine (((um ▸ ut).trans uv).trans ux).cover fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), by decide, by decide⟩
    all_goals exact ⟨_, List.mem_cons_self, by decide, by decide⟩
  · have key (i : Nat) (hi : i < 12) : word u.mem base (3776 + (e % 2 * 96 + 8 * i)) = s.mem.readW (T + BitVec.ofNat 64 (96 * e + 8 * i)) 64 := by
      rw [um, show e % 2 * 96 + 8 * i = 8 * (e % 2 * 12 + i) by omega, vt _ (by omega)]
      congr 3; omega
    have kv (m : Nat) (hm : m < 24) : word v.mem base (3776 + 8 * m) = word u.mem base (3776 + 8 * m) :=
      uv.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)
    rw [ym, ← key i hi, show e % 2 * 96 + 8 * i = 8 * (e % 2 * 12 + i) by omega]
    by_cases h : i < 8
    · have := wx i h
      rw [Nat.add_zero, Nat.add_zero, show e % 2 * 96 + 8 * i = 8 * (e % 2 * 12 + i) by omega, kv _ (by omega)] at this
      exact this
    · rw [ux.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only; omega) (by omega)]
      have := wv (i - 4) (by omega)
      rw [show 3648 + 32 + 8 * (i - 4) = 3648 + 8 * i by omega, show e % 2 * 96 + 32 + 8 * (i - 4) = 8 * (e % 2 * 12 + i) by omega] at this
      exact this
end

section
variable {base : Addr}

/-- The digit's table. -/
theorem table_ok {s : State} {j : Nat} (hj : j < 55) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block table) s fun t => (t.gpr .rdx = s.syms "VG_P384_COMB" + BitVec.ofNat 64 (6144 * j) ∧ t.mem = s.mem) ∧ KeepRegs [.rax, .rcx, .rdx] s t := by
  refine wpk _ ?_ rfl
  unfold table
  xrun [hb]
  have e : (BitVec.ofNat 64 j).toNat * (BitVec.setWidth 64 (6144 : BitVec 32)).toNat = 6144 * j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]; rfl
  rw [e]
  rfl
end

section
variable {base T : Addr}

/-- The tables: entry `e` of table `j` is `xy j e`. -/
structure Tab (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (s : State) : Prop where
  sym : s.syms "VG_P384_COMB" = T
  rd : InRegions (s.rd ++ s.wr) T 337920
  far : Far base T 337920
  val : ∀ j < 55, ∀ e < 64, xy j e = (Fin.ofNat p (wordsVal s.mem T (6144 * j + 96 * e) 6) * rho, Fin.ofNat p (wordsVal s.mem T (6144 * j + 96 * e + 48) 6) * rho)

theorem Tab.word {xy : Nat → Nat → Fin p × Fin p} {s : State} (h : Tab base T xy s) {m : Mem} {W : List (Nat × Nat)} (hU : Unch base W s.mem m) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192)
    {a n : Nat} (ha : a + 8 * n ≤ 337920) : wordsVal m T a n = wordsVal s.mem T a n :=
  words_eq n a a fun _ _ => h.far.word hU hW (by omega)

theorem Tab.next {xy : Nat → Nat → Fin p × Fin p} {s t : State} (h : Tab base T xy s) {rs : List Reg} (k : KeepRegs rs s t) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192)
    (hs : t.syms = s.syms) : Tab base T xy t :=
  ⟨by rw [hs]; exact h.sym, by rw [k.rd, k.wr]; exact h.rd, h.far, fun j hj e he => by
    rw [h.word hU hW (by omega), h.word hU hW (by omega)]; exact h.val j hj e he⟩

/-- What the blocks need. -/
structure CR (base : Addr) (s : State) : Prop where
  scr : Scr s base 8192
  kok : KOk base s.mem
  r10 : s.gpr .r10 = base + BitVec.ofNat 64 3296

theorem CR.next {rs : List Reg} {s t : State} (h : CR base s) (k : KeepRegs rs s t) (hr : .rdi ∉ rs ∧ .r10 ∉ rs) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, 3536 ≤ w.1 ∨ w.1 + w.2 ≤ 3296) : CR base t :=
  ⟨h.scr.of_keepRegs k hr.1, h.kok.unch hU hW, (k.gpr _ hr.2).trans h.r10⟩

theorem CR.ctx {s : State} (h : CR base s) : Ctx par0 s := ctx0_ok h.scr (by decide) h.r10 h.kok

/-- What an entry writes. -/
def eW : List (Nat × Nat) := [(3648, 96), (3776, 192)]

/-- What making an entry needs. -/
structure Ent (base T : Addr) (xy : Nat → Nat → Fin p × Fin p) (K : Nat) (s : State) : Prop where
  tab : Tab base T xy s
  dg : wordsVal s.mem base 3968 8 = 2 ^ 64 * K

/-- The first table's second entry, negated. -/
def two : List Instr :=
  ([.leaSym .rdx "VG_P384_COMB", .alu .add .rdx (.imm 96), .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.imm 1)] : List Instr) ++ limbsV

end

section
variable {base T : Addr}

/-- `R⁻¹` in limbs. -/
def riL (i : Nat) : Nat := rInv / 2 ^ (48 * i) % 2 ^ 48

/-- What the set-up writes. -/
def iW : List (Nat × Nat) := [(1024, 48), (3296, 240), (3968, 64), (4096, 64)]

theorem zero_ok {s : State} (hs : Scr s base 8192) : WP isa (.block [.alu32 .xor .rax (.reg .rax), .store (sc KD) .rax, .store (sc (KD + 56)) .rax]) s fun t =>
    (Mont.word t.mem base 3968 = 0 ∧ Mont.word t.mem base 4024 = 0 ∧ Unch base [(3968, 64)] s.mem t.mem) ∧ KeepRegs [.rax] s t := by
  have hn := hs.nowrap
  have e (t : State) : t.ea (sc KD) = t.gpr .rdi + BitVec.ofNat 64 3968 := ea_sc t _
  have e' (t : State) : t.ea (sc (KD + 56)) = t.gpr .rdi + BitVec.ofNat 64 4024 := ea_sc t _
  have w := in_wr hs (d := 3968) (n := 8) (by decide) (by decide)
  have w' := in_wr hs (d := 4024) (n := 8) (by decide) (by decide)
  have hdi := hs.rdi
  refine wpk _ ?_ rfl
  xrun [e, e', hdi, w, w']
  have u1 := (writeW_outside s.mem base (d := 3968) (0 : BitVec 64) (by omega)).unch
  have u2 := (writeW_outside (s.mem.writeW (base + BitVec.ofNat 64 3968) (0 : BitVec 64)) base (d := 4024) (0 : BitVec 64) (by omega)).unch
  exact ⟨(u2.word (by decide) (by omega)).trans (word_writeW_self ..), word_writeW_self .., (u1.trans u2).cover (by decide)⟩

theorem rbx0_ok (s : State) : WP isa (.block [.alu32 .xor .rbx (.reg .rbx)]) s fun t => (t.gpr .rbx = 0 ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  xrun []

theorem top_zero {m : Mem} {d k : Nat} (h : Mont.word m base (d + 8 * k) = 0) : wordsVal m base d (k + 1) = wordsVal m base d k := by
  rw [wordsVal_succ_top, h]
  exact Nat.add_zero _

theorem n_lt : Cv.n + 2 < 2 ^ (64 * 6) := by decide +kernel

end

section
variable {base T : Addr}

/-- Where the modulus and its products' own space are. -/
structure MP (M : Impl.Mont.Mod) : Prop where
  n : M.n = 6
  mo : M.mo = 64
  tmp : M.tmp = 4048

/-- The element that the number at `x` is in Montgomery's form. -/
def tm (base : Addr) (m : Mem) (x : Nat) : Fin p := toM p (2 ^ (64 * 6)) (wordsVal m base x 6)

theorem unitP (k : Nat) : UnitMod p (2 ^ k) := unitMod_pow_two (by decide +kernel) k
theorem unitR : UnitMod p (2 ^ (64 * 6)) := by apply unitP

theorem rho_mul {R : Nat} (hR : UnitMod p R) (h : rInv * R % p = 1 % p) (x : Nat) : toM p R x = Fin.ofNat p x * rho := (toM_of (ofNat_rinv hR h) x).symm

theorem tm_rho (m : Mem) (x : Nat) : tm base m x = Fin.ofNat p (wordsVal m base x 6) * rho := by
  have hR := unitR
  have h : rInv * 2 ^ (64 * 6) % p = 1 % p := by decide +kernel
  unfold tm
  generalize 2 ^ (64 * 6) = R at hR h ⊢
  exact rho_mul hR h _

theorem mul_dx {R c : Nat} (hR : UnitMod p R) (hc : c = R * R % p) (v : Nat) : toM p R v * toM p R c = Fin.ofNat p v := by
  subst hc
  have h1 := toM_mont hR (x := R)
  have h2 := mul_rinv hR
  rw [h1]
  unfold toM
  grind

theorem r2 : ∃ c, c = 2 ^ 768 % p ∧ c < p ∧ ∀ v, toM p (2 ^ (64 * 6)) v * toM p (2 ^ (64 * 6)) c = Fin.ofNat p v := by
  have hR := unitR
  have h : 2 ^ 768 % p = 2 ^ (64 * 6) * 2 ^ (64 * 6) % p := by decide +kernel
  have hl : 2 ^ 768 % p < p := by decide +kernel
  revert h hl
  generalize 2 ^ 768 % p = c
  generalize 2 ^ (64 * 6) = R at hR ⊢
  exact fun h hl => ⟨c, rfl, hl, mul_dx hR h⟩

theorem slots6 {M : Impl.Mont.Mod} (h : MP M) : Lay M 8192 (· ∈ [736, 784, 832, 880]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.n]; decide
  · rw [h.n]; exact fun x y hx hy => (by decide : ∀ x ∈ [736, 784, 832, 880], ∀ y ∈ [736, 784, 832, 880], x ≠ y → x + 8 * 6 ≤ y ∨ y + 8 * 6 ≤ x) x hx y hy
  · rw [h.n, h.mo]; decide
  · rw [h.n, h.tmp]; decide

/-- What the conversion writes. -/
def oW : List (Nat × Nat) := [(736, 192), (2240, 1056), (4048, 48)]

/-- A lane of the last product into words. -/
theorem lane_ok {M : Impl.Mont.Mod} (h : MP M) {s t : State} (F : Fr base 8192 oW s t) (hM : ModOkW M 8192 p s.mem base) {l o : Nat} (hl : l < 4) (ho : o = 736 ∨ o = 784 ∨ o = 832)
    (hb : ln base t.mem l < 2 * p) : WP isa (.block (pack M l o)) t fun u => wordsVal u.mem base o 6 = ln base t.mem l % p ∧ Fr base 8192 oW s u ∧
      Unch base [(o, 48), (4048, 48)] t.mem u.mem := by
  have hM' := hM.unch F.unch (by rw [h.n, h.mo]; decide) F.scr.nowrap
  refine WP.mono (pack_ok (m := p) F.scr (by decide) h.n hM' (by rw [h.tmp]; decide) hl (by omega) (by omega) (by rw [h.mo]; omega) hb) fun u ⟨v, k, U⟩ => ?_
  rw [h.tmp] at U
  refine ⟨v, F.next k (by decide) U fun w hw => ?_, U⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨(736, 192), by simp [oW], by dsimp only; omega, by dsimp only; omega⟩
  · exact ⟨(4048, 48), by simp [oW], by decide, by decide⟩

theorem ops1 (E : Nat → Fin p) : runOps [.mul 832 832 880] E 736 = E 736 ∧ runOps [.mul 832 832 880] E 784 = E 784 ∧ runOps [.mul 832 832 880] E 832 = E 832 * E 880 :=
  ⟨rfl, rfl, rfl⟩

theorem toR_ok {M : Impl.Mont.Mod} (h : MP M) {s : State} (hc : CR base s) (hM : ModOkW M 8192 p s.mem base) {x : Nat → Fin p} (hH : Holds 0 8 s one4 x) :
    WP isa (toR M).inline s fun t => Fr base 8192 oW s t ∧ ModOkW M 8192 p t.mem base ∧ (∀ a ∈ [736, 784, 832], wordsVal t.mem base a 6 < p) ∧
      tm base t.mem 736 = x 0 * rho ∧ tm base t.mem 784 = x 1 * rho ∧ tm base t.mem 832 = x 2 := by
  have e0 : (toR M).inline = .seq (.block ((carI ++ save Impl.Fe48.X86_64.ST) ++ (([.vop .vzeroupper] : List Instr) ++ (pack M 0 736 ++ (pack M 1 784 ++ (pack M 2 832 ++ setConst 6 880 (2 ^ 768 % Spec.P384.p)))))))
      (fprogB M [.mul 832 832 880]).inline := by
    simp only [toR, Code.inline, List.append_assoc]; rfl
  have hn := hc.scr.nowrap
  have hp0 : 0 < p := by decide +kernel
  have Cs : Ctx par s := hc.ctx.zs (by decide) (by decide)
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (ln_ok Cs hc.scr.rdi (by decide) hH) fun a ⟨va, ha⟩ => ?_
  have Fa : Fr base 8192 oW s a := (Fr.refl hc.scr).vs va (by simp [oW, xz])
  rw [WP.block_append_iff]
  refine WP.mono (vz_ok a) fun b ⟨bm, kb⟩ => ?_
  have Fb := Fa.regs kb (by decide) bm
  rw [← bm] at ha
  rw [WP.block_append_iff]
  refine WP.mono (lane_ok h Fb hM (l := 0) (o := 736) (by decide) (by decide) (ha 0 (by decide)).1) fun c ⟨c1, Fc, Uc⟩ => ?_
  rw [WP.block_append_iff]
  have lc (l : Nat) (hl : l < 4) : ln base c.mem l = ln base b.mem l := ln_eq Uc (by decide) hl
  refine WP.mono (lane_ok h Fc hM (l := 1) (o := 784) (by decide) (by decide) (by rw [lc 1 (by decide)]; exact (ha 1 (by decide)).1)) fun d ⟨d1, Fd, Ud⟩ => ?_
  rw [lc 1 (by decide)] at d1
  rw [WP.block_append_iff]
  have ld (l : Nat) (hl : l < 4) : ln base d.mem l = ln base b.mem l := (ln_eq Ud (by decide) hl).trans (lc l hl)
  refine WP.mono (lane_ok h Fd hM (l := 2) (o := 832) (by decide) (by decide) (by rw [ld 2 (by decide)]; exact (ha 2 (by decide)).1)) fun e ⟨e1, Fe, Ue⟩ => ?_
  rw [ld 2 (by decide)] at e1
  obtain ⟨c2, hc2, hl2, hm2⟩ := r2
  refine WP.mono (setConst_ok Fe.scr (n := 6) (o := 880) (x := 2 ^ 768 % Spec.P384.p) (by decide) (by decide +kernel)) fun f ⟨f1, kf, Of⟩ => ?_
  rw [← hc2] at f1
  have Uf := Of.unch
  have Ff := Fe.next kf (by decide) Uf (by decide)
  have g0 := ((Ud.trans (Ue.trans Uf)).wordsVal (d := 736) (k := 6) (by decide) (by omega)).trans c1
  have g1 := ((Ue.trans Uf).wordsVal (d := 784) (k := 6) (by decide) (by omega)).trans d1
  have g2 := (Uf.wordsVal (d := 832) (k := 6) (by decide) (by omega)).trans e1
  have hM' := hM.unch Ff.unch (by rw [h.n, h.mo]; decide) hn
  have lt (a : Nat) : a % p < p := Nat.mod_lt _ hp0
  refine WP.mono (fprogB_ok (slots6 h) (by rw [h.n]; exact unitR) [.mul 832 832 880] (V := [736, 784, 832, 880]) (E := tm base f.mem)
    ⟨Ff.scr, hM', fun _ hx => hx, by
      rw [h.n]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [g0, g1, g2, f1]
      exact ⟨lt _, lt _, lt _, hl2⟩, by rw [h.n]; exact fun _ _ => rfl⟩ (by decide) (by decide)) fun t ⟨k, I⟩ => ?_
  have kr : KeepRegs (clob 6) f t := by rw [← h.n]; exact ⟨k.gpr, k.rd, k.wr⟩
  have hU := k.unch
  rw [h.n, h.tmp] at hU
  have Ft := Ff.next kr (by decide) (W' := [(832, 48), (4048, 48)]) hU (by decide)
  have V (a : Nat) (ha : a ∈ [736, 784, 832]) := And.intro (I.lt a (by revert a; decide)) (I.val a (by revert a; decide))
  rw [h.n] at V
  have o (l : Nat) : Fin.ofNat p (l % p) = Fin.ofNat p l := ofNat_mod l
  have q0 : tm base f.mem 736 = x 0 * rho := by rw [tm_rho, g0, o, (ha 0 (by decide)).2]
  have q1 : tm base f.mem 784 = x 1 * rho := by rw [tm_rho, g1, o, (ha 1 (by decide)).2]
  refine ⟨Ft, I.mod, fun a ha => (V a ha).1, (V 736 (by decide)).2.trans ((ops1 _).1.trans q0), (V 784 (by decide)).2.trans ((ops1 _).2.1.trans q1), (V 832 (by decide)).2.trans ((ops1 _).2.2.trans ?_)⟩
  unfold tm
  rw [g2, f1, hm2, o, (ha 2 (by decide)).2]
end

section
variable {base T : Addr} {xy : Nat → Nat → Fin p × Fin p}

/-- What the comb writes. -/
def fW : List (Nat × Nat) := [(736, 192), (1024, 48), (2240, 1056), (3296, 304), (3648, 96), (3776, 192), (3968, 64), (4048, 48), (4096, 64), (4160, 2112)]

/-- The sign of `Y`. -/
theorem sign_ok' {M : Impl.Mont.Mod} (h : MP M) {s : State} (hs : Scr s base 8192) (hM : ModOkW M 8192 p s.mem base) (hz : wordsVal s.mem base 208 6 = 0)
    (hy : wordsVal s.mem base 784 6 < p) :
    WP isa (.block (Impl.Mont.X86_64.sub M S1 208 RY ++ parity KS ++ Impl.Weierstrass.X86_64.sel 6 RY RY S1)) s fun t => Fr base 8192 [(784, 48), (1024, 48), (4048, 48)] s t ∧
      wordsVal t.mem base 784 6 < p ∧ tm base t.mem 784 = if wordsVal s.mem base 1552 6 % 2 = 1 then tm base s.mem 784 else - tm base s.mem 784 := by
  have hn := hs.nowrap
  have h6 := h.n
  have hp : 0 < p := Nat.zero_lt_of_lt hy
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (sub_ok hs hM (o := 1024) (a := 208) (b := 784) (by rw [h6]; decide) (by rw [h6]; decide) (by rw [h6]; decide) (by rw [h6, h.tmp]; decide) (by rw [h6, h.tmp]; decide)
    (by rw [h6, h.tmp]; decide) (by rw [h6, h.mo]; decide) (by rw [h6, hz]; exact hp) (by rw [h6]; exact hy)) fun a ⟨ka, va⟩ => ?_
  rw [h6, hz] at va
  have Ua : Unch base [(1024, 48), (4048, 48)] s.mem a.mem := fun x hx => ka.mem x (by rw [h6]; exact hx (1024, 48) (by simp)) (by rw [h6, h.tmp]; exact hx (4048, 48) (by simp))
  have Ka : KeepRegs (clob 6) s a := ⟨fun r hr => ka.gpr r (by rw [h6]; exact hr), ka.rd, ka.wr⟩
  have ha := hs.of_keepRegs Ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (parityMask_ok ha (x := 1552) (by decide)) fun b ⟨bx, kb⟩ => ?_
  have hb := ha.of_keeps kb (by decide)
  have bm : b.mem = a.mem := kb.2.1
  rw [Ua.word (by decide) (by omega)] at bx
  rw [show decide ((Mont.word s.mem base 1552).toNat % 2 = 0) = decide (wordsVal s.mem base 1552 6 % 2 = 0) by rw [← wordsVal_mod_two _ _ _ 6 (by decide)]] at bx
  refine WP.mono (VG.Proof.Weierstrass.X86_64.sel_ok (decide (wordsVal s.mem base 1552 6 % 2 = 0)) 6 hb bx (o := 784) (a := 784) (b := 1024) (by decide) (by decide) (by decide) (by decide) (by decide)) fun t ⟨tv, kt, Ot⟩ => ?_
  rw [bm, va, Ua.wordsVal (d := 784) (by decide) (by omega)] at tv
  refine ⟨((((Fr.refl hs).next (Ka.mono (by decide)) (rs := invClob 9 |>.erase .rdi) (by decide) Ua (by simp)).regs (Keeps.regs kb) (by decide) bm).next kt (by decide) Ot.unch (by simp)), ?_, ?_⟩
  · rw [tv]; split
    · exact Nat.mod_lt _ hp
    · exact hy
  · unfold tm
    rw [tv]
    by_cases h1 : wordsVal s.mem base 1552 6 % 2 = 1
    · rw [decide_eq_false (by omega), ite_eq_left h1]; rfl
    · rw [decide_eq_true (by omega), ite_eq_right h1]
      show toM p _ ((0 + p - _) % p) = _
      rw [toM_sub (by omega), toM_zero]
      exact z_sub _

theorem rho9 : rho * (rho * rho * rho * rho * (rho * rho * rho * rho)) ≠ 0 := by decide +kernel

theorem mulr9 (r a : Fin p) : r * r * r * r * (r * r * r * r) * a * r = r * (r * r * r * r * (r * r * r * r)) * a := by grind -lia

end

end VG.Proof.Fe48.X86_64.P384.Comb
