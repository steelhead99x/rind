module

import VerifiedGarbage.Proof.Rsa.Ranges
import VerifiedGarbage.Proof.Bignum.X86_64.R2wStep
public import VerifiedGarbage.Proof.Bignum.X86_64.PubR2
public import VerifiedGarbage.Impl.Bignum.X86_64.R2Words
public import VerifiedGarbage.Proof.Bignum.X86_64.R2
import VerifiedGarbage.Proof.Bignum.X86_64.R2wDiv
import VerifiedGarbage.Proof.Bignum.X86_64.Row
import VerifiedGarbage.Proof.Bignum.X86_64.Loop
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Bignum.WordStep
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
public import VerifiedGarbage.Impl.Bignum.X86_64.R2Squares
import VerifiedGarbage.Proof.Framework.Omega

/-! ### `Bignum.X86_64.R2Squares`, which this module and modules that import it used -/

section

/-! # Counted R² squarings preserve the original arithmetic and frame -/

@[expose] public section
namespace VG.Proof.Bignum.X86_64
open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Proof.MlKem.X86_64

theorem r2Counter_change {s t : State} {B : Addr} {Z w : Nat} {mi : BitVec 64} {v : Nat}
    (hg : Good s B Z w mi) (hZ : slot w 8 ≤ Z)
    (hm : t.mem = s.mem.writeW (off B (8 * sCnt)) (BitVec.ofNat 64 v))
    (hk : Keep [.rax] s t) :
    Good t B Z w mi ∧ word t.mem B (8 * sCnt) = BitVec.ofNat 64 v ∧
    (∀ a, a < 8 → wv t.mem B (slot w a) w = wv s.mem B (slot w a) w) ∧
    word t.mem B (slot w aN) = word s.mem B (slot w aN) ∧
    Frm B (r2Ranges w) s.mem t.mem := by
  have hn : B.toNat + slot w 8 ≤ 2 ^ 64 := by have := hg.scr.nowrap; omega_using [hZ, this]
  refine ⟨⟨hg.scr.congr hk.2.2, (hk.gpr (by decide)).trans hg.rdi, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hm]; exact Hdr.store hg.hdr (by decide) (by decide) _
  · rw [hm, word_writeW_self]
  · intro a ha; rw [hm, hdrStore_wv _ _ _ (by decide) ha hn]
  · rw [hm, hdrStore_word _ _ _ (by decide) (by decide) hn]
  · rw [hm]
    exact Frm.of_outside (writeW_outside _ _ _ (by
      have := hdr_lt_slot w 0 (show sCnt < 32 by decide)
      have := slot_le (w := w) (show 0 < 8 by decide)
      omega_arith)) (by simp [r2Ranges])

theorem r2Squares_init {s : State} {B : Addr} {Z w n : Nat} {mi : BitVec 64}
    (hg : Good s B Z w mi) (hZ : slot w 8 ≤ Z) (hn : n + 1 < 2 ^ 32) :
    WP isa (.block (R2Squares.init n)) s fun t =>
      t.mem = s.mem.writeW (off B (8 * sCnt)) (BitVec.ofNat 64 (n + 1)) ∧ Keep [.rax] s t := by
  refine WP.mono (WP.keep [.rax] (Q := fun t =>
    t.mem = s.mem.writeW (off B (8 * sCnt)) (BitVec.ofNat 64 (n + 1))) ?_ rfl)
    fun t ⟨hm, hk⟩ => ⟨hm, hk⟩
  have cast : (BitVec.ofNat 32 (n + 1)).setWidth 64 = BitVec.ofNat 64 (n + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  xrun [R2Squares.init, State.ea, hdr, hg.rdi, hdrOff, cast,
    hg.scr.st (d := 8 * sCnt) (by
      have := hdr_lt_slot w 0 (show sCnt < 32 by decide)
      have := slot_le (w := w) (show 0 < 8 by decide)
      omega_arith)]

theorem r2Squares_next {s : State} {B : Addr} {Z w n : Nat} {mi : BitVec 64}
    (hg : Good s B Z w mi) (hZ : slot w 8 ≤ Z)
    (hn : word s.mem B (8 * sCnt) = BitVec.ofNat 64 n) (h1 : 1 ≤ n) (hb : n < 2 ^ 64) :
    WP isa (.block R2Squares.next) s fun t =>
      t.mem = s.mem.writeW (off B (8 * sCnt)) (BitVec.ofNat 64 (n - 1)) ∧
      t.zf = some (decide (n - 1 = 0)) ∧ Keep [.rax] s t := by
  have hr : 8 * sCnt + 8 ≤ Z := by
    have := hdr_lt_slot w 0 (show sCnt < 32 by decide)
    have := slot_le (w := w) (show 0 < 8 by decide)
    omega_arith
  refine WP.mono (WP.keep [.rax] (Q := fun t =>
    t.mem = s.mem.writeW (off B (8 * sCnt)) (BitVec.ofNat 64 (n - 1)) ∧
    t.zf = some (decide (n - 1 = 0))) ?_ rfl) fun t ⟨⟨hm, hz⟩, hk⟩ => ⟨hm, hz, hk⟩
  xrun [R2Squares.next, State.ea, hdr, hg.rdi, hdrOff, hg.scr.ld hr, hg.scr.st hr, hn,
    ofNat64_pred h1 hb, ofNat64_beq_zero (show n - 1 < 2 ^ 64 by omega_using [hb])]

theorem rolled_sqs_ok (M : Mont) {s : State} {B : Addr} {Z w n : Nat} {mi : BitVec 64}
    {N E : Nat} (hg : Good s B Z w mi) (hZ : slot w 8 ≤ Z) (hw : 2 ≤ w) (hw' : w < 2 ^ 31)
    (hn32 : n + 1 < 2 ^ 32) (hR : Nat.Coprime (2 ^ (64 * w)) N)
    (hn : wv s.mem B (slot w aN) w = N)
    (hinv : ((word s.mem B (slot w aN)).toNat * mi.toNat + 1) % 2 ^ 64 = 0)
    (hlt : wv s.mem B (slot w aR2) w < N)
    (hc : wv s.mem B (slot w aR2) w % N = 2 ^ E * 2 ^ (64 * w) % N) :
    WP isa (R2Squares.run M.mm n) s fun t => Good t B Z w mi ∧
      wv t.mem B (slot w aR2) w < N ∧
      wv t.mem B (slot w aR2) w % N = 2 ^ (2 ^ (n + 1) * E) * 2 ^ (64 * w) % N ∧
      Frm B (r2Ranges w) s.mem t.mem ∧ Keep mmRegs s t := by
  let I := fun k (t : State) => 1 ≤ k ∧ k ≤ n + 1 ∧ Good t B Z w mi ∧
    wv t.mem B (slot w aN) w = N ∧
    ((word t.mem B (slot w aN)).toNat * mi.toNat + 1) % 2 ^ 64 = 0 ∧
    wv t.mem B (slot w aR2) w < N ∧
    wv t.mem B (slot w aR2) w % N = 2 ^ (2 ^ (n + 1 - k) * E) * 2 ^ (64 * w) % N ∧
    word t.mem B (8 * sCnt) = BitVec.ofNat 64 k ∧
    Frm B (r2Ranges w) s.mem t.mem ∧ Keep mmRegs s t
  unfold R2Squares.run
  refine WP.seq (WP.mono (r2Squares_init hg hZ hn32) fun t ⟨hm, hk⟩ => ?_)
  obtain ⟨hgt, count, values, wordN, frame⟩ := r2Counter_change hg hZ hm hk
  have start : I (n + 1) t := ⟨by omega_using [], by omega_using [], hgt,
    by rw [values _ (by decide)]; exact hn, by rw [wordN]; exact hinv,
    by rw [values _ (by decide)]; exact hlt,
    by simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul]
       rw [values aR2 (by decide)]; exact hc,
    count, frame, hk.mono (by decide)⟩
  refine WP.loop I ?_ (n + 1) t start
  intro k u hu
  obtain ⟨h1, hb, hgu, nEq, inv, lt, val, count, frame, keep⟩ := hu
  refine WP.seq (WP.mono (sq_ok M hgu hZ hw hw' hR nEq inv lt val)
    fun v ⟨hgv, nEqv, invv, ltv, valv, arr, kv⟩ => ?_)
  have countv := (arr.hslot (show sCnt < 32 by decide)).trans count
  refine WP.mono (r2Squares_next hgv hZ countv h1 (by omega_using [hn32, hb])) fun z ⟨hm, hz, kz⟩ => ?_
  obtain ⟨hgz, countz, values, wordN, ff⟩ := r2Counter_change hgv hZ hm kz
  have fz := (frame.trans (Frm.of_arrays arr (by simp [r2Ranges]))).trans ff
  have kz' : Keep mmRegs s z := ((keep.trans kv).trans kz).mono (by decide)
  have vz : wv z.mem B (slot w aR2) w % N =
      2 ^ (2 ^ (n + 1 - (k - 1)) * E) * 2 ^ (64 * w) % N := by
    have he : 2 * (2 ^ (n + 1 - k) * E) = 2 ^ (n + 1 - (k - 1)) * E := by
      rw [show n + 1 - (k - 1) = n + 1 - k + 1 by omega_using [h1, hb], Nat.pow_succ]
      ac_rfl
    rw [values _ (by decide), valv, he]
  by_cases hk : k = 1
  · subst k
    exact Or.inl ⟨by simp [eval, hz], hgz, by rw [values _ (by decide)]; exact ltv,
      by simpa using vz, fz, kz'⟩
  · refine Or.inr ⟨by simp [eval, hz, show k - 1 ≠ 0 by omega_using [h1, hk]], k - 1, by omega_using [h1],
      by omega_using [h1, hk], by omega_using [hb], hgz, ?_, ?_, ?_, vz, countz, fz, kz'⟩
    · rw [values _ (by decide)]; exact nEqv
    · rw [wordN]; exact invv
    · rw [values _ (by decide)]; exact ltv

theorem rolled_sqs_spec (M : Mont) (n : Nat) (hn32 : n + 1 < 2 ^ 32) :
    R2SquareSpec (R2Squares.run M.mm n) (n + 1) := by
  intro t B Z w mi N E hg hZ hw hw' hR hn hinv hlt hc
  exact rolled_sqs_ok M hg hZ hw hw' hn32 hR hn hinv hlt hc

end VG.Proof.Bignum.X86_64

end

end

/-!
# `R² mod m` by word steps on x86-64

`steps`: `c` word steps, `x := x 2^(64 c) mod m` (`steps_ok`); `fast`:
`R - m`, the reciprocal `v` of `m`'s top word, `w / 4` steps and two
squarings, `R² mod m` (`fast_ok`); and
`choice`, which takes `fast` for `m`'s top bit set and `w` a multiple of 4,
`vg_rsa_public`'s computation otherwise (`choice_ok`, with `r2_ok`'s
result).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86_64.R2w

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.R2Words VG.Impl.Bignum.X86_64.Public
open VG.Proof.MlKem.X86_64 VG.Proof.Bignum.WordStep

/-! ## The steps -/

/-- After `j` of `c` steps from `s`, from `x = X`, modulo `m = M` whose top
word is `T`, with `v = ⌊(2^128 - 1) / T⌋ - 2^64` the temporary's first word. -/
structure StepsInv (s : State) (B : Addr) (Z w : Nat) (minv : BitVec 64) (c X M T j : Nat) (t : State) :
    Prop where
  scr : Scr t B Z
  rdi : t.gpr .rdi = B
  hdr : Hdr t.mem B w minv
  cnt : word t.mem B (8 * sCnt) = BitVec.ofNat 64 (c - j)
  xv : wv t.mem B (slot w aR2) w = X * 2 ^ (64 * j) % M
  nv : wv t.mem B (slot w aN) w = M
  top : (word t.mem B (slot w aN + 8 * (w - 1))).toNat = T
  rcp : (word t.mem B (slot w aTmp)).toNat = (2 ^ 128 - 1) / T - 2 ^ 64
  frm : Frm B (r2Ranges w) s.mem t.mem
  keep : Keep mmRegs s t

theorem steps_eq : steps =
    .seq (.block [.store (hdr sCnt) .rcx]) (.loop (.seq step (.block (dblCount sCnt))) .ne) := rfl

/-- `steps`' start: the count `c` into `sCnt`. -/
theorem stepsStart_ok {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} (hs : Scr s B Z)
    (hdi : s.gpr .rdi = B) (hH : Hdr s.mem B w minv) (hZ : slot w 8 ≤ Z) {c : Nat}
    (hcx : s.gpr .rcx = BitVec.ofNat 64 c) (hO : wv s.mem B (slot w aR2) w < wv s.mem B (slot w aN) w)
    (hv : (word s.mem B (slot w aTmp)).toNat =
      (2 ^ 128 - 1) / (word s.mem B (slot w aN + 8 * (w - 1))).toNat - 2 ^ 64) :
    WP isa (.block [.store (hdr sCnt) .rcx]) s (StepsInv s B Z w minv c (wv s.mem B (slot w aR2) w)
      (wv s.mem B (slot w aN) w) (word s.mem B (slot w aN + 8 * (w - 1))).toNat 0) := by
  have hn := hs.nowrap
  obtain hsl8 := slot_le (w := w) (show aN < 8 by decide)
  obtain hsr8 := slot_le (w := w) (show aR2 < 8 by decide)
  obtain hsv := slot_le (w := w) (show aTmp < 8 by decide)
  obtain hhs : ∀ j, 8 * sCnt + 8 ≤ slot w j := fun j => hdr_lt_slot w j (show sCnt < 32 by decide)
  obtain hZ0 := slot_le (w := w) (show 0 < 8 by decide)
  obtain hc0 : 8 * sCnt + 8 ≤ Z := by have := hhs 0; omega_using [hZ, hZ0, this]
  refine WP.mono (WP.keep [] (Q := fun t => t.mem = s.mem.writeW (off B (8 * sCnt)) (s.gpr .rcx))
    (by xrun [State.ea, hdr, hdi, hdrOff, hs.st hc0]) rfl) fun s₁ ⟨hm₁, k₁⟩ => ?_
  obtain o₁ : Outside B (8 * sCnt) 8 s.mem s₁.mem := by rw [hm₁]; exact writeW_outside _ _ _ (by omega_using [hn, hc0])
  exact ⟨hs.congr k₁.2.2, (k₁.gpr (by decide)).trans hdi, by rw [hm₁]; exact Hdr.store hH (by decide) (by decide) _,
      by rw [hm₁, word_writeW_self, hcx, Nat.sub_zero],
      by rw [o₁.wv (by have := hhs aR2; omega_using [this]) (by omega_using [hZ, hn, hsr8]), Nat.mul_zero, Nat.pow_zero, Nat.mul_one,
        Nat.mod_eq_of_lt hO],
      o₁.wv (by have := hhs aN; omega_using [this]) (by omega_using [hZ, hn, hsl8]),
      by rw [o₁.word (by have := hhs aN; omega_using [this]) (by omega_using [hZ, hn, hsl8])],
      by rw [o₁.word (by have := hhs aTmp; omega_using [this]) (by omega_using [hZ, hn, hsv])]; exact hv,
      Frm.of_outside o₁ (by simp [r2Ranges]), k₁.mono (by decide)⟩

/-- What `steps` leaves, from `StepsInv`. -/
theorem StepsInv.post {s : State} {B : Addr} {Z w : Nat} {minv : BitVec 64} {c X M T : Nat} {t : State}
    (hZ : slot w 8 ≤ Z) (hI : StepsInv s B Z w minv c X M T c t) :
    wv t.mem B (slot w aR2) w = X * 2 ^ (64 * c) % M ∧ wv t.mem B (slot w aN) w = M ∧
      (word t.mem B (slot w aN) = word s.mem B (slot w aN)) ∧
      Frm B (r2Ranges w) s.mem t.mem ∧ Good t B Z w minv ∧ Keep mmRegs s t := by
  have hn := hI.scr.nowrap
  obtain hsl8 := slot_le (w := w) (show aN < 8 by decide)
  exact ⟨hI.xv, hI.nv, by
      rw [hI.frm.word_eq (fun r hr => by
        have := r2Ranges_arr w (j := aN) (by decide) (by decide) (by decide) r hr; omega_using [this]) (by omega_using [hZ, hn, hsl8])],
    hI.frm, ⟨hI.scr, hI.rdi, hI.hdr⟩, hI.keep⟩

/-- After `j` words of `x := 0 - m` from `s₀`: `X_j + M_j = 2^(64 j) b`. -/
structure NegInv (s₀ : State) (B : Addr) (Z ex em : Nat) (j : Nat) (t : State) : Prop where
  scr : Scr t B Z
  keep : Keep [.rax, .rbp, .r14] s₀ t
  r14 : t.gpr .r14 = BitVec.ofNat 64 j
  out : Outside B ex (8 * j) s₀.mem t.mem
  val : ∃ b : Bool, t.gpr .rbp = mask b ∧ wv t.mem B ex j + wv s₀.mem B em j = 2 ^ (64 * j) * b.toNat

theorem negStep_ok {s₀ : State} {B : Addr} {Z w ex em : Nat}
    (hbx : s₀.gpr .rbx = off B ex) (h10 : s₀.gpr .r10 = off B em) (h12 : s₀.gpr .r12 = BitVec.ofNat 64 w)
    (_hw : w < 2 ^ 31) (hX : ex + 8 * w ≤ Z) (hM : em + 8 * w ≤ Z) (sM : ex + 8 * w ≤ em ∨ em + 8 * w ≤ ex)
    {j : Nat} (hj : j < w) {t : State} (hI : NegInv s₀ B Z ex em j t) :
    WP isa (.block (negBody ++ ([.alu .add .r14 (.imm 1), .alu .cmp .r14 (.reg .r12)] : List Instr))) t fun t' =>
      t'.zf = some (decide (j + 1 = w)) ∧ NegInv s₀ B Z ex em (j + 1) t' := by
  have hn := hI.scr.nowrap
  obtain tbx : t.gpr .rbx = off B ex := (hI.keep.gpr (by decide)).trans hbx
  obtain t10 : t.gpr .r10 = off B em := (hI.keep.gpr (by decide)).trans h10
  obtain t12 : t.gpr .r12 = BitVec.ofNat 64 w := (hI.keep.gpr (by decide)).trans h12
  obtain ⟨b, hbp, hval⟩ := hI.val
  obtain hld : InRegions (t.rd ++ t.wr) (off B (em + 8 * j)) 8 := hI.scr.ld (by omega_using [hM, hj])
  obtain hst : InRegions t.wr (off B (ex + 8 * j)) 8 := hI.scr.st (by omega_using [hX, hj])
  rw [WP.block_append_iff]
  refine WP.mono (WP.keep [.rax, .rbp] (Q := fun t₁ => ∃ (v : BitVec 64) (b' : Bool),
      t₁.mem = t.mem.writeW (off B (ex + 8 * j)) v ∧ t₁.gpr .rbp = mask b' ∧
      v.toNat + (t.mem.readW (off B (em + 8 * j)) 64).toNat + b.toNat = 2 ^ 64 * b'.toNat) ?_ rfl)
    fun t₁ ⟨⟨v, b', hm₁, hbp₁, hv₁⟩, k₁⟩ => ?_
  · unfold negBody cfFromRbp cfToRbp
    xrun [State.ea, ix, addr0 tbx hI.r14, addr0 t10 hI.r14, hld, hst, hbp, cf_mask]
    have := sbb_toNat (BitVec.setWidth 64 (0 : BitVec 32)) (t.mem.readW (off B (em + 8 * j)) 64) b
    rw [show (BitVec.setWidth 64 (0 : BitVec 32)).toNat = 0 from rfl, Nat.zero_add] at this
    exact ⟨_, _, rfl, rfl, this⟩
  obtain t₁14 : t₁.gpr .r14 = BitVec.ofNat 64 j := (k₁.gpr (by decide)).trans hI.r14
  obtain t₁12 : t₁.gpr .r12 = BitVec.ofNat 64 w := (k₁.gpr (by decide)).trans t12
  refine WP.mono (count_ok t₁ t₁14 t₁12 (by omega_using [hM, hj, hn]) (by omega_using [hM, hn])) fun t' ⟨hz, h14, hm', k'⟩ => ⟨hz, ?_⟩
  obtain hy : t.mem.readW (off B (em + 8 * j)) 64 = word s₀.mem B (em + 8 * j) := hI.out.word (by omega_using [sM, hj])
      (by omega_using [hM, hj, hn])
  rw [hy] at hv₁
  obtain hmem : t'.mem = t.mem.writeW (off B (ex + 8 * j)) v := by rw [hm', hm₁]
  refine ⟨hI.scr.congr (k'.2.2.trans k₁.2.2), ((hI.keep.trans k₁).trans k').mono (by decide), h14, ?_,
    ⟨b', (k'.gpr (by decide)).trans hbp₁, ?_⟩⟩
  · rw [hmem]
    intro x hx'
    rw [writeW_outside t.mem B v (by omega_using [hX, hj, hn]) x (by omega_using [hx'])]
    exact hI.out x (by omega_using [hx'])
  · rw [hmem, wv_writeW_top _ _ _ _ _ (by omega_using [hX, hj, hn])]
    simp only [wv]
    rw [pow64_succ]
    grind

/-- `x := 0 - m` over `w` words, for `x` at `rbx` and `m` at `r10`: `R - m`,
for `0 < m < R`. -/
theorem neg_ok {s : State} {B : Addr} {Z w ex em : Nat} (hs : Scr s B Z)
    (hbx : s.gpr .rbx = off B ex) (h10 : s.gpr .r10 = off B em) (h12 : s.gpr .r12 = BitVec.ofNat 64 w)
    (hbp : s.gpr .rbp = mask false) (hw : 1 ≤ w) (hw' : w < 2 ^ 31) (hX : ex + 8 * w ≤ Z)
    (hM : em + 8 * w ≤ Z) (sM : ex + 8 * w ≤ em ∨ em + 8 * w ≤ ex) (hM0 : 0 < wv s.mem B em w) :
    WP isa (wordLoop 0 negBody) s fun t =>
      wv t.mem B ex w = 2 ^ (64 * w) - wv s.mem B em w ∧ Outside B ex (8 * w) s.mem t.mem ∧
      Keep [.rax, .rbp, .r14] s t := by
  obtain h0 : ∀ t, t.gpr .r14 = BitVec.ofNat 64 0 → t.mem = s.mem → Keep [.r14] s t →
      NegInv s B Z ex em 0 t := fun t h14 hm k =>
    ⟨hs.congr k.2.2, k.mono (by decide), h14, by rw [hm]; exact Outside.refl _ _ _ _,
      ⟨false, (k.gpr (by decide)).trans hbp, by simp [wv]⟩⟩
  refine WP.mono (wordLoop_ok (start := 0) (N := w) (by omega_using [hw]) hw' (NegInv s B Z ex em) h0
    (fun j _ hj t hI => negStep_ok hbx h10 h12 hw' hX hM sM hj hI)) fun t hI => ?_
  obtain ⟨b, -, hval⟩ := hI.val
  refine ⟨?_, hI.out, hI.keep⟩
  obtain h1 := wv_lt t.mem B ex w
  obtain h2 := wv_lt s.mem B em w
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one] at hval <;> omega_using [hM0, hval]

/-! ## `R² mod m` by word steps -/

theorem shr2_ofNat {w : Nat} (hw : w < 2 ^ 64) : BitVec.ofNat 64 w >>> 2 = BitVec.ofNat 64 (w / 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega_using [hw])]

/-- `R - m ≡ R (mod m)`, and so for its multiples. -/
theorem sub_mul_mod {R N k : Nat} (h : N ≤ R) : (R - N) * k % N = R * k % N := by
  obtain ⟨D, rfl⟩ : ∃ D, R = D + N := ⟨R - N, by omega_using [h]⟩
  rw [Nat.add_sub_cancel, Nat.add_mul, Nat.add_mul_mod_self_left]

theorem fast_eq (mul : Nat → Nat → Nat → Prog isa) : fast mul = .seq (.block [.mov .rbx (.mem (hdr (sArr aR2))),
      .mov .r10 (.mem (hdr (sArr aN))), .mov .r12 (.mem (hdr sW)), .mov .r8 (.mem (hdr (sArr aTmp))),
      .alu32 .xor .rbp (.reg .rbp)])
    (.seq (wordLoop 0 negBody) (.seq recip (.seq (.block [.mov .rcx (.mem (hdr sW)), .shift .shr .rcx 2])
      (.seq steps (R2Squares.run mul 1))))) := rfl

/-- `fastTest`'s flag: whether the top bit of `T` is set and `w` is a multiple
of 4. -/
theorem fastFlag (T : BitVec 64) {w : Nat} (hw : w < 2 ^ 64) :
    ((T >>> 63 ^^^ BitVec.signExtend 64 (1 : BitVec 32)) ||| (BitVec.ofNat 64 w &&& BitVec.signExtend 64 (3 : BitVec 32))
      == 0) = decide (2 ^ 63 ≤ T.toNat ∧ w % 4 = 0) := by
  obtain h1 : (T >>> 63).toNat = T.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  obtain h3 : (BitVec.ofNat 64 w &&& BitVec.signExtend 64 (3 : BitVec 32)).toNat = w % 4 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, show (BitVec.signExtend 64 (3 : BitVec 32)).toNat
      = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hT := T.isLt
  generalize hx : (T >>> 63 ^^^ BitVec.signExtend 64 (1 : BitVec 32)) = x
  generalize hy : (BitVec.ofNat 64 w &&& BitVec.signExtend 64 (3 : BitVec 32)) = y at h3
  obtain hx' : x.toNat = if 2 ^ 63 ≤ T.toNat then 0 else 1 := by
    rw [← hx, BitVec.toNat_xor, h1, show (BitVec.signExtend 64 (1 : BitVec 32)).toNat = 1 from rfl]
    by_cases h : 2 ^ 63 ≤ T.toNat
    · simp only [h, ite_true, show T.toNat / 2 ^ 63 = 1 by omega_using [h]]; rfl
    · simp only [h, ite_false, show T.toNat / 2 ^ 63 = 0 by omega_using [h]]; rfl
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    obtain e := congrArg BitVec.toNat h
    rw [BitVec.toNat_or, show (0 : BitVec 64).toNat = 0 from rfl, Nat.or_eq_zero_iff] at e
    rw [hx'] at e
    refine ⟨?_, by omega_using [h3, e]⟩
    by_contra hc; simp only [hc, ite_false] at e; omega_using [e]
  · rintro ⟨hP, hQ⟩
    obtain ex : x = 0 := BitVec.eq_of_toNat_eq (by rw [hx']; simp [hP])
    obtain ey : y = 0 := BitVec.eq_of_toNat_eq (by rw [h3, hQ]; rfl)
    rw [ex, ey]; rfl

theorem old_eq (M : Mont) : seqs (old M.mm) = seqs (r2StepsWith (R2Squares.run M.mm 5)) := rfl

end VG.Proof.Bignum.X86_64.R2w
