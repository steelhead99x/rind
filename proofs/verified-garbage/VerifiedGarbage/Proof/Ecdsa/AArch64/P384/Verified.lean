module

public import VerifiedGarbage.Proof.Ecdh.AArch64.P384.Area
public import VerifiedGarbage.Proof.P384.AArch64.Comb
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.P384.Comb7
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
public import VerifiedGarbage.Proof.Ecdsa.AArch64.P384.Contract
public import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.MontModuli
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.CombCall
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.P384.Lit
meta import VerifiedGarbage.Proof.P384.Point
meta import VerifiedGarbage.Proof.Framework.AArch64.LaneSymTaint
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.P384.Prime
meta import VerifiedGarbage.Proof.P384.Order
import VerifiedGarbage.Proof.Weierstrass.AArch64.MontModuli
import VerifiedGarbage.Proof.Ecdsa.AArch64.P384.Lit
import VerifiedGarbage.Proof.P384.Point
import VerifiedGarbage.Proof.Ecdsa.AArch64.CombCall
import VerifiedGarbage.Proof.P384.Prime
import VerifiedGarbage.Proof.P384.Order
import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Impl.Ecdsa.P384.AArch64

/-!
# ECDSA over P-384 on AArch64: `Verified`

P-384 is a curve the proof supports (`p384_ok`, given the inversions' soundness `InvSounds`, and `Law` for its group
law, which the registration file supplies: `Proof.P384.law` and `invSound_of_toM`), so `sign_ok` gives
the contract's postcondition; `x19`–`x25` are restored, and no instruction
writes the other callee-saved registers, `sp` or a SIMD register
(`abiPreserved_of`). Constant time by taint tracking: the only branches are on
loop counters, and every address is an argument plus a constant or a counter.
-/

@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.Ecdsa.AArch64.P384

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass

theorem p384_nBits : 64 * p384.n ≤ Spec.Ecdsa.nBits p384.C := by
  show 384 ≤ Spec.P384.curve.n.log2 + 1
  have : 383 ≤ Spec.P384.curve.n.log2 :=
    (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  omega_using [this]

theorem p384_ok (hI : Weierstrass.AArch64.InvSounds) : CfgOk p384 where
  window_tmp := by decide +kernel
  n0 := by decide
  n10 := by decide
  onG := Proof.P384.onCurve_G
  p_odd := by decide +kernel
  n_odd := by decide +kernel
  p_lt := by decide +kernel
  n_lt := by decide +kernel
  p_ge := by decide +kernel
  n_ge := by decide +kernel
  p_lt_2n := by decide +kernel
  minv_p := by decide +kernel
  minv_n := by decide +kernel
  red_p := by decide +kernel
  red_n := by decide +kernel
  len8 := by decide
  len_lo := by decide
  len_hi := by decide
  sh := by have := p384_nBits; have : p384.n = 6 := rfl; have : p384.C.len = 48 := rfl; unfold Cfg.sh; omega_arith
  n4 := by decide
  sound_p := hI (by
    show IsPrime Spec.P384.curve.p
    rw [show Spec.P384.curve.p =
      39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319
      by decide +kernel]
    exact Proof.P384.prime_39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319)
  inv_p := InvOk.ofMod (by decide +kernel) (by decide)
  inv_n := fun _ => ⟨hI Proof.P384.n_prime, InvOk.ofMod (by decide +kernel) (by decide)⟩
  chain_n := fun h => absurd h (by decide)
  am3 := by unfold AM3; decide +kernel
  call_p := fun _ _ h => by
    have e : (Mont.callOf p384.MP').map Prod.snd = some p384.C.p := by decide +kernel
    obtain rfl : _ = _ := Option.some.inj (e.symm.trans (congrArg (Option.map Prod.snd) h))
    exact ⟨rfl, Mont.p384p_ok⟩
  call_n := fun _ _ h => by
    have e : (Mont.callOf p384.MN').map Prod.snd = some p384.C.n := by decide +kernel
    obtain rfl : _ = _ := Option.some.inj (e.symm.trans (congrArg (Option.map Prod.snd) h))
    exact ⟨rfl, Mont.p384n_ok⟩
  inv_at := .inr (by decide +kernel)
  inv_fn := fun _ => ⟨by decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide⟩
  padd := fun h => absurd rfl h
  check_fn := fun _ => ⟨by lit_decide, by lit_decide, by lit_decide⟩

theorem pre_of {s : State} (h : signAArch64.pre s) : Pre p384 s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, held, fit, hdw⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    ⟨by rw [h1]; simp, held, fit, hdw _ (by simp)⟩⟩

/-! ## `[k]G` -/

section Comb

open VG.Impl.Fe58.AArch64.Area (near)
open VG.Impl.Ecdh.AArch64.P384Window (at_)
open VG.Proof.Mont.AArch64.P384Field (p)
open VG.Proof.Fe58.AArch64 (M T Kv tR look env)
open VG.Proof.P384.AArch64 (sl wv sl_w Crv)
open VG.Proof.P384.AArch64.Comb (Tbs Le tau tw Mu mult_ok bdV)
open VG.Proof.Ecdh.AArch64.Area (Part near_st look_keep)
open VG.Proof.Ecdh.AArch64.P384.Window (cp_ok out_ok rep_scale r6 r6_inv)

/-- The table's entries. -/
def xy (c : Cfg) (j e : Nat) : Fe c.C × Fe c.C := (Fin.ofNat c.C.p ((combAt c.tbl j e).1 * c.R % c.C.p), Fin.ofNat c.C.p ((combAt c.tbl j e).2 * c.R % c.C.p))

theorem words_num (m : Mem) (T : Addr) (a : Nat) : wv (fun i => m.readW (T + BitVec.ofNat 64 (a + 8 * i)) 64) 0 6 = wordsVal m T a 6 := by
  simp only [wv, wordsVal, Mont.word, off, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, Nat.zero_add]

theorem tbs_of {c : Cfg} (h6 : c.n = 6) (H : Crv c.C) (hs : c.tsym = "VG_P384_COMB") (hJ : c.tbl.length = 55) (hH : ∀ j < 55, (c.tbl.getD j []).length = 64) {base τ : Addr} {s : State}
    (hy : s.syms c.tsym = τ) (hT : TblMem s τ c.combWords) (ho : ∀ i < c.combWords.length, ∀ b < 8, size ≤ ofs base (τ + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) :
    Tbs (base + 4096#64) c.C (xy c) (env (base + 4096#64) s) := by
  have hl : c.combWords.length = 42240 := by rw [Cfg.combWords, tcombWords_length hJ hH, h6]
  rw [hl] at ho
  have hr := hT.rd
  rw [hl] at hr
  have hb {j u : Nat} : tau (env (base + 4096#64) s) j + BitVec.ofNat 64 u = τ + BitVec.ofNat 64 (6144 * j + u) := by
    show s.syms "VG_P384_COMB" + BitVec.ofNat 64 (6144 * j) + BitVec.ofNat 64 u = _
    rw [← hs, hy, Offset.add_add]
  have out {j u : Nat} (hj : j < 55) (hu : u < 6144) : 4096 ≤ ofs (base + 4096#64) (τ + BitVec.ofNat 64 (6144 * j + u)) := by
    have := ho ((6144 * j + u) / 8) (by omega) ((6144 * j + u) % 8) (by omega)
    rw [Offset.add_add, Nat.div_add_mod] at this
    generalize τ + BitVec.ofNat 64 (6144 * j + u) = x at *
    simp only [ofs, size] at this ⊢
    rw [VG.Proof.Ecdh.AArch64.Area.sub_sub]
    generalize x - base = y at *
    bv_omega
  have rd {j u : Nat} (hj : j < 55) (hu : u + 48 ≤ 6144) : tw (env (base + 4096#64) s) (tau (env (base + 4096#64) s) j) u = wordsVal s.mem τ (6144 * j + u) 6 := by
    rw [← words_num]
    refine VG.Proof.P384.AArch64.wv_congr fun i _ hi => ?_
    rw [hb, ← Nat.add_assoc]
    refine Mem.readW_congr fun b hb => ?_
    show (if _ then _ else _) = _
    rw [Offset.add_add, Nat.add_assoc, Nat.add_assoc]
    exact ite_eq_right (Nat.not_lt.2 (out hj (by omega)))
  have hp := H.p
  have p0 : 0 < c.C.p ∧ c.C.p ≤ 2 ^ 384 := by rw [hp]; decide
  have ent {j e : Nat} (hj : j < 55) (he : e < 64) : wordsVal s.mem τ (6144 * j + 96 * e) 6 = (combAt c.tbl j e).1 * c.R % c.C.p ∧ wordsVal s.mem τ (6144 * j + (96 * e + 48)) 6 = (combAt c.tbl j e).2 * c.R % c.C.p := by
    have hx (x : Nat) : x * c.R % c.C.p < 2 ^ (64 * c.n) := Nat.lt_of_lt_of_le (Nat.mod_lt _ p0.1) (by rw [h6]; exact p0.2)
    have := tbl_entry hT hJ hH hj he (hx _) (hx _)
    rw [h6] at this
    have t (a b : Nat) : wordsVal (s.mem) (τ + BitVec.ofNat 64 a) b 6 = wordsVal s.mem τ (a + b) 6 := by
      rw [← words_num, ← words_num]
      exact VG.Proof.P384.AArch64.wv_congr fun i _ hi => by rw [Offset.add_add, Nat.add_assoc]
    rw [t, t] at this
    exact ⟨(congrArg (wordsVal s.mem τ · 6) (by omega)).trans this.1, (congrArg (wordsVal s.mem τ · 6) (by omega)).trans this.2⟩
  have le (x : Nat) : x * c.R % c.C.p ≤ p := hp ▸ Nat.le_of_lt (Nat.mod_lt _ p0.1)
  refine ⟨fun j hj => ⟨⟨fun o ho => ?_, fun o ho => ?_⟩, fun e he => ⟨?_, ?_⟩⟩, fun j hj e he => ?_, fun j hj e he => ?_⟩
  · rw [hb]; exact VG.CallLay.inRegions_sub hr (by omega) (by decide)
  · rw [hb]; exact out hj ho
  · rw [rd hj (by omega), (ent hj he).1]; exact le _
  · rw [rd hj (by omega), (ent hj he).2]; exact le _
  · exact congrArg (Fin.ofNat c.C.p) ((rd hj (by omega)).trans (ent hj he).1)
  · exact congrArg (Fin.ofNat c.C.p) ((rd hj (by omega)).trans (ent hj he).2)

theorem clob6 : ∀ r ∈ tcombClob 9, r ∈ tcombClob 6 := by decide +kernel

/-- The comb computes `[k]G`. -/
theorem combPlain_ok {c : Cfg} (hc : BaseCfgOk c) (h6 : c.n = 6) (H : Crv c.C) (hy : c.tsym = "VG_P384_COMB") (hJ : c.tbl.length = 55)
    (hH : ∀ j < 55, (c.tbl.getD j []).length = 64) {kmax : Nat} (hh : ∀ k, k % 2 = 1 → k < c.C.n → OddComb.Hyp c.C 55 kmax (xy c) k) : CombCorrect c c.combPlain := by
  intro base k τ s hs hm hf ⟨hk, hn⟩
  have h7 := hc.n10
  have h9 : c.n ≤ 9 := by omega
  have hW : (4096, 4096) ∈ combPW c := List.mem_append_right _ (by simp)
  have hR : ∀ i ∈ [RX, RY, RZ], (c.sl i, 8 * c.n) ∈ combPW c := fun i hi => by
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [tcombW_eq]
    refine List.mem_append_left _ (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n)) ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    grind
  unfold Cfg.combPlain
  -- The scalar and the order.
  refine WP.seq (WP.block_append_iff.2 (WP.mono_syms (cp_ok (W := [(4096, 4096)]) h6 hs (n := 10) (i := K) (by decide) (by decide) (by decide) (by decide) (List.mem_singleton_self _)) fun s1 ⟨v1, k1, w1⟩ y1 =>
    WP.mono_syms (cp_ok (W := [(4096, 4096)]) h6 (k1.scr hs) (n := 11) (i := MN) (by decide) (by decide) (by decide) (by decide) (List.mem_singleton_self _)) fun s2 ⟨v2, k2, w2⟩ y2 => ?_))
  have v1 := ((sl_w (n := 10) (by decide) fun i h1 h2 => w2 _ (by omega) (by omega)).trans v1).trans hk
  have v2 := (v2.trans (sv_unch k1.mem h7 hs.nowrap (by decide) fun w hw => List.mem_singleton.mp hw ▸ .inl (sl_le_half c h7 (i := MN) (by decide) (by decide)))).trans hn
  have q2 := k1.trans k2
  have t2 := tbs_of h6 H hy hJ hH (s := s2) (by rw [y2, y1]; exact hf.tsym) (TblMem.of_unch hf.tbl (by rw [q2.rd, q2.wr]) q2.mem (by decide) hf.out) hf.out
  have q2 := q2.mono fun w hw => List.mem_singleton.mp hw ▸ hW
  -- The multiplication.
  refine WP.seq (WP.mono (near_st (W := combPW c) (V := bdV) (Q := fun m => (∀ n < 3, sl m n < p) ∧ (1 ≤ k → k < c.C.n → Rep c.C (Proof.P384.AArch64.ev c.C.p m 0) (Proof.P384.AArch64.ev c.C.p m 1) (Proof.P384.AArch64.ev c.C.p m 2) (mul k (G c.C)))) (q2.scr hs) (fun m hx hm he => ?_) hW)
    fun s3 ⟨⟨m, ⟨l3, r3⟩, g3⟩, k3⟩ => ?_)
  · have e (n : Nat) (h : n < 48) (h8 : n ≠ 8) : sl m n = sl (look (base + 4096#64) s2) n := sl_w h8 fun i h1 h2 => hm i (by omega)
    refine T.mono (mult_ok H hh hx ((e 11 (by decide) (by decide)).trans v2) (by rw [he]; exact t2)) fun m' h => ⟨⟨h.lt, ?_⟩, h.ln1, ?_⟩
    · have := h.r
      rw [(e 10 (by decide) (by decide)).trans v1] at this
      exact this
    · exact (Kv.refl _ _ _ _).trans h.fr (by decide) (fun _ h => h) fun j hj => by simp only [VG.Proof.P384.AArch64.Comb.muW] at hj; omega
  have q3 := q2.trans k3
  have g3 (n : Nat) (hn : n < 3) : sl (look (base + 4096#64) s3) n = sl m n := sl_w (by omega) fun i h1 h2 => g3 _ (by omega)
  -- The coordinates.
  have up {s t : State} {i n : Nat} (hi : i ∈ [RX, RY, RZ]) (hn : n < 3) (u : Unch base (slW c [i]) s.mem t.mem) : sl (look (base + 4096#64) t) n = sl (look (base + 4096#64) s) n :=
    VG.Proof.Ecdh.AArch64.P384.Window.Part.look u (fun w hw => by
      have h := (by decide : ∀ i ∈ [RX, RY, RZ], i < 45 ∧ i ≠ TMP) i hi
      rw [List.mem_singleton.mp hw]; exact sl_le_half c h7 h.1 h.2) (by omega) (by omega)
  refine WP.block_append_iff.2 (WP.mono (out_ok h6 (q3.scr hs) (n := 0) (i := RX) (by decide) (by decide) (by simp) (hR _ (by simp))) fun s4 ⟨v4, k4, u4⟩ => ?_)
  refine WP.block_append_iff.2 (WP.mono (out_ok h6 ((q3.trans k4).scr hs) (n := 1) (i := RY) (by decide) (by decide) (by simp) (hR _ (by simp))) fun s5 ⟨v5, k5, u5⟩ => ?_)
  refine WP.mono (out_ok h6 (((q3.trans k4).trans k5).scr hs) (n := 2) (i := RZ) (by decide) (by decide) (by simp) (hR _ (by simp))) fun t ⟨v6, k6, u6⟩ => ?_
  have q := ((q3.trans k4).trans k5).trans k6
  have eX : sv c base t RX = sl m 0 :=
    ((sv_unch u6 h7 hs.nowrap (by decide) (apart_slW (by decide))).trans (sv_unch u5 h7 hs.nowrap (by decide) (apart_slW (by decide)))).trans (v4.trans (g3 0 (by decide)))
  have eY : sv c base t RY = sl m 1 := (sv_unch u6 h7 hs.nowrap (by decide) (apart_slW (by decide))).trans (v5.trans ((up (by simp) (by decide) u4).trans (g3 1 (by decide))))
  have eZ : sv c base t RZ = sl m 2 := v6.trans ((up (by simp) (by decide) u5).trans ((up (by simp) (by decide) u4).trans (g3 2 (by decide))))
  refine ⟨⟨fun r hr => q.gpr r fun h => hr (by show r ∈ tcombClob c.n; rw [h6]; exact clob6 r h), q.rd, q.wr, q.sp⟩, q.mem, hm.unch q.mem (apart_combP h7 (i := MP) (by decide) (by decide)) hs.nowrap, fun x hx => ?_, fun h1 h2 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [H.p]
    rcases hx with rfl | rfl | rfl
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq eX) (l3 0 (by decide))
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq eY) (l3 1 (by decide))
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq eZ) (l3 2 (by decide))
  · have t6 {i n : Nat} (h : sv c base t i = sl m n) : tmv c.C c.n base t (c.sl i) = Proof.P384.AArch64.ev c.C.p m n * rinv c.C.p (2 ^ (64 * 6)) := by
      show toM _ (2 ^ (64 * c.n)) (Ecdsa.AArch64.sv c base t i) = _
      rw [h, h6]; rfl
    show Rep c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY)) (tmv c.C c.n base t (c.sl RZ)) _
    rw [t6 eX, t6 eY, t6 eZ]
    exact rep_scale H.law (fun e => H.law.one_ne_zero (by rw [← r6_inv hc.p_odd, e]; grind)) (r3 h1 h2)

/-- The words are the coordinates: `R` times what `p384Plain` divides by `R`. -/
theorem plain_r (x : Nat) : Fin.ofNat Spec.P384.curve.p (x * p384RInv % Spec.P384.curve.p * p384.R % p384.C.p) = Fin.ofNat Spec.P384.curve.p x := by
  refine Fin.ext ?_
  show _ % Spec.P384.curve.p % Spec.P384.curve.p = _ % _
  rw [Nat.mod_mod, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, show p384RInv * p384.R % Spec.P384.curve.p = 1 by decide +kernel, Nat.mul_one, Nat.mod_mod]

/-- What the multiplication needs of P-384 and its table. -/
theorem hyp_of (hL : Law Spec.P384.curve) (hT : CombOkW Spec.P384.curve 7 55 Impl.P384.p384Comb7 Impl.P384.p384Comb7Start)
    (ha : AM3 Spec.P384.curve) {k : Nat} (h : k % 2 = 1) (hk : k < 2 ^ 384) : OddComb.Hyp Spec.P384.curve 55 (2 ^ 384) (xy p384) k where
  law := hL
  am3 := ha
  gen := Proof.P384.onCurve_G
  booth := Proof.P384.booth hL rfl rfl
  ord := ⟨383, by decide, by decide +kernel⟩
  odd := h
  lt := hk
  rep j hj e he := by
    have := hT.entry j hj e he
    have c : combAt p384.tbl j e = ((combAt Impl.P384.p384Comb7 j e).1 * p384RInv % Spec.P384.curve.p, (combAt Impl.P384.p384Comb7 j e).2 * p384RInv % Spec.P384.curve.p) := by
      rw [combAt, p384_tbl_row, getD_map _ _ _ (0, 0) (by simp), combAt]
    unfold xy
    rw [combPtW, c]
    show Rep _ (Fin.ofNat _ (_ * _ % _ * _ % _)) (Fin.ofNat _ (_ * _ % _ * _ % _)) _ _
    rw [plain_r, plain_r, this]
    exact rep_affine' hL _ _

theorem combP384_correct (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hT : CombOkW Spec.P384.curve 7 55 Impl.P384.p384Comb7 Impl.P384.p384Comb7Start) : CombCorrect p384 combP384 := by
  have hc := p384_ok hI
  have H := VG.Proof.Ecdh.AArch64.P384.Window.crv hL hO hc.am3
  show CombCorrect p384 p384.combPlain
  exact combPlain_ok hc.toBaseCfgOk rfl H rfl p384_tbl_len p384_tbl_lenH (fun k h hk => hyp_of hL hT hc.am3 h (Nat.lt_trans hk H.n4))

end Comb

/-- A call of `vg_p384_comb` does what the comb does (`combCorrect_call`). -/
theorem gMulP384_correct (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hT : CombOkW Spec.P384.curve 7 55 Impl.P384.p384Comb7 Impl.P384.p384Comb7Start) : CombCorrect p384 gMulP384 :=
  combCorrect_call (comb := combP384) (combP384_correct hL hO hI hT) (by lit_decide)

theorem sign_ct : ConstantTime isa signAArch64.pre signAArch64.pub signP384 :=
  VG.Taint.constantTime (A := taintLS [p384.tsym]) (LaneTaint.ofRegs [.x0, .x1, .x2, .x3, .x4])
    (fun _ _ _ _ ⟨h0, h1, h2, h3, h4, hsp, hsy⟩ => LaneSymTaint.agree_ofRegs ⟨⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4⟩, fun n hn => by
      simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩) (by taint_decide)

end VG.Proof.Ecdsa.AArch64.P384
