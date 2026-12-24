module

public import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Ecdsa.X86_64.Inv
import VerifiedGarbage.Proof.Ecdsa.X86_64.Scalar

/-!
# ECDSA on x86-64: the whole function

`sign_ok`: `Cfg.sign` computes the specification's signature of the hash
with `d` and `k`, for any curve the proof of the code supports (`CfgOk`)
whose group law the proofs support (`Law`), with its comb's tables, if
any, right (`CombTbls`), and restores the callee-saved registers. Four
stages, each a lemma: the setup and the table of `k`'s bits (`stage₁`, in
`Stages.lean`), `[k]G` (`gMulK_ok`) and `Z^(p-2)` (`stage₂`, `pPow_ok`), `x`,
`r`, the checks and `k^(n-2)` (`stage₃`, `nPow_ok`), and `s`, its check and the result
(`stage₄`); `signWith_eq` connects what they compute to the specification.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps)

variable {c : Cfg}

/-- After `[k]G` and `Z^(p-2)`. -/
structure St₂ (c : Cfg) (hs : Option Nat) (s₀ : State) (base : Addr) (s : State) : Prop
    extends Keep c s₀ base s where
  k : sv c base s K = kv c s₀
  d : sv c base s D = dv c s₀ >>> shAt c hs D
  e : sv c base s E = ofBytes (Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .rdx) c.C.len) >>> shAt c hs E
  flag : word s.mem base (c.sl FLAG) = BitVec.allOnes 64
  rep : 0 < kv c s₀ → kv c s₀ < c.C.n → Rep c.C (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY))
    (tmv c.C c.n base s (c.sl RZ)) (mul (kv c s₀) (G c.C))
  acc_lt : sv c base s ACC < c.C.p
  acc : toM c.C.p (2 ^ (64 * c.n)) (sv c base s ACC) = tmv c.C c.n base s (c.sl RZ) ^ (c.C.p - 2)
  rz_lt : sv c base s RZ < c.C.p

/-- The program `P` computes `R = [k]G` for a secret `k` after the setup and
(unless `skip`) the table of its bits, and writes only `W`, which misses what
the later steps read. -/
structure GMul (c : Cfg) (skip : Bool) (P : Prog isa) (W : List (Nat × Nat)) : Prop where
  fixed : FixedOk c W
  apart : ∀ i ∈ [K, D, E, FLAG], ∀ w ∈ W, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i
  run : ∀ {hs : Option Nat} {s₀ : State}, Pre c s₀ → ∀ {s : State}, St₁ c hs s₀ (s₀.gpr .r8) s skip →
    WP isa P s fun s' => KeepRegs (powClob c.n) s s' ∧ Unch (s₀.gpr .r8) W s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem (s₀.gpr .r8) ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem (s₀.gpr .r8) x c.n < c.C.p) ∧
      (0 < kv c s₀ → kv c s₀ < c.C.n → Rep c.C (tmv c.C c.n (s₀.gpr .r8) s' (c.sl RX)) (tmv c.C c.n (s₀.gpr .r8) s' (c.sl RY))
        (tmv c.C c.n (s₀.gpr .r8) s' (c.sl RZ)) (mul (kv c s₀) (G c.C)))

theorem apart_gWA4 : ∀ i ∈ [K, D, E, FLAG], ∀ w ∈ gWA c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := fun i hi => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> exact apart_gWA (by decide) (by decide) (by decide)

/-- `gMulKCI_ok`, as a `GMul`. -/
theorem gMulKCI_gMul (hc : BaseCfgOk c) (hmb : MulBaseOkI c) (hC : Law c.C) (hT : CombTbls c) :
    GMul c c.callsMul (gMulKCI c) (gWA c) :=
  ⟨fixedOk_gWA, apart_gWA4, fun hp _ hS =>
    WP.mono (gMulKCI_ok hc hmb hC hT hp hS) fun _ ⟨K', U', M', L', R'⟩ => ⟨K', U', M', L', fun _ => R'⟩⟩

/-- `[k]G`, then `Z^(p-2)`. -/
theorem stage₂ (hc : BaseCfgOk c) {skip : Bool} {P : Prog isa} {W : List (Nat × Nat)} (hP : GMul c skip P W)
    {hs : Option Nat} {s₀ : State} (hp : Pre c s₀) {base : Addr}
    (hb : base = s₀.gpr .r8) {s : State} (hS : St₁ c hs s₀ base s skip)
    {rest : Prog isa} {Q : State → Prop} (h : ∀ s', St₂ c hs s₀ base s' → WP isa rest s' Q) :
    WP isa (.seq P (.seq c.pPow.inline rest)) s Q := by
  subst hb
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hS.scr.nowrap
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  have F := hS.fixed
  refine WP.seq (WP.mono (hP.run hp hS) fun s₅ ⟨K₅, U₅, M₅, L₅, R₅⟩ => ?_)
  obtain hs₅ := hS.scr.of_keepRegs K₅ (rdi_not_powClob _)
  obtain F₅ := F.unch h7 hn hP.fixed U₅
  refine WP.seq (WP.mono (pPow_ok hc hs₅ M₅
    (L₅ (c.sl RZ) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))) fun s₆ ⟨K₆, U₆, lt₆, v₆⟩ => h s₆ ?_)
  obtain e₆ : ∀ {i}, i < 45 → i ∉ [ACC, PT, TMP, DX, DY] → i ∈ [K, D, E, FLAG] →
      sv c (s₀.gpr .r8) s₆ i = sv c (s₀.gpr .r8) s i := fun hi h₁ h₂ =>
    (sv_unch U₆ h7 hn hi (apart_pwW hi h₁)).trans (sv_unch U₅ h7 hn hi (hP.apart _ h₂))
  obtain r₆ : ∀ {i}, i < 45 → i ∉ [ACC, PT, TMP, DX, DY] → sv c (s₀.gpr .r8) s₆ i = sv c (s₀.gpr .r8) s₅ i := fun hi h₁ =>
    sv_unch U₆ h7 hn hi (apart_pwW hi h₁)
  have hF₅ : word s₅.mem (s₀.gpr .r8) (c.sl FLAG) = word s.mem (s₀.gpr .r8) (c.sl FLAG) := by
    have hF := sl_le c h7 (i := FLAG) (by decide)
    refine U₅.word (fun w hw => ?_) (by omega_using [h0, hn, hF])
    rcases hP.apart FLAG (by decide) w hw with h | h
    · exact Or.inl (by omega_using [h0, h])
    · exact Or.inr h
  refine ⟨⟨hs₅.of_keepRegs K₆ (rdi_not_invClob _), ?_, by rw [K₆.wr, K₅.wr, hS.wr],
    F₅.unch h7 hn fixedOk_pwW U₆⟩,
    by rw [e₆ (by decide) (by decide) (by decide), hS.k],
    by rw [e₆ (by decide) (by decide) (by decide), hS.d],
    by rw [e₆ (by decide) (by decide) (by decide), hS.e],
    by rw [flag_unch_pwW U₆ h7 h0 hn, hF₅, hS.flag], ?_, lt₆, ?_,
    ?_⟩
  · rw [K₆.gpr _ (rsi_not_invClob _), K₅.gpr _ (rsi_not_powClob _), hS.rsi]
  · show _ → _ → Rep c.C (toM _ _ (sv c (s₀.gpr .r8) s₆ RX)) (toM _ _ (sv c (s₀.gpr .r8) s₆ RY)) (toM _ _ (sv c (s₀.gpr .r8) s₆ RZ)) _
    rw [r₆ (i := RX) (by decide) (by decide), r₆ (i := RY) (by decide) (by decide),
      r₆ (i := RZ) (by decide) (by decide)]
    exact R₅
  · show _ = toM _ _ (sv c (s₀.gpr .r8) s₆ RZ) ^ _
    rw [r₆ (i := RZ) (by decide) (by decide)]
    exact v₆
  · rw [r₆ (i := RZ) (by decide) (by decide)]
    exact L₅ (c.sl RZ) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))

/-- After `x`, `r`, the checks and `k^(n-2)`. -/
structure St₃ (c : Cfg) (s₀ : State) (base : Addr) (s : State) : Prop extends Keep c s₀ base s where
  d : sv c base s D = dv c s₀
  e : sv c base s E = ev c s₀
  rep : 0 < kv c s₀ → kv c s₀ < c.C.n → Rep c.C (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY))
    (tmv c.C c.n base s (c.sl RZ)) (mul (kv c s₀) (G c.C))
  x_lt : sv c base s X < c.C.p
  x : Fin.ofNat c.C.p (sv c base s X) =
    tmv c.C c.n base s (c.sl RX) * tmv c.C c.n base s (c.sl RZ) ^ (c.C.p - 2)
  rr : sv c base s RR = sv c base s X % c.C.n
  flag : word s.mem base (c.sl FLAG) = BitVec.allOnes 64 &&&
    mask (0 < dv c s₀ ∧ dv c s₀ < c.C.n) &&& mask (0 < kv c s₀ ∧ kv c s₀ < c.C.n) &&&
    mask (sv c base s X % c.C.n ≠ 0)
  acc : toM c.C.n (2 ^ (64 * c.n)) (sv c base s ACC) = Fin.ofNat c.C.n (kv c s₀) ^ (c.C.n - 2)

/-- `x`, `r`, `k R mod n` and the checks, then `k^(n-2)`. -/
theorem stage₃ (hc : BaseCfgOk c) {s₀ : State} {base : Addr} {s : State} (hS : St₂ c (some E) s₀ base s)
    {rest : Prog isa} {Q : State → Prop} (h : ∀ s', St₃ c s₀ base s' → WP isa rest s' Q) :
    WP isa (.seq c.middle.inline (.seq c.nPow.inline rest)) s Q := by
  obtain hSd : sv c base s D = dv c s₀ := by rw [hS.d, shAt_E_D, Nat.shiftRight_zero]
  obtain hSe : sv c base s E = ev c s₀ := by rw [hS.e, shAt_self]
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hS.scr.nowrap
  obtain hnR := unitMod_pow_two hc.n_odd (64 * c.n)
  have F := hS.fixed
  refine WP.seq ?_
  rw [middle_eq hc]
  refine midOps_ok hc hS.scr (modP_of hc F.mp) (modN_of hc F.mn) hS.acc_lt F.one F.zero F.r2n
    fun s₇ Mp => ?_
  obtain F₇ := F.unch h7 hn (fixedOk_slW (l := [XM, X, RR, KM, TMP]) (by decide)) Mp.unch
  refine WP.mono (checks_ok hc Mp.scr F₇.mn) fun s₈ ⟨f₈, k₈, O₈⟩ => ?_
  obtain hs₈ := Mp.scr.of_keepRegs k₈ (by decide)
  obtain F₈ := F₇.unch h7 hn fixedOk_flag O₈.unch
  obtain e₈ : ∀ {i}, i < 45 → i ≠ FLAG → sv c base s₈ i = sv c base s₇ i := fun hi hf =>
    sv_flag O₈ h0 h7 hn hi hf
  obtain e₇ : ∀ {i}, i < 45 → i ∉ [XM, X, RR, KM, TMP] → sv c base s₇ i = sv c base s i := fun hi hl =>
    sv_unch Mp.unch h7 hn hi (apart_slW hl)
  refine WP.seq (WP.mono (nPow_ok hc hs₈ (modN_of hc F₈.mn)
    (lt_of_eq_of_lt (e₈ (i := KM) (by decide) (by decide)) Mp.km_lt)) fun s₉ ⟨K₉, U₉, lt₉, v₉⟩ => h s₉ ?_)
  obtain e₉ : ∀ {i}, i < 45 → i ∉ [ACC, PT, TMP, DX, DY] → sv c base s₉ i = sv c base s₈ i := fun hi hl =>
    sv_unch U₉ h7 hn hi (apart_pwW hi hl)
  -- The slots `middle` and the power do not write.
  obtain a₉ : ∀ {i}, i < 45 → i ∉ [ACC, PT, TMP, DX, DY] → i ≠ FLAG → i ∉ [XM, X, RR, KM, TMP] →
      sv c base s₉ i = sv c base s i := fun hi h₁ h₂ h₃ =>
    ((e₉ hi h₁).trans (e₈ hi h₂)).trans (e₇ hi h₃)
  obtain x₉ : sv c base s₉ X = sv c base s₇ X :=
    (e₉ (i := X) (by decide) (by decide)).trans (e₈ (by decide) (by decide))
  obtain rr₉ : sv c base s₉ RR = sv c base s₇ RR :=
    (e₉ (i := RR) (by decide) (by decide)).trans (e₈ (by decide) (by decide))
  obtain tR : ∀ i ∈ [RX, RY, RZ], tmv c.C c.n base s₉ (c.sl i) = tmv c.C c.n base s (c.sl i) := by
    intro i hi
    show toM _ _ (sv c base s₉ i) = toM _ _ (sv c base s i)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rw [a₉ (by decide) (by decide) (by decide) (by decide)]
  refine ⟨⟨hs₈.of_keepRegs K₉ (rdi_not_invClob _), ?_, by rw [K₉.wr, k₈.wr, Mp.wr, hS.wr],
    F₈.unch h7 hn fixedOk_pwW U₉⟩,
    by rw [a₉ (i := D) (by decide) (by decide) (by decide) (by decide), hSd],
    by rw [a₉ (i := E) (by decide) (by decide) (by decide) (by decide), hSe],
    by rw [tR RX (by simp), tR RY (by simp), tR RZ (by simp)]; exact hS.rep,
    by rw [x₉]; exact Mp.x_lt,
    by rw [x₉, Mp.x, tR RX (by simp), tR RZ (by simp), hS.acc],
    by rw [rr₉, x₉]; exact Mp.rr, ?_, ?_⟩
  · rw [K₉.gpr _ (rsi_not_invClob _), k₈.gpr _ (by decide), Mp.gpr _ (rsi_not_clob _), hS.rsi]
  · rw [flag_unch_pwW U₉ h7 h0 hn, f₈, flag_unch Mp.unch h7 h0 hn (by decide), hS.flag,
      e₇ (i := D) (by decide) (by decide), e₇ (i := K) (by decide) (by decide), hSd, hS.k, Mp.rr, x₉]
  · refine v₉.trans ?_
    show toM c.C.n (2 ^ (64 * c.n)) (sv c base s₈ KM) ^ _ = _
    rw [e₈ (i := KM) (by decide) (by decide), Mp.km, hS.k]

/-- The result the contract asks for: the specification's signature of the
hash with `d` and `k`, big-endian, and `1`, or zeros and `0`. -/
def SignPost (c : Cfg) (s₀ s' : State) : Prop :=
  match Spec.Ecdsa.signWith c.C (dv c s₀)
      (Spec.Ecdsa.hashToInt c.C (Spec.Ecdsa.bytesAt s₀.mem (s₀.gpr .rdx) c.C.len)) (kv c s₀) with
  | some rs => (s'.gpr .rax).setWidth 32 = 1 ∧
      Spec.Ecdsa.bytesAt s'.mem (s₀.gpr .rdi) (2 * c.C.len) = Spec.Ecdsa.encode c.C rs
  | none => (s'.gpr .rax).setWidth 32 = 0 ∧
      Spec.Ecdsa.bytesAt s'.mem (s₀.gpr .rdi) (2 * c.C.len) = List.replicate (2 * c.C.len) 0

theorem kBitsIf_inline (c : Cfg) (b : Bool) : (c.kBitsIf b).inline = c.kBitsIf b := by
  cases b <;> rfl

/-- The signature inlined: only `[k]G` and the inversions call functions. -/
theorem sign_inline (c : Cfg) : c.sign.inline = .seq (.block c.setup) (.seq c.kBits
    (.seq c.gMulKC.inline (.seq c.pPow.inline (.seq c.middle.inline (.seq c.nPow.inline c.scalar.inline))))) := by
  show Code.seq _ (Code.seq c.kBits.inline (Code.seq _
    (Code.seq c.pPow.inline (Code.seq c.middle.inline (Code.seq c.nPow.inline c.scalar.inline))))) = _
  rw [Cfg.kBits, kBitsIf_inline]
  rfl

/-- The signature as the proofs run it: inlined, with `[k]G` as `P`. -/
def signP (c : Cfg) (P : Prog isa) : Prog isa := .seq (.block c.setup) (.seq c.kBits
    (.seq P (.seq c.pPow.inline (.seq c.middle.inline (.seq c.nPow.inline c.scalar.inline)))))

/-- The signature as the proofs run it: inlined, with `[k]G` as `gMulKCI`. -/
def signI (c : Cfg) : Prog isa := signP c (gMulKCI c)

/-- Where `vg_<curve>_mul_base` calls nothing, the signature inlined is `signI`. -/
theorem sign_inline_signI {c : Cfg} (hmb : MulBaseOk c) : c.sign.inline = signI c := by
  rw [sign_inline, gMulKC_inline hmb]; rfl

end VG.Proof.Ecdsa.X86_64
