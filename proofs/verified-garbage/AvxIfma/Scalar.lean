import AvxIfma.Mem
import AvxIfma.Check

/-!
# General-purpose instructions on the two machines

The general-purpose instructions the checker pairs with themselves
(`sinfo`) compute the same on two machines that agree on what they read:
`SRel` relates the original's state to the re-encoded code's where the
latter's stack pointer is `δ` lower, its writable regions have `W` before
the original's, and its memory differs only in `F`, which no region of the
original's overlaps. Such an instruction that does not name `rsp` (when `δ`
is not zero) makes the same accesses on both and keeps the relation.
-/

namespace AvxIfma

open VG VG.X86_64

structure SRel (F : Region) (δ : BitVec 64) (W : List Region) (s t : State) : Prop where
  gpr : ∀ r, r ≠ .rsp → t.gpr r = s.gpr r
  rsp : t.gpr .rsp = s.gpr .rsp - δ
  cf : t.cf = s.cf
  zf : t.zf = s.zf
  sf : t.sf = s.sf
  of : t.of = s.of
  rd : t.rd = s.rd
  wr : t.wr = W ++ s.wr
  mem : ∀ x, ¬ F.Contains x 1 → t.mem x = s.mem x
  sep : ∀ r ∈ s.rd ++ s.wr, ∀ x, r.Contains x 1 → ¬ F.Contains x 1

/-- The registers `rs` are not `rsp`, unless the stack pointers agree. -/
def RspOK (δ : BitVec 64) (rs : List Reg) : Prop := δ = 0 ∨ .rsp ∉ rs

namespace SRel

variable {F : Region} {δ : BitVec 64} {W : List Region} {s t : State}

theorem gpr' (h : SRel F δ W s t) {r : Reg} (hr : δ = 0 ∨ r ≠ .rsp) : t.gpr r = s.gpr r := by
  by_cases e : r = .rsp
  · subst e; rcases hr with hr | hr
    · rw [h.rsp, hr]; simp
    · exact absurd rfl hr
  · exact h.gpr r e

theorem gpr_of (h : SRel F δ W s t) {rs : List Reg} (hrs : RspOK δ rs) {r : Reg} (hr : r ∈ rs) :
    t.gpr r = s.gpr r :=
  h.gpr' (hrs.imp id fun hn e => hn (e ▸ hr))

theorem ea (h : SRel F δ W s t) {m : MemOp} (hm : RspOK δ (memRegs m)) : t.ea m = s.ea m := by
  have hb := h.gpr_of hm (List.mem_cons_self ..)
  unfold State.ea
  cases hi : m.index with
  | none => simp [hb]
  | some i =>
    have := h.gpr_of hm (r := i) (by simp [memRegs, hi])
    simp [hb, this]

theorem inRegions (h : SRel F δ W s t) {a : Addr} {n : Nat} (ha : InRegions (s.rd ++ s.wr) a n) :
    InRegions (t.rd ++ t.wr) a n := by
  obtain ⟨r, hr, hc⟩ := ha
  refine ⟨r, ?_, hc⟩
  rw [h.rd, h.wr]; simp only [List.mem_append] at hr ⊢
  rcases hr with hr | hr
  · exact Or.inl hr
  · exact Or.inr (Or.inr hr)

theorem inRegions_wr (h : SRel F δ W s t) {a : Addr} {n : Nat} (ha : InRegions s.wr a n) :
    InRegions t.wr a n := by
  obtain ⟨r, hr, hc⟩ := ha
  exact ⟨r, by rw [h.wr]; exact List.mem_append_right _ hr, hc⟩

theorem readW (h : SRel F δ W s t) {a : Addr} {w : Nat} (ha : InRegions (s.rd ++ s.wr) a (w / 8)) :
    t.mem.readW a w = s.mem.readW a w := by
  obtain ⟨r, hr, hc⟩ := ha
  exact readW_congr fun k hk => h.mem _ (h.sep r hr _ (contains_byte hc hk))

theorem byte (h : SRel F δ W s t) {a : Addr} (ha : InRegions (s.rd ++ s.wr) a 1) :
    t.mem a = s.mem a := by
  obtain ⟨r, hr, hc⟩ := ha
  exact h.mem _ (h.sep r hr _ hc)

theorem setReg (h : SRel F δ W s t) {d : Reg} (hd : d ≠ .rsp) (v : BitVec 64) :
    SRel F δ W (s.setReg d v) (t.setReg d v) where
  gpr r hr := by simp only [State.setReg]; split <;> simp [h.gpr r hr]
  rsp := by simp only [State.setReg, if_neg (Ne.symm hd)]; exact h.rsp
  cf := h.cf
  zf := h.zf
  sf := h.sf
  of := h.of
  rd := h.rd
  wr := h.wr
  mem := h.mem
  sep := h.sep

theorem setFlags (h : SRel F δ W s t) (c o z n : Option Bool) :
    SRel F δ W (s.setFlags c o z n) (t.setFlags c o z n) :=
  { h with cf := rfl, zf := rfl, sf := rfl, of := rfl }

/-- A write within the original's writable regions keeps the relation, and
leaves `F` as it was. -/
theorem write (h : SRel F δ W s t) {a : Addr} {w : Nat} (v : BitVec w)
    (ha : InRegions s.wr a (w / 8)) :
    SRel F δ W { s with mem := s.mem.writeW a v } { t with mem := t.mem.writeW a v } ∧
      ∀ x, F.Contains x 1 → t.mem.writeW a v x = t.mem x := by
  obtain ⟨r, hr, hc⟩ := ha
  have hr' : r ∈ s.rd ++ s.wr := List.mem_append_right _ hr
  refine ⟨{ h with
    mem := fun x hx => by
      simp only [Mem.writeW, write_apply]
      split
      · rfl
      · exact h.mem x hx }, fun x hx => ?_⟩
  simp only [Mem.writeW, write_apply]
  split
  · next hlt => exact absurd hx (h.sep r hr' x (contains_of_written hc hlt))
  · rfl

end SRel

/-! ## Loads and stores -/

section
variable {F : Region} {δ : BitVec 64} {W : List Region} {s t : State}

theorem load64_eq (h : SRel F δ W s t) {a : Addr} {v : BitVec 64} (hl : s.load64 a = some v) :
    t.load64 a = some v := by
  unfold State.load64 at *
  split at hl
  · next ha => rw [if_pos (h.inRegions ha), h.readW ha]; exact hl
  · cases hl

theorem load32_eq (h : SRel F δ W s t) {a : Addr} {v : BitVec 32} (hl : s.load32 a = some v) :
    t.load32 a = some v := by
  unfold State.load32 at *
  split at hl
  · next ha => rw [if_pos (h.inRegions ha), h.readW ha]; exact hl
  · cases hl

theorem load8_eq (h : SRel F δ W s t) {a : Addr} {v : Byte} (hl : s.load8 a = some v) :
    t.load8 a = some v := by
  unfold State.load8 at *
  split at hl
  · next ha => rw [if_pos (h.inRegions ha), h.byte ha]; exact hl
  · cases hl

theorem load256_eq (h : SRel F δ W s t) {a : Addr} {v : BitVec 256} (hl : s.load256 a = some v) :
    t.load256 a = some v := by
  unfold State.load256 at *
  split at hl
  · next ha => rw [if_pos (h.inRegions ha), h.readW ha]; exact hl
  · cases hl

/-- The parts of a state no general-purpose instruction changes. -/
structure Same (s s₁ : State) : Prop where
  xmm : s₁.xmm = s.xmm
  ymmHi : s₁.ymmHi = s.ymmHi
  zmmHi : s₁.zmmHi = s.zmmHi
  ymmH : s₁.ymmH = s.ymmH
  zmmHiH : s₁.zmmHiH = s.zmmHiH
  mxcsr : s₁.mxcsr = s.mxcsr
  rd : s₁.rd = s.rd
  wr : s₁.wr = s.wr
  unknowns : s₁.unknowns = s.unknowns
  syms : s₁.syms = s.syms

/-- After a general-purpose instruction, from `s` and `t` to `s₁` and `t₁`:
the relation, `F` as it was on both, and the rest as it was. -/
structure Out (F : Region) (δ : BitVec 64) (W : List Region) (s s₁ t t₁ : State) : Prop where
  rel : SRel F δ W s₁ t₁
  tF : ∀ x, F.Contains x 1 → t₁.mem x = t.mem x
  sF : ∀ x, F.Contains x 1 → s₁.mem x = s.mem x
  tS : Same t t₁
  sS : Same s s₁
  tR : t₁.gpr .rsp = t.gpr .rsp
  sR : s₁.gpr .rsp = s.gpr .rsp

namespace Out

theorem refl (h : SRel F δ W s t) : Out F δ W s s t t :=
  ⟨h, fun _ _ => rfl, fun _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem setReg {s₁ t₁ : State} (o : Out F δ W s s₁ t t₁) {d : Reg} (hd : d ≠ .rsp) (v : BitVec 64) :
    Out F δ W s (s₁.setReg d v) t (t₁.setReg d v) :=
  ⟨o.rel.setReg hd v, o.tF, o.sF, { o.tS with }, { o.sS with },
    by simp [State.setReg, Ne.symm hd, o.tR], by simp [State.setReg, Ne.symm hd, o.sR]⟩

theorem setFlags {s₁ t₁ : State} (o : Out F δ W s s₁ t t₁) (c v z n : Option Bool) :
    Out F δ W s (s₁.setFlags c v z n) t (t₁.setFlags c v z n) :=
  ⟨o.rel.setFlags c v z n, o.tF, o.sF, { o.tS with }, { o.sS with }, o.tR, o.sR⟩

end Out

theorem store_gen (h : SRel F δ W s t) {a : Addr} {w : Nat} (v : BitVec w)
    (ha : InRegions s.wr a (w / 8)) :
    Out F δ W s { s with mem := s.mem.writeW a v } t { t with mem := t.mem.writeW a v } := by
  refine ⟨(h.write v ha).1, (h.write v ha).2, fun x hx => ?_,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl⟩
  obtain ⟨r, hr, hc⟩ := ha
  simp only [Mem.writeW, write_apply]
  split
  · next hlt => exact absurd hx (h.sep r (List.mem_append_right _ hr) x (contains_of_written hc hlt))
  · rfl

theorem store64_eq (h : SRel F δ W s t) {a : Addr} {v : BitVec 64} {s₁ : State}
    (hs : s.store64 a v = some s₁) : ∃ t₁, t.store64 a v = some t₁ ∧ Out F δ W s s₁ t t₁ := by
  unfold State.store64 at *
  split at hs
  · next ha => cases hs; exact ⟨_, if_pos (h.inRegions_wr ha), store_gen h v ha⟩
  · cases hs

theorem store8_eq (h : SRel F δ W s t) {a : Addr} {v : Byte} {s₁ : State}
    (hs : s.store8 a v = some s₁) : ∃ t₁, t.store8 a v = some t₁ ∧ Out F δ W s s₁ t t₁ := by
  unfold State.store8 at *
  split at hs
  · next ha => cases hs; exact ⟨_, if_pos (h.inRegions_wr ha), store_gen h v ha⟩
  · cases hs

theorem store128_eq (h : SRel F δ W s t) {a : Addr} {v : BitVec 128} {s₁ : State}
    (hs : s.store128 a v = some s₁) : ∃ t₁, t.store128 a v = some t₁ ∧ Out F δ W s s₁ t t₁ := by
  unfold State.store128 at *
  split at hs
  · next ha => cases hs; exact ⟨_, if_pos (h.inRegions_wr ha), store_gen h v ha⟩
  · cases hs

theorem store256_eq (h : SRel F δ W s t) {a : Addr} {v : BitVec 256} {s₁ : State}
    (hs : s.store256 a v = some s₁) : ∃ t₁, t.store256 a v = some t₁ ∧ Out F δ W s s₁ t t₁ := by
  unfold State.store256 at *
  split at hs
  · next ha => cases hs; exact ⟨_, if_pos (h.inRegions_wr ha), store_gen h v ha⟩
  · cases hs

theorem readSrc_eq (h : SRel F δ W s t) {src : Src} (hr : RspOK δ (srcRegs src)) {b : BitVec 64}
    (hb : readSrc s src = some b) : readSrc t src = some b := by
  cases src with
  | reg r => simp only [readSrc] at *; rw [h.gpr_of hr (List.mem_singleton_self r)]; exact hb
  | imm v => exact hb
  | mem m => simp only [readSrc] at *; rw [h.ea hr]; exact load64_eq h hb

theorem readSrc32_eq (h : SRel F δ W s t) {src : Src} (hr : RspOK δ (srcRegs src)) {b : BitVec 32}
    (hb : readSrc32 s src = some b) : readSrc32 t src = some b := by
  cases src with
  | reg r => simp only [readSrc32] at *; rw [h.gpr_of hr (List.mem_singleton_self r)]; exact hb
  | imm v => exact hb
  | mem m => simp only [readSrc32] at *; rw [h.ea hr]; exact load32_eq h hb

theorem srcAddrs_eq (h : SRel F δ W s t) {src : Src} (hr : RspOK δ (srcRegs src)) :
    srcAddrs t src = srcAddrs s src := by
  cases src with
  | mem m => simp only [srcAddrs]; rw [h.ea hr]
  | _ => rfl

end

theorem RspOK.sub {δ : BitVec 64} {rs rs' : List Reg} (h : RspOK δ rs') (hs : ∀ r ∈ rs, r ∈ rs') :
    RspOK δ rs := h.imp id fun hn hm => hn (hs _ hm)

theorem RspOK.tail {δ : BitVec 64} {r : Reg} {rs : List Reg} (h : RspOK δ (r :: rs)) : RspOK δ rs :=
  h.sub fun _ hm => List.mem_cons_of_mem _ hm

theorem RspOK.head {δ : BitVec 64} {r : Reg} {rs : List Reg} (h : RspOK δ (r :: rs)) :
    δ = 0 ∨ r ≠ .rsp := h.imp id fun hn e => hn (e ▸ List.mem_cons_self ..)

/-- A general-purpose instruction the checker pairs with itself makes the
same accesses on the two machines and keeps the relation. -/
theorem scalar_sim {F : Region} {δ : BitVec 64} {W : List Region} {s t s₁ : State} {i : Instr}
    {rd wr : List Reg} (hi : sinfo i = some (rd, wr)) (hrd : RspOK δ rd) (hwr : .rsp ∉ wr)
    (h : SRel F δ W s t) (hs : exec i s = some s₁) :
    ∃ t₁, exec i t = some t₁ ∧ Out F δ W s s₁ t t₁ ∧ addrs i t = addrs i s := by
  have o := Out.refl h
  cases i <;> simp only [sinfo, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi <;>
    obtain ⟨rfl, rfl⟩ := hi <;> try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hwr
  case mov d src =>
    simp only [exec, addrs] at hs ⊢
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hs
    rw [readSrc_eq h hrd hb]
    exact ⟨_, rfl, o.setReg (Ne.symm hwr) b, srcAddrs_eq h hrd⟩
  case store m r =>
    simp only [exec, addrs] at hs ⊢
    rw [h.ea hrd.tail, h.gpr' hrd.head]
    obtain ⟨t₁, ht, ho⟩ := store64_eq h hs
    exact ⟨t₁, ht, ho, by first | rfl | trivial⟩
  case alu op d src =>
    simp only [exec, execAlu, addrs] at hs ⊢
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.1 hs
    rw [readSrc_eq h hrd.tail hb, Option.bind_some, h.gpr d (Ne.symm hwr), h.cf,
      srcAddrs_eq h hrd.tail]
    have hd := Ne.symm hwr
    cases op <;> simp only [arithFlags] at hs ⊢
    all_goals first
      | (cases hs; exact ⟨_, rfl, (o.setFlags _ _ _ _).setReg hd _, by first | rfl | trivial⟩)
      | (cases hs; exact ⟨_, rfl, o.setFlags _ _ _ _, by first | rfl | trivial⟩)
      | (cases hc : s.cf with
          | none => simp [hc] at hs
          | some c =>
            simp only [hc, Option.map_some, Option.some.injEq] at hs ⊢
            cases hs; exact ⟨_, rfl, (o.setFlags _ _ _ _).setReg hd _, by first | rfl | trivial⟩)
  case mov32 d src =>
    simp only [exec, addrs] at hs ⊢
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hs
    rw [readSrc32_eq h hrd hb]
    exact ⟨_, rfl, o.setReg (Ne.symm hwr) _, srcAddrs_eq h hrd⟩
  case alu32 op d src =>
    simp only [exec, execAlu32, addrs] at hs ⊢
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.1 hs
    rw [readSrc32_eq h hrd.tail hb, Option.bind_some, h.gpr d (Ne.symm hwr), h.cf,
      srcAddrs_eq h hrd.tail]
    have hd := Ne.symm hwr
    cases op <;> simp only [arithFlags, State.setReg32] at hs ⊢
    all_goals first
      | (cases hs; exact ⟨_, rfl, (o.setFlags _ _ _ _).setReg hd _, by first | rfl | trivial⟩)
      | (cases hs; exact ⟨_, rfl, o.setFlags _ _ _ _, by first | rfl | trivial⟩)
      | (cases hc : s.cf with
          | none => simp [hc] at hs
          | some c =>
            simp only [hc, Option.map_some, Option.some.injEq] at hs ⊢
            cases hs; exact ⟨_, rfl, (o.setFlags _ _ _ _).setReg hd _, by first | rfl | trivial⟩)
  case movzx8 d m =>
    simp only [exec, addrs] at hs ⊢
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hs
    rw [h.ea hrd, load8_eq h hb]
    exact ⟨_, rfl, o.setReg (Ne.symm hwr) _, by first | rfl | trivial⟩
  case store8 m r =>
    simp only [exec, addrs] at hs ⊢
    rw [h.ea hrd.tail, h.gpr' hrd.head]
    obtain ⟨t₁, ht, ho⟩ := store8_eq h hs
    exact ⟨t₁, ht, ho, by first | rfl | trivial⟩
  case shift op d n =>
    simp only [exec, execShift, addrs] at hs ⊢
    rw [h.gpr d (Ne.symm hwr), h.zf, h.sf]
    have hd := Ne.symm hwr
    split at hs
    · next hn =>
      rw [if_pos hn]
      cases op <;> simp only at hs ⊢ <;> cases hs <;>
        exact ⟨_, rfl, (o.setFlags _ _ _ _).setReg hd _, by first | rfl | trivial⟩
    · cases hs
  case movImm64 d v =>
    simp only [exec, addrs, Option.some.injEq] at hs ⊢
    cases hs; exact ⟨_, rfl, o.setReg (Ne.symm hwr) _, by first | rfl | trivial⟩
  case mul r =>
    simp only [exec, execMul, addrs, Option.some.injEq] at hs ⊢
    rw [h.gpr' hrd.head, h.gpr' hrd.tail.head]
    cases hs; exact ⟨_, rfl, ((o.setFlags _ _ _ _).setReg (by decide) _).setReg (by decide) _, by first | rfl | trivial⟩
  case imul3 d r v =>
    simp only [exec, execImul3, addrs, Option.some.injEq] at hs ⊢
    rw [h.gpr' hrd.head]
    cases hs; exact ⟨_, rfl, (o.setFlags _ _ _ _).setReg (Ne.symm hwr) _, by first | rfl | trivial⟩
  case mulx hi lo src =>
    simp only [exec, execMulx, addrs] at hs ⊢
    cases src with
    | imm v => cases hs
    | reg r | mem r =>
      simp only at hs ⊢
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hs
      rw [readSrc_eq h hrd.tail hb, h.gpr' hrd.head, srcAddrs_eq h hrd.tail]
      exact ⟨_, rfl, (o.setReg (Ne.symm hwr.2) _).setReg (Ne.symm hwr.1) _, by first | rfl | trivial⟩
  case adcx d src =>
    simp only [exec, execAdcx, addrs] at hs ⊢
    cases src with
    | imm v => cases hs
    | reg r | mem r =>
      simp only at hs ⊢
      obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.1 hs
      rw [readSrc_eq h hrd.tail hb, Option.bind_some, h.cf, h.of, h.zf, h.sf,
        h.gpr d (Ne.symm hwr), srcAddrs_eq h hrd.tail]
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hs
      rw [hc]
      exact ⟨_, rfl, (o.setFlags _ _ _ _).setReg (Ne.symm hwr) _, by first | rfl | trivial⟩
  case adox d src =>
    simp only [exec, execAdox, addrs] at hs ⊢
    cases src with
    | imm v => cases hs
    | reg r | mem r =>
      simp only at hs ⊢
      obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.1 hs
      rw [readSrc_eq h hrd.tail hb, Option.bind_some, h.cf, h.of, h.zf, h.sf,
        h.gpr d (Ne.symm hwr), srcAddrs_eq h hrd.tail]
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hs
      rw [hc]
      exact ⟨_, rfl, (o.setFlags _ _ _ _).setReg (Ne.symm hwr) _, by first | rfl | trivial⟩
  case cmov cc d src =>
    simp only [exec, execCmov, addrs] at hs ⊢
    have he : eval cc t = eval cc s := by cases cc <;> simp [eval, h.zf, h.cf]
    cases src with
    | imm v => cases hs
    | reg r | mem r =>
      simp only at hs ⊢
      obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.1 hs
      rw [readSrc_eq h hrd.tail hb, Option.bind_some, he, srcAddrs_eq h hrd.tail]
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hs
      rw [hc]
      cases c
      · exact ⟨_, rfl, o, by first | rfl | trivial⟩
      · exact ⟨_, rfl, o.setReg (Ne.symm hwr) _, by first | rfl | trivial⟩

end AvxIfma
