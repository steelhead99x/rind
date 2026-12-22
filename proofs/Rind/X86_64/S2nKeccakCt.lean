module
public import Rind.X86_64.Taint
public import RindIsa.X86_64.S2nKeccak
public import VerifiedGarbage.Proof.Framework.Offset
@[expose] public section

/-!
# Constant time of s2n-bignum's scalar Keccak-f1600

R8 holds the public loop count, spilled to [RSP + 200] for two rounds.
The taint checker proves the addresses match even treating every load as
secret. To recover agreement on R8 at the branch, `rounds_restore` proves
that neither of the two 200-byte states the rounds swap overlaps the
spill, and that all stores between spill and reload stay in those states.
-/

namespace rind.x86_64.s2n

open VG VG.X86_64 Rind.X86_64.S2nKeccak taint

private abbrev S := Rind.X86_64.State
private abbrev I := Rind.X86_64.isa
private abbrev Ins := Rind.X86_64.Instr

/-- The mutable state is separate from the counter in the callee's own
stack frame, six pushes and 208 bytes below the entry stack pointer. -/
def KeccakStack (s : Rind.X86_64.State) : Prop :=
  Mem.Sep (s.vg.gpr .rsp - 256 + 200) 8 (s.vg.gpr .rdi) 200

private def Fits (s : S) : Prop :=
  Mem.Sep (s.vg.ea counter) 8 (s.vg.gpr .rdi) 200 ∧
  Mem.Sep (s.vg.ea counter) 8 (s.vg.gpr .r15) 200

private def saved (s : S) := s.vg.mem.readW (s.vg.ea counter) 64

private def Keeps (s u : S) : Prop := Fits s → Fits u ∧ saved u = saved s

private def dataReg (d : Reg) : Bool := decide (d ≠ .rsp ∧ d ≠ .rdi ∧ d ≠ .r15)

/-- A write to a data register, possibly also changing flags. -/
private theorem reg_keeps {s : S} {g : VG.X86_64.State} {d : Reg} {v : Addr}
    (hd : dataReg d) (hr : g.gpr = s.vg.gpr) (hm : g.mem = s.vg.mem) :
    Keeps s { s with vg := g.setReg d v } := by
  unfold dataReg at hd
  obtain ⟨ha, hb, hc⟩ := of_decide_eq_true hd
  simp [Keeps, Fits, saved, show counter = ({base := .rsp, disp := 200} : MemOp) from rfl,
    State.ea, State.setReg, hr, hm, Ne.symm ha, Ne.symm hb, Ne.symm hc]

private def withinState (m : MemOp) : Bool :=
  decide ((m.base = .rdi ∨ m.base = .r15) ∧ m.index = none ∧ 0 ≤ m.disp ∧ m.disp ≤ 192)

private theorem store_sep {s : S} {m : MemOp} (hf : Fits s) (hm : withinState m) :
    Mem.Sep (s.vg.ea counter) 8 (s.vg.ea m) 8 := by
  unfold withinState at hm
  obtain ⟨hb, hi, hlo, hhi⟩ := of_decide_eq_true hm
  have h : Mem.Sep (s.vg.ea counter) 8 (s.vg.gpr m.base) 200 := by
    rcases hb with hb | hb
    · rw [hb]; exact hf.1
    · rw [hb]; exact hf.2
  intro x hx hy
  apply h x hx
  rw [State.ea, hi, show BitVec.ofInt 64 m.disp = BitVec.ofNat 64 m.disp.toNat by
    conv => lhs; rw [← Int.toNat_of_nonneg hlo]
    rfl] at hy
  have := (Offset.lt_iff x (s.vg.gpr m.base) (d := m.disp.toNat) (n := 8) (by omega)).mp hy
  omega

/-- Only the two state pointers may be exchanged and only their states
written. Unrecognized instructions fail the check. -/
private def preserves : Ins → Bool
  | .vg (.store m _) => withinState m
  | .vg (.mov d _) | .vg (.alu _ d _) | .rol d _ | .notReg d | .lea d _ => dataReg d
  | .xchg .rdi .r15 => true
  | _ => false

set_option maxHeartbeats 800000 in
private theorem preserves_sound {i : Ins} {s u : S} (hp : preserves i)
    (he : Rind.X86_64.exec i s = some u) : Keeps s u := by
  unfold preserves at hp
  split at hp
  · simp only [Rind.X86_64.exec, VG.X86_64.exec, State.store64, Option.map_eq_some_iff] at he
    obtain ⟨_, hs, rfl⟩ := he
    obtain ⟨-, rfl⟩ := ite_some hs
    intro hf
    exact ⟨hf, Mem.readW_writeW_sep (w := 64) (w' := 64) (store_sep hf hp) (by decide)⟩
  · simp only [Rind.X86_64.exec, VG.X86_64.exec, Option.map_eq_some_iff] at he
    obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := he
    exact reg_keeps hp rfl rfl
  · rename_i op d src
    simp only [Rind.X86_64.exec, VG.X86_64.exec, execAlu, Option.map_eq_some_iff,
      Option.bind_eq_some_iff] at he
    obtain ⟨_, ⟨_, -, he⟩, rfl⟩ := he
    cases op <;> simp only [Option.some.injEq, Option.map_eq_some_iff] at he
    all_goals first | subst he | obtain ⟨_, -, rfl⟩ := he
    case cmp | test => exact fun h => ⟨h, rfl⟩
    all_goals exact reg_keeps hp rfl rfl
  · simp only [Rind.X86_64.exec] at he
    obtain ⟨-, rfl⟩ := ite_some he
    exact reg_keeps hp rfl rfl
  · simp only [Rind.X86_64.exec] at he
    obtain ⟨-, rfl⟩ := ite_some he
    exact reg_keeps hp rfl rfl
  · simp only [Rind.X86_64.exec] at he
    split at he <;> simp only [reduceCtorEq, Option.some.injEq] at he
    subst he
    exact reg_keeps hp rfl rfl
  · simp only [Rind.X86_64.exec] at he
    obtain ⟨-, rfl⟩ := ite_some he
    exact fun h => ⟨⟨h.2, h.1⟩, rfl⟩
  · contradiction

private theorem uncons {i : Ins} {is : List Ins} {s u : S} {t : List Leak}
    (h : execBlock I (i :: is) s = some (u, t)) :
    ∃ v t', Rind.X86_64.exec i s = some v ∧ execBlock I is v = some (u, t') := by
  simp only [execBlock] at h
  split at h
  · contradiction
  rename_i v hv
  obtain ⟨⟨w, t'⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨v, t', hv, (Prod.mk.inj he).1 ▸ hw⟩

private theorem block_keeps {is : List Ins} {s u : S} {t : List Leak}
    (hp : is.all preserves) (he : execBlock I is s = some (u, t)) : Keeps s u := by
  induction is generalizing s t with
  | nil =>
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at he
    rw [he.1]; exact fun h => ⟨h, rfl⟩
  | cons i is ih =>
    obtain ⟨v, _, hv, ht⟩ := uncons he
    simp only [List.all_cons, Bool.and_eq_true] at hp
    intro hf
    obtain ⟨hvf, hs⟩ := preserves_sound hp.1 hv hf
    obtain ⟨huf, hu⟩ := ih hp.2 ht hvf
    exact ⟨huf, hu.trans hs⟩

private theorem single {i : Ins} {s u : S} {t : List Leak}
    (h : execBlock I [i] s = some (u, t)) : Rind.X86_64.exec i s = some u := by
  obtain ⟨v, _, hv, ht⟩ := uncons h
  simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at ht
  exact ht.1 ▸ hv

private theorem rounds_restore {s u : S} {t : List Leak} (hf : Fits s)
    (he : Exec I rounds s t u) : Fits u ∧ u.vg.gpr .r8 = s.vg.gpr .r8 := by
  cases he with | seq spill rest =>
  cases rest with | seq body reload =>
  cases spill with | block hs =>
  cases body with | block hb =>
  cases reload with | block hr =>
  have hs := single hs
  have hr := single hr
  simp only [Rind.X86_64.exec, VG.X86_64.exec, State.store64, Option.map_eq_some_iff] at hs
  obtain ⟨_, hstore, rfl⟩ := hs
  obtain ⟨-, rfl⟩ := ite_some hstore
  obtain ⟨hf', hs'⟩ := block_keeps (by decide +kernel) hb hf
  simp only [Rind.X86_64.exec, VG.X86_64.exec, readSrc, State.load64, Option.map_eq_some_iff] at hr
  obtain ⟨_, ⟨_, hv, rfl⟩, rfl⟩ := hr
  obtain ⟨-, rfl⟩ := ite_some hv
  exact ⟨hf', hs'.trans (Mem.readW_writeW_self64 _ _ _)⟩

/-- Before R15 is set up, the state pointer stays fixed and only the
remaining stack adjustment changes. -/
private def Clear (s : S) (n : Addr) : Prop :=
  Mem.Sep (s.vg.gpr .rsp - n + 200) 8 (s.vg.gpr .rdi) 200

private theorem push {s u : S} {n : Addr} {r : Reg} (h : Clear s (8 + n))
    (e : Rind.X86_64.exec (.push r) s = some u) : Clear u n := by
  simp only [Rind.X86_64.exec] at e
  split at e
  · contradiction
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨v, hv, g, hg, rfl⟩ := e
  unfold Clear
  dsimp only
  rw [(same_store64 hg).gpr, (moveSp_vg hv).gpr]
  simpa [State.setReg, BitVec.sub_sub, Clear] using h

private theorem sub {s u : S} (h : Clear s 208)
    (e : Rind.X86_64.exec (.aluRsp .sub 208) s = some u) : Clear u 0#64 := by
  simp only [Rind.X86_64.exec, VG.X86_64.exec, execAlu, readSrc, Option.bind_some,
    true_or] at e
  unfold Clear
  rw [(moveSp_vg e).gpr, BitVec.sub_zero]
  exact h

private theorem complement {s u : S} {m : MemOp} (h : Clear s 0#64)
    (e : Rind.X86_64.exec (.notMem m) s = some u) : Clear u 0#64 := by
  simp only [Rind.X86_64.exec, Option.map_eq_some_iff] at e
  obtain ⟨g, hg, rfl⟩ := e
  unfold Clear
  dsimp only
  rw [(same_store64 hg).gpr]; exact h

private theorem lea {s u : S} (hc : Clear s 0#64)
    (e : Rind.X86_64.exec (.lea .r15 (m .rsp 0)) s = some u) : Fits u := by
  simp only [Rind.X86_64.exec, reduceCtorEq, ite_false, Option.some.injEq] at e
  subst u
  unfold Clear at hc
  rw [BitVec.sub_zero] at hc
  exact ⟨hc, Offset.sep (s.vg.gpr .rsp) (d := 200) (n := 8) (e := 0) (k := 200)
    (by decide) (by decide) (by decide)⟩

private theorem setup_fits {s u : S} {t : List Leak} (h : KeccakStack s)
    (he : Exec I (.block setup) s t u) : Fits u := by
  cases he with | block e =>
  unfold setup at e
  obtain ⟨v, _, h0, e⟩ := uncons e
  simp only [Rind.X86_64.exec, Option.some.injEq] at h0; subst v
  have hc : Clear s 256 := h
  obtain ⟨_, _, p, e⟩ := uncons e
  have hc := push (n := 248) hc p
  obtain ⟨_, _, p, e⟩ := uncons e
  have hc := push (n := 240) hc p
  obtain ⟨_, _, p, e⟩ := uncons e
  have hc := push (n := 232) hc p
  obtain ⟨_, _, p, e⟩ := uncons e
  have hc := push (n := 224) hc p
  obtain ⟨_, _, p, e⟩ := uncons e
  have hc := push (n := 216) hc p
  obtain ⟨_, _, p, e⟩ := uncons e
  have hc := push (n := 208) hc p
  obtain ⟨_, _, p, e⟩ := uncons e
  have hc := sub hc p
  iterate 6
    obtain ⟨_, _, p, e⟩ := uncons e
    have hc := complement hc p
  obtain ⟨_, _, p, e⟩ := uncons e
  exact (block_keeps (by decide +kernel) e (lea hc p)).1

private def start := entry [.rdi, .rsi, .rsp]
private def pointers := entry [.rdi, .rsi, .rsp, .r15]
private def inv := pointers.set .r8 true

/-- Agreement at the loop head includes R8. Nothing about memory is public. -/
private def Rel (s v : S) : Prop := Fits s ∧ Fits v ∧ Agree [] inv s v

private theorem pair_ct {s v u w : S} {t t' : List Leak} (h : Rel s v)
    (e : Exec I pair s t u) (f : Exec I pair v t' w) :
    t = t' ∧ Rel u w ∧ I.eval (.vg .ne) u = I.eval (.vg .ne) w := by
  cases e with | @seq _ _ _ s' _ _ _ a b =>
  cases f with | @seq _ _ _ v' _ _ _ c d =>
  have hc : check [] rounds inv = some pointers := by decide +kernel
  obtain ⟨ht, hp⟩ := check_sound hc h.2.2 a c
  obtain ⟨hu, hu8⟩ := rounds_restore h.1 a
  obtain ⟨hw, hw8⟩ := rounds_restore h.2.1 c
  have hr : Agree [] inv s' v' := by
    refine Agree.of_agreeV ⟨fun r hreg => ?_, fun hf => absurd hf (by decide),
      fun hf => absurd hf (by decide), hp.1.2.2.2⟩ rfl
    unfold inv at hreg
    rw [Taint.pub_set] at hreg
    split at hreg
    · subst r
      rw [hu8, hw8, h.2.2.1.gpr (r := .r8) (by decide)]
    · exact hp.1.gpr hreg
  have hadv : check [] (.block advance) inv = some (inv.flags true true) := by decide +kernel
  obtain ⟨ht', hp'⟩ := check_sound hadv hr b d
  cases b with | block eb =>
  cases d with | block ed =>
  exact ⟨by rw [ht, ht'], ⟨(block_keeps (by decide) eb hu).1, (block_keeps (by decide) ed hw).1,
    hp'.mono (by decide)⟩, eval_eq (by decide) hp'⟩

private theorem loop_ct {s v u w : S} {t t' : List Leak} (h : Rel s v)
    (e : Exec I (.loop pair (.vg .ne)) s t u) (f : Exec I (.loop pair (.vg .ne)) v t' w) :
    t = t' ∧ Rel u w := by
  generalize he : (Code.loop pair (.vg .ne) : Prog I) = p at e
  induction e generalizing v t' with
  | loopExit x hx =>
    cases he
    cases f with
    | loopExit y _ =>
      obtain ⟨ht, hr, -⟩ := pair_ct h x y
      exact ⟨by rw [ht], hr⟩
    | loopNext y hy _ => rw [(pair_ct h x y).2.2, hy] at hx; contradiction
  | loopNext x hx _ _ ih =>
    cases he
    cases f with
    | loopExit y hy => rw [(pair_ct h x y).2.2, hy] at hx; contradiction
    | loopNext y _ z =>
      obtain ⟨ht, hr, -⟩ := pair_ct h x y
      obtain ⟨ht', hr'⟩ := ih hr z rfl
      exact ⟨by rw [ht, ht'], hr'⟩
  | _ => cases he

/-- The scalar permutation's branch and address trace depends only on
the state, round-constant and stack pointers. -/
theorem sha3_keccak_f1600_ct :
    ConstantTime Rind.X86_64.isa KeccakStack (Agree [] (entry [.rdi, .rsi, .rsp])) prog := by
  intro s v t t' u w hs hv hp e f
  cases e with | seq a b =>
  cases f with | seq c d =>
  cases b with | seq x y =>
  cases d with | seq z q =>
  have hsetup : check [] (.block setup) start = some (inv.flags true true) := by decide +kernel
  obtain ⟨h₁, ha⟩ := check_sound hsetup hp a c
  obtain ⟨h₂, hb⟩ := loop_ct ⟨setup_fits hs a, setup_fits hv c, ha.mono (by decide)⟩ x z
  have h₃ := constantTime_of_regs (c := .block finish) (rs := [.rdi, .rsi, .rsp]) (by decide +kernel)
  rw [h₁, h₂, h₃ _ _ _ _ _ _ trivial trivial (hb.2.2.mono (by decide)) y q]

end rind.x86_64.s2n
