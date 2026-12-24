module
public import Rind.Aarch64.VpaesModes
public import Rind.Aarch64.VpaesSail
public import Rind.Aarch64.VpaesSetKey
import all ArmPilot.Scope

/-!
# VPAES's callers on Arm's Sail model

VPAES key setup, the schedule core and both modes have fixed-trace runs for
every input stream. Their emitted functions, and the one-block wrappers of
`VpaesSail`, lift through RET under linker assumptions, including empty calls.
When every BL encodes its callee's address (`LoadedCalls`), the `Direct`
theorems state these lifts for the machines' own word-by-word runs.
-/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

variable {im : Image} {p : Addr}

section ScheduleCore
open Rind.AArch64.Vpaes rind.aarch64.vpaes rind.aarch64.taint

/-- The caller fixes the setup, including the frame saved on entry, before
the linker supplies any helper-call inputs. -/
structure ScheduleEntry (s : State) (k : Setup) : Prop where
  initial : Initial k
  buffers : Buffers k
  saved : SavedFrame k
  start : k.start = pushFrame s
  aligned : s.vg.sp.toNat % 16 = 0
  writable : InRegions s.vg.wr (rind.aarch64.vpaes.frame s) 16

def VpaesSchedulePre (s : State) : Prop := ∃ k, ScheduleEntry s k

variable {s : State} {k : Setup}

/-- The model run and its original setup. -/
theorem vpaesScheduleCoreRun (pre : VpaesSchedulePre s) :
    ∃ t v, Exec isa scheduleCore s t v ∧ ∃ k, ScheduleEntry s k ∧ Done k v := by
  obtain ⟨k, h⟩ := pre
  obtain ⟨t, v, run, done⟩ := schedule_correct h.start h.aligned h.writable h.initial h.buffers h.saved
  exact ⟨t, v, run, k, h, done⟩

/-- x0–x3 and x8 carry the input address, length, destination, direction and row offset. -/
def SchedulePublic := Agree [consts] ⟨0x10f, false⟩

theorem vpaesScheduleCoreConstantTime :
    ConstantTime isa (fun _ => True) SchedulePublic scheduleCore := by
  apply constantTime_of_check (a' := ⟨0xd0f, false⟩)
  decide +kernel

/-- A helper's linker inputs cannot change the initial memory or any scheduled store. -/
private theorem through_feed (k : Setup) (u : Inputs) (i : Nat) :
    ({ k with start := feed k.start u } : Setup).through i = k.through i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Setup.through, ih]; rfl

/-- The same trace and the same schedule specification work for every stream. -/
theorem vpaesScheduleCoreInputs (h : ScheduleEntry s k)
    {t b} (run : Exec isa scheduleCore s t b) (u : Inputs) :
    ∃ v, Exec isa scheduleCore (feed s u) t v ∧ v.vg.gpr .x30 = s.vg.gpr .x30 ∧ Done k v := by
  let ku := { k with start := feed k.start u }
  have start : ku.start = pushFrame (feed s u) := congrArg (feed · u) h.start
  have i := h.initial
  have buf := h.buffers
  have initial : Initial ku := ⟨i.dir, i.dest, i.offset, i.bits, i.read, i.data, i.short, i.long⟩
  have buffers : Buffers ku :=
    ⟨⟨buf.constants.readable, buf.constants.row⟩, buf.aligned, buf.tablesSafe, buf.write⟩
  have saved : SavedFrame ku := ⟨h.saved.aligned, h.saved.read, h.saved.safe⟩
  obtain ⟨t', v, e, post⟩ := schedule_correct start h.aligned h.writable initial buffers saved
  have pub : SchedulePublic s (feed s u) :=
    ⟨fun _ _ => rfl, by simp, rfl, fun _ _ => rfl⟩
  have trace := vpaesScheduleCoreConstantTime _ _ _ _ _ _ trivial trivial pub run e
  have done : Done k v := ⟨post.gpr, post.v, post.sp, post.fp, post.lr, post.rd, post.wr,
    post.mem.trans (through_feed k u _), post.zero⟩
  refine ⟨v, trace.symm ▸ e, ?_, done⟩
  rw [done.lr, h.start]
  exact (getFrame s).2

/-- Public-equivalent calls to the loaded core return to their own links
with their own schedules and identical observations. -/
theorem vpaesScheduleCoreSail {a b : Machine} {s' : State} {k' : Setup}
    (core : Loaded im scheduleCore a.pc) (helpers : ScheduleHelpers im) (pc : b.pc = a.pc)
    (h : ScheduleEntry s k) (h' : ScheduleEntry s' k') (pub : SchedulePublic s s')
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    Paired (SailExec im) a b (Done k) (Done k') := by
  obtain ⟨t, _, run, _⟩ := vpaesScheduleCoreRun ⟨k, h⟩
  obtain ⟨t', _, run', _⟩ := vpaesScheduleCoreRun ⟨k', h'⟩
  obtain rfl := vpaesScheduleCoreConstantTime _ _ _ _ _ _ trivial trivial pub run run'
  obtain ⟨_, layout, ret⟩ := scheduleCoreLayout core helpers
  exact ((layout.lifts (by decide +kernel)).routine ret).paired pc rel rel' sym sym' (Done k) (Done k')
    (vpaesScheduleCoreInputs h run) (vpaesScheduleCoreInputs h' run')

/-- The six helpers of the schedule core, loaded with any function that reaches it. -/
theorem LoadedCalls.schedule {c : Prog isa} {p : Addr} (h : LoadedCalls im c p)
    (reach : ∀ x ∈ scheduleCore.calls, x ∈ c.calls) : ScheduleHelpers im.direct where
  preheat := h.helperOf (reach _ (List.mem_of_getElem? (i := 0) rfl))
  transform := h.helperOf (reach _ (List.mem_of_getElem? (i := 1) rfl))
  smear := h.helperOf (reach _ (List.mem_of_getElem? (i := 12) rfl))
  low := h.helperOf (reach _ (List.mem_of_getElem? (i := 6) rfl))
  round := h.helperOf (reach _ (List.mem_of_getElem? (i := 4) rfl))
  mangle := h.helperOf (reach _ (List.mem_of_getElem? (i := 3) rfl))

/-- When each BL encodes its callee's address, the paired calls are the
machines' own word-by-word runs. -/
theorem vpaesScheduleCoreDirect {a b : Machine} {s' : State} {k' : Setup}
    (loaded : LoadedCalls im scheduleCore a.pc) (pc : b.pc = a.pc) (h : ScheduleEntry s k) (h' : ScheduleEntry s' k')
    (pub : SchedulePublic s s') (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    Paired im.Runs a b (Done k) (Done k') :=
  (vpaesScheduleCoreSail loaded.direct (loaded.schedule fun _ => id) pc h h' pub rel rel' sym sym').direct

end ScheduleCore

namespace rind.aarch64.vpaes

theorem KeyPre.feed (pre : rind.aarch64.vpaes.KeyPre alg kw s) (u : Inputs) :
    rind.aarch64.vpaes.KeyPre alg kw (feed s u) := by
  exact ⟨⟨pre.constants.readable, pre.constants.row⟩, pre.aligned, pre.stack, pre.writable,
    pre.bits, pre.read, pre.data, pre.write, pre.inputSafe, pre.inputKey, pre.tablesSafe,
    pre.tablesKey, pre.keySafe⟩

end rind.aarch64.vpaes

theorem vpaesSetKeyInputs (dec : Bool) (alg : rind.vale.Algorithm)
    (kw : rind.aarch64.vpaes.Words) (pre : rind.aarch64.vpaes.KeyPre alg kw s)
    {t b} (run : Exec Rind.AArch64.isa (Rind.AArch64.Vpaes.setKey dec) s t b) (u : Inputs) :
    ∃ v, Exec Rind.AArch64.isa (Rind.AArch64.Vpaes.setKey dec) (feed s u) t v ∧
      v.vg.gpr .x30 = s.vg.gpr .x30 ∧ rind.aarch64.vpaes.KeyPost dec alg kw s v := by
  obtain ⟨t', v, e, post⟩ := rind.aarch64.vpaes.setKey_run dec (rind.aarch64.vpaes.KeyPre.feed pre u)
  have pub : rind.aarch64.taint.Agree [Rind.AArch64.Vpaes.consts] ⟨7, false⟩ s (feed s u) := by
    refine ⟨fun _ _ => rfl, ?_, rfl, ?_⟩
    · intro _
      exact ⟨rfl, rfl, rfl, rfl⟩
    · intro _ _
      rfl
  have trace : t = t' := rind.aarch64.vpaes.setKey_constant_time dec s (feed s u) t t' b v
    trivial trivial pub run e
  rw [← trace] at e
  have post' : rind.aarch64.vpaes.KeyPost dec alg kw s v := by
    refine ⟨?_, ?_, ?_, post.zero, ?_, post.fp⟩
    · simpa [rind.aarch64.vpaes.baseKey, feed] using post.rounds
    · intro i hi
      simpa [rind.aarch64.vpaes.baseKey, feed] using post.key i hi
    · intro i hs hk
      apply post.other i
      · simpa [rind.aarch64.vpaes.stackKey, feed] using hs
      · simpa [rind.aarch64.vpaes.baseKey, feed] using hk
    · refine ⟨?_, ?_, ?_⟩
      · intro r hr
        simpa [feed] using post.abi.1 r hr
      · simpa [feed] using post.abi.2.1
      · simpa [feed] using post.abi.2.2
  exact ⟨v, e, post'.abi.1 .x30 (by decide), post'⟩

open Rind.AArch64.Vpaes _root_.rind.aarch64.vpaes rind.aarch64.taint in
/-- Both key setup directions return their own key schedules and have
identical Sail observations for public-equivalent inputs. -/
theorem vpaesSetKeySail {a b : Machine} {s s' : State} {alg : rind.vale.Algorithm}
    {kw kw' : Words} (dec : Bool) (caller : Loaded im (setKey dec) a.pc)
    (core : Loaded im scheduleCore (helperPc im "schedule_core")) (helpers : ScheduleHelpers im)
    (pc : b.pc = a.pc) (pre : KeyPre alg kw s) (pre' : KeyPre alg kw' s')
    (pub : Agree [consts] ⟨7, false⟩ s s')
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    Paired (SailExec im) a b (KeyPost dec alg kw s) (KeyPost dec alg kw' s') := by
  obtain ⟨_, _, run, _⟩ := setKey_run dec pre
  obtain ⟨_, _, run', _⟩ := setKey_run dec pre'
  obtain rfl := setKey_constant_time dec _ _ _ _ _ _ trivial trivial pub run run'
  obtain ⟨_, layout, ret⟩ := setKeyLayout dec caller core helpers
  exact ((layout.lifts (by cases dec <;> decide +kernel)).routine ret).paired pc rel rel' sym sym'
    (KeyPost dec alg kw s) (KeyPost dec alg kw' s')
    (vpaesSetKeyInputs dec alg kw pre run) (vpaesSetKeyInputs dec alg kw' pre' run')

open Rind.AArch64.Vpaes _root_.rind.aarch64.vpaes rind.aarch64.taint in
/-- When each BL encodes its callee's address, the paired calls are the
machines' own word-by-word runs. -/
theorem vpaesSetKeyDirect {a b : Machine} {s s' : State} {alg : rind.vale.Algorithm}
    {kw kw' : Words} (dec : Bool) (loaded : LoadedCalls im (setKey dec) a.pc)
    (pc : b.pc = a.pc) (pre : KeyPre alg kw s) (pre' : KeyPre alg kw' s')
    (pub : Agree [consts] ⟨7, false⟩ s s')
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    Paired im.Runs a b (KeyPost dec alg kw s) (KeyPost dec alg kw' s') := by
  have calls : (setKey dec).calls = (helperName "schedule_core", scheduleCore) :: scheduleCore.calls := by
    cases dec <;> rfl
  exact (vpaesSetKeySail dec loaded.direct (loaded.helper (k := 0) (by rw [calls]; rfl))
    (loaded.schedule fun _ h => by rw [calls]; exact .tail _ h) pc pre pre' pub rel rel' sym sym').direct

section Modes
open _root_.rind.aarch64.vpaes

variable {j : Job} {m : Mode} {s : State}

/-- Replacing the unused inputs leaves every CBC chaining value unchanged. -/
private theorem chain_feed (j : Job) (u : Inputs) (i : Nat) :
    ({ j with start := feed j.start u } : Job).chain i = j.chain i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Job.chain, Job.chain, ih]; rfl

/-- The public layout fixes the trace. Each stream still computes the output
and final IV of the original job. -/
theorem vpaesModeInputs (h : ModePre j) (u : Inputs) :
    ∃ v, Exec isa (modeCode j.mode) (feed j.start u) j.trace v ∧
      v.vg.gpr .x30 = j.start.vg.gpr .x30 ∧ ModePost j v := by
  let k := { j with start := feed j.start u }
  have pre : ModePre k :=
    ⟨⟨h.bound, h.write, h.safeKey, h.safeTable, h.aligned, h.table, h.row, h.key, h.rounds, h.word⟩,
      h.pos, h.src, h.dst, h.len, h.schedule, h.iv, h.dir, h.syms, h.sp, h.stack, h.writable,
      h.read, h.update, h.ivSafe, h.ivKey, h.ivTable, h.dataStack, h.ivStack, h.keyStack, h.tableStack⟩
  obtain ⟨v, e, post⟩ := pre.run
  refine ⟨v, e, post.abi.1 .x30 (by decide), ?_, ?_, post.mem, post.abi, post.fp⟩
  · intro i hi
    have eq : k.out i = j.out i := by rw [Job.out, Job.out, chain_feed]; rfl
    exact (post.result i hi).trans eq
  · exact post.iv.trans (by rw [chain_feed]; rfl)

/-- CBC touches no memory on empty input. CTR may write its save area. -/
def EmptyPost (m : Mode) (s v : State) : Prop :=
  AArch64.abiPreserved s.vg v.vg ∧ v.x29 = s.x29 ∧
    ∀ x, (m = .ctr → ¬(x - bottom .ctr s).toNat < 80) → v.vg.mem x = s.vg.mem x

theorem vpaesEmptyInputs (pre : EmptyPre m s) (u : Inputs) :
    ∃ v, Exec isa (modeCode m) (feed s u) (emptyTrace m s.vg.sp) v ∧
      v.vg.gpr .x30 = s.vg.gpr .x30 ∧ EmptyPost m s v := by
  obtain ⟨v, e, abi, fp, mem⟩ := empty_run m (s := feed s u) ⟨pre.1, pre.2⟩
  exact ⟨v, e, abi.1 .x30 (by decide), abi, fp, mem⟩

/-- The caller supplies the loaded helper images reached by the selected mode. -/
def ModeHelpers (im : Image) (m : Mode) : Prop :=
  if m = .ctr then CtrHelpers im else CbcHelpers im

theorem LoadedCalls.mode (h : LoadedCalls im (modeCode m) p) : ModeHelpers im.direct m := by
  cases m
  · exact { preheat := h.helper (k := 0) rfl, one := h.helper (k := 2) rfl, pair := h.helper (k := 1) rfl }
  all_goals exact { preheat := h.helper (k := 4) rfl, one := h.helper (k := 5) rfl,
                    invPreheat := h.helper (k := 0) rfl, invOne := h.helper (k := 2) rfl,
                    invPair := h.helper (k := 1) rfl }

private theorem modeThroughRet (caller : Loaded im (modeCode m) p) (helpers : ModeHelpers im m) :
    ThroughRet im (modeCode m) p := by
  unfold ModeHelpers at helpers
  unfold modeCode at caller ⊢
  split at helpers
  · next eq =>
    rw [ite_eq_left eq] at caller ⊢
    obtain ⟨_, layout, ret⟩ := ctrLayout caller helpers
    exact (layout.lifts (by decide +kernel)).routine ret
  · next ne =>
    rw [ite_eq_right ne] at caller ⊢
    exact cbcThroughRet caller helpers

/-- A shared public layout gives identical fetch and data traces, with
each caller's own output blocks, final IV and return address. -/
theorem vpaesModeSail {a b : Machine} {s' : State} {l : _root_.rind.aarch64.vpaes.Layout}
    {ks ks' : List rind.vale.Quad32} (caller : Loaded im (modeCode l.mode) a.pc)
    (helpers : ModeHelpers im l.mode) (pc : b.pc = a.pc)
    (pre : ModePre ⟨l, ks, s⟩) (pre' : ModePre ⟨l, ks', s'⟩)
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    Paired (SailExec im) a b (ModePost ⟨l, ks, s⟩) (ModePost ⟨l, ks', s'⟩) :=
  (modeThroughRet caller helpers).paired pc rel rel' sym sym'
    (ModePost ⟨l, ks, s⟩) (ModePost ⟨l, ks', s'⟩) (vpaesModeInputs pre) (vpaesModeInputs pre')

/-- When each BL encodes its callee's address, the paired calls are the
machines' own word-by-word runs. -/
theorem vpaesModeDirect {a b : Machine} {s' : State} {l : _root_.rind.aarch64.vpaes.Layout}
    {ks ks' : List rind.vale.Quad32} (loaded : LoadedCalls im (modeCode l.mode) a.pc) (pc : b.pc = a.pc)
    (pre : ModePre ⟨l, ks, s⟩) (pre' : ModePre ⟨l, ks', s'⟩)
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    Paired im.Runs a b (ModePost ⟨l, ks, s⟩) (ModePost ⟨l, ks', s'⟩) :=
  (vpaesModeSail loaded.direct loaded.mode pc pre pre' rel rel' sym sym').direct

/-- Empty calls need no valid data, key or IV pointers. Only CTR uses the stack. -/
theorem vpaesEmptySail {a b : Machine} {s' : State} (caller : Loaded im (modeCode m) a.pc)
    (helpers : ModeHelpers im m) (pc : b.pc = a.pc)
    (pre : EmptyPre m s) (pre' : EmptyPre m s') (sp : m = .ctr → s.vg.sp = s'.vg.sp)
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    Paired (SailExec im) a b (EmptyPost m s) (EmptyPost m s') := by
  refine (modeThroughRet caller helpers).paired pc rel rel' sym sym'
    (EmptyPost m s) (EmptyPost m s') (vpaesEmptyInputs pre) ?_
  have same : emptyTrace m s.vg.sp = emptyTrace m s'.vg.sp := by
    by_cases h : m = .ctr
    · rw [sp h]
    · simp [emptyTrace, h]
  rw [same]
  exact vpaesEmptyInputs pre'

/-- When each BL encodes its callee's address, the paired calls are the
machines' own word-by-word runs. -/
theorem vpaesEmptyDirect {a b : Machine} {s' : State} (loaded : LoadedCalls im (modeCode m) a.pc) (pc : b.pc = a.pc)
    (pre : EmptyPre m s) (pre' : EmptyPre m s') (sp : m = .ctr → s.vg.sp = s'.vg.sp)
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    Paired im.Runs a b (EmptyPost m s) (EmptyPost m s') :=
  (vpaesEmptySail loaded.direct loaded.mode pc pre pre' sp rel rel' sym sym').direct

end Modes

end ArmPilot.Routine

/-! These model proofs use only Lean's logical axioms. The linked Sail
proofs also use ArmPilot's bit-vector certificates. -/
/-- info: 'ArmPilot.Routine.vpaesScheduleCoreRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesScheduleCoreRun

/-- info: 'ArmPilot.Routine.vpaesScheduleCoreConstantTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesScheduleCoreConstantTime

/-- info: 'ArmPilot.Routine.vpaesScheduleCoreInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesScheduleCoreInputs

/-- info: 'ArmPilot.Routine.vpaesSetKeyInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesSetKeyInputs

/-- info: 'ArmPilot.Routine.vpaesModeInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesModeInputs

/-- info: 'ArmPilot.Routine.vpaesEmptyInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesEmptyInputs
