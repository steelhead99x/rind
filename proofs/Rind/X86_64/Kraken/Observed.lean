module
public import Rind.X86_64.Kraken.State

/-!
# RindIsa with the observer's leakage policy

VG treats a shift by CL as constant time and records nothing for it. The
observer records its count, so `observed` does too. A routine whose shift
count is secret then has no constant-time proof over `observed`, whatever
it has over `isa`. Both run the same steps, and code without such a shift
has the same traces (`ConstantTime.observed`).
-/

@[expose] public section
namespace Rind.X86_64.Ground

def quiet : Instr → Bool
  | .vg (.shiftCl ..) => false
  | _ => true

/-- `addrs` and the masked count of a shift by CL. -/
def leaks : Instr → State → List VG.Addr
  | .vg (.shiftCl ..), s => [.ofNat 64 ((s.vg.gpr .rcx).toNat % 64)]
  | i, s => addrs i s

theorem leaks_quiet {i : Instr} (h : quiet i = true) (s : State) : leaks i s = addrs i s := by
  unfold leaks
  split
  · cases h
  · rfl

/-- RindIsa's steps under another record of what each instruction leaks. -/
abbrev tracing (f : Instr → State → List VG.Addr) : VG.ISA := { isa with addrs := f }

abbrev observed : VG.ISA := tracing leaks

variable {f f' : Instr → State → List VG.Addr}

theorem execBlock_retrace (same : ∀ i, quiet i = true → ∀ s, f i s = f' i s) {items : List Instr}
    {s t : State} {l} (e : VG.execBlock (tracing f) items s = some (t, l)) :
    ∃ m, VG.execBlock (tracing f') items s = some (t, m) ∧ (items.all quiet = true → m = l) := by
  induction items generalizing s l with
  | nil => cases e; exact ⟨[], rfl, fun _ => rfl⟩
  | cons i items ih =>
    rw [VG.execBlock] at e
    split at e <;> try contradiction
    rename_i u step
    obtain ⟨⟨_, r⟩, rest, eq⟩ := Option.map_eq_some_iff.mp e
    cases eq
    obtain ⟨m, run, tr⟩ := ih rest
    refine ⟨(f' i s).map .addr ++ m, ?_, fun all => ?_⟩
    · rw [VG.execBlock, show (tracing f').exec i s = some u from step]
      exact Option.map_eq_some_iff.mpr ⟨_, run, rfl⟩
    · rw [List.all_cons, Bool.and_eq_true] at all
      rw [tr all.2]
      exact congrArg (fun a => a.map VG.Leak.addr ++ r) (same i all.1 s).symm

theorem Exec.retrace (same : ∀ i, quiet i = true → ∀ s, f i s = f' i s)
    {code : VG.Prog (tracing f)}
    {s t : State} {l} (e : VG.Exec (tracing f) code s l t) :
    ∃ m, VG.Exec (tracing f') code s m t ∧ (code.all quiet = true → m = l) := by
  induction e with
  | block e =>
    obtain ⟨m, run, tr⟩ := execBlock_retrace same e
    exact ⟨m, .block run, tr⟩
  | seq _ _ iha ihb =>
    obtain ⟨m, x, a⟩ := iha
    obtain ⟨n, y, b⟩ := ihb
    refine ⟨m ++ n, .seq x y, fun all => ?_⟩
    simp only [VG.Code.all, Bool.and_eq_true] at all
    rw [a all.1, b all.2]
  | iteT test _ ih =>
    obtain ⟨m, x, a⟩ := ih
    refine ⟨_, .iteT test x, fun all => ?_⟩
    simp only [VG.Code.all, Bool.and_eq_true] at all
    rw [a all.1]
  | iteF test _ ih =>
    obtain ⟨m, x, a⟩ := ih
    refine ⟨_, .iteF test x, fun all => ?_⟩
    simp only [VG.Code.all, Bool.and_eq_true] at all
    rw [a all.2]
  | loopExit _ test ih =>
    obtain ⟨m, x, a⟩ := ih
    exact ⟨_, .loopExit x test, fun all => by rw [a all]⟩
  | loopNext _ test _ iha ihb =>
    obtain ⟨m, x, a⟩ := iha
    obtain ⟨n, y, b⟩ := ihb
    exact ⟨_, .loopNext x test y, fun all => by rw [a all, b all]⟩
  | call enter _ leave ih =>
    obtain ⟨m, x, a⟩ := ih
    exact ⟨_, .call enter x leave, fun all => by rw [a all]⟩
  | frame push | icall push | icallNext push => cases push

/-- Constant time carries over to the observer's policy where no shift takes
its count from CL. Other code needs its own proof over `observed`. -/
theorem ConstantTime.observed {code : VG.Prog isa} {pre : State → Prop} {pub : State → State → Prop}
    (free : code.all quiet = true) (ct : VG.ConstantTime isa pre pub code) :
    VG.ConstantTime observed pre pub code := by
  intro s u l r t v p q eq x y
  obtain ⟨_, x, hx⟩ := Exec.retrace (f' := addrs) (fun _ h s => leaks_quiet h s) x
  obtain ⟨_, y, hy⟩ := Exec.retrace (f' := addrs) (fun _ h s => leaks_quiet h s) y
  rw [← hx free, ← hy free]
  exact ct _ _ _ _ _ _ p q eq x y

end Rind.X86_64.Ground
