module
public import RindIsa.Peephole.Live
@[expose] public section

/-!
A computable checker like AvxIfma's `chkBlock` and `chkCode`. For a local
rewrite the continuation is known, so check liveness on the original suffix.
This lets each rule forget dead outputs without weakening the equivalence at
block boundaries. The proofs compare partial executions, including faults.
-/

namespace Rind.X86_64.Peephole

open VG
open VG.X86_64 (Reg execAlu execShift arithFlags readSrc srcAddrs)

/-- The same terminating executions in both directions, down to the
final machine state and the exact leakage trace. -/
def Bisim (a b : Prog isa) : Prop := ∀ s l t, Exec isa a s l t ↔ Exec isa b s l t

/-- Replace one instruction by a window. `none` declines this match. -/
structure Rule where
  apply : Instr → List Instr → Option (List Instr)
  sound : ∀ i is js, apply i is = some js →
    ∀ s, execBlock isa (i :: is) s = execBlock isa (js ++ is) s

def window : List Rule → Instr → List Instr → List Instr
  | [], i, _ => [i]
  | r :: rs, i, is => (r.apply i is).getD (window rs i is)

def chkBlock (rules : List Rule) : List Instr → List Instr
  | [] => []
  | i :: is => window rules i is ++ chkBlock rules is

private theorem underPrefix {a b : List Instr} (h : ∀ s, execBlock isa a s = execBlock isa b s)
    (p : List Instr) (s : State) : execBlock isa (p ++ a) s = execBlock isa (p ++ b) s := by
  induction p generalizing s with
  | nil => exact h s
  | cons i p ih => simp only [List.cons_append, execBlock]; split <;> simp [ih]

theorem block_sound (rules : List Rule) (is : List Instr) (s : State) :
    execBlock isa is s = execBlock isa (chkBlock rules is) s := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [chkBlock, ← underPrefix ih]
    clear ih
    induction rules with
    | nil => rfl
    | cons r rs h =>
      rw [window]
      cases e : r.apply i is with
      | none => exact h
      | some js => exact r.sound i is js e s

/-- Match entire blocks and compositions with the same boundaries. -/
def chkCode (rules : List Rule) : Prog isa → Prog isa → Bool
  | .block is, .block js => decide (chkBlock rules is = js)
  | .seq a b, .seq c d => chkCode rules a c && chkCode rules b d
  | _, _ => false

theorem sound (rules : List Rule) (a b : Prog isa) (h : chkCode rules a b = true) : Bisim a b := by
  induction a generalizing b with
  | block is =>
    cases b <;> simp only [chkCode, decide_eq_true_eq, reduceCtorEq] at h
    subst_vars
    intro s l t
    constructor
    · intro he
      cases he with
      | block e => exact .block ((block_sound rules is s).symm.trans e)
    · intro he
      cases he with
      | block e => exact .block ((block_sound rules is s).trans e)
  | seq a a' iha iha' =>
    cases b <;> simp only [chkCode, Bool.and_eq_true, reduceCtorEq] at h
    have ac := iha _ h.1
    have bd := iha' _ h.2
    intro s l t
    constructor
    · intro he
      cases he with
      | seq ha hb => exact .seq ((ac ..).mp ha) ((bd ..).mp hb)
    · intro he
      cases he with
      | seq hc hd => exact .seq ((ac ..).mpr hc) ((bd ..).mpr hd)
  | _ => cases b <;> simp [chkCode] at h

/-- Lower a 64-bit SHRD using an independent temporary register. -/
def lower (d x tmp : Reg) (n : Nat) : List Instr :=
  [.vg (.mov tmp (.reg x)), .vg (.shift .shl tmp (64 - n)),
   .vg (.shift .shr d n), .vg (.alu .or d (.reg tmp))]

/-- The two shifts produce the two terms of the model's SHRD verbatim.
Only the temporary and flags need the continuation's liveness proof. -/
theorem shrd_sound (d x tmp : Reg) (n : Nat) (is : List Instr)
    (hn : 1 ≤ n ∧ n ≤ 63) (hd : d ≠ tmp) (hr : Reg.rsp ≠ tmp)
    (ht : deadReg tmp is = true) (hf : deadFlags is = true) (s : State) :
    execBlock isa (.shrd d x n :: is) s = execBlock isa (lower d x tmp n ++ is) s := by
  have hn' : 1 ≤ 64 - n ∧ 64 - n ≤ 63 := by omega
  let w := s.vg.gpr x <<< (64 - n)
  let v := (s.vg.gpr d >>> n) ||| w
  let t := { s with vg := (s.vg.setFlags (some ((s.vg.gpr d).getLsbD (n - 1)))
    (if n = 1 then some (v.msb != (s.vg.gpr d).msb) else none) (some (v == 0)) (some v.msb)).setReg d v }
  let u := { t with vg := t.vg.setFlags (some false) (some false) (some (v == 0)) (some v.msb) }
  have eq : execBlock isa is t = execBlock isa is (put tmp w u) := by
    rw [deadReg_sound hr ht u w]
    exact (deadFlags_sound hf t _ _ _ _).symm
  have noLeak (a : Option (State × List Leak)) :
      a.map (fun p => (p.1, p.2)) = a := Option.map_id'
  refine Eq.trans (b := execBlock isa is t) ?_ ?_
  · simp only [execBlock, isa, exec, addrs, hn, List.map_nil, List.nil_append, noLeak]
    <;> rfl
  rw [eq]
  simp only [lower, List.cons_append, List.nil_append, execBlock, isa, exec, addrs,
    VG.X86_64.exec, VG.X86_64.addrs, srcAddrs, readSrc, execShift, execAlu, hn, hn',
    ↓reduceIte, Option.map_some, Option.bind_some, List.map_nil, noLeak, arithFlags,
    VG.X86_64.State.setReg, VG.X86_64.State.setFlags]
  apply congrArg (execBlock isa is)
  simp [put, u, t, v, w, VG.X86_64.State.setReg, VG.X86_64.State.setFlags, hd, Ne.symm hd]
  funext a
  by_cases e : a = d
  · subst a; simp [hd]
  · by_cases f : a = tmp <;> simp [e, f, Ne.symm hd]

def shrd (tmp : Reg) : Rule where
  apply
    | .shrd d x n, is =>
      if (1 ≤ n ∧ n ≤ 63) ∧ d ≠ tmp ∧ Reg.rsp ≠ tmp ∧ deadReg tmp is ∧ deadFlags is then
        some (lower d x tmp n)
      else none
    | _, _ => none
  sound := by
    intro i is js h
    split at h
    · split at h
      · next ok =>
        cases h
        exact shrd_sound _ _ _ _ _ ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2
      · contradiction
    · contradiction

section
-- A dead temporary and flags, then the same window with a live carry
-- or an address that observes the temporary.
private def accepts (suffix : List Instr) :=
  chkCode [shrd .rbx] (.block (.shrd .r8 .r9 9 :: suffix))
    (.block (lower .r8 .r9 .rbx 9 ++ suffix))

example : accepts [.vg (.shift .shr .r9 9), .pop .rbx] = true := by decide
example : accepts [.vg (.alu .adc .r9 (.imm 0)), .pop .rbx] = false := by decide
example : accepts [.vg (.shift .shr .r9 9), .vg (.store { base := .rbx } .r8),
    .pop .rbx] = false := by decide
example : accepts [.vg (.shift .shr .r9 9)] = false := by decide
end

end Rind.X86_64.Peephole
