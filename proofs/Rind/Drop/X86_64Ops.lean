module
public import Rind.Drop.Heap
public import Rind.X86_64.Kraken.Moves
public import Kraken.X64.OmniSemantics
@[expose] public section

/-!
# The instructions of release drop glue on Kraken

An `Op` is one instruction of the glue. `Op.directive` is its Kraken AST, and
`Rind.Drop.X86_64Code` has its bytes. Each `run_` theorem is what Kraken's
`step1` does on that AST, in every program and layout that holds it.
-/

namespace Rind.Drop.X86_64
open VG
open Rind.X86_64.Ground (Bytes Backed Extends)

/-- Where a branch goes: a label of its own function, at an 8-bit distance or a
32-bit one, or a symbol. -/
inductive Target where
  | here (n : Nat)
  | far (n : Nat)
  | sym (name : String)
  deriving DecidableEq

inductive Op where
  | label (n : Nat)
  /-- `mov name(%rip), %eax` -/
  | load (name : String)
  /-- `mov $n, %d`, 32 bits wide -/
  | imm (d : Reg64) (n : BitVec 32)
  /-- `mov %s, %d`, 64 bits wide -/
  | mov (d s : Reg64)
  /-- `mov off(%r), %d`, 64 bits wide -/
  | get (d r : Reg64) (off : Nat)
  /-- `movq $0, off(%r)` -/
  | clear (r : Reg64) (off : Nat)
  /-- `movl $0, off(%r)` -/
  | clear32 (r : Reg64) (off : Nat)
  /-- `test %eax, %eax` -/
  | test
  /-- `test %r, %r`, 64 bits wide -/
  | testq (r : Reg64)
  /-- `test $k, %eax` -/
  | mask (k : BitVec 32)
  /-- `not %eax` -/
  | not
  | push (r : Reg64)
  | pop (r : Reg64)
  /-- `add $8, %rsp` -/
  | free
  /-- `add $n, %r` -/
  | add (r : Reg64) (n : Nat)
  /-- `shl $10, %r`, 64 bits wide -/
  | shl (r : Reg64)
  | je (t : Target)
  | jne (t : Target)
  | jmp (t : Target)
  /-- `jmp *name@GOTPCREL(%rip)` -/
  | jmpGot (name : String)
  /-- `jmp *%r` -/
  | jmpReg (r : Reg64)
  | call (name : String)
  /-- `call *name@GOTPCREL(%rip)` -/
  | callGot (name : String)
  /-- `call *%r` -/
  | callReg (r : Reg64)
  /-- `mov name@GOTPCREL(%rip), %d` -/
  | loadGot (d : Reg64) (name : String)
  /-- `xor %eax, %eax` -/
  | zero
  /-- `cmpb $k, off(%r)` -/
  | cmp (r : Reg64) (off : Nat) (k : BitVec 8)
  /-- `movzbl off(%rbx), %eax` -/
  | tag (off : Nat)
  /-- `cmp $k, %eax` -/
  | cmpTag (k : BitVec 32)
  /-- `lea off(%r), %d` -/
  | lea (d r : Reg64) (off : Nat)
  /-- `cmove %rcx, %rax` -/
  | cmove
  | ret
  deriving DecidableEq

/-- The symbol whose GOT entry the instruction reads. -/
def Op.symbol : Op → Option String
  | .jmpGot name | .callGot name | .loadGot _ name => some name
  | _ => none

/-- The label of a place in the function `f`, and of a symbol's GOT entry.
No Rust path has a `#` or begins with `GOT.`. -/
def place (f : String) (n : Nat) : String := f ++ String.ofList (List.replicate (n + 1) '#')
def got (name : String) : String := "GOT." ++ name

def Target.label (f : String) : Target → String
  | .here n | .far n => place f n
  | .sym name => name

/-- An operand `name(%rip)`, and a branch to `name`, as Kraken's parser reads them. -/
def rel (name : String) : ConstExpr := .sub (.label name) .after_current_instruction
def rip (name : String) : AddrExpr := ⟨some .rip, none, rel name⟩

/-- An operand `off(%r)`. -/
def ptr (r : Reg64) (off : Nat) : AddrExpr := ⟨some (.reg r), none, .int64 (.ofNat off)⟩

/-- The instruction in Kraken's syntax. -/
def Op.directive (f : String) : Op → Directive
  | .label n => .label (place f n)
  | .load name => .instr (.regular .W64 .W32 (.mov (.reg .eax) (.mem (rip name))))
  | .imm d n => .instr (.regular .W64 .W32 (.mov (.reg (.low d .W32)) (.imm (.int64 (.ofNat n.toNat)))))
  | .mov d s => .instr (.regular .W64 .W64 (.mov (.reg (.low d .W64)) (.reg (.low s .W64))))
  | .get d r off => .instr (.regular .W64 .W64 (.mov (.reg (.low d .W64)) (.mem (ptr r off))))
  | .clear r off => .instr (.regular .W64 .W64 (.mov (.mem (ptr r off)) (.imm (.int64 0))))
  | .clear32 r off => .instr (.regular .W64 .W32 (.mov (.mem (ptr r off)) (.imm (.int64 0))))
  | .test => .instr (.regular .W64 .W32 (.test (.reg .eax) (.reg .eax)))
  | .testq r => .instr (.regular .W64 .W64 (.test (.reg (.low r .W64)) (.reg (.low r .W64))))
  | .mask k => .instr (.regular .W64 .W32 (.test (.reg .eax) (.imm (.int64 (.ofNat k.toNat)))))
  | .not => .instr (.regular .W64 .W32 (.not (.reg .eax)))
  | .push r => .instr (.regular .W64 .W64 (.push (.reg (.low r .W64))))
  | .pop r => .instr (.regular .W64 .W64 (.pop (.reg (.low r .W64))))
  | .free => .instr (.regular .W64 .W64 (.add (.reg .rsp) (.imm (.int64 8))))
  | .add r n => .instr (.regular .W64 .W64 (.add (.reg (.low r .W64)) (.imm (.int64 (.ofNat n)))))
  | .shl r => .instr (.regular .W64 .W64 (.shl (.reg (.low r .W64)) (.imm8 (.int64 10))))
  | .je t => .instr (.regular .W64 .W64 (.jcc .z (t.label f)))
  | .jne t => .instr (.regular .W64 .W64 (.jcc .nz (t.label f)))
  | .jmp t => .instr (.regular .W64 .W64 (.jmp (.rel (rel (t.label f)))))
  | .jmpGot name => .instr (.regular .W64 .W64 (.jmp (.mem (rip (got name)))))
  | .jmpReg r => .instr (.regular .W64 .W64 (.jmp (.reg (.low r .W64))))
  | .call name => .instr (.regular .W64 .W64 (.call (.rel (rel name))))
  | .callGot name => .instr (.regular .W64 .W64 (.call (.mem (rip (got name)))))
  | .callReg r => .instr (.regular .W64 .W64 (.call (.reg (.low r .W64))))
  | .loadGot d name => .instr (.regular .W64 .W64 (.mov (.reg (.low d .W64)) (.mem (rip (got name)))))
  | .zero => .instr (.regular .W64 .W32 (.xor (.reg .eax) (.reg .eax)))
  | .cmp r off k => .instr (.regular .W64 .W8 (.cmp (.mem (ptr r off)) (.imm (.int64 (.ofNat k.toNat)))))
  | .tag off => .instr (.regular .W64 .W32 (.movzx (w' := .W8) (.reg .eax) (.mem (ptr .rbx off))))
  | .cmpTag k => .instr (.regular .W64 .W32 (.cmp (.reg .eax) (.imm (.int64 (.ofNat k.toNat)))))
  | .lea d r off => .instr (.regular .W64 .W64 (.lea (.low d .W64) (ptr r off)))
  | .cmove => .instr (.regular .W64 .W64 (.cmovcc .z (.low .rax .W64) (.reg (.low .rcx .W64))))
  | .ret => .instr (.regular .W64 .W64 .ret)

/-- A function of the release build. -/
structure Fun where
  name : String
  body : List Op
  deriving DecidableEq

def Fun.program (f : Fun) : Program := f.body.map (·.directive f.name)

theorem findIdx_label {l : String} : ∀ {p : Program} {k : Nat}, (Kraken.Program.labels p).Nodup →
    p[k]? = some (.label l) → p.findIdx? (·.isLabel l) = some k
  | [], _, _, h => by simp at h
  | d :: p, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    simp [List.findIdx?_cons, h, Kraken.Directive.isLabel]
  | d :: p, k + 1, nodup, h => by
    simp only [List.getElem?_cons_succ] at h
    have mem : l ∈ Kraken.Program.labels p := List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? h, rfl⟩
    have other : d.isLabel l = false := by
      refine Bool.eq_false_iff.mpr fun e => ?_
      rw [Kraken.Directive.isLabel_iff] at e
      subst e
      exact (List.nodup_cons.mp (show (l :: Kraken.Program.labels p).Nodup from nodup)).1 mem
    have nodup' : (Kraken.Program.labels p).Nodup := by
      cases d <;> first | exact nodup | exact (List.nodup_cons.mp nodup).2
    rw [List.findIdx?_cons, other, findIdx_label nodup' h]
    rfl

abbrev gpr (s : MachineData) (r : Reg64) : BitVec 64 := s.regs.get64 r

theorem gpr_set (s : MachineData) (d r : Reg64) (v : BitVec 64) :
    (s.regs.set64 d v).get64 r = if r = d then v else gpr s r := by
  cases d <;> cases r <;> rfl

/-- The address of a label. -/
def At (p : Program) [Kraken.WellFormedLayout p] (name : String) (pc : Int64) : Prop :=
  p.toExecutable.labels.label? name = some pc

variable {p : Program} [wf : Kraken.WellFormedLayout p]

abbrev addr (p : Program) [Kraken.WellFormedLayout p] (k : Nat) : Int64 := p.toExecutable.addrOf k

/-- A label's address is that of the directive after it. -/
theorem label_at {l : String} {k : Nat} (h : p[k]? = some (.label l)) : At p l (addr p (k + 1)) := by
  have hc : p.toExecutable.program[k]? = some {directive := .label l, size := 0} := by
    simp [Kraken.Layout.apply_getElem?, h, Kraken.Layout.size]
  rw [addr, p.toExecutable.addrOf_succ hc, At, Kraken.label?_eq_some_addrOf (findIdx_label wf.unique_labels h)]
  simp

section Run
variable {k : Nat} {f : String} {b : MachineData} {post : MachineState → Prop} {l : String} {pc : Int64}

private theorem rel_eq {_ : Kraken.Labels} (h : Kraken.label? l = some pc) (q : Std.Rco Int64) :
    q.upper + (rel l).interp! q = pc := by
  simp only [rel, ConstExpr.interp!, Kraken.Labels.label!_of_label? h]
  exact Int64.add_sub_cancel_left _ _

private theorem rip_eq {_ : Kraken.Labels} (h : Kraken.label? l = some pc) (q : Std.Rco Int64) (r : Reg64s) :
    (rip l).interp (address_size := ⟨.W64⟩) r q = pc.toBitVec := by
  rw [← rel_eq h q]
  simp [rip, AddrExpr.interp, BitVec.ofInt_add, Width.bits]

theorem run_label {n} (h : p[k]? = some ((Op.label n).directive f)) (ok : post ⟨b, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ :=
  eventually_of_interp h ok

private theorem imm32 (n : BitVec 32) : (Int64.ofNat n.toNat).toBitVec.setWidth 32 = n := by
  apply BitVec.eq_of_toNat_eq
  have := n.isLt
  simp [Int64.toBitVec_ofNat']

theorem run_imm {d n} (h : p[k]? = some ((Op.imm d n).directive f))
    (ok : post ⟨{ b with regs := b.regs.set64 d (n.setWidth 64) }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  refine eventually_of_interp h ?_
  change post ⟨{ b with regs := b.regs.set64 d (((Int64.ofNat n.toNat).toBitVec.setWidth 32).setWidth 64) }, _⟩
  rwa [imm32]

private theorem get_64 (r : Reg64s) (q : Reg64) : r.get (.low q .W64) = r.get64 q := by
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]

theorem get_32 (r : Reg64s) (q : Reg64) : r.get (.low q .W32) = (r.get64 q).setWidth 32 := by
  simp only [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]
  simp
  exact (BitVec.setWidth_eq_extractLsb' (by decide)).symm

theorem run_mov {d q} (h : p[k]? = some ((Op.mov d q).directive f))
    (ok : post ⟨{ b with regs := b.regs.set64 d (gpr b q) }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  refine eventually_of_interp h ?_
  change post ⟨{ b with regs := b.regs.set64 d (b.regs.get (.low q .W64)) }, _⟩
  rwa [get_64]

/-- `test` leaves AF undefined, so nothing may rest on it. -/
theorem run_test (h : p[k]? = some (Op.test.directive f))
    (ok : ∀ st : StatusFlags, st.zf = decide ((gpr b .rax).setWidth 32 = 0) →
      post ⟨{ b with status := st }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  refine eventually_of_interp h ?_
  intro af
  apply ok
  change (b.regs.get (.low .rax .W32) &&& b.regs.get (.low .rax .W32) == BitVec.zero _) = _
  rw [get_32, BitVec.and_self]
  rfl

theorem run_testq {r} (h : p[k]? = some ((Op.testq r).directive f))
    (ok : ∀ st : StatusFlags, st.zf = (gpr b r == 0) → post ⟨{ b with status := st }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  refine eventually_of_interp h ?_
  intro af
  apply ok
  change (b.regs.get (.low r .W64) &&& b.regs.get (.low r .W64) == BitVec.zero _) = _
  rw [get_64, BitVec.and_self]
  rfl

theorem run_mask {m} (h : p[k]? = some ((Op.mask m).directive f))
    (ok : ∀ st : StatusFlags, st.zf = decide ((gpr b .rax).setWidth 32 &&& m = 0) →
      post ⟨{ b with status := st }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  refine eventually_of_interp h ?_
  intro af
  apply ok
  change (b.regs.get (.low .rax .W32) &&& ((Int64.ofNat m.toNat).toBitVec.setWidth 32) == BitVec.zero _) = _
  rw [get_32, imm32]
  rfl

theorem run_not (h : p[k]? = some (Op.not.directive f))
    (ok : post ⟨{ b with regs := b.regs.set64 .rax ((~~~((gpr b .rax).setWidth 32)).setWidth 64) }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  refine eventually_of_interp h ?_
  change post ⟨{ b with regs := b.regs.set64 .rax ((~~~(b.regs.get (.low .rax .W32))).setWidth 64) }, _⟩
  rwa [get_32]

theorem run_free (h : p[k]? = some (Op.free.directive f))
    (ok : ∀ st, post ⟨{ b with regs := b.regs.set64 .rsp (gpr b .rsp + 8), status := st }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  refine eventually_of_interp h ?_
  have := ok (.from_result ((8 : BitVec 64) + b.regs.get (.low .rsp .W64)) {
      cf := ((8 : BitVec 64) + b.regs.get (.low .rsp .W64)).unsigned != (8 : BitVec 64).unsigned + (b.regs.get (.low .rsp .W64)).unsigned
      af := (((8 : BitVec 64) + b.regs.get (.low .rsp .W64)).take 4).unsigned != ((8 : BitVec 64).take 4).unsigned + ((b.regs.get (.low .rsp .W64)).take 4).unsigned
      of := ((8 : BitVec 64) + b.regs.get (.low .rsp .W64)).signed != (8 : BitVec 64).signed + (b.regs.get (.low .rsp .W64)).signed })
  rw [← show (8 : BitVec 64) + b.regs.get (.low .rsp .W64) = gpr b .rsp + 8 by rw [get_64, BitVec.add_comm]] at this
  exact this

theorem run_add {r n} (h : p[k]? = some ((Op.add r n).directive f))
    (ok : ∀ st, post ⟨{ b with regs := b.regs.set64 r (gpr b r + BitVec.ofNat 64 n), status := st }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  refine eventually_of_interp h ?_
  let i : BitVec 64 := (Int64.ofNat n).toBitVec.setWidth 64
  have := ok (.from_result (i + b.regs.get (.low r .W64)) {
      cf := (i + b.regs.get (.low r .W64)).unsigned != i.unsigned + (b.regs.get (.low r .W64)).unsigned
      af := ((i + b.regs.get (.low r .W64)).take 4).unsigned != (i.take 4).unsigned + ((b.regs.get (.low r .W64)).take 4).unsigned
      of := (i + b.regs.get (.low r .W64)).signed != i.signed + (b.regs.get (.low r .W64)).signed })
  rw [← show i + b.regs.get (.low r .W64) = gpr b r + BitVec.ofNat 64 n by
    rw [get_64, BitVec.add_comm]
    exact congrArg (_ + ·) ((BitVec.setWidth_eq _).trans Int64.toBitVec_ofNat')] at this
  exact this

/-- `shl` leaves AF and, of such a count, OF undefined, so nothing may rest on them. -/
theorem run_shl {r} (h : p[k]? = some ((Op.shl r).directive f))
    (ok : ∀ st, post ⟨{ b with regs := b.regs.set64 r (gpr b r <<< 10), status := st }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  letI := p.toExecutable.labels
  refine eventually_of_interp h ?_
  have count : ((Int64.toBitVec 10).take 8).toNat &&& 0x3f = 10 := by decide
  simp only [Op.directive, _root_.Directive.interp, _root_.Instr.interp, Operation.interp, MachineData.set, RegOrMem.interp,
    ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!, count, get_64]
  exact fun _ _ => ok _

theorem run_jcc {t : Target} {z : Bool} (h : p[k]? = some ((if z then Op.je t else Op.jne t).directive f))
    (at' : At p (t.label f) pc)
    (ok : post ⟨b, if b.status.zf = z then pc else addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  letI := p.toExecutable.labels
  have tgt : Kraken.label! (t.label f) = pc := Kraken.Labels.label!_of_label? at'
  cases z <;> refine eventually_of_interp h ?_
  · change (if (!b.status.zf) = true then Kraken.Effects.done ⟨b, Kraken.label! (t.label f)⟩ else .done ⟨b, _⟩).All post
    rw [tgt]
    cases hz : b.status.zf <;> simpa [hz, Kraken.Effects.All] using ok
  · change (if b.status.zf = true then Kraken.Effects.done ⟨b, Kraken.label! (t.label f)⟩ else .done ⟨b, _⟩).All post
    rw [tgt]
    cases hz : b.status.zf <;> simpa [hz, Kraken.Effects.All] using ok

theorem run_jmp {t : Target} (h : p[k]? = some ((Op.jmp t).directive f)) (at' : At p (t.label f) pc)
    (ok : post ⟨b, pc⟩) : Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  letI := p.toExecutable.labels
  refine eventually_of_interp h ?_
  change post ⟨b, .ofBitVec (_ + (rel (t.label f)).interp! _).toBitVec⟩
  rw [rel_eq at', Int64.ofBitVec_toBitVec]
  exact ok

variable {m : VG.Mem}

private theorem read {w : Width} {a : Addr} {ret : w.type → MachineData → Effects} (bytes : Bytes m b.dmem)
    (at' : Backed b.dmem a w.bytes) (ok : (ret (m.readW a w.bits) b).All post) :
    (b.load a w ret).All post := by
  unfold MachineData.load
  rw [Kraken.Effects.All_require_read_access, bytes.load at']
  simp only [Rind.X86_64.Ground.readBits]
  cases w <;> exact ok

theorem run_load {name : String} (h : p[k]? = some ((Op.load name).directive f)) (at' : At p name pc)
    (bytes : Bytes m b.dmem) (mapped : Backed b.dmem pc.toBitVec 4)
    (ok : post ⟨{ b with regs := b.regs.set64 .rax ((m.readW pc.toBitVec 32).setWidth 64) }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  letI := p.toExecutable.labels
  refine eventually_of_interp h ?_
  change (b.load (((rip name).interp (address_size := ⟨.W64⟩) b.regs _).setWidth 64) .W32 fun v s =>
    .done ⟨{ s with regs := s.regs.set64 .rax (v.setWidth 64) }, _⟩).All post
  rw [rip_eq at']
  erw [BitVec.setWidth_eq]
  exact read bytes mapped ok

/-- An indirect jump through a GOT entry. -/
theorem run_jmpGot {name : String} {q : Int64} (h : p[k]? = some ((Op.jmpGot name).directive f)) (at' : At p (got name) q)
    (bytes : Bytes m b.dmem) (mapped : Backed b.dmem q.toBitVec 8) (slot : m.readW q.toBitVec 64 = pc.toBitVec)
    (ok : post ⟨b, pc⟩) : Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  letI := p.toExecutable.labels
  refine eventually_of_interp h ?_
  change (b.load (((rip (got name)).interp (address_size := ⟨.W64⟩) b.regs _).setWidth 64) .W64 fun v s =>
    .done ⟨s, .ofBitVec v⟩).All post
  rw [rip_eq at']
  erw [BitVec.setWidth_eq]
  refine read bytes mapped ?_
  change post ⟨b, .ofBitVec (m.readW q.toBitVec 64)⟩
  rwa [slot, Int64.ofBitVec_toBitVec]

theorem run_jmpReg {r} (h : p[k]? = some ((Op.jmpReg r).directive f)) (to : gpr b r = pc.toBitVec)
    (ok : post ⟨b, pc⟩) : Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  refine eventually_of_interp h ?_
  change post ⟨b, .ofBitVec (b.regs.get (.low r .W64))⟩
  rwa [get_64, show b.regs.get64 r = _ from to, Int64.ofBitVec_toBitVec]

theorem run_loadGot {d} {name : String} {q : Int64} (h : p[k]? = some ((Op.loadGot d name).directive f))
    (at' : At p (got name) q) (bytes : Bytes m b.dmem) (mapped : Backed b.dmem q.toBitVec 8)
    (ok : post ⟨{ b with regs := b.regs.set64 d (m.readW q.toBitVec 64) }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  letI := p.toExecutable.labels
  refine eventually_of_interp h ?_
  change (b.load (((rip (got name)).interp (address_size := ⟨.W64⟩) b.regs _).setWidth 64) .W64 fun v s =>
    .done ⟨{ s with regs := s.regs.set64 d v }, _⟩).All post
  rw [rip_eq at']
  erw [BitVec.setWidth_eq]
  exact read bytes mapped ok

/-- Storing a quadword just below the stack pointer, as `push` and `call` do. -/
private theorem pushes {v : BitVec 64} {ret : MachineData → Effects} (bytes : Bytes m b.dmem)
    (mapped : Backed b.dmem (gpr b .rsp - 8) 8)
    (ok : ∀ d, Bytes (m.writeW (gpr b .rsp - 8) v) d → Extends b.dmem d →
      (ret { b with regs := b.regs.set64 .rsp (gpr b .rsp - 8), dmem := d }).All post) :
    (MachineData.store { b with regs := b.regs.set64 .rsp (gpr b .rsp - 8) } (gpr b .rsp - 8) (w := .W64) v ret).All post := by
  unfold MachineData.store
  rw [Kraken.Effects.All_require_write_access, bytes.load mapped]
  exact ok _ (bytes.store _ (n := 8) (by decide) _) (.store _ _ _ _)

theorem run_push {r} (h : p[k]? = some ((Op.push r).directive f)) (bytes : Bytes m b.dmem)
    (mapped : Backed b.dmem (gpr b .rsp - 8) 8)
    (ok : ∀ d, Bytes (m.writeW (gpr b .rsp - 8) (gpr b r)) d → Extends b.dmem d →
      post ⟨{ b with regs := b.regs.set64 .rsp (gpr b .rsp - 8), dmem := d }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  refine eventually_of_interp h ?_
  change (MachineData.store { b with regs := b.regs.set64 .rsp (gpr b .rsp - 8) } (gpr b .rsp - 8) (w := .W64)
    (b.regs.get (.low r .W64)) fun s => .done ⟨s, _⟩).All post
  rw [get_64]
  exact pushes bytes mapped ok

theorem run_call {name : String} (h : p[k]? = some ((Op.call name).directive f)) (at' : At p name pc)
    (bytes : Bytes m b.dmem) (mapped : Backed b.dmem (gpr b .rsp - 8) 8)
    (ok : ∀ d, Bytes (m.writeW (gpr b .rsp - 8) (addr p (k + 1)).toBitVec) d → Extends b.dmem d →
      Eventually (step1 p.toExecutable) post
        ⟨{ b with regs := b.regs.set64 .rsp (gpr b .rsp - 8), dmem := d }, pc⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  letI := p.toExecutable.labels
  refine step_at h ?_
  change (MachineData.store { b with regs := b.regs.set64 .rsp (gpr b .rsp - 8) } (gpr b .rsp - 8) (w := .W64)
    _ fun s => .done ⟨s, .ofBitVec (_ + (rel name).interp! _).toBitVec⟩).All _
  rw [rel_eq at', Int64.ofBitVec_toBitVec]
  exact pushes bytes mapped ok

theorem run_callGot {name : String} {q : Int64} (h : p[k]? = some ((Op.callGot name).directive f))
    (at' : At p (got name) q) (bytes : Bytes m b.dmem) (entry : Backed b.dmem q.toBitVec 8)
    (slot : m.readW q.toBitVec 64 = pc.toBitVec) (mapped : Backed b.dmem (gpr b .rsp - 8) 8)
    (ok : ∀ d, Bytes (m.writeW (gpr b .rsp - 8) (addr p (k + 1)).toBitVec) d → Extends b.dmem d →
      post ⟨{ b with regs := b.regs.set64 .rsp (gpr b .rsp - 8), dmem := d }, pc⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  letI := p.toExecutable.labels
  refine eventually_of_interp h ?_
  change (b.load (((rip (got name)).interp (address_size := ⟨.W64⟩) b.regs _).setWidth 64) .W64 fun v s =>
    MachineData.store { s with regs := s.regs.set64 .rsp (gpr s .rsp - 8) } (gpr s .rsp - 8) (w := .W64)
      _ fun s => .done ⟨s, .ofBitVec v⟩).All post
  rw [rip_eq at']
  erw [BitVec.setWidth_eq]
  refine read bytes entry ?_
  change (MachineData.store _ _ _ fun s => .done ⟨s, .ofBitVec (m.readW q.toBitVec 64)⟩).All post
  rw [slot, Int64.ofBitVec_toBitVec]
  exact pushes bytes mapped ok

theorem run_callReg {r} (h : p[k]? = some ((Op.callReg r).directive f)) (to : gpr b r = pc.toBitVec)
    (bytes : Bytes m b.dmem) (mapped : Backed b.dmem (gpr b .rsp - 8) 8)
    (ok : ∀ d, Bytes (m.writeW (gpr b .rsp - 8) (addr p (k + 1)).toBitVec) d → Extends b.dmem d →
      post ⟨{ b with regs := b.regs.set64 .rsp (gpr b .rsp - 8), dmem := d }, pc⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  refine eventually_of_interp h ?_
  change (MachineData.store { b with regs := b.regs.set64 .rsp (gpr b .rsp - 8) } (gpr b .rsp - 8) (w := .W64)
    _ fun s => .done ⟨s, .ofBitVec (b.regs.get (.low r .W64))⟩).All _
  rw [get_64, show b.regs.get64 r = _ from to, Int64.ofBitVec_toBitVec]
  exact pushes bytes mapped ok

theorem run_pop {r} (h : p[k]? = some ((Op.pop r).directive f)) (bytes : Bytes m b.dmem)
    (mapped : Backed b.dmem (gpr b .rsp) 8)
    (ok : post ⟨{ b with regs := (b.regs.set64 .rsp (gpr b .rsp + 8)).set64 r (m.readW (gpr b .rsp) 64) }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  refine eventually_of_interp h ?_
  change (b.load (gpr b .rsp) .W64 fun v s =>
    .done ⟨{ s with regs := (s.regs.set64 .rsp (gpr b .rsp + 8)).set64 r v }, _⟩).All post
  exact read bytes mapped ok

private theorem ptr_eq {_ : Kraken.Labels} (d : Reg64) (off : Nat) (q : Std.Rco Int64) (r : Reg64s) :
    (ptr d off).interp (address_size := ⟨.W64⟩) r q = r.get64 d + BitVec.ofNat 64 off := by
  simp only [ptr, AddrExpr.interp, ConstExpr.interp!, Width.bits, BitVec.toAddressSize, BitVec.take, BitVec.signed,
    Int.add_zero, BitVec.ofInt_add, ← Int64.toInt_toBitVec, Int64.toBitVec_ofNat', BitVec.ofInt_toInt]
  simp

/-- `xor` leaves AF undefined, so nothing may rest on it. -/
theorem run_zero (h : p[k]? = some (Op.zero.directive f))
    (ok : ∀ st, post ⟨{ b with regs := b.regs.set64 .rax 0, status := st }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  refine eventually_of_interp h ?_
  intro af
  have := ok (.from_result (b.regs.get (.low .rax .W32) ^^^ b.regs.get (.low .rax .W32)) { cf := false, of := false, af })
  rw [show (0 : BitVec 64) = (b.regs.get (.low .rax .W32) ^^^ b.regs.get (.low .rax .W32)).setWidth 64 by
    rw [BitVec.xor_self]; rfl] at this
  exact this

theorem run_get {d r off} (h : p[k]? = some ((Op.get d r off).directive f)) (bytes : Bytes m b.dmem)
    (mapped : Backed b.dmem (gpr b r + BitVec.ofNat 64 off) 8)
    (ok : post ⟨{ b with regs := b.regs.set64 d (m.read (gpr b r + BitVec.ofNat 64 off) 8) }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  letI := p.toExecutable.labels
  refine eventually_of_interp h ?_
  change (b.load (((ptr r off).interp (address_size := ⟨.W64⟩) b.regs _).setWidth 64) .W64 fun v s =>
    .done ⟨{ s with regs := s.regs.set64 d v }, _⟩).All post
  rw [ptr_eq]
  erw [BitVec.setWidth_eq]
  exact read bytes mapped ok

/-- Storing zeros. -/
private theorem wiped {w : Width} {a : Addr} {ret : MachineData → Effects} (bytes : Bytes m b.dmem)
    (mapped : Backed b.dmem a w.bytes)
    (ok : ∀ d, Bytes (Rind.Zero.wipe m a w.bytes) d → Extends b.dmem d → (ret { b with dmem := d }).All post) :
    (b.store a (w := w) 0 ret).All post := by
  unfold MachineData.store
  rw [Kraken.Effects.All_require_write_access, bytes.load mapped]
  refine ok _ ?_ (.store _ _ _ _)
  rw [← write_zero]
  cases w <;> exact bytes.store a (by decide) 0

theorem run_clear {r off} (h : p[k]? = some ((Op.clear r off).directive f)) (bytes : Bytes m b.dmem)
    (mapped : Backed b.dmem (gpr b r + BitVec.ofNat 64 off) 8)
    (ok : ∀ d, Bytes (Rind.Zero.wipe m (gpr b r + BitVec.ofNat 64 off) 8) d → Extends b.dmem d →
      post ⟨{ b with dmem := d }, addr p (k + 1)⟩) : Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  letI := p.toExecutable.labels
  refine eventually_of_interp h ?_
  change (b.store (((ptr r off).interp (address_size := ⟨.W64⟩) b.regs _).setWidth 64) (w := .W64) 0 fun s =>
    .done ⟨s, _⟩).All post
  rw [ptr_eq]
  erw [BitVec.setWidth_eq]
  exact wiped bytes mapped ok

theorem run_clear32 {r off} (h : p[k]? = some ((Op.clear32 r off).directive f)) (bytes : Bytes m b.dmem)
    (mapped : Backed b.dmem (gpr b r + BitVec.ofNat 64 off) 4)
    (ok : ∀ d, Bytes (Rind.Zero.wipe m (gpr b r + BitVec.ofNat 64 off) 4) d → Extends b.dmem d →
      post ⟨{ b with dmem := d }, addr p (k + 1)⟩) : Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  letI := p.toExecutable.labels
  refine eventually_of_interp h ?_
  change (b.store (((ptr r off).interp (address_size := ⟨.W64⟩) b.regs _).setWidth 64) (w := .W32) 0 fun s =>
    .done ⟨s, _⟩).All post
  rw [ptr_eq]
  erw [BitVec.setWidth_eq]
  exact wiped bytes mapped ok

theorem run_cmp {r off n} (h : p[k]? = some ((Op.cmp r off n).directive f)) (bytes : Bytes m b.dmem)
    (mapped : Backed b.dmem (gpr b r + BitVec.ofNat 64 off) 1)
    (ok : ∀ st : StatusFlags, st.zf = (m (gpr b r + BitVec.ofNat 64 off) == n) →
      post ⟨{ b with status := st }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  letI := p.toExecutable.labels
  refine eventually_of_interp h ?_
  let i : BitVec 8 := (Int64.ofNat n.toNat).toBitVec.setWidth 8
  change (b.load (((ptr r off).interp (address_size := ⟨.W64⟩) b.regs _).setWidth 64) .W8 fun x s =>
    .done ⟨{ s with status := .from_result (x - i) {
      cf := (x - i).unsigned != x.unsigned - i.unsigned
      af := ((x - i).take 4).unsigned != (x.take 4).unsigned - (i.take 4).unsigned
      of := (x - i).signed != x.signed - i.signed } }, _⟩).All post
  rw [ptr_eq]
  erw [BitVec.setWidth_eq]
  change Backed b.dmem (b.regs.get64 r + _) 1 at mapped
  generalize e : b.regs.get64 r + BitVec.ofNat 64 off = q at mapped ⊢
  rw [show gpr b r + BitVec.ofNat 64 off = q from e] at ok
  refine read bytes mapped (ok _ ?_)
  have hi : i = n := by
    apply BitVec.eq_of_toNat_eq
    have := n.isLt
    simp only [i, BitVec.toNat_setWidth, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    omega
  have hx : m.readW q 8 = m q := BitVec.eq_of_toNat_eq (by simp [VG.Mem.readW, VG.Mem.read])
  change (m.readW q 8 - i == 0) = _
  rw [hx, hi, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, BitVec.sub_eq_iff_eq_add,
    show (0 : BitVec 8) + n = n from BitVec.zero_add n]

theorem run_tag {off} (h : p[k]? = some ((Op.tag off).directive f)) (bytes : Bytes m b.dmem)
    (mapped : Backed b.dmem (gpr b .rbx + BitVec.ofNat 64 off) 1)
    (ok : post ⟨{ b with regs := b.regs.set64 .rax ((m (gpr b .rbx + BitVec.ofNat 64 off)).setWidth 64) }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  letI := p.toExecutable.labels
  refine eventually_of_interp h ?_
  change (b.load (((ptr .rbx off).interp (address_size := ⟨.W64⟩) b.regs _).setWidth 64) .W8 fun v s =>
    .done ⟨{ s with regs := s.regs.set64 .rax ((v.setWidth 32).setWidth 64) }, _⟩).All post
  rw [ptr_eq]
  erw [BitVec.setWidth_eq]
  change Backed b.dmem (b.regs.get64 .rbx + _) 1 at mapped
  generalize e : b.regs.get64 .rbx + BitVec.ofNat 64 off = q at mapped ⊢
  rw [show gpr b .rbx + BitVec.ofNat 64 off = q from e] at ok
  refine read bytes mapped ?_
  have hx : ((m.readW q 8).setWidth 32).setWidth 64 = (m q).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    have := (m q).isLt
    simp [VG.Mem.readW, VG.Mem.read]
  change post ⟨{ b with regs := b.regs.set64 .rax (((m.readW q 8).setWidth 32).setWidth 64) }, _⟩
  rwa [hx]

theorem run_lea {d r off} (h : p[k]? = some ((Op.lea d r off).directive f))
    (ok : post ⟨{ b with regs := b.regs.set64 d (gpr b r + BitVec.ofNat 64 off) }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  letI := p.toExecutable.labels
  refine eventually_of_interp h ?_
  change post ⟨{ b with regs := b.regs.set64 d (((ptr r off).interp (address_size := ⟨.W64⟩) b.regs _).setWidth 64) }, _⟩
  rw [ptr_eq]
  erw [BitVec.setWidth_eq]
  exact ok

theorem run_cmove (h : p[k]? = some (Op.cmove.directive f))
    (ok : post ⟨{ b with regs := b.regs.set64 .rax (if b.status.zf then gpr b .rcx else gpr b .rax) }, addr p (k + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  refine eventually_of_interp h ?_
  change post ⟨{ b with regs := (b.regs.set64 .rax
    (if b.status.zf then b.regs.get (.low .rcx .W64) else b.regs.get (.low .rax .W64))) }, _⟩
  rwa [get_64, get_64]

theorem run_ret (h : p[k]? = some (.instr (.regular .W64 .W64 .ret))) (bytes : Bytes m b.dmem)
    (mapped : Backed b.dmem (gpr b .rsp) 8) (to : m.readW (gpr b .rsp) 64 = pc.toBitVec)
    (ok : post ⟨{ b with regs := b.regs.set64 .rsp (gpr b .rsp + 8) }, pc⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  refine eventually_of_interp h ?_
  change (b.load (gpr b .rsp) .W64 fun v s => .done ⟨{ s with regs := s.regs.set64 .rsp (gpr b .rsp + 8) }, .ofBitVec v⟩).All post
  refine read bytes mapped ?_
  change post ⟨_, .ofBitVec (m.readW (gpr b .rsp) 64)⟩
  rwa [to, Int64.ofBitVec_toBitVec]

end Run
end Rind.Drop.X86_64
