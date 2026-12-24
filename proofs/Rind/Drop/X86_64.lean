module
public import Rind.Drop.Explore
public import Rind.Drop.X86_64Ops
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# Release drop glue on Kraken

`step` runs one `Op` on symbolic registers, stack and feature word, follows
calls into the glue's own functions, and refuses any use it does not list.
Paths meet at each load of the feature word: what they found of the last one
says nothing of the next.
`sound` proves it over Kraken's `step1`, for every program and layout that
holds the functions.

Two routines stay contracts: `detect_once` (`Detects`), which reads CPUID,
which Kraken lacks, and `__rust_dealloc` (`Frees`).
-/

namespace Rind.Drop.X86_64
open VG
open Rind.X86_64.Ground (Bytes Backed Extends)

def features : String := "rind::low::x86_64::cpu::FEATURES"
def detect : String := "rind::low::x86_64::cpu::detect_once"
def sse2 : String := "rind::low::x86_64::cpu::zero_bytes_sse2"
def avx2 : String := "rind::low::x86_64::cpu::zero_bytes_avx2"
def dealloc : String := "_RNvC7___rustc14___rust_dealloc"

/-- `cpuid.rs`'s AVX and AVX2 bits, which `zero_bytes_avx2` needs. -/
def avxBits : BitVec 32 := 0x300

/-- The registers the SysV ABI has a callee keep, besides `rsp`. -/
def saved : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

instance (r : Reg64) : Decidable (r ∈ saved) :=
  decidable_of_iff (saved.any fun q => decide (q = r)) (by simp)

/-! ## Contracts -/

/-- What the theorems leave open about the machine: whether its CPU has AVX2,
the stack `detect_once` and `__rust_dealloc` need below their return addresses,
the bytes `detect_once` writes besides (`FEATURES` and std's own feature
cache), and the allocator. -/
structure Env where
  avx2 : Prop
  room : Nat
  cache : Addr → Prop
  heap : Heap

/-- A feature word that claims AVX and AVX2 only of a CPU with AVX2. -/
def Env.Honest (env : Env) (w : BitVec 32) : Prop := w &&& avxBits = avxBits → env.avx2

/-- `s` has just entered a function that returns to `ra`. `m` is its memory,
with any value for a byte Kraken does not map. -/
structure Called (s : MachineData) (ra : Int64) (m : VG.Mem) : Prop where
  bytes : Bytes m s.dmem
  top : Backed s.dmem (gpr s .rsp) 8
  ra : m.readW (gpr s .rsp) 64 = ra.toBitVec

/-- `z` has returned to `ra` from a function `s` had entered, as the ABI says. -/
structure Back (s : MachineData) (ra : Int64) (z : MachineState) : Prop where
  pc : z.pc = ra
  rsp : gpr z.data .rsp = gpr s .rsp + 8
  saved : ∀ r ∈ saved, gpr z.data r = gpr s r
  df : z.data.df = s.df

variable (p : Program) [Kraken.WellFormedLayout p]

/-- The routine at `pc` wipes `rsi` bytes at `rdi`, if its return address is elsewhere. -/
def Wipes (pc : Int64) : Prop :=
  ∀ s ra m, Called s ra m → Backed s.dmem (gpr s .rdi) (gpr s .rsi).toNat →
    (∀ i < 8, ¬ (gpr s .rsp + BitVec.ofNat 64 i - gpr s .rdi).toNat < (gpr s .rsi).toNat) →
    Eventually (step1 p.toExecutable) (fun z => Back s ra z ∧ Extends s.dmem z.data.dmem ∧
      Bytes (Rind.Zero.wipe m (gpr s .rdi) (gpr s .rsi).toNat) z.data.dmem) ⟨s, pc⟩

/-- The feature word in memory is honest. -/
def Env.Static (env : Env) (m : VG.Mem) : Prop := ∀ q, At p features q → env.Honest (m.readW q.toBitVec 32)

/-- The routine at `pc` returns an honest feature word in `eax`, leaves one in
memory, and writes only its stack and its cache. -/
def Detects (env : Env) (pc : Int64) : Prop :=
  ∀ s ra m, Called s ra m → Backed s.dmem (gpr s .rsp - BitVec.ofNat 64 env.room) env.room →
    (gpr s .rsp).toNat % 16 = 8 → (∀ x, env.cache x → x ∈ s.dmem) → env.Static p m →
    Eventually (step1 p.toExecutable) (fun z => Back s ra z ∧ Extends s.dmem z.data.dmem ∧
      env.Honest ((gpr z.data .rax).setWidth 32) ∧
      ∃ m', Bytes m' z.data.dmem ∧ env.Static p m' ∧
        ∀ x, ¬ env.cache x → ¬ Below (gpr s .rsp) env.room x → m' x = m x) ⟨s, pc⟩

/-- `__rust_dealloc`'s contract, all that a drop assumes of the allocator's
code. It is called with the start, size and alignment of a live block, whose
bytes are all zero unless the block is public, with all the allocator's own
memory mapped, and with an aligned stack pointer, at which its return address
and below which `env.room` bytes are no other live block's and not the
allocator's. It returns as the ABI says, the block is no longer live, and all
memory but that stack, the block and the allocator's own is unchanged. No step
of Kraken's unmaps a byte, so none is. -/
def Frees (env : Env) (pc : Int64) : Prop :=
  ∀ s ra m (L : Cell → Prop) (c : Cell), Called s ra m → Backed s.dmem (gpr s .rsp - BitVec.ofNat 64 env.room) env.room →
    (gpr s .rsp).toNat % 16 = 8 → (∀ x, env.heap.own x → x ∈ s.dmem) → env.heap.live m L → L c → Backed s.dmem c.start c.size →
    gpr s .rdi = c.start → (gpr s .rsi).toNat = c.size → (gpr s .rdx).toNat = c.align → 0 < c.size →
    (c.public = false → ∀ x, c.Has x → m x = 0) →
    (∀ x, Below (gpr s .rsp) env.room x ∨ (x - gpr s .rsp).toNat < 8 → env.heap.Spares (fun d => L d ∧ d ≠ c) x) →
    Eventually (step1 p.toExecutable) (fun z => Back s ra z ∧ Extends s.dmem z.data.dmem ∧
      ∃ m', Bytes m' z.data.dmem ∧ env.heap.live m' (fun d => L d ∧ d ≠ c) ∧
        ∀ x, ¬ Below (gpr s .rsp) env.room x → env.heap.Spares (fun d => L d ∧ d ≠ c) x → m' x = m x) ⟨s, pc⟩

/-- The program holds `f` whole from its `k`th directive on, where `f`'s symbol
is. LLVM merges functions with the same code, so two may be at one place. -/
structure Placed (f : Fun) (k : Nat) : Prop where
  symbol : At p f.name (addr p k)
  body : ∀ (i : Nat) d, f.program[i]? = some d → p[k + i]? = some d

/-- The program holds every function of `code` whole, and routines that meet
the contracts of the ones `step` does not enter. -/
structure Loaded (env : Env) (code : List Fun) : Prop where
  funs : ∀ f ∈ code, ∃ k, Placed p f k
  sse2 : ∃ pc, At p sse2 pc ∧ Wipes p pc
  avx2 : ∃ pc, At p avx2 pc ∧ (env.avx2 → Wipes p pc)
  detect : ∃ pc, At p detect pc ∧ Detects p env pc
  dealloc : ∃ pc, At p dealloc pc ∧ Frees p env pc

/-- The stack a drop may use: sixteen quadwords, the last of them the return
address of `detect_once` or `__rust_dealloc`, and what those need. -/
def Env.stack (env : Env) : Nat := env.room + 128

/-- The bytes a drop may change besides its value and the value's blocks. -/
def Env.Scratch (env : Env) (a : MachineData) (x : Addr) : Prop :=
  Below (gpr a .rsp) env.stack x ∨ env.cache x

/-- `x` is no byte a drop may change, nor one the allocator may while the blocks `rest` are live. -/
structure Env.Other (env : Env) (a : MachineData) (m : VG.Mem) (sh : Shape) (rest : Cell → Prop) (x : Addr) : Prop where
  scratch : ¬ env.Scratch a x
  spared : env.heap.Spares rest x
  value : ∀ b, ¬ sh.In m (gpr a .rdi) b x

/-- `a` has just called a drop of the value at `rdi`, which owns the blocks
`sh` lists apart from the live blocks `rest`. -/
structure Ready (env : Env) (code : List Fun) (a : MachineData) (ra : Int64) (m : VG.Mem) (sh : Shape)
    (rest : Cell → Prop) : Prop extends Called a ra m where
  aligned : (gpr a .rsp).toNat % 16 = 8
  stack : Backed a.dmem (gpr a .rsp - BitVec.ofNat 64 env.stack) (env.stack + 8)
  owns : sh.Owns env.heap rest (env.Scratch a) m (gpr a .rdi)
  value : Backed a.dmem (gpr a .rdi) sh.size
  blocks : ∀ b, sh.Has m (gpr a .rdi) b → Backed a.dmem (b.cell m (gpr a .rdi)).start (b.cell m (gpr a .rdi)).size
  heap : ∀ x, env.heap.own x → x ∈ a.dmem
  apart : ∀ i < 8, env.Other a m sh rest (gpr a .rsp + BitVec.ofNat 64 i)
  cache : ∀ x, env.cache x → x ∈ a.dmem
  /-- The cache is apart from the stack and the return address. -/
  statics : ∀ x, env.cache x → ¬ (x - (gpr a .rsp - BitVec.ofNat 64 env.stack)).toNat < env.stack + 8
  features : ∃ q, At p features q ∧ Backed a.dmem q.toBitVec 4 ∧
    (∀ i < 4, env.cache (q.toBitVec + BitVec.ofNat 64 i)) ∧ env.Honest (m.readW q.toBitVec 32)
  /-- The loader has resolved each GOT entry, apart from all a drop may write. -/
  got : ∀ f ∈ code, ∀ op ∈ f.body, ∀ name, op.symbol = some name → ∃ q pc, At p (got name) q ∧ At p name pc ∧
    Backed a.dmem q.toBitVec 8 ∧ (∀ i < 8, env.Other a m sh rest (q.toBitVec + BitVec.ofNat 64 i)) ∧
    m.readW q.toBitVec 64 = pc.toBitVec

/-! ## Symbolic execution -/

/-- What a register or a stack slot holds: a register's value on entry, a
constant, the path's feature word or its complement in the low 32 bits, the
address `off` past the start of a block, the start of a block shifted left by
`s`, the address of a symbol or of an instruction of a function, or anything. A
quadword the value or a block of it held on entry is the start of the block at
its own base, though it may be a length. -/
inductive Val where
  | init (r : Reg64)
  | const (n : BitVec 32)
  | word
  | missing
  | ptr (b : Base) (off : Nat)
  | shl (b : Base) (s : Nat)
  | sym (name : String)
  | link (f : Fun) (i : Nat)
  | junk
  deriving DecidableEq

def Val.forget : Val → Val
  | .word | .missing => .junk
  | v => v

/-- Where in the value or a block of it this points. -/
def Val.place : Val → Option (Base × Nat)
  | .init r => if r = .rdi then some ([], 0) else none
  | .ptr b off => some (b, off)
  | _ => none

/-- This as the length of a wipe or a block. -/
def Val.len : Val → Option Len
  | .const n => some (.const n.toNat)
  | .ptr b 0 => Base.len b 0
  | .shl b s => Base.len b s
  | _ => none

/-- This as an alignment. -/
def Val.num : Val → Option Nat
  | .const n => some n.toNat
  | _ => none

/-- Whether this is zero. -/
def Val.zero : Val → Option Cond
  | .const n => some (.known (n == 0))
  | .ptr b 0 => some (.zero b)
  | _ => none

/-- What a function whose `rax` holds this returns. -/
def Val.ret : Val → Ret
  | .const n => if n = 0 then .null else .any
  | .ptr [] off => .field off
  | _ => .any

/-- What ZF says: the feature word is zero, or it has every bit of `k`, or a
condition on the value holds. -/
inductive Test where
  | word
  | missing (k : BitVec 32)
  | on (c : Cond)
  deriving DecidableEq

/-- The next instruction of a function, or a routine that runs whole. -/
inductive Loc where
  | fn (f : Fun) (i : Nat)
  | leaf (avx : Bool)
  | dealloc
  deriving DecidableEq

/-- A point on a path: the masks its feature word was found to have, and what
it found of the value and did. -/
structure Sym extends Trace where
  loc : Loc
  regs : Reg64 → Val := .init
  /-- Pushed since entry, latest first. -/
  stack : List Val := []
  flags : Option Test := none
  has : List (BitVec 32) := []

def allRegs : List Reg64 := [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

instance : Same Sym where
  same s t := s.loc = t.loc && s.toTrace = t.toTrace && s.stack = t.stack && s.flags = t.flags && s.has = t.has &&
    allRegs.all fun r => s.regs r = t.regs r
  eq {s t} h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨loc, trace⟩, stack⟩, flags⟩, has⟩, regs⟩ := h
    cases s
    cases t
    simp only at loc trace stack flags has regs
    simp only [Sym.mk.injEq]
    exact ⟨trace, loc, funext fun r => regs r (by cases r <;> simp [allRegs]), stack, flags, has⟩

def Sym.set (s : Sym) (r : Reg64) (v : Val) : Sym := { s with regs := fun q => if q = r then v else s.regs q }

/-- `s` with a new feature word: nothing says anything of the last one. -/
def Sym.renew (s : Sym) : Sym :=
  { s with regs := fun r => (s.regs r).forget, stack := s.stack.map Val.forget, flags := none, has := [] }

def goto (code : List Fun) (f : Fun) : Target → Option Loc
  | .here n | .far n => (f.body.findIdx? (· = .label n)).map (.fn f <| · + 1)
  | .sym name =>
    if name = sse2 then some (.leaf false)
    else if name = avx2 then some (.leaf true)
    else if name = X86_64.dealloc then some .dealloc
    else (code.find? (·.name = name)).map (.fn · 0)

/-- `s` after each outcome of a test. -/
def Sym.fork (s : Sym) : Test → List (Bool × Sym)
  | .word => [(true, s), (false, s)]
  | .missing k => [(true, { s with has := k :: s.has }), (false, s)]
  | .on c => (s.toTrace.fork c).map fun (z, t) => (z, { s with toTrace := t })

/-- Return to the caller: one on the path, or the entry's own once no block of the value is left. -/
def Sym.back (sh : Shape) (s : Sym) : Option (Next Sym) :=
  match s.stack with
  | [] =>
    if (∀ r ∈ saved, s.regs r = .init r) ∧ sh.done s.toTrace then some (.done ⟨s.toTrace, (s.regs .rax).ret⟩) else none
  | .link f i :: stack => some (.go [{ s with stack, loc := .fn f i }])
  | _ :: _ => none

/-- After a routine, which the ABI lets change every register but the saved ones. -/
def Sym.called (s : Sym) (t : Trace) : Sym :=
  { s with toTrace := t, regs := fun r => if r ∈ saved then s.regs r else .junk, flags := none }

/-- A wipe. The AVX2 one needs a mask that found AVX and AVX2 (`List.any`, as
deciding `∃ k ∈ s.has` would try every 32-bit `k`). -/
def Sym.wipe (sh : Shape) (avx : Bool) (s : Sym) : Option Sym := do
  let (b, off) ← (s.regs .rdi).place
  let len ← (s.regs .rsi).len
  if avx = true → s.has.any (· &&& avxBits == avxBits) then return s.called (← sh.wipe s.toTrace b off len) else none

/-- `__rust_dealloc`. -/
def Sym.free (sh : Shape) (s : Sym) : Option Sym := do
  let (b, off) ← (s.regs .rdi).place
  let len ← (s.regs .rsi).len
  let align ← (s.regs .rdx).num
  if off = 0 ∧ s.stack.length % 2 = 0 then return s.called (← sh.free s.toTrace b len align) else none

/-- The quadword `off` past where `v` points: zero, or what it was on entry. -/
def Sym.quad (sh : Shape) (s : Sym) (v : Val) (off : Nat) : Option Val := do
  let (b, o) ← v.place
  return if ← sh.read s.toTrace b (o + off) 8 then .const 0 else .ptr (b ++ [o + off]) 0

/-- The byte of the value `off` past where `v` points: where it is, and whether it was wiped. -/
def Sym.byte (sh : Shape) (s : Sym) (v : Val) (off : Nat) : Option (Nat × Bool) := do
  let (b, o) ← v.place
  if b = [] then return (o + off, ← sh.read s.toTrace [] (o + off) 1) else none

/-- A store of `n` zero bytes `off` past where `v` points. -/
def Sym.clean (sh : Shape) (s : Sym) (v : Val) (off n : Nat) : Option Sym := do
  let (b, o) ← v.place
  return { s with toTrace := ← sh.wipe s.toTrace b (o + off) (.const n) }

/-- One instruction, or one routine that runs whole. -/
def step (code : List Fun) (sh : Shape) (s : Sym) : Option (Next Sym) :=
  match s.loc with
  | .leaf avx => (s.wipe sh avx).bind (Sym.back sh)
  | .dealloc => (s.free sh).bind (Sym.back sh)
  | .fn f i =>
    let on (s : Sym) : Option (Next Sym) := some (.go [{ s with loc := .fn f (i + 1) }])
    let branch (t : Target) (z : Bool) : Option (Next Sym) := do
      let test ← s.flags
      let loc ← goto code f t
      return .go ((s.fork test).map fun (z', t) => { t with loc := if z' = z then loc else .fn f (i + 1) })
    let jump (name : String) : Option (Next Sym) := (goto code f (.sym name)).map fun loc => .go [{ s with loc }]
    -- Room for the quadwords `Env.stack` allows.
    let call (name : String) : Option (Next Sym) :=
      if 16 ≤ s.stack.length then none
      else (goto code f (.sym name)).map fun loc => .go [{ s with stack := .link f (i + 1) :: s.stack, loc }]
    match f.body[i]? with
    | none => none
    | some op => match op with
      | .label _ => on s
      | .load name =>
        if name = features then some (.meet { s.renew.set .rax .word with loc := .fn f (i + 1) }) else none
      | .imm d n => if d = .rsp then none else on (s.set d (.const n))
      | .mov d q => if d = .rsp ∨ q = .rsp then none else on (s.set d (s.regs q))
      | .get d r off =>
        match s.quad sh (s.regs r) off with
        | some v => if d = .rsp ∨ r = .rsp then none else on (s.set d v)
        | none => none
      | .clear r off => if r = .rsp then none else (s.clean sh (s.regs r) off 8).bind on
      | .clear32 r off => if r = .rsp then none else (s.clean sh (s.regs r) off 4).bind on
      | .test =>
        match s.regs .rax with
        | .word => on { s with flags := some .word }
        | .const n => on { s with flags := some (.on (.known (n = 0))) }
        | _ => none
      | .testq r =>
        match (s.regs r).zero with
        | some c => if r = .rsp then none else on { s with flags := some (.on c) }
        | none => none
      | .mask k => if s.regs .rax = .missing then on { s with flags := some (.missing k) } else none
      | .not => if s.regs .rax = .word then on (s.set .rax .missing) else none
      | .push r =>
        if r = .rsp ∨ 16 ≤ s.stack.length then none else on { s with stack := s.regs r :: s.stack }
      | .pop r =>
        match s.stack with
        | v :: stack => if r = .rsp then none else on ({ s with stack }.set r v)
        | [] => none
      | .free =>
        match s.stack with
        | _ :: stack => on { s with stack, flags := none }
        | [] => none
      | .add r n =>
        match (s.regs r).place with
        | some (b, off) => if r = .rsp then none else on ({ s with flags := none }.set r (.ptr b (off + n)))
        | none => none
      | .shl r =>
        match s.regs r with
        | .ptr b 0 => if r = .rsp then none else on ({ s with flags := none }.set r (.shl b 10))
        | _ => none
      | .je t => branch t true
      | .jne t => branch t false
      | .jmp t => (goto code f t).map fun loc => .go [{ s with loc }]
      | .jmpGot name => jump name
      | .jmpReg r =>
        match s.regs r with
        | .sym name => if r = .rsp then none else jump name
        | _ => none
      | .call name =>
        if name = detect then
          -- The ABI's stack alignment too.
          if s.stack.length % 2 = 1 ∧ s.stack.length < 16 then
            let t := s.renew
            on ({ t with regs := fun r => if r ∈ saved then t.regs r else .junk }.set .rax .word)
          else none
        else call name
      | .callGot name => call name
      | .callReg r =>
        match s.regs r with
        | .sym name => if r = .rsp then none else call name
        | _ => none
      | .loadGot d name => if d = .rsp then none else on (s.set d (.sym name))
      | .zero => on ({ s with flags := none }.set .rax (.const 0))
      | .cmp r off k =>
        match s.byte sh (s.regs r) off with
        | some (o, z) =>
          if r = .rsp then none
          else on { s with flags := some (.on (if z then .known (0 == k) else .fact { off := o, k, is := true })) }
        | none => none
      | .tag off =>
        match s.byte sh (s.regs .rbx) off with
        | some (_, true) => on (s.set .rax (.const 0))
        | _ => none
      | .cmpTag _ => none
      | .lea d r n =>
        match (s.regs r).place with
        | some (b, off) => if d = .rsp ∨ r = .rsp then none else on (s.set d (.ptr b (off + n)))
        | none => none
      | .cmove => do
        let test ← s.flags
        return .go ((s.fork test).map fun (z, t) =>
          { t.set .rax (s.regs (if z then .rcx else .rax)) with loc := .fn f (i + 1) })
      | .ret => s.back sh

/-! ## Soundness -/

/-- `pc` is where `loc` is in the program. -/
def Loc.At (code : List Fun) : Loc → Int64 → Prop
  | .fn f i, pc => f ∈ code ∧ ∃ k, Placed p f k ∧ pc = addr p (k + i)
  | .leaf avx, pc => X86_64.At p (if avx then avx2 else sse2) pc
  | .dealloc, pc => X86_64.At p X86_64.dealloc pc

/-- What `x` is if `v` says what it holds, on a path from `a` with memory `m`, whose feature word is `w`. -/
def Val.Holds (code : List Fun) (a : MachineData) (m : VG.Mem) (w : BitVec 32) : Val → BitVec 64 → Prop
  | .init r, x => x = gpr a r
  | .const n, x => x = n.setWidth 64
  | .word, x => x.setWidth 32 = w
  | .missing, x => x.setWidth 32 = ~~~w
  | .ptr b off, x => x = start m (gpr a .rdi) b + BitVec.ofNat 64 off
  | .shl b s, x => x = start m (gpr a .rdi) b <<< s
  | .sym name, x => ∃ pc, At p name pc ∧ x = pc.toBitVec
  | .link f i, x => ∃ pc, (Loc.fn f i).At p code pc ∧ x = pc.toBitVec
  | .junk, _ => True

variable {p : Program} [wf : Kraken.WellFormedLayout p] {env : Env} {code : List Fun}
  {a : MachineData} {ra : Int64} {m₀ : VG.Mem} {sh : Shape} {rest : Cell → Prop}

theorem Val.Holds.ret {w x} : ∀ {v : Val}, v.Holds p code a m₀ w x → v.ret.Holds (gpr a .rdi) x
  | .const n, h => by
    change (if n = 0 then Ret.null else Ret.any).Holds _ x
    split
    · next z => rw [z] at h; exact h
    · trivial
  | .ptr [] _, h => h
  | .init _, _ | .word, _ | .missing, _ | .ptr (_ :: _) _, _ | .shl .., _ | .sym _, _ | .link .., _ | .junk, _ => trivial

theorem Val.Holds.forget {w w' x} : ∀ {v : Val}, v.Holds p code a m₀ w x → v.forget.Holds p code a m₀ w' x
  | .init _, h | .const _, h | .ptr .., h | .shl .., h | .sym _, h | .link .., h => h
  | .word, _ | .missing, _ | .junk, _ => trivial

theorem Val.Holds.place {w x} {c : Base} {off : Nat} : ∀ {v : Val}, v.Holds p code a m₀ w x → v.place = some (c, off) →
    x = start m₀ (gpr a .rdi) c + BitVec.ofNat 64 off
  | .init r, h, e => by
    simp only [Val.place] at e
    split at e <;> cases e
    next z => subst z; exact h.trans (BitVec.add_zero _).symm
  | .ptr .., h, e => by cases e; exact h

theorem const_nat (n : BitVec 32) : (n.setWidth 64).toNat = n.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le n.isLt (by decide))]

theorem Val.Holds.len {w x} {l : Len} : ∀ {v : Val}, v.Holds p code a m₀ w x → v.len = some l →
    l.of m₀ (gpr a .rdi) < 2 ^ 64 → x.toNat = l.of m₀ (gpr a .rdi)
  | .const n, h, e, _ => by cases e; exact (congrArg _ h).trans (const_nat n)
  | .ptr b 0, h, e, lt => by
    rw [← Base.len_of e lt, show x = _ from h, BitVec.shiftLeft_zero]
    exact congrArg _ (BitVec.add_zero _)
  | .shl .., h, e, lt => by rw [← Base.len_of e lt, show x = _ from h]

theorem Val.Holds.num {w x} {n : Nat} : ∀ {v : Val}, v.Holds p code a m₀ w x → v.num = some n → x.toNat = n
  | .const n, h, e => by cases e; exact (congrArg _ h).trans (const_nat n)

theorem Val.Holds.zero {w x} {c : Cond} : ∀ {v : Val}, v.Holds p code a m₀ w x → v.zero = some c →
    c.Is m₀ (gpr a .rdi) (x == 0)
  | .const n, h, e => by
    cases e
    rw [show x = _ from h]
    refine Bool.eq_iff_iff.mpr ?_
    rw [beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj, const_nat]
    exact Iff.rfl
  | .ptr _ 0, h, e => by cases e; exact congrArg (· == _) ((BitVec.add_zero _).symm.trans (Eq.symm h))

/-- ZF, given the feature word and the memory on entry, where the value starts at `q`. -/
def Test.Is (w : BitVec 32) (m : VG.Mem) (q : Addr) : Test → Bool → Prop
  | .word, z => z = decide (w = 0)
  | .missing k, z => z = decide (~~~w &&& k = 0)
  | .on c, z => c.Is m q z

/-- The `n`th quadword pushed since entry. -/
def slot (a : MachineData) (n : Nat) : Addr := gpr a .rsp - BitVec.ofNat 64 (8 * n)

def Stacked (p : Program) [Kraken.WellFormedLayout p] (code : List Fun) (a : MachineData) (m₀ : VG.Mem) (w : BitVec 32)
    (m : VG.Mem) : List Val → Prop
  | [] => True
  | v :: vs => v.Holds p code a m₀ w (m.readW (slot a (vs.length + 1)) 64) ∧ Stacked p code a m₀ w m vs

theorem Stacked.keep {w m m'} : ∀ {vs : List Val}, Stacked p code a m₀ w m vs →
    (∀ n, 1 ≤ n → n ≤ vs.length → m'.readW (slot a n) 64 = m.readW (slot a n) 64) → Stacked p code a m₀ w m' vs
  | [], _, _ => trivial
  | v :: vs, h, e => by
    refine ⟨?_, h.2.keep fun n lo hi => e n lo (Nat.le_succ_of_le hi)⟩
    rw [e _ (by omega) (by simp)]
    exact h.1

theorem Stacked.forget {w w' m} : ∀ {vs : List Val}, Stacked p code a m₀ w m vs → Stacked p code a m₀ w' m (vs.map Val.forget)
  | [], _ => trivial
  | v :: vs, h => ⟨by rw [List.length_map]; exact h.1.forget, h.2.forget⟩

theorem _root_.Rind.X86_64.Ground.Backed.part {d : DataMem} {x : Addr} {n i k : Nat} (h : Backed d x n) (fits : i + k ≤ n) (_ : 0 < k) :
    Backed d (x + BitVec.ofNat 64 i) k := by
  have := h.bound
  simp only [UInt64.size] at this
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [UInt64.size, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.mapped _ (by omega)

theorem _root_.Rind.X86_64.Ground.Backed.mono {d d' : DataMem} {x : Addr} {n : Nat} (h : Backed d x n) (e : Extends d d') : Backed d' x n :=
  ⟨h.bound, fun i hi => e _ (h.mapped i hi)⟩

theorem goto_at (load : Loaded p env code) {f : Fun} {k : Nat} (hf : f ∈ code)
    (at' : Placed p f k) {t : Target} {loc : Loc}
    (h : goto code f t = some loc) : ∃ pc, At p (t.label f.name) pc ∧ loc.At p code pc := by
  have label {n : Nat} (h : (f.body.findIdx? (· = .label n)).map (.fn f <| · + 1) = some loc) :
      ∃ pc, At p (place f.name n) pc ∧ loc.At p code pc := by
    obtain ⟨i, found, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨lt, is, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    have here : p[k + i]? = some (.label (place f.name n)) := by
      refine at'.body _ _ ?_
      simp only [Fun.program, List.getElem?_map, List.getElem?_eq_getElem lt,
        of_decide_eq_true is, Option.map_some]
      rfl
    exact ⟨_, label_at here, hf, k, at', rfl⟩
  cases t with
  | here n | far n => exact label h
  | sym name =>
    simp only [goto] at h
    split at h
    · next e => cases h; obtain ⟨pc, l, _⟩ := load.sse2; exact ⟨pc, e ▸ l, l⟩
    split at h
    · next e => cases h; obtain ⟨pc, l, _⟩ := load.avx2; exact ⟨pc, e ▸ l, l⟩
    split at h
    · next e => cases h; obtain ⟨pc, l, _⟩ := load.dealloc; exact ⟨pc, e ▸ l, l⟩
    obtain ⟨g, found, rfl⟩ := Option.map_eq_some_iff.mp h
    have hg := List.mem_of_find?_eq_some found
    have name' : g.name = name := by simpa using List.find?_some found
    obtain ⟨k', at''⟩ := load.funs g hg
    exact ⟨_, name' ▸ at''.symbol, hg, k', at'', rfl⟩

/-- The machine's registers and memory `b` hold what `s` says, having run from
`a` with memory `m₀`. `w` is the path's feature word and `m` its memory. -/
structure Core (p : Program) [Kraken.WellFormedLayout p] (env : Env) (code : List Fun) (a : MachineData)
    (m₀ : VG.Mem) (sh : Shape) (rest : Cell → Prop) (w : BitVec 32) (m : VG.Mem) (s : Sym) (b : MachineData) : Prop where
  regs : ∀ r, r ≠ .rsp → (s.regs r).Holds p code a m₀ w (gpr b r)
  depth : s.stack.length ≤ 16
  df : b.df = a.df
  bytes : Bytes m b.dmem
  mapped : Extends a.dmem b.dmem
  stack : Stacked p code a m₀ w m s.stack
  trace : s.toTrace.Holds sh env.heap rest (env.Scratch a) m₀ (gpr a .rdi) m
  static : env.Static p m
  flags : ∀ t, s.flags = some t → t.Is w m₀ (gpr a .rdi) b.status.zf
  has : ∀ k ∈ s.has, w &&& k = k
  honest : env.Honest w

/-- And it is at the point `s`. -/
structure Rel (p : Program) [Kraken.WellFormedLayout p] (env : Env) (code : List Fun) (a : MachineData)
    (m₀ : VG.Mem) (sh : Shape) (rest : Cell → Prop) (w : BitVec 32) (m : VG.Mem) (s : Sym) (b : MachineState) : Prop
    extends Core p env code a m₀ sh rest w m s b.data where
  loc : s.loc.At p code b.pc
  rsp : gpr b.data .rsp = slot a s.stack.length

def Describes (p : Program) [Kraken.WellFormedLayout p] (env : Env) (code : List Fun) (a : MachineData)
    (m₀ : VG.Mem) (sh : Shape) (rest : Cell → Prop) (s : Sym) (b : MachineState) : Prop :=
  ∃ w m, Rel p env code a m₀ sh rest w m s b

/-- A path returned as it says, what it found of the value holds, its effects
are all it did to memory but for its scratch and the allocator's own, and it
left no block of the value's. -/
structure Ends (env : Env) (a : MachineData) (ra : Int64) (m₀ : VG.Mem) (sh : Shape) (rest : Cell → Prop) (e : End)
    (z : MachineState) : Prop where
  back : Back a ra z
  ret : e.ret.Holds (gpr a .rdi) (gpr z.data .rax)
  done : sh.done e.toTrace = true
  mem : ∃ m, Bytes m z.data.dmem ∧ e.toTrace.Holds sh env.heap rest (env.Scratch a) m₀ (gpr a .rdi) m
  mapped : Extends a.dmem z.data.dmem

theorem Ready.low (ready : Ready p env code a ra m₀ sh rest) : env.stack ≤ (gpr a .rsp).toNat ∧
    (gpr a .rsp).toNat + 8 ≤ 2 ^ 64 := by
  have := ready.stack.bound
  have small : env.stack < 2 ^ 64 := by simp only [UInt64.size] at this; omega
  simp only [UInt64.size, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at this
  have := (gpr a .rsp).isLt
  omega

theorem slot_nat (ready : Ready p env code a ra m₀ sh rest) {n : Nat} (hn : n ≤ 16) :
    (slot a n).toNat = (gpr a .rsp).toNat - 8 * n := by
  have := ready.low
  simp only [Env.stack] at this
  rw [slot, BitVec.toNat_sub_of_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem slot_backed (ready : Ready p env code a ra m₀ sh rest) {n : Nat} (hn : n ≤ 16) :
    Backed a.dmem (slot a n) 8 := by
  have low := ready.low
  have h := Backed.part ready.stack (i := env.stack - 8 * n) (k := 8) (by omega) (by decide)
  simp only [Env.stack] at h low
  rw [show slot a n = gpr a .rsp - BitVec.ofNat 64 (env.room + 128) + BitVec.ofNat 64 (env.room + 128 - 8 * n) from ?_]
  · exact h
  apply BitVec.eq_of_toNat_eq
  rw [slot_nat ready hn, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := (gpr a .rsp).isLt
  omega

/-- The bytes of a pushed quadword are in the stack a drop may use. -/
theorem slot_below (ready : Ready p env code a ra m₀ sh rest) {n : Nat} (lo : 1 ≤ n) (hn : n ≤ 16) {x : Addr}
    (h : (x - slot a n).toNat < 8) : Below (gpr a .rsp) env.stack x := by
  have low := ready.low
  have eq := slot_nat ready hn
  simp only [Env.stack, Below] at low ⊢
  have lt := (gpr a .rsp).isLt
  have e : (gpr a .rsp - BitVec.ofNat 64 (env.room + 128)).toNat = (gpr a .rsp).toNat - (env.room + 128) := by
    rw [BitVec.toNat_sub_of_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.toNat_sub] at h ⊢
  have := x.isLt
  rw [e]
  rw [eq] at h
  omega

/-- The first `n ≤ 16` slots and the return address, as offsets into the stack a drop may use. -/
private theorem slot_off (ready : Ready p env code a ra m₀ sh rest) {n : Nat} (hn : n ≤ 16) :
    (slot a n - (gpr a .rsp - BitVec.ofNat 64 env.stack)).toNat = env.stack - 8 * n := by
  have low := ready.low
  have eq := slot_nat ready hn
  simp only [Env.stack] at low ⊢
  have lt := (gpr a .rsp).isLt
  have e : (gpr a .rsp - BitVec.ofNat 64 (env.room + 128)).toNat = (gpr a .rsp).toNat - (env.room + 128) := by
    rw [BitVec.toNat_sub_of_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.toNat_sub, e, eq]
  omega

/-- `detect_once`, its cache and `__rust_dealloc` leave the slots alone. -/
private theorem slot_clear (ready : Ready p env code a ra m₀ sh rest) {n k i : Nat} (hn : n ≤ k) (hk : k ≤ 16) (hi : i < 8) :
    ¬ env.cache (slot a n + BitVec.ofNat 64 i) ∧ ¬ Below (slot a k) env.room (slot a n + BitVec.ofNat 64 i) := by
  have low := ready.low
  have en := slot_nat ready (n := n) (by omega)
  have ek := slot_nat ready hk
  have off := slot_off ready (n := n) (by omega)
  simp only [Env.stack] at low off
  have lt := (gpr a .rsp).isLt
  constructor
  · intro c
    refine ready.statics _ c ?_
    simp only [Env.stack]
    rw [BitVec.toNat_sub] at off ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, en]
    rw [en] at off
    omega
  · simp only [Below]
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, en, BitVec.toNat_sub, BitVec.toNat_ofNat, ek]
    omega

/-- A routine's stack is within the drop's. -/
private theorem slot_callee (ready : Ready p env code a ra m₀ sh rest) {n : Nat} (hn : n ≤ 16) {x : Addr}
    (h : Below (slot a n) env.room x) : Below (gpr a .rsp) env.stack x := by
  have low := ready.low
  have nat := slot_nat ready hn
  simp only [Below, Env.stack] at h low ⊢
  have := x.isLt
  have := (gpr a .rsp).isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat] at h ⊢
  rw [nat] at h
  omega

/-- And mapped. -/
private theorem slot_room (ready : Ready p env code a ra m₀ sh rest) {n : Nat} (hn : n ≤ 16) :
    Backed a.dmem (slot a n - BitVec.ofNat 64 env.room) env.room := by
  have low := ready.low
  have nat := slot_nat ready hn
  have part := Backed.part ready.stack (i := 128 - 8 * n) (k := env.room) (by simp only [Env.stack]; omega)
  rcases Nat.eq_zero_or_pos env.room with zero | pos
  · rw [zero]
    exact ⟨Nat.le_of_lt (BitVec.isLt _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · rw [show slot a n - BitVec.ofNat 64 env.room = _ from ?_]
    · exact part pos
    apply BitVec.eq_of_toNat_eq
    simp only [Env.stack] at low ⊢
    have := (gpr a .rsp).isLt
    rw [BitVec.toNat_sub, nat, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega

theorem slot_succ (a : MachineData) (n : Nat) : slot a n - 8 = slot a (n + 1) := by
  simp only [slot]
  rw [BitVec.sub_sub]
  congr 1
  rw [Nat.mul_succ, BitVec.ofNat_add]
  rfl

theorem slot_pred (a : MachineData) (n : Nat) : slot a (n + 1) + 8 = slot a n := by
  rw [← slot_succ, BitVec.sub_add_cancel]

/-- Slots are apart. -/
private theorem slot_sep (ready : Ready p env code a ra m₀ sh rest) {i j : Nat} (hi : i ≤ 16) (hj : j ≤ 16) (ne : i ≠ j) :
    VG.Mem.Sep (slot a i) 8 (slot a j) 8 := by
  intro x hx hx'
  have low := ready.low
  simp only [Env.stack] at low
  have ei := slot_nat ready hi
  have ej := slot_nat ready hj
  rw [BitVec.toNat_sub] at hx hx'
  have := x.isLt
  have := (gpr a .rsp).isLt
  omega

/-- No slot, nor the return address, is in the value or a block of it, or the allocator's. -/
theorem slot_apart (ready : Ready p env code a ra m₀ sh rest) {n i : Nat} (hn : n ≤ 16) (hi : i < 8) :
    env.heap.Spares rest (slot a n + BitVec.ofNat 64 i) ∧ ∀ b, ¬ sh.In m₀ (gpr a .rdi) b (slot a n + BitVec.ofNat 64 i) := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · rw [show slot a 0 = gpr a .rsp from BitVec.sub_zero _]
    exact ⟨(ready.apart i hi).spared, (ready.apart i hi).value⟩
  · have below : env.Scratch a (slot a n + BitVec.ofNat 64 i) :=
      .inl (slot_below ready pos hn (by rw [at_offset (by omega)]; exact hi))
    exact ⟨ready.owns.spared _ (.inr below), fun b h => ready.owns.in_clear h below⟩

/-- What leaves the cache leaves the feature word. -/
theorem Ready.static (ready : Ready p env code a ra m₀ sh rest) {m m' : VG.Mem} (h : env.Static p m)
    (same : ∀ x, env.cache x → m' x = m x) : env.Static p m' := by
  obtain ⟨q, at', _, cached, _⟩ := ready.features
  intro q' h'
  obtain rfl : q = q' := Option.some.inj (at'.symm.trans h')
  rw [show m'.readW q.toBitVec 32 = m.readW q.toBitVec 32 from Mem.readW_congr fun i hi => same _ (cached i hi)]
  exact h q at'

theorem Ready.uncached (ready : Ready p env code a ra m₀ sh rest) {x : Addr} (h : env.cache x) :
    ¬ Below (gpr a .rsp) env.stack x := fun c => ready.statics x h (Nat.lt_of_lt_of_le c (Nat.le_add_right _ _))

variable {w : BitVec 32} {m : VG.Mem} {s : Sym} {b : MachineData} {pc : Int64}

/-- What no drop writes, `b` holds as `a` did. -/
theorem Core.outside (r : Core p env code a m₀ sh rest w m s b) {x : Addr} (h : env.Other a m₀ sh rest x) : m x = m₀ x :=
  r.trace.other h.scratch h.spared h.value

theorem Core.slot (ready : Ready p env code a ra m₀ sh rest) (r : Core p env code a m₀ sh rest w m s b) {n : Nat}
    (hn : n ≤ 16) : Backed b.dmem (slot a n) 8 :=
  (slot_backed ready hn).mono r.mapped

/-- What a path may read or wipe is mapped. -/
theorem Core.reach (ready : Ready p env code a ra m₀ sh rest) (r : Core p env code a m₀ sh rest w m s b) {c : Base} {off : Nat}
    {l : Len} (h : sh.reaches s.toTrace c off l = true) :
    Backed b.dmem (start m₀ (gpr a .rdi) c + BitVec.ofNat 64 off) (l.of m₀ (gpr a .rdi)) := by
  have small := r.trace.small ready.owns h
  rcases Nat.eq_zero_or_pos (l.of m₀ (gpr a .rdi)) with zero | pos
  · rw [zero]
    exact ⟨Nat.le_of_lt (BitVec.isLt _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rcases r.trace.within h with zero | ⟨rfl, le⟩ | ⟨d, has, rfl, le⟩
  · omega
  · exact (Backed.part ready.value le pos).mono r.mapped
  · exact (Backed.part (ready.blocks d has) le pos).mono r.mapped

/-- A new register value, at a new point. -/
theorem Rel.set (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩) {loc : Loc} {pc' : Int64} (at' : loc.At p code pc')
    {d : Reg64} (nd : d ≠ .rsp) {v : Val} {x : BitVec 64} (h : v.Holds p code a m₀ w x) :
    Rel p env code a m₀ sh rest w m { s.set d v with loc } ⟨{ b with regs := b.regs.set64 d x }, pc'⟩ :=
  { r with
    loc := at'
    regs := fun q hq => by
      simp only [gpr, gpr_set, Sym.set]
      split
      · exact h
      · exact r.regs q hq
    rsp := by
      simp only [gpr, gpr_set, Ne.symm nd, ↓reduceIte]
      exact r.rsp }

theorem Rel.flag (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩) {loc : Loc} {pc' : Int64} (at' : loc.At p code pc')
    {t : Option Test} {st : StatusFlags} (h : ∀ u, t = some u → u.Is w m₀ (gpr a .rdi) st.zf) :
    Rel p env code a m₀ sh rest w m { s with flags := t, loc } ⟨{ b with status := st }, pc'⟩ :=
  { r with loc := at', flags := h, regs := r.regs, rsp := r.rsp }

theorem Rel.move (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩) {loc : Loc} {pc' : Int64} (at' : loc.At p code pc') :
    Rel p env code a m₀ sh rest w m { s with loc } ⟨b, pc'⟩ :=
  { r with loc := at', regs := r.regs, rsp := r.rsp }

/-- What a path learns of the outcome of its last test. -/
theorem Rel.fork (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩) {t : Test} (h : s.flags = some t) :
    ∃ s', (b.status.zf, s') ∈ s.fork t ∧ Rel p env code a m₀ sh rest w m s' ⟨b, pc⟩ := by
  have is := r.flags _ h
  cases t with
  | word =>
    refine ⟨s, ?_, r⟩
    cases b.status.zf
    · exact .tail _ (.head _)
    · exact .head _
  | missing k =>
    cases hz : b.status.zf with
    | false => exact ⟨s, .tail _ (.head _), r⟩
    | true =>
      refine ⟨_, .head _, { r with has := ?_, regs := r.regs, rsp := r.rsp }⟩
      intro k' hk
      rcases List.mem_cons.mp hk with rfl | hk
      · have z := of_decide_eq_true (is.symm.trans hz)
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have z := congrArg (·.getLsbD i) z
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at z ⊢
        revert z
        cases w.getLsbD i <;> cases k'.getLsbD i <;> simp
      · exact r.has k' hk
  | on c =>
    obtain ⟨t', mem, trace⟩ := r.trace.fork is
    exact ⟨_, List.mem_map_of_mem mem, { r with trace, regs := r.regs, rsp := r.rsp }⟩

theorem Rel.renew (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩) {w' : BitVec 32} (honest : env.Honest w') :
    Rel p env code a m₀ sh rest w' m s.renew ⟨b, pc⟩ :=
  { r with
    regs := fun q hq => (r.regs q hq).forget
    rsp := by simpa only [Sym.renew, List.length_map] using r.rsp
    depth := by simpa only [Sym.renew, List.length_map] using r.depth
    stack := r.stack.forget
    flags := nofun
    has := nofun
    honest }

/-- The push of `x`, or of a return address. -/
theorem Rel.pushed (ready : Ready p env code a ra m₀ sh rest) (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩)
    (dep : s.stack.length < 16) {x : BitVec 64} :
    Stacked p code a m₀ w (m.writeW (gpr b .rsp - 8) x) s.stack ∧
    ∀ y, ¬ Below (gpr a .rsp) env.stack y → m.writeW (gpr b .rsp - 8) x y = m y := by
  rw [show gpr b .rsp = X86_64.slot a s.stack.length from r.rsp, slot_succ]
  refine ⟨r.stack.keep fun n lo hi => ?_, fun y hy => ?_⟩
  · exact Mem.readW_writeW_sep (w := 64) (w' := 64)
      (slot_sep ready (i := n) (j := s.stack.length + 1) (by omega) (by omega) (by omega)) (by decide)
  · refine Mem.write_apply fun h => hy (slot_below ready (by omega) (by omega) h)

/-- Where the push goes. -/
theorem Rel.pushes (ready : Ready p env code a ra m₀ sh rest) (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩)
    (dep : s.stack.length < 16) : Backed b.dmem (gpr b .rsp - 8) 8 := by
  rw [show gpr b .rsp = X86_64.slot a s.stack.length from r.rsp, slot_succ]
  exact r.slot ready (by omega)

theorem Rel.push (ready : Ready p env code a ra m₀ sh rest) (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩)
    (dep : s.stack.length < 16) {v : Val} {x : BitVec 64} (h : v.Holds p code a m₀ w x) {d : DataMem}
    (bytes : Bytes (m.writeW (gpr b .rsp - 8) x) d) (ext : Extends b.dmem d) {loc : Loc} {pc' : Int64}
    (at' : loc.At p code pc') :
    Rel p env code a m₀ sh rest w (m.writeW (gpr b .rsp - 8) x) { s with stack := v :: s.stack, loc }
      ⟨{ b with regs := b.regs.set64 .rsp (gpr b .rsp - 8), dmem := d }, pc'⟩ := by
  obtain ⟨old, apart⟩ := r.pushed ready dep (x := x)
  have top : gpr b .rsp - 8 = X86_64.slot a (s.stack.length + 1) := by
    rw [show gpr b .rsp = X86_64.slot a s.stack.length from r.rsp, slot_succ]
  exact { r with
    loc := at'
    regs := fun q' hq => by simpa only [gpr, gpr_set, hq, ↓reduceIte] using r.regs q' hq
    rsp := by simpa only [gpr, gpr_set, ↓reduceIte, List.length_cons] using top
    depth := dep
    bytes, mapped := fun x hx => ext x (r.mapped x hx)
    stack := ⟨by rw [← top, Mem.readW_writeW_self64]; exact h, old⟩
    trace := r.trace.write ready.owns fun x hx => apart x fun h => hx (.inl h)
    static := ready.static r.static fun x hx => apart x (ready.uncached hx) }

/-- `s` without its latest quadword. -/
theorem Rel.drop (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩) {v : Val} {stack : List Val} (is : s.stack = v :: stack) :
    v.Holds p code a m₀ w (m.readW (gpr b .rsp) 64) ∧
    Rel p env code a m₀ sh rest w m { s with stack } ⟨{ b with regs := b.regs.set64 .rsp (gpr b .rsp + 8) }, pc⟩ := by
  have dep := r.depth
  have hs := r.stack
  have hr := r.rsp
  rw [is] at dep hs hr
  simp only [List.length_cons] at dep hr
  refine ⟨by rw [show gpr b .rsp = _ from hr]; exact hs.1, ?_⟩
  exact { r with
    regs := fun q' hq => by simpa only [gpr, gpr_set, hq, ↓reduceIte] using r.regs q' hq
    rsp := by
      simp only [gpr, gpr_set, ↓reduceIte]
      rw [show b.regs.get64 .rsp = _ from hr, slot_pred]
    depth := by simp only; omega
    stack := hs.2 }

/-- What the stack pointer points at is a return address, wherever it is from. -/
theorem Rel.called (ready : Ready p env code a ra m₀ sh rest) (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩) :
    Called b (.ofBitVec (m.readW (gpr b .rsp) 64)) m where
  bytes := r.bytes
  top := by rw [show gpr b .rsp = _ from r.rsp]; exact r.slot ready r.depth
  ra := (Int64.toBitVec_ofBitVec _).symm

/-- Returning to the quadword on top of the stack. -/
theorem Core.back (ready : Ready p env code a ra m₀ sh rest) {z : MachineState} (r : Core p env code a m₀ sh rest w m s z.data)
    (rsp : gpr z.data .rsp = X86_64.slot a s.stack.length + 8) (to : m.readW (X86_64.slot a s.stack.length) 64 = z.pc.toBitVec)
    {next : Next Sym} (h : s.back sh = some next) :
    next.Covers (Describes p env code a m₀ sh rest) (Ends env a ra m₀ sh rest) z := by
  unfold Sym.back at h
  split at h
  · next empty =>
    split at h <;> cases h
    next ok =>
    rw [empty] at rsp to
    have here : X86_64.slot a 0 = gpr a .rsp := BitVec.sub_zero _
    refine ⟨⟨?_, rsp.trans (congrArg (· + 8) here), fun q hq => ?_, r.df⟩, (r.regs .rax (by decide)).ret, ok.2,
      ⟨m, r.bytes, r.trace⟩, r.mapped⟩
    · refine Int64.toBitVec_inj.mp (to.symm.trans (Eq.trans ?_ ready.ra))
      rw [show X86_64.slot a ([] : List Val).length = gpr a .rsp from here]
      exact Mem.readW_congr fun i hi => r.outside (ready.apart i hi)
    · have := r.regs q (by rintro rfl; revert hq; decide)
      rwa [ok.1 q hq] at this
  · next f i stack is =>
    cases h
    have dep := r.depth
    have hs := r.stack
    rw [is] at dep hs rsp to
    obtain ⟨⟨pc', at', eq⟩, hs⟩ := hs
    rw [List.length_cons] at rsp to dep
    obtain rfl : z.pc = pc' := Int64.toBitVec_inj.mp (to.symm.trans eq)
    exact ⟨_, .head _, w, m, { r with
      loc := at', rsp := by rw [rsp, slot_pred], depth := by simp only; omega, stack := hs, regs := r.regs }⟩
  · contradiction

/-- A quadword of the value or a block of it. -/
theorem Rel.quad (ready : Ready p env code a ra m₀ sh rest) (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩) {q : Reg64}
    (nq : q ≠ .rsp) {n : Nat} {v : Val} (h : s.quad sh (s.regs q) n = some v) :
    Backed b.dmem (gpr b q + BitVec.ofNat 64 n) 8 ∧
      v.Holds p code a m₀ w (m.read (gpr b q + BitVec.ofNat 64 n) 8) := by
  simp only [Sym.quad, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists] at h
  obtain ⟨c, o, place, z, read, rfl⟩ := h
  rw [(r.regs q nq).place place, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨r.reach ready (Shape.read_reaches read), ?_⟩
  rw [r.trace.quad ready.owns read]
  cases z with
  | false => exact (BitVec.add_zero _).symm
  | true => rfl

/-- A byte of the value. -/
theorem Rel.byte (ready : Ready p env code a ra m₀ sh rest) (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩) {q : Reg64}
    (nq : q ≠ .rsp) {n off : Nat} {z : Bool} (h : s.byte sh (s.regs q) n = some (off, z)) :
    Backed b.dmem (gpr b q + BitVec.ofNat 64 n) 1 ∧
      m (gpr b q + BitVec.ofNat 64 n) = if z then 0 else m₀ (gpr a .rdi + BitVec.ofNat 64 off) := by
  simp only [Sym.byte, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, o, place, h⟩ := h
  split at h <;> try contradiction
  next nil =>
  subst nil
  simp only [Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, read, rfl, rfl⟩ := h
  rw [(r.regs q nq).place place, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨r.reach ready (Shape.read_reaches read), ?_⟩
  have byte := (r.trace.read ready.owns read (i := 0) (by decide)).2
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at byte

/-- What a wipe that the shape allows leaves. -/
theorem Rel.wiped (ready : Ready p env code a ra m₀ sh rest) (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩) {t : Trace}
    {c : Base} {off : Nat} {l : Len} (h : sh.wipe s.toTrace c off l = some t) {d : DataMem} (ext : Extends b.dmem d) :
    let m' := Rind.Zero.wipe m (start m₀ (gpr a .rdi) c + BitVec.ofNat 64 off) (l.of m₀ (gpr a .rdi))
    (∀ n ≤ 16, m'.readW (X86_64.slot a n) 64 = m.readW (X86_64.slot a n) 64) ∧ Stacked p code a m₀ w m' s.stack ∧
      t.Holds sh env.heap rest (env.Scratch a) m₀ (gpr a .rdi) m' ∧ env.Static p m' ∧ Extends a.dmem d := by
  obtain ⟨inside, trace⟩ := r.trace.wipe ready.owns h
  have slots (n : Nat) (hn : n ≤ 16) : Mem.readW (Rind.Zero.wipe m (start m₀ (gpr a .rdi) c + BitVec.ofNat 64 off)
      (l.of m₀ (gpr a .rdi))) (X86_64.slot a n) 64 = m.readW (X86_64.slot a n) 64 :=
    Mem.readW_congr fun i hi => ite_eq_right fun hit => (slot_apart ready hn hi).2 _ (inside _ hit)
  refine ⟨slots, r.stack.keep fun n _ hi => slots n (Nat.le_trans hi r.depth), trace, ?_, fun x hx => ext x (r.mapped x hx)⟩
  exact ready.static r.static fun x hx => ite_eq_right fun hit => ready.owns.in_clear (inside _ hit) (.inr hx)

/-- Storing zeros where a register points. -/
theorem Rel.clean (ready : Ready p env code a ra m₀ sh rest) (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩) {q : Reg64}
    (nq : q ≠ .rsp) {off n : Nat} {t : Sym} (h : s.clean sh (s.regs q) off n = some t) :
    Backed b.dmem (gpr b q + BitVec.ofNat 64 off) n ∧
      ∀ d, Bytes (Rind.Zero.wipe m (gpr b q + BitVec.ofNat 64 off) n) d → Extends b.dmem d → ∀ {loc pc'}, Loc.At p code loc pc' →
        Rel p env code a m₀ sh rest w (Rind.Zero.wipe m (gpr b q + BitVec.ofNat 64 off) n) { t with loc } ⟨{ b with dmem := d }, pc'⟩ := by
  simp only [Sym.clean, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq] at h
  obtain ⟨c, o, place, t, wipe, rfl⟩ := h
  rw [(r.regs q nq).place place, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨r.reach ready (Shape.wipe_reaches wipe), fun d bytes ext loc pc' at' => ?_⟩
  obtain ⟨_, stack, trace, static, mapped⟩ := r.wiped ready wipe ext
  exact { r with loc := at', bytes, stack, trace, static, mapped, regs := r.regs, rsp := r.rsp }

/-- Registers after a routine. -/
private theorem Back.regs (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩) {ra' : Int64} {z : MachineState} (back : Back b ra' z)
    {t : Trace} (q : Reg64) (hq : q ≠ .rsp) : ((s.called t).regs q).Holds p code a m₀ w (gpr z.data q) := by
  simp only [Sym.called]
  split
  · next keep => rw [back.saved q keep]; exact r.regs q hq
  · trivial

/-- The wipes. -/
theorem Rel.wipe (load : Loaded p env code) (ready : Ready p env code a ra m₀ sh rest)
    (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩) {avx : Bool} (loc : (Loc.leaf avx).At p code pc) {t : Sym}
    (h : s.wipe sh avx = some t) : t.stack = s.stack ∧
    Eventually (step1 p.toExecutable) (fun z => Back b (.ofBitVec (m.readW (gpr b .rsp) 64)) z ∧
      ∃ m', Core p env code a m₀ sh rest w m' t z.data ∧
        m'.readW (X86_64.slot a s.stack.length) 64 = m.readW (X86_64.slot a s.stack.length) 64) ⟨b, pc⟩ := by
  simp only [Sym.wipe, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, off, place, l, len, h⟩ := h
  split at h <;> try contradiction
  next tested =>
  simp only [Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨t, wipe, rfl⟩ := h
  have reach := Shape.wipe_reaches wipe
  have di := (r.regs .rdi (by decide)).place place
  have si := (r.regs .rsi (by decide)).len len (r.trace.small ready.owns reach)
  have hr : gpr b .rsp = X86_64.slot a s.stack.length := r.rsp
  have wipes : Wipes p pc := by
    cases avx with
    | false =>
      obtain ⟨pc', at', h⟩ := load.sse2
      rwa [show pc = pc' from Option.some.inj (loc.symm.trans at')]
    | true =>
      obtain ⟨pc', at', h⟩ := load.avx2
      obtain ⟨k, hk, bits⟩ := List.any_eq_true.mp (tested rfl)
      rw [beq_iff_eq] at bits
      rw [show pc = pc' from Option.some.inj (loc.symm.trans at')]
      exact h (r.honest (by rw [← bits, ← BitVec.and_assoc, r.has k hk]))
  refine ⟨rfl, eventually_weaken _ _ _ _ ?_ (wipes b _ m (r.called ready) (by rw [di, si]; exact r.reach ready reach)
    fun i hi => by
      rw [hr, di, si]
      exact fun hit => (slot_apart ready r.depth hi).2 _ ((r.trace.wipe ready.owns wipe).1 _ hit))⟩
  rintro z ⟨back, ext, bytes⟩
  rw [di, si] at bytes
  obtain ⟨slots, stack, trace, static, mapped⟩ := r.wiped ready wipe ext
  exact ⟨back, _, { r with
    regs := back.regs r, df := back.df.trans r.df, bytes, stack, trace, static, mapped, flags := nofun }, slots _ r.depth⟩

/-- `__rust_dealloc`. -/
theorem Rel.free (load : Loaded p env code) (ready : Ready p env code a ra m₀ sh rest)
    (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩) (loc : Loc.dealloc.At p code pc) {t : Sym} (h : s.free sh = some t) :
    t.stack = s.stack ∧ Eventually (step1 p.toExecutable) (fun z => Back b (.ofBitVec (m.readW (gpr b .rsp) 64)) z ∧
      ∃ m', Core p env code a m₀ sh rest w m' t z.data ∧
        m'.readW (X86_64.slot a s.stack.length) 64 = m.readW (X86_64.slot a s.stack.length) 64) ⟨b, pc⟩ := by
  simp only [Sym.free, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨c, off, place, l, len, align, num, h⟩ := h
  split at h <;> try contradiction
  next ok =>
  obtain ⟨rfl, even⟩ := ok
  simp only [Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨t, free, rfl⟩ := h
  obtain ⟨e, start, size, al, live, pos, ⟨d, has, eq⟩, zero, others, next⟩ := r.trace.free ready.owns free
  have low := ready.low
  simp only [Env.stack] at low
  have dep := r.depth
  have hr : gpr b .rsp = X86_64.slot a s.stack.length := r.rsp
  have nat := slot_nat ready dep
  have aligned := ready.aligned
  have spared {x : Addr} (h : env.heap.Spares rest x) := h.mono others
  have small : l.of m₀ (gpr a .rdi) < 2 ^ 64 := by
    rw [← size, eq]
    exact ready.owns.small d has
  have block : Backed b.dmem e.start e.size := by
    have := ready.blocks d has
    rw [← eq] at this
    exact this.mono r.mapped
  obtain ⟨pc', at', frees⟩ := load.dealloc
  rw [show pc = pc' from Option.some.inj (loc.symm.trans at')]
  refine ⟨rfl, eventually_weaken _ _ _ _ ?_ (frees b _ m _ e (r.called ready) ?_ (by rw [hr, nat]; omega)
    (fun x hx => r.mapped x (ready.heap x hx)) r.trace.live live block
    (((r.regs .rdi (by decide)).place place).trans ((BitVec.add_zero _).trans start.symm))
    (((r.regs .rsi (by decide)).len len small).trans size.symm) (((r.regs .rdx (by decide)).num num).trans al.symm)
    pos zero ?_)⟩
  · rintro z ⟨back, ext, m', bytes, live', same⟩
    rw [hr] at same
    have slots (n : Nat) (hn : n ≤ s.stack.length) : m'.readW (X86_64.slot a n) 64 = m.readW (X86_64.slot a n) 64 :=
      Mem.readW_congr fun i hi => same _ (slot_clear ready hn dep hi).2 (spared (slot_apart ready (by omega) hi).1)
    refine ⟨back, m', { r with
      regs := back.regs r, df := back.df.trans r.df, bytes
      mapped := fun x hx => ext x (r.mapped x hx)
      stack := r.stack.keep fun n _ hi => slots n hi
      trace := next _ live' fun x hx h => same x (fun c => hx (.inl (slot_callee ready dep c))) h
      static := ready.static r.static fun x hx => same x (fun c => ready.uncached hx (slot_callee ready dep c))
        (spared (ready.owns.spared x (.inr (.inr hx))))
      flags := nofun }, slots _ (Nat.le_refl _)⟩
  · rw [hr]
    exact (slot_room ready dep).mono r.mapped
  · rw [hr]
    rintro x (h | h)
    · exact spared (ready.owns.spared x (.inr (.inl (slot_callee ready dep h))))
    · have := (slot_apart ready dep h).1
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
      exact spared this

/-- A GOT entry. -/
theorem Rel.got (ready : Ready p env code a ra m₀ sh rest) (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩) {f : Fun} (hf : f ∈ code)
    {i : Nat} {op : Op} (is : f.body[i]? = some op) {name : String} (reads : op.symbol = some name) :
    ∃ q pc', At p (X86_64.got name) q ∧ At p name pc' ∧ Backed b.dmem q.toBitVec 8 ∧ m.readW q.toBitVec 64 = pc'.toBitVec := by
  obtain ⟨q, pc', at', there, mapped, apart, slot⟩ := ready.got f hf op (List.mem_of_getElem? is) name reads
  exact ⟨q, pc', at', there, mapped.mono r.mapped,
    (Mem.readW_congr fun i hi => r.outside (apart i hi)).trans slot⟩

/-- Where a path is in the program after its directive. -/
private theorem fetch {f : Fun} {i : Nat} (h : (Loc.fn f i).At p code pc) {op : Op} (is : f.body[i]? = some op) :
    ∃ k, pc = addr p k ∧ p[k]? = some (op.directive f.name) ∧ (Loc.fn f (i + 1)).At p code (addr p (k + 1)) := by
  obtain ⟨hf, k, at', rfl⟩ := h
  exact ⟨_, rfl, at'.body i _ (by simp only [Fun.program, List.getElem?_map, is, Option.map_some]), hf, k, at', rfl⟩

/-- Where a symbol's address leads. -/
private theorem enter (load : Loaded p env code) {f : Fun} {i : Nat} (h : (Loc.fn f i).At p code pc) {name : String}
    {loc : Loc} (to : goto code f (.sym name) = some loc) {pc' : Int64} (at' : At p name pc') : loc.At p code pc' := by
  obtain ⟨hf, k, placed, _⟩ := h
  obtain ⟨q, there, ok⟩ := goto_at load hf placed to
  rwa [Option.some.inj (at'.symm.trans there)]

/-- A branch on the last test. -/
private theorem forked (load : Loaded p env code) (r : Rel p env code a m₀ sh rest w m s ⟨b, pc⟩) {f : Fun} (hf : f ∈ code)
    {k₀ : Nat} (at₀ : Placed p f k₀) {i : Nat} {t : Target} {z : Bool} {k : Nat}
    (hd : p[k]? = some ((if z then Op.je t else Op.jne t).directive f.name)) (next : (Loc.fn f (i + 1)).At p code (addr p (k + 1)))
    {nx : Next Sym}
    (e : (do
      let test ← s.flags
      let loc ← goto code f t
      return Next.go ((s.fork test).map fun (z', t) => { t with loc := if z' = z then loc else .fn f (i + 1) })) = some nx) :
    Eventually (step1 p.toExecutable) (nx.Covers (Describes p env code a m₀ sh rest) (Ends env a ra m₀ sh rest)) ⟨b, addr p k⟩ := by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨u, flag, loc', to, rfl⟩ := e
  obtain ⟨q, at', there⟩ := goto_at load hf at₀ to
  obtain ⟨s', mem, l⟩ := r.fork flag
  refine run_jcc hd at' ⟨_, List.mem_map_of_mem mem, w, m, l.move ?_⟩
  dsimp only
  split <;> assumption

theorem sound (load : Loaded p env code) (ready : Ready p env code a ra m₀ sh rest) :
    Sound (step1 p.toExecutable) (step code sh) (Describes p env code a m₀ sh rest) (Ends env a ra m₀ sh rest) := by
  rintro s ⟨b, pc⟩ nx ⟨w, m, r⟩ e
  have low := ready.low
  have hr : gpr b .rsp = slot a s.stack.length := r.rsp
  -- A routine that ran whole returns.
  have returns {t : Sym} (same : t.stack = s.stack) (back : t.back sh = some nx) (z : MachineState) :
      Back b (.ofBitVec (m.readW (gpr b .rsp) 64)) z ∧ (∃ m', Core p env code a m₀ sh rest w m' t z.data ∧
        m'.readW (slot a s.stack.length) 64 = m.readW (slot a s.stack.length) 64) →
      nx.Covers (Describes p env code a m₀ sh rest) (Ends env a ra m₀ sh rest) z := by
    rintro ⟨ret, m', core, top⟩
    refine core.back ready (by rw [ret.rsp, hr, same]) ?_ back
    rw [same, top, ret.pc, Int64.toBitVec_ofBitVec, hr]
  unfold step at e
  split at e
  · -- a wipe
    next avx loc =>
    obtain ⟨t, h, back⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨same, run⟩ := r.wipe load ready (loc ▸ r.loc) h
    exact eventually_weaken _ _ _ _ (returns same back) run
  · -- a free
    next loc =>
    obtain ⟨t, h, back⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨same, run⟩ := r.free load ready (loc ▸ r.loc) h
    exact eventually_weaken _ _ _ _ (returns same back) run
  next f i loc =>
  dsimp only at e
  split at e <;> try contradiction
  next op is =>
  have here := r.loc
  rw [loc] at here
  have hf := here.1
  obtain ⟨k₀, at₀, _⟩ := here.2
  obtain ⟨k, rfl, hd, next⟩ := fetch here is
  split at e
  · -- label
    cases e
    exact run_label hd ⟨_, .head _, _, _, r.move next⟩
  · -- load
    split at e <;> cases e
    next name ok =>
    subst ok
    obtain ⟨q, at', mapped, cached, _⟩ := ready.features
    refine run_load hd at' r.bytes (mapped.mono r.mapped)
      ⟨m.readW q.toBitVec 32, m, ?_⟩
    refine Rel.set (s := s.renew) (pc := addr p k) (r.renew (r.static q at')) next (by decide) ?_
    simp only [Val.Holds]
    exact BitVec.setWidth_setWidth_of_le _ (by decide)
  · -- imm
    split at e <;> cases e
    next ne => exact run_imm hd ⟨_, .head _, _, _, r.set next ne rfl⟩
  · -- mov
    split at e <;> cases e
    next ne =>
    rw [not_or] at ne
    exact run_mov hd ⟨_, .head _, _, _, r.set next ne.1 (r.regs _ ne.2)⟩
  · -- get
    split at e <;> try contradiction
    next v held =>
    split at e <;> cases e
    next ne =>
    rw [not_or] at ne
    obtain ⟨mapped, holds⟩ := r.quad ready ne.2 held
    exact run_get hd r.bytes mapped ⟨_, .head _, _, _, r.set next ne.1 holds⟩
  · -- clear
    split at e <;> try contradiction
    next ne =>
    obtain ⟨t, h, e⟩ := Option.bind_eq_some_iff.mp e
    cases e
    obtain ⟨mapped, after⟩ := r.clean ready ne h
    exact run_clear hd r.bytes mapped fun d bytes ext => ⟨_, .head _, _, _, after d bytes ext next⟩
  · -- clear32
    split at e <;> try contradiction
    next ne =>
    obtain ⟨t, h, e⟩ := Option.bind_eq_some_iff.mp e
    cases e
    obtain ⟨mapped, after⟩ := r.clean ready ne h
    exact run_clear32 hd r.bytes mapped fun d bytes ext => ⟨_, .head _, _, _, after d bytes ext next⟩
  · -- test
    have v := r.regs .rax (by decide)
    split at e
    all_goals first
      | contradiction
      | next v' =>
        cases e
        refine run_test hd fun st hz => ⟨_, .head _, _, _, r.flag next ?_⟩
        rintro _ ⟨⟩
        rw [hz]
        rw [v'] at v
        simp only [Val.Holds] at v
        rw [v]
        simp [Test.Is, Cond.Is]
  · -- testq
    split at e <;> try contradiction
    next c held =>
    split at e <;> cases e
    next ne =>
    refine run_testq hd fun st hz => ⟨_, .head _, _, _, r.flag next ?_⟩
    rintro _ ⟨⟩
    rw [hz]
    exact (r.regs _ ne).zero held
  · -- mask
    split at e <;> cases e
    next v =>
    have v := r.regs .rax (by decide)
    refine run_mask hd fun st hz => ⟨_, .head _, _, _, r.flag next ?_⟩
    rintro _ ⟨⟩
    rw [hz]
    simp_all [Val.Holds, Test.Is]
  · -- not
    split at e <;> cases e
    next v =>
    have v := r.regs .rax (by decide)
    refine run_not hd ⟨_, .head _, _, _, r.set next (by decide) ?_⟩
    simp_all [Val.Holds]
  · -- push
    split at e <;> cases e
    next q ok =>
    rw [not_or, Nat.not_le] at ok
    exact run_push hd r.bytes (r.pushes ready ok.2) fun d bytes ext =>
      ⟨_, .head _, w, _, r.push ready ok.2 (r.regs _ ok.1) bytes ext next⟩
  · -- pop
    split at e <;> try contradiction
    split at e <;> cases e
    next v stack is' ne =>
    obtain ⟨holds, r'⟩ := r.drop is'
    exact run_pop hd r.bytes (r.called ready).top ⟨_, .head _, w, m,
      Rel.set (s := { s with stack }) (pc := addr p k) r' next ne holds⟩
  · -- free
    split at e <;> cases e
    next v stack is' =>
    exact run_free hd fun st => ⟨_, .head _, w, m, (r.drop is').2.flag next nofun⟩
  · -- add
    split at e <;> try contradiction
    split at e <;> cases e
    next q n c off place ne =>
    refine run_add hd fun st => ⟨_, .head _, w, m, ?_⟩
    refine Rel.set (s := { s with flags := none }) (pc := addr p k) (b := { b with status := st })
      (r.flag (t := none) r.loc nofun) next ne ?_
    simp only [Val.Holds]
    rw [(r.regs _ ne).place place, BitVec.add_assoc, ← BitVec.ofNat_add]
  · -- shl
    split at e <;> try contradiction
    next q c held =>
    split at e <;> cases e
    next ne =>
    refine run_shl hd fun st => ⟨_, .head _, w, m, ?_⟩
    refine Rel.set (s := { s with flags := none }) (pc := addr p k) (b := { b with status := st })
      (r.flag (t := none) r.loc nofun) next ne ?_
    have v := r.regs _ ne
    rw [held] at v
    exact congrArg (fun y : BitVec 64 => y <<< 10) ((show gpr b _ = _ from v).trans (BitVec.add_zero _))
  · -- je
    exact forked load r hf at₀ (z := true) hd next e
  · -- jne
    exact forked load r hf at₀ (z := false) hd next e
  · -- jmp
    obtain ⟨loc', to, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    obtain ⟨q, at', there⟩ := goto_at load hf at₀ to
    exact run_jmp hd at' ⟨_, .head _, _, _, r.move there⟩
  · -- jmpGot
    obtain ⟨loc', to, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    obtain ⟨q, pc', at', there, mapped, slot⟩ := r.got ready hf is rfl
    exact run_jmpGot hd at' r.bytes mapped slot ⟨_, .head _, _, _, r.move (enter load here to there)⟩
  · -- jmpReg
    split at e <;> try contradiction
    split at e <;> try contradiction
    next q name held ne =>
    obtain ⟨loc', to, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    have v := r.regs _ ne
    rw [held] at v
    obtain ⟨pc', there, v⟩ := v
    exact run_jmpReg hd v ⟨_, .head _, _, _, r.move (enter load here to there)⟩
  · -- call
    split at e
    rotate_left
    · next name other =>
      split at e <;> try contradiction
      next dep =>
      rw [Nat.not_le] at dep
      obtain ⟨loc', to, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      obtain ⟨pc', at', there⟩ := goto_at load hf at₀ to
      exact run_call hd at' r.bytes (r.pushes ready dep) fun d bytes ext =>
        .done _ ⟨_, .head _, w, _, r.push ready dep (v := .link f (i + 1)) ⟨_, next, rfl⟩ bytes ext there⟩
    next name is' =>
    subst is'
    split at e <;> cases e
    next ok =>
    obtain ⟨odd, dep⟩ := ok
    obtain ⟨q, at', contract⟩ := load.detect
    obtain ⟨old, apart⟩ := r.pushed ready dep (x := (addr p (k + 1)).toBitVec)
    have top : gpr b .rsp - 8 = slot a (s.stack.length + 1) := by rw [hr, slot_succ]
    refine run_call hd at' r.bytes (r.pushes ready dep) fun d bytes ext => ?_
    let t : MachineData := { b with regs := b.regs.set64 .rsp (gpr b .rsp - 8), dmem := d }
    have sp : gpr t .rsp = slot a (s.stack.length + 1) := by
      simp only [t, gpr, gpr_set, ↓reduceIte]
      exact top
    have nat := slot_nat ready (n := s.stack.length + 1) (by omega)
    have align := ready.aligned
    have run := contract t (addr p (k + 1)) (m.writeW (gpr b .rsp - 8) (addr p (k + 1)).toBitVec)
      ⟨bytes, sp ▸ (r.slot ready (n := s.stack.length + 1) (by omega)).mono ext, by rw [sp, top, Mem.readW_writeW_self64]⟩ ?_
      (by rw [sp, nat]; simp only [Env.stack] at low; omega)
      (fun x hx => ext x (r.mapped x (ready.cache x hx)))
      (ready.static r.static fun x hx => apart x (ready.uncached hx))
    · refine eventually_weaken _ _ _ _ ?_ run
      rintro z ⟨back, grown, honest, m', bytes', static, kept⟩
      rw [sp] at kept
      have r' := r.renew honest
      refine ⟨_, .head _, (gpr z.data .rax).setWidth 32, m', ?_⟩
      exact {
        loc := by rw [back.pc]; exact next
        regs := fun q' hq => by
          simp only [Sym.set]
          split
          · next e => subst e; rfl
          split
          · next keep =>
            have same : gpr z.data q' = gpr b q' :=
              (back.saved q' keep).trans (by simp only [t, gpr, gpr_set, hq, ↓reduceIte])
            rw [same]
            exact r'.regs q' hq
          · trivial
        rsp := by rw [back.rsp, sp, slot_pred]; exact r'.rsp ▸ hr.symm
        depth := r'.depth
        df := back.df.trans r.df
        bytes := bytes'
        mapped := fun x hx => grown x (ext x (r.mapped x hx))
        stack := by
          refine (Stacked.forget old).keep fun n lo hi => Mem.readW_congr fun i hi' => ?_
          have hi : n ≤ s.stack.length := by simpa only [Sym.renew, List.length_map] using hi
          have c := slot_clear ready (n := n) (k := s.stack.length + 1) (by omega) (by omega) hi'
          exact kept _ c.1 c.2
        trace := r.trace.write ready.owns fun x hx =>
          (kept x (fun c => hx (.inr c)) fun c => hx (.inl (slot_callee ready (by omega) c))).trans
            (apart x fun c => hx (.inl c))
        static
        flags := nofun
        has := nofun
        honest }
    · rw [sp]
      exact ((slot_room ready (n := s.stack.length + 1) (by omega)).mono r.mapped).mono ext
  · -- callGot
    split at e <;> try contradiction
    next dep =>
    rw [Nat.not_le] at dep
    obtain ⟨loc', to, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    obtain ⟨q, pc', at', there, mapped, slot⟩ := r.got ready hf is rfl
    exact run_callGot hd at' r.bytes mapped slot (r.pushes ready dep) fun d bytes ext =>
      ⟨_, .head _, w, _, r.push ready dep (v := .link f (i + 1)) ⟨_, next, rfl⟩ bytes ext (enter load here to there)⟩
  · -- callReg
    split at e <;> try contradiction
    split at e <;> try contradiction
    next q name held ne =>
    split at e <;> try contradiction
    next dep =>
    rw [Nat.not_le] at dep
    obtain ⟨loc', to, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    have v := r.regs _ ne
    rw [held] at v
    obtain ⟨pc', there, v⟩ := v
    exact run_callReg hd v r.bytes (r.pushes ready dep) fun d bytes ext =>
      ⟨_, .head _, w, _, r.push ready dep (v := .link f (i + 1)) ⟨_, next, rfl⟩ bytes ext (enter load here to there)⟩
  · -- loadGot
    split at e <;> cases e
    next ne =>
    obtain ⟨q, pc', at', there, mapped, slot⟩ := r.got ready hf is rfl
    exact run_loadGot hd at' r.bytes mapped ⟨_, .head _, _, _, r.set next ne (v := .sym _) ⟨pc', there, slot⟩⟩
  · -- zero
    cases e
    refine run_zero hd fun st => ⟨_, .head _, w, m, ?_⟩
    exact Rel.set (s := { s with flags := none }) (pc := addr p k) (b := { b with status := st })
      (r.flag (t := none) r.loc nofun) next (by decide) rfl
  · -- cmp
    split at e <;> try contradiction
    next q n k' _ off z held =>
    split at e <;> cases e
    next ne =>
    obtain ⟨mapped, byte⟩ := r.byte ready ne held
    refine run_cmp hd r.bytes mapped fun st hz => ⟨_, .head _, _, _, r.flag next ?_⟩
    rintro _ ⟨⟩
    rw [hz, byte]
    cases z
    · exact (Fact.on_byte ..).trans (beq_true _)
    · rfl
  · -- tag
    split at e <;> try contradiction
    next held =>
    cases e
    obtain ⟨mapped, byte⟩ := r.byte ready (by decide) held
    refine run_tag hd r.bytes mapped ⟨_, .head _, _, _, r.set next (by decide) ?_⟩
    rw [byte]
    rfl
  · contradiction
  · -- lea
    split at e <;> try contradiction
    split at e <;> cases e
    next c off place ne =>
    rw [not_or] at ne
    refine run_lea hd ⟨_, .head _, _, _, r.set next ne.1 ?_⟩
    simp only [Val.Holds]
    rw [(r.regs _ ne.2).place place, BitVec.add_assoc, ← BitVec.ofNat_add]
  · -- cmove
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨u, flag, rfl⟩ := e
    obtain ⟨s', mem, l⟩ := r.fork flag
    refine run_cmove hd ⟨_, List.mem_map_of_mem mem, w, m, l.set next (by decide) ?_⟩
    cases b.status.zf
    · exact r.regs .rax (by decide)
    · exact r.regs .rcx (by decide)
  · -- ret
    have called := r.called ready
    refine run_ret hd called.bytes called.top called.ra (Core.back ready (s := s) (m := m) (w := w) ?_ ?_ ?_ e)
    · exact { r with regs := fun q' hq => by simpa only [gpr, gpr_set, hq, ↓reduceIte] using r.regs q' hq }
    · simp only [gpr, gpr_set, ↓reduceIte]
      rw [show b.regs.get64 .rsp = _ from hr]
    · rw [Int64.toBitVec_ofBitVec, hr]

/-- A function's entry is where its first path starts. -/
theorem Ready.start (load : Loaded p env code) (ready : Ready p env code a ra m₀ sh rest) {f : Fun} (hf : f ∈ code)
    (at' : At p f.name pc) : Describes p env code a m₀ sh rest { loc := .fn f 0 } ⟨a, pc⟩ := by
  obtain ⟨k, holds⟩ := load.funs f hf
  have start : pc = addr p (k + 0) := Option.some.inj (at'.symm.trans holds.symbol)
  obtain ⟨q, there, _, _, honest⟩ := ready.features
  exact ⟨0, m₀, {
    loc := ⟨hf, k, holds, start⟩, regs := fun _ _ => rfl, rsp := by simp [slot], depth := by simp, df := rfl
    bytes := ready.bytes, mapped := fun _ h => h, stack := trivial, trace := .entry ready.owns
    static := fun q' h => Option.some.inj (there.symm.trans h) ▸ honest
    flags := nofun, has := nofun
    honest := fun h => absurd h (by decide) }⟩

/-- What a drop with this certificate leaves at `z`, called at `a` on the value
that `rdi` points to: it returned to its caller as the ABI says, no block the
value owned is still live, and all memory but those blocks, the drop's scratch
and the allocator's own is unchanged but for the value's first `g.zeroed`
bytes, which are zero. -/
structure Dropped (env : Env) (a : MachineData) (ra : Int64) (m : VG.Mem) (sh : Shape) (rest : Cell → Prop) (g : Glue)
    (z : MachineState) : Prop where
  back : Back a ra z
  freed : ∃ m', Bytes m' z.data.dmem ∧ env.heap.live m' rest
  mem : ∀ x v, a.dmem[x]? = some v → ¬ env.Scratch a x → env.heap.Spares rest x →
    (∀ b, sh.Has m (gpr a .rdi) b → ¬ (b.cell m (gpr a .rdi)).Has x) →
    z.data.dmem[x]? = some (if (x - gpr a .rdi).toNat < g.zeroed then 0 else v)

/-- From its entry in a program that holds it, a function whose paths are its
certificate's drops its value. -/
theorem wipes (load : Loaded p env code) {f : Fun} (hf : f ∈ code) {fuel : Nat} {g : Glue} (cert : g.ok)
    (boxed : g.boxed = true) (size : sh.size = g.size)
    (found : (explore (step code sh) fuel { loc := .fn f 0 }).any g.found = true)
    (ready : Ready p env code a ra m₀ sh rest) (at' : At p f.name pc) :
    Eventually (step1 p.toExecutable) (Dropped env a ra m₀ sh rest g) ⟨a, pc⟩ := by
  refine eventually_weaken _ _ _ _ ?_ ((sound load ready).wipes found (ready.start load hf at'))
  rintro z ⟨e, mem, ends⟩
  obtain ⟨m, bytes, trace⟩ := ends.mem
  obtain ⟨freed, same⟩ := trace.covered ends.done (size ▸ Glue.covers cert boxed mem)
  refine ⟨ends.back, ⟨m, bytes, freed⟩, fun x v hv out spared other => ?_⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (Std.ExtHashMap.isSome_getElem?_iff_mem.mpr
    (ends.mapped x (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hv]; rfl))))
  rw [hu]
  refine congrArg some (UInt8.toBitVec_inj.mp ?_)
  rw [bytes x u hu, same x out spared other]
  simp only [Rind.Zero.wipe]
  split
  · rfl
  · exact (ready.bytes x v hv).symm

/-- From its entry in a program that holds it, an accessor whose paths find
the variant `v` returns to its caller with the address of `v`'s payload if the
value is of that variant, or null if not, and every byte outside its scratch
unchanged. -/
theorem finds_at (load : Loaded p env code) {e : Enum} {v : Variant} (ready : Ready p env code a ra m₀ ⟨e.size, []⟩ rest)
    {f : Fun} (hf : f ∈ code) {fuel : Nat}
    (found : (explore (step code ⟨e.size, []⟩) fuel { loc := .fn f 0 }).any (v.found e) = true) (at' : At p f.name pc) :
    Eventually (step1 p.toExecutable) (fun z => Back a ra z ∧ gpr z.data .rax = v.payload e m₀ (gpr a .rdi) ∧
      ∀ x u, a.dmem[x]? = some u → ¬ env.Scratch a x → env.heap.Spares rest x → z.data.dmem[x]? = some u) ⟨a, pc⟩ := by
  refine eventually_weaken _ _ _ _ ?_ ((sound load ready).finds found (ready.start load hf at'))
  rintro z ⟨all, ok, d, mem, ends⟩
  obtain ⟨m, bytes, trace⟩ := ends.mem
  obtain ⟨none, is⟩ := Variant.found_payload ok mem trace.facts ends.ret
  refine ⟨ends.back, is, fun x u hu out spared => ?_⟩
  obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp (Std.ExtHashMap.isSome_getElem?_iff_mem.mpr
    (ends.mapped x (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hu]; rfl))))
  have same := trace.mem x out (spared.mono fun _ => .inl)
  rw [none] at same
  rw [hu', UInt8.toBitVec_inj.mp ((bytes x u' hu').trans (same.trans (ready.bytes x u hu).symm))]

end Rind.Drop.X86_64
