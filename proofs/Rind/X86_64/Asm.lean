module
public import Rind.X86_64.AsmLayout
public import Rind.Asm
public import RindIsa.X86_64
public import Rind.Word64
public import Std.Tactic.BVDecide
@[expose] public section

open VG VG.X86_64

/-!
# Running rind's x86_64 programs symbolically

What the proofs of aws-lc's routines on rind's extension of VG's x86_64
model (`RindIsa/X86_64.lean`) share: `simp` runs a block one instruction at
a time (`execAcc_cons`), keeping each state a term of folded updates
(`setReg`, `arithFlags`, `setMem`, `execMul`) whose projections it reads
through the lemmas below, and the products, carries, and addresses in forms
`omega` and `bv_omega` take.
-/

namespace rind.x86_64.asm

export rind.word64 (mulHi mulLo carry decide_carry decide_carry' mul_toNat mul_le ofBool_toNat
  addc_toNat mac acc mac_toNat acc_toNat)

open Lean Elab Tactic in
/-- Runs `t` without error recovery, so that a discharger's failure stays a
failure rather than an error logged against an admitted goal, as the last
alternative of a `first` otherwise is. -/
elab "no_recover " t:tactic : tactic => withoutRecover (evalTactic t)

abbrev Ins := Rind.X86_64.Instr

/-! ## Blocks, one instruction at a time -/

/-- The rest of a block, `is`, run from `o`, its trace appended to `acc`.
`execAcc_congr` keeps `simp` from running the rest of the block before the
instruction in front of it has run. -/
def execAcc (o : Option S) (acc : List Leak) (is : List Ins) : Option (S × List Leak) :=
  o.bind fun s => (execBlock I is s).map fun p => (p.1, acc ++ p.2)

@[congr] theorem execAcc_congr {o o' : Option S} {acc acc' : List Leak} (h : o = o') (h' : acc = acc')
    (is : List Ins) : execAcc o acc is = execAcc o' acc' is := h ▸ h' ▸ rfl

theorem execBlock_acc {is : List Ins} {s : S} : execBlock I is s = execAcc (some s) [] is := by
  simp only [execAcc, Option.bind_some, List.nil_append]
  cases execBlock I is s <;> rfl

theorem execAcc_cons {i : Ins} {is : List Ins} {s : S} {acc : List Leak} :
    execAcc (some s) acc (i :: is) =
      execAcc (Rind.X86_64.exec i s) (acc ++ (Rind.X86_64.addrs i s).map .addr) is := by
  simp only [execAcc, Option.bind_some]
  show ((execBlock I (i :: is) s).map _) = _
  simp only [execBlock]
  cases Rind.X86_64.exec i s with
  | none => rfl
  | some s₁ =>
    simp only [Option.bind_some, Option.map_map]
    cases execBlock I is s₁ <;> simp [I, List.append_assoc]

theorem execAcc_nil {s : S} {acc : List Leak} : execAcc (some s) acc [] = some (s, acc) := by
  simp [execAcc, execBlock]

export rind.asm (execBlock_append exec_det read_congr write_other add_sub_left)

theorem ex_of_eq {α : Type} {o : Option (α × List Leak)} {x : α} {t t' : List Leak} {P : α → Prop}
    (h : o = some (x, t)) (ht : t = t') (hp : P x) : ∃ s', o = some (s', t') ∧ P s' :=
  ⟨x, ht ▸ h, hp⟩

/-- The block completes without fault, with some address trace. -/
def Runs (l : List Ins) (s u : S) : Prop := ∃ t, execBlock I l s = some (u, t)

theorem Runs.append {a b : List Ins} {s u w : S} (ha : Runs a s u) (hb : Runs b u w) :
    Runs (a ++ b) s w := by
  obtain ⟨t, h⟩ := ha
  obtain ⟨t', h'⟩ := hb
  exact ⟨t ++ t', by rw [execBlock_append, h]; simp [h']⟩

theorem runs_of_eq {l : List Ins} {s u : S} {t : List Leak} {P : S → Prop}
    (h : execBlock I l s = some (u, t)) (hp : P u) : ∃ u, Runs l s u ∧ P u :=
  ⟨u, ⟨t, h⟩, hp⟩

/-! ## Folded state updates -/

/-- The state with memory `m`. -/
def setMem (s : VG.X86_64.State) (m : Mem) : VG.X86_64.State := { s with mem := m }

section
variable (s : VG.X86_64.State)
@[simp] theorem gpr_setReg (d : Reg) (v : BitVec 64) (r : Reg) :
    (s.setReg d v).gpr r = if r = d then v else s.gpr r := rfl
@[simp] theorem mem_setReg (d : Reg) (v : BitVec 64) : (s.setReg d v).mem = s.mem := rfl
@[simp] theorem rd_setReg (d : Reg) (v : BitVec 64) : (s.setReg d v).rd = s.rd := rfl
@[simp] theorem wr_setReg (d : Reg) (v : BitVec 64) : (s.setReg d v).wr = s.wr := rfl
@[simp] theorem cf_setReg (d : Reg) (v : BitVec 64) : (s.setReg d v).cf = s.cf := rfl
@[simp] theorem zf_setReg (d : Reg) (v : BitVec 64) : (s.setReg d v).zf = s.zf := rfl
@[simp] theorem xmm_setReg (d : Reg) (v : BitVec 64) : (s.setReg d v).xmm = s.xmm := rfl
@[simp] theorem others_setReg (d : Reg) (v : BitVec 64) : others (s.setReg d v) = others s := rfl
@[simp] theorem gpr_setFlags (a b c d : Option Bool) : (s.setFlags a b c d).gpr = s.gpr := rfl
@[simp] theorem mem_setFlags (a b c d : Option Bool) : (s.setFlags a b c d).mem = s.mem := rfl
@[simp] theorem rd_setFlags (a b c d : Option Bool) : (s.setFlags a b c d).rd = s.rd := rfl
@[simp] theorem wr_setFlags (a b c d : Option Bool) : (s.setFlags a b c d).wr = s.wr := rfl
@[simp] theorem cf_setFlags (a b c d : Option Bool) : (s.setFlags a b c d).cf = a := rfl
@[simp] theorem zf_setFlags (a b c d : Option Bool) : (s.setFlags a b c d).zf = c := rfl
@[simp] theorem xmm_setFlags (a b c d : Option Bool) : (s.setFlags a b c d).xmm = s.xmm := rfl
@[simp] theorem others_setFlags (a b c d : Option Bool) : others (s.setFlags a b c d) = others s := rfl
@[simp] theorem gpr_arithFlags {w : Nat} (x : BitVec w) (c o : Bool) : (arithFlags s x c o).gpr = s.gpr := rfl
@[simp] theorem mem_arithFlags {w : Nat} (x : BitVec w) (c o : Bool) : (arithFlags s x c o).mem = s.mem := rfl
@[simp] theorem rd_arithFlags {w : Nat} (x : BitVec w) (c o : Bool) : (arithFlags s x c o).rd = s.rd := rfl
@[simp] theorem wr_arithFlags {w : Nat} (x : BitVec w) (c o : Bool) : (arithFlags s x c o).wr = s.wr := rfl
@[simp] theorem cf_arithFlags {w : Nat} (x : BitVec w) (c o : Bool) : (arithFlags s x c o).cf = some c := rfl
@[simp] theorem zf_arithFlags {w : Nat} (x : BitVec w) (c o : Bool) :
    (arithFlags s x c o).zf = some (x == 0) := rfl
@[simp] theorem xmm_arithFlags {w : Nat} (x : BitVec w) (c o : Bool) : (arithFlags s x c o).xmm = s.xmm := rfl
@[simp] theorem others_arithFlags {w : Nat} (x : BitVec w) (c o : Bool) :
    others (arithFlags s x c o) = others s := rfl
@[simp] theorem gpr_setMem (m : Mem) : (setMem s m).gpr = s.gpr := rfl
@[simp] theorem mem_setMem (m : Mem) : (setMem s m).mem = m := rfl
@[simp] theorem rd_setMem (m : Mem) : (setMem s m).rd = s.rd := rfl
@[simp] theorem wr_setMem (m : Mem) : (setMem s m).wr = s.wr := rfl
@[simp] theorem cf_setMem (m : Mem) : (setMem s m).cf = s.cf := rfl
@[simp] theorem zf_setMem (m : Mem) : (setMem s m).zf = s.zf := rfl
@[simp] theorem xmm_setMem (m : Mem) : (setMem s m).xmm = s.xmm := rfl
@[simp] theorem others_setMem (m : Mem) : others (setMem s m) = others s := rfl

@[simp] theorem gpr_execImul (d r r' : Reg) : (execImul d r s).gpr r' =
    if r' = d then s.gpr d * s.gpr r else s.gpr r' := by
  simp only [execImul, VG.X86_64.State.setReg, VG.X86_64.State.setFlags]
  split_ifs
  · rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  · rfl
@[simp] theorem mem_execImul (d r : Reg) : (execImul d r s).mem = s.mem := rfl
@[simp] theorem rd_execImul (d r : Reg) : (execImul d r s).rd = s.rd := rfl
@[simp] theorem wr_execImul (d r : Reg) : (execImul d r s).wr = s.wr := rfl
@[simp] theorem xmm_execImul (d r : Reg) : (execImul d r s).xmm = s.xmm := rfl
@[simp] theorem others_execImul (d r : Reg) : others (execImul d r s) = others s := rfl

variable (r : Reg)
@[simp] theorem gpr_execMul (r' : Reg) : (execMul r s).gpr r' =
    if r' = .rdx then mulHi (s.gpr .rax) (s.gpr r) else if r' = .rax then mulLo (s.gpr .rax) (s.gpr r)
    else s.gpr r' := by
  simp only [execMul, mulHi, mulLo, VG.X86_64.State.setReg]; split_ifs <;> simp_all
@[simp] theorem mem_execMul : (execMul r s).mem = s.mem := rfl
@[simp] theorem rd_execMul : (execMul r s).rd = s.rd := rfl
@[simp] theorem wr_execMul : (execMul r s).wr = s.wr := rfl
@[simp] theorem xmm_execMul : (execMul r s).xmm = s.xmm := rfl
@[simp] theorem others_execMul : others (execMul r s) = others s := rfl
@[simp] theorem cf_execMul : (execMul r s).cf = some (mulHi (s.gpr .rax) (s.gpr r) != 0) := rfl

theorem load64_of {a : Addr} (h : InRegions (s.rd ++ s.wr) a 8) : s.load64 a = some (s.mem.readW a 64) := by
  simp [State.load64, h]
theorem store64_of {a : Addr} {v : BitVec 64} (h : InRegions s.wr a 8) :
    s.store64 a v = some (setMem s (s.mem.writeW a v)) := by
  simp [State.store64, h, setMem]
theorem load32_of {a : Addr} (h : InRegions (s.rd ++ s.wr) a 4) : s.load32 a = some (s.mem.readW a 32) := by
  simp [State.load32, h]
theorem store32_of {a : Addr} {v : BitVec 32} (h : InRegions s.wr a 4) :
    s.store32 a v = some (setMem s (s.mem.writeW a v)) := by
  simp [State.store32, h, setMem]

/-- Read a different register through a write, for a proof whose registers vary by round. The
possible rotations are checked by reduction, independently of the data. -/
theorem different (d e : Reg) (v : BitVec 64) (h : e ≠ d) : (s.setReg d v).gpr e = s.gpr e := by simp [h]
theorem written (d : Reg) (v : BitVec 64) : (s.setReg d v).gpr d = v := by simp
end

theorem low_extend (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by simp

@[simp] theorem signExtend_zero : (0#32).signExtend 64 = 0 := by decide

theorem signExtend_zero' : (0 : BitVec 32).signExtend 64 = 0 := by decide

theorem ofNat_zero : BitVec.ofNat 64 0 = 0 := rfl

theorem add_zero' (x : BitVec 64) : x + 0 = x := BitVec.add_zero x

theorem zero_add' (x : BitVec 64) : 0 + x = x := BitVec.zero_add x

/-! ## Memory -/

/-- The quadwords at `a` and `b` do not overlap. -/
def Apart (a b : Addr) : Prop := 8 ≤ (b - a).toNat ∧ 8 ≤ (a - b).toNat

theorem readW_writeW_sep (m : Mem) (a b : Addr) (v : BitVec 64) (h : Apart a b) :
    (m.writeW a v).readW b 64 = m.readW b 64 := by
  simp only [Mem.readW, Mem.writeW, Nat.reduceDiv, Nat.reduceMul]
  congr 1
  apply read_congr
  intro k hk
  apply write_other
  obtain ⟨h1, h2⟩ := h
  have : (b + BitVec.ofNat 64 k - a).toNat = (b - a).toNat + k := by
    have : (BitVec.ofNat 64 k).toNat = k := by simp; omega
    bv_omega
  omega

theorem readW_writeW_self (m : Mem) (a : Addr) (v : BitVec 64) : (m.writeW a v).readW a 64 = v := by
  simp only [Mem.readW, Mem.writeW, Mem.read, Mem.write, BitVec.add_assoc, BitVec.reduceAdd, add_sub_left,
    BitVec.sub_self, BitVec.toNat_ofNat, Nat.reduceDiv, Nat.reduceMul]
  simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
  bv_decide

theorem readW_writeW_eq (m : Mem) (a b : Addr) (v : BitVec 64) (h : a = b) :
    (m.writeW a v).readW b 64 = v := h ▸ readW_writeW_self m a v

theorem readW_writeW_disj (m : Mem) (a b : Addr) {w : Nat} (v : BitVec w) (w' : Nat)
    (h : w / 8 ≤ (b - a).toNat ∧ w' / 8 ≤ (a - b).toNat) : (m.writeW a v).readW b w' = m.readW b w' := by
  simp only [Mem.readW, Mem.writeW]
  congr 1
  apply read_congr
  intro k hk
  apply write_other
  obtain ⟨h1, h2⟩ := h
  have : (b + BitVec.ofNat 64 k - a).toNat = (b - a).toNat + k := by
    have : (BitVec.ofNat 64 k).toNat = k := by simp; omega
    bv_omega
  omega

/-- An access `n` bytes long at `a`, which lies in the region `r` of `rs`. -/
theorem inR {rs : List Region} {r : Region} {a : Addr} {n : Nat} (hr : r ∈ rs)
    (h : (a - r.base).toNat + n ≤ r.len) : InRegions rs a n := ⟨r, hr, h⟩

/-! ## Addresses

`simp` brings an indexed operand's address `b + x·8 + d`, for an index
`x = j + c` and constants `c` and `d`, to `b + (j + c')·8`, the form the
word `j + c'` of an array at `b` is read at. -/

theorem ofInt_lit (d : Int) : BitVec.ofInt 64 d = BitVec.ofNat 64 (d % 2 ^ 64).toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

theorem ea_pos (b x : BitVec 64) (L : Nat) (h : L % 8 = 0 ∧ L < 2 ^ 63) :
    b + x * 8#64 + BitVec.ofNat 64 L = b + (x + BitVec.ofNat 64 (L / 8)) * 8#64 := by
  rw [BitVec.add_mul, ← BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem ea_neg (b x : BitVec 64) (L : Nat) (h : L % 8 = 0 ∧ 2 ^ 63 ≤ L ∧ L < 2 ^ 64) :
    b + x * 8#64 + BitVec.ofNat 64 L = b + (x - BitVec.ofNat 64 ((2 ^ 64 - L) / 8)) * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_sub]
  omega

/-- A displacement alone: the word `L / 8`. -/
theorem disp_pos (b : BitVec 64) (L : Nat) (h : L % 8 = 0 ∧ 0 < L ∧ L < 2 ^ 63) :
    b + BitVec.ofNat 64 L = b + BitVec.ofNat 64 (L / 8) * 8#64 := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem ea_comb (b x y : BitVec 64) : b + x * 8#64 + y * 8#64 = b + (x + y) * 8#64 := by
  rw [BitVec.add_mul, BitVec.add_assoc]

theorem ofNat_add_pos (n L : Nat) (_h : L < 2 ^ 63) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 L = BitVec.ofNat 64 (n + L) := BitVec.ofNat_add_ofNat ..

theorem ofNat_add_neg (n L : Nat) (h : 2 ^ 63 ≤ L ∧ L < 2 ^ 64 ∧ 2 ^ 64 - L ≤ n) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 L = BitVec.ofNat 64 (n - (2 ^ 64 - L)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem ofNat_sub_ofNat (n a c : Nat) (h : c ≤ a) :
    BitVec.ofNat 64 (n + a) - BitVec.ofNat 64 c = BitVec.ofNat 64 (n + (a - c)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## The stack pointer -/

namespace stack

/-- `g` once `rsp` is `v`, the first of the `n` bytes claimed. -/
def grow (g : VG.X86_64.State) (v : Addr) (n : Nat) (rest : List Region) : VG.X86_64.State :=
  { g.setReg .rsp v with wr := ⟨v, n⟩ :: rest }

section
variable (g : VG.X86_64.State) (v : Addr) (n : Nat) (rest : List Region)
theorem gpr_grow (r : Reg) : (grow g v n rest).gpr r = if r = .rsp then v else g.gpr r := rfl
theorem wr_grow : (grow g v n rest).wr = ⟨v, n⟩ :: rest := rfl
theorem mem_grow : (grow g v n rest).mem = g.mem := rfl
theorem rd_grow : (grow g v n rest).rd = g.rd := rfl
theorem syms_grow : (grow g v n rest).syms = g.syms := rfl
end

theorem moveSp_down (s : S) (v : Addr) {n : Nat} {rest : List Region}
    (hw : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: rest)
    (h : s.lo.toNat ≤ v.toNat ∧ v.toNat ≤ (s.vg.gpr .rsp).toNat) :
    Rind.X86_64.moveSp s v =
      some {s with vg := grow s.vg v (n + ((s.vg.gpr .rsp).toNat - v.toNat)) rest} := by
  simp only [Rind.X86_64.moveSp, Rind.X86_64.claimed, hw, ↓reduceIte, Option.bind_some, h,
    List.tail_cons, grow, and_self]

theorem push_of (s : S) (r : Reg) {n : Nat} {rest : List Region}
    (hr : r ≠ .rsp) (hw : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: rest)
    (hl : s.lo.toNat + 8 ≤ (s.vg.gpr .rsp).toNat) :
    Rind.X86_64.exec (.push r) s = some
      {s with vg := setMem (grow s.vg (s.vg.gpr .rsp - 8) (n+8) rest) (s.vg.mem.writeW (s.vg.gpr .rsp - 8) (s.vg.gpr r))} := by
  have e : (s.vg.gpr .rsp - 8).toNat + 8 = (s.vg.gpr .rsp).toNat := by
    bv_omega
  rw [Rind.X86_64.exec, ite_eq_right hr, moveSp_down s _ hw ⟨by omega, by omega⟩,
    show (s.vg.gpr .rsp).toNat - (s.vg.gpr .rsp - 8).toNat = 8 by omega, Option.bind_some]
  rw [store64_of, Option.map_some]
  · rfl
  · apply inR List.mem_cons_self
    simp [grow]

/-- `u` once `rsp` is back at `sp`, the `n` bytes below it lost and `k` still claimed. -/
def release (u : S) (sp fp : Addr) (k : Nat) (rest : List Region) : S :=
  let n := sp.toNat - fp.toNat
  { u with vg := { u.vg.setReg .rsp sp with
      wr := ⟨sp, k⟩ :: rest
      mem := lose u.vg.mem fp n u.vg.unknowns
      unknowns := fun i => u.vg.unknowns (i + 2 * ((n + 7) / 8)) } }

theorem moveSp_up (u : S) (sp fp : Addr) {k : Nat} {rest : List Region}
    (hw : u.vg.wr = ⟨fp, k + (sp.toNat - fp.toNat)⟩ :: rest) (hs : u.vg.gpr .rsp = fp)
    (lt : fp.toNat < sp.toNat) : Rind.X86_64.moveSp u sp = some (release u sp fp k rest) := by
  simp only [Rind.X86_64.moveSp, Rind.X86_64.claimed, hw, hs, ↓reduceIte, Option.bind_some, List.tail_cons]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
  rfl

/-- `and rsp, -64` -/
theorem round_down (x : Addr) :
    let y := x &&& (-64 : BitVec 32).signExtend 64
    y.toNat ≤ x.toNat ∧ x.toNat ≤ y.toNat + 63 ∧ y.toNat % 16 = 0 := by
  have eq : x &&& (-64 : BitVec 32).signExtend 64 = x >>> 6 <<< 6 := by
    rw [BitVec.shiftLeft_ushiftRight]; rfl
  simp only [eq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

end stack

/-! ## Frames and loops -/

/-- What a block leaves unchanged: the general registers but `gs`, and the rest of the state but memory and
the flags. -/
structure Frame (s s' : S) (gs : List Reg) : Prop where
  gpr : ∀ r, r ∉ gs → s'.vg.gpr r = s.vg.gpr r
  others : others s'.vg = others s.vg
  wr : s'.vg.wr = s.vg.wr
  xmm : s'.vg.xmm = s.vg.xmm
  lo : s'.lo = s.lo

theorem Frame.refl (s : S) (gs : List Reg) : Frame s s gs := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Frame.trans {s₁ s₂ s₃ : S} {gs : List Reg} (h₁ : Frame s₁ s₂ gs) (h₂ : Frame s₂ s₃ gs) :
    Frame s₁ s₃ gs :=
  ⟨fun r hr => (h₂.gpr r hr).trans (h₁.gpr r hr), h₂.others.trans h₁.others, h₂.wr.trans h₁.wr,
    h₂.xmm.trans h₁.xmm, h₂.lo.trans h₁.lo⟩

theorem Frame.mono {s s' : S} {gs gs' : List Reg} (h : Frame s s' gs) (hg : ∀ r ∈ gs, r ∈ gs') :
    Frame s s' gs' :=
  ⟨fun r hr => h.gpr r fun h' => hr (hg r h'), h.others, h.wr, h.xmm, h.lo⟩

theorem Frame.rd {s s' : S} {gs : List Reg} (h : Frame s s' gs) : s'.vg.rd = s.vg.rd :=
  congrArg (fun x => x.2.2.2.2.2.1) h.others

/-- A loop's trace from index `j`, `m + 1` iterations long, each `d` on from the last. -/
def loopTrace (T : Nat → List Leak) (d j : Nat) : Nat → List Leak
  | 0 => T j ++ [.branch false]
  | m + 1 => T j ++ .branch true :: loopTrace T d (j + d) m

/-- A loop that runs `m + 1` times: each iteration, from index `j` in range, keeps `Inv`, and continues
while `go j`. -/
theorem loop_ok {body : Prog I} {c : Rind.X86_64.Cond} (Inv : Nat → S → Prop) (R : Nat → Prop) (go : Nat → Bool)
    (T : Nat → List Leak) (d : Nat)
    (hstep : ∀ j s, Inv j s → R j → ∃ s', Exec I body s (T j) s' ∧ I.eval c s' = some (go j) ∧ Inv (j + d) s') :
    ∀ m j s, Inv j s → (∀ i ≤ m, R (j + d * i)) → (∀ i < m, go (j + d * i) = true) → go (j + d * m) = false →
      ∃ s', Exec I (.loop body c) s (loopTrace T d j m) s' ∧ Inv (j + d * (m + 1)) s' := by
  intro m
  induction m with
  | zero =>
    intro j s hI hR _ hg
    obtain ⟨s', hx, hc, hI'⟩ := hstep j s hI (by simpa using hR 0 (by omega))
    refine ⟨s', Exec.loopExit hx ?_, by simpa using hI'⟩
    rw [hc]; simpa using hg
  | succ m ih =>
    intro j s hI hR hgo hg
    obtain ⟨s₁, hx, hc, hI₁⟩ := hstep j s hI (by simpa using hR 0 (by omega))
    obtain ⟨s', hx', hI'⟩ := ih (j + d) s₁ hI₁
      (fun i hi => by have := hR (i + 1) (by omega); rwa [show j + d * (i + 1) = j + d + d * i by ring] at this)
      (fun i hi => by have := hgo (i + 1) (by omega); rwa [show j + d * (i + 1) = j + d + d * i by ring] at this)
      (by rwa [show j + d * (m + 1) = j + d + d * m by ring] at hg)
    refine ⟨s', Exec.loopNext hx (by rw [hc]; simpa using hgo 0 (by omega)) hx', ?_⟩
    rwa [show j + d * (m + 1 + 1) = j + d + d * (m + 1) by ring]

/-! ## Offsets from a base -/

theorem readW_writeW_apart (mem : Mem) (buf : Addr) (x o : Nat) {n : Nat} (v : BitVec n) (w : Nat)
    (h : x + n / 8 ≤ o ∨ o + w / 8 ≤ x) (hn : 0 < n / 8) (hw : 0 < w / 8)
    (hx : x + n / 8 ≤ 2 ^ 64) (ho : o + w / 8 ≤ 2 ^ 64) :
    (mem.writeW (buf + BitVec.ofNat 64 x) v).readW (buf + BitVec.ofNat 64 o) w =
      mem.readW (buf + BitVec.ofNat 64 o) w := by
  apply readW_writeW_disj
  rw [rind.asm.add_sub_add, rind.asm.add_sub_add, BitVec.toNat_sub, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem inRegions_sub {rs : List Region} {buf : Addr} {len o n : Nat} (h : InRegions rs buf len)
    (ho : o + n ≤ len) : InRegions rs (buf + BitVec.ofNat 64 o) n := by
  obtain ⟨r, hr, hc⟩ := h
  refine ⟨r, hr, ?_⟩
  unfold Region.Contains at hc ⊢
  rw [show buf + BitVec.ofNat 64 o - r.base = buf - r.base + BitVec.ofNat 64 o by bv_omega, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

/-! ## Loops with any trace -/

/-- A loop that runs `n + 1` times from index `t`, each pass in range keeping `Inv`. -/
theorem loop_run {body : Prog I} {c : Rind.X86_64.Cond} (Inv : Nat → S → Prop) (R : Nat → Prop) (go : Nat → Bool)
    (hstep : ∀ t s, Inv t s → R t → ∃ s' tr, Exec I body s tr s' ∧ I.eval c s' = some (go t) ∧ Inv (t + 1) s') :
    ∀ n t s, Inv t s → (∀ i ≤ n, R (t + i)) → (∀ i < n, go (t + i) = true) → go (t + n) = false →
      ∃ s' tr, Exec I (.loop body c) s tr s' ∧ Inv (t + n + 1) s' := by
  intro n
  induction n with
  | zero =>
    intro t s hI hR _ hg
    obtain ⟨s', tr, hx, hc, hI'⟩ := hstep t s hI (hR 0 (Nat.le_refl 0))
    exact ⟨s', _, Exec.loopExit hx (by rw [hc]; simpa using hg), hI'⟩
  | succ n ih =>
    intro t s hI hR hgo hg
    obtain ⟨s₁, tr, hx, hc, hI₁⟩ := hstep t s hI (by simpa using hR 0 (by omega))
    obtain ⟨s', tr', hx', hI'⟩ := ih (t + 1) s₁ hI₁
      (fun i hi => by have := hR (i + 1) (by omega); rwa [show t + (i + 1) = t + 1 + i by omega] at this)
      (fun i hi => by have := hgo (i + 1) (by omega); rwa [show t + (i + 1) = t + 1 + i by omega] at this)
      (by rwa [show t + (n + 1) = t + 1 + n by omega] at hg)
    exact ⟨s', _, Exec.loopNext hx (by rw [hc]; simpa using hgo 0 (by omega)) hx',
      by rwa [show t + (n + 1) + 1 = t + 1 + n + 1 by omega]⟩

end rind.x86_64.asm
