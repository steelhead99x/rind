module
public import Rind.X86_64.ChaCha20Poly1305Rounds
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec
open Rind.X86_64.ChaCha20Poly1305 (constsName k col4Sse diag4Sse col4Avx2 diag4Avx2)

set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

/-!
# ChaCha20's rounds on four register groups

`admin/chacha20poly1305-x86/generate` names the halves of a double round
that run on four register groups at once, an instruction to each group in
turn: `col4Sse` and `diag4Sse` on four blocks' rows in the sixteen `xmm`
registers, and `col4Avx2` and `diag4Avx2` on eight blocks', two to each
group, one in each 128-bit lane of the `ymm` registers. With every register
holding a row, the last group's third row, `xmm8` or `ymm8`, goes to the
frame at `rbp+80` (SSE4.1) or `rbp+128` (AVX2) while `xmm8` holds a
`pshufb` mask or a rotation's scratch.

`col4Sse_eq` to `diag4Avx2_eq` run each once: each group's rows become
`colV` or `diagV` of theirs (`quad`), as `colSse_eq` and its kin leave one
group's, and the spill slot the last group's third row before it is turned;
nothing else changes but, with AVX2, every vector register's bits above
255, which clear (`half4OutY`). The theorems take the slot's alignment and
permissions, and its distance from the masks, as hypotheses (`Spill`,
`SpillY`), for the whole program's proof to discharge from the frame.

The seals' init rounds run the halves whole, ten double rounds on four
blocks with SSE4.1 (`initRoundsSse_loop`) and on eight with AVX2
(`initRoundsAvx2_loop`), leaving `innerBlock^[10]` of each block in its
rows (`rows_*_iter`). The main loops and the AVX2 512-byte tails run the
same instructions with Poly1305's spread among them, which a later step
separates, then runs by these theorems.
-/

namespace rind.x86_64.chacha20poly1305asm

/-! ## Memory -/

theorem readW_writeW_128 (mm : Mem) (a : Addr) (v : BitVec 128) : (mm.writeW a v).readW a 128 = v := by
  simp only [Mem.readW, Mem.writeW, Mem.read, Mem.write, BitVec.add_assoc, BitVec.reduceAdd, add_sub_left,
    BitVec.sub_self, BitVec.toNat_ofNat, Nat.reduceDiv, Nat.reduceMul]
  simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
  bv_decide

theorem readW_writeW_256 (mm : Mem) (a : Addr) (v : BitVec 256) : (mm.writeW a v).readW a 256 = v := by
  simp only [Mem.readW, Mem.writeW, Mem.read, Mem.write, BitVec.add_assoc, BitVec.reduceAdd, add_sub_left,
    BitVec.sub_self, BitVec.toNat_ofNat, Nat.reduceDiv, Nat.reduceMul]
  simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
  bv_decide

/-- A store over another of the same width at the same address. -/
theorem writeW_writeW {w : Nat} (mm : Mem) (a : Addr) (v v' : BitVec w) :
    (mm.writeW a v).writeW a v' = mm.writeW a v' := by
  funext x
  simp only [Mem.writeW, Mem.write]
  split <;> rfl

theorem append_lo (hi lo : BitVec 128) : (hi ++ lo).extractLsb' 0 128 = lo := by
  bv_decide
theorem append_hi (hi lo : BitVec 128) : (hi ++ lo).extractLsb' 128 128 = hi := by
  bv_decide

theorem load128_some {g : VG.X86_64.State} {a : Addr} {v : BitVec 128} (h : g.load128 a = some v) :
    InRegions (g.rd ++ g.wr) a 16 ∧ g.mem.readW a 128 = v := by
  unfold VG.X86_64.State.load128 at h
  split at h
  · exact ⟨by assumption, Option.some.inj h⟩
  · exact absurd h (by simp)

theorem load256_some {g : VG.X86_64.State} {a : Addr} {v : BitVec 256} (h : g.load256 a = some v) :
    InRegions (g.rd ++ g.wr) a 32 ∧ g.mem.readW a 256 = v := by
  unfold VG.X86_64.State.load256 at h
  split at h
  · exact ⟨by assumption, Option.some.inj h⟩
  · exact absurd h (by simp)

/-! ## The spill slot -/

/-- `g` with memory `mm`, which a store leaves: a name, so that a store's
state does not copy the writes before it into each of its fields. -/
def _root_.VG.X86_64.State.withMem (g : VG.X86_64.State) (mm : Mem) : VG.X86_64.State := { g with mem := mm }

/-- The frame's slot `d` bytes past `rbp`. -/
def spillAt (g : VG.X86_64.State) (d : Int) : Addr := g.gpr .rbp + BitVec.ofInt 64 d

/-- The `n` bytes at `a` and at `b` do not overlap. -/
def Sep (n : Nat) (a b : Addr) : Prop := n ≤ (b - a).toNat ∧ n ≤ (a - b).toNat

/-- The SSE4.1 spill slot, `rbp+80`: aligned, writable, and apart from the
masks. -/
structure Spill (g : VG.X86_64.State) : Prop where
  al : (spillAt g 80).toNat % 16 = 0
  wr : InRegions g.wr (spillAt g 80) 16
  rd : InRegions (g.rd ++ g.wr) (spillAt g 80) 16
  sep8 : Sep 16 (spillAt g 80) (kAt g.syms 32)
  sep16 : Sep 16 (spillAt g 80) (kAt g.syms 64)

/-- The AVX2 spill slot, `rbp+128`, the same, and the masks aligned for
`vmovdqa`. -/
structure SpillY (g : VG.X86_64.State) : Prop where
  al : (spillAt g 128).toNat % 32 = 0
  wr : InRegions g.wr (spillAt g 128) 32
  rd : InRegions (g.rd ++ g.wr) (spillAt g 128) 32
  sep8 : Sep 32 (spillAt g 128) (kAt g.syms 32)
  sep16 : Sep 32 (spillAt g 128) (kAt g.syms 64)
  al8 : (kAt g.syms 32).toNat % 32 = 0
  al16 : (kAt g.syms 64).toNat % 32 = 0

/-! ## The halves on four groups -/

/-- What a half computes on one group's rows: `colV` or `diagV`. -/
abbrev Half : Type :=
  BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128

/-- The rows `h` leaves in each of the four groups, `(xmm3, xmm7, xmm11,
xmm15)`, `(xmm2, xmm6, xmm10, xmm14)`, `(xmm1, xmm5, xmm9, xmm13)`, and
`(xmm0, xmm4, xmm8, xmm12)`, from the rows `f` holds. -/
def quad (h : Half)
    (f : XReg → BitVec 128) : XReg → BitVec 128
  | .xmm3 => (h (f .xmm3) (f .xmm7) (f .xmm11) (f .xmm15)).1
  | .xmm7 => (h (f .xmm3) (f .xmm7) (f .xmm11) (f .xmm15)).2.1
  | .xmm11 => (h (f .xmm3) (f .xmm7) (f .xmm11) (f .xmm15)).2.2.1
  | .xmm15 => (h (f .xmm3) (f .xmm7) (f .xmm11) (f .xmm15)).2.2.2
  | .xmm2 => (h (f .xmm2) (f .xmm6) (f .xmm10) (f .xmm14)).1
  | .xmm6 => (h (f .xmm2) (f .xmm6) (f .xmm10) (f .xmm14)).2.1
  | .xmm10 => (h (f .xmm2) (f .xmm6) (f .xmm10) (f .xmm14)).2.2.1
  | .xmm14 => (h (f .xmm2) (f .xmm6) (f .xmm10) (f .xmm14)).2.2.2
  | .xmm1 => (h (f .xmm1) (f .xmm5) (f .xmm9) (f .xmm13)).1
  | .xmm5 => (h (f .xmm1) (f .xmm5) (f .xmm9) (f .xmm13)).2.1
  | .xmm9 => (h (f .xmm1) (f .xmm5) (f .xmm9) (f .xmm13)).2.2.1
  | .xmm13 => (h (f .xmm1) (f .xmm5) (f .xmm9) (f .xmm13)).2.2.2
  | .xmm0 => (h (f .xmm0) (f .xmm4) (f .xmm8) (f .xmm12)).1
  | .xmm4 => (h (f .xmm0) (f .xmm4) (f .xmm8) (f .xmm12)).2.1
  | .xmm8 => (h (f .xmm0) (f .xmm4) (f .xmm8) (f .xmm12)).2.2.1
  | .xmm12 => (h (f .xmm0) (f .xmm4) (f .xmm8) (f .xmm12)).2.2.2

/-- What the halves leave in the spill slot, or in each lane of it: the
last group's third row before it is turned. -/
def spillRow (f : XReg → BitVec 128) : BitVec 128 := (qrV (f .xmm0) (f .xmm4) (f .xmm8) (f .xmm12)).2.2.1

/-- The state an SSE4.1 half on four groups, `h` its rows, leaves. -/
def half4Out (h : Half)
    (g : VG.X86_64.State) : VG.X86_64.State :=
  { g with xmm := quad h g.xmm, mem := g.mem.writeW (spillAt g 80) (spillRow g.xmm) }

/-- The state an AVX2 half on four groups leaves: `h` in each lane, and
every register's bits above 255 cleared. -/
def half4OutY (h : Half)
    (g : VG.X86_64.State) : VG.X86_64.State :=
  { g with
    xmm := quad h g.xmm
    ymmHi := quad h g.ymmHi
    zmmHi := fun _ => 0
    mem := g.mem.writeW (spillAt g 128) (spillRow g.ymmHi ++ spillRow g.xmm) }

/-- What a half on four groups leaks: the spill slot's address at each
store and reload, and the masks'. -/
def spillTrace (g : VG.X86_64.State) (d : Int) : List Leak :=
  [.addr (spillAt g d), .addr (kAt g.syms 64), .addr (spillAt g d), .addr (spillAt g d), .addr (kAt g.syms 32),
    .addr (spillAt g d), .addr (spillAt g d), .addr (spillAt g d)]

theorem ea_rbp (g : VG.X86_64.State) (d : Int) :
    g.ea (Rind.X86_64.ChaCha20Poly1305.m .rbp d) = g.gpr .rbp + BitVec.ofInt 64 d := rfl
theorem ea_op_rbp (g : VG.X86_64.State) (d : Int) :
    (Rind.X86_64.Mem.op (Rind.X86_64.ChaCha20Poly1305.m .rbp d)).ea g = g.gpr .rbp + BitVec.ofInt 64 d := rfl
/-- Folds the slot's address back, once the registers under it reduce to
the block's first state's. -/
theorem spillAt_fold (g : VG.X86_64.State) (d : Int) : g.gpr .rbp + BitVec.ofInt 64 d = spillAt g d := rfl

section
variable (g : VG.X86_64.State) (mm : Mem) (d : Int)
@[simp] theorem spillAt_mem : spillAt { g with mem := mm } d = spillAt g d := rfl
theorem withMem_setXmm (r : XReg) (v : BitVec 128) : (g.setXmm r v).withMem mm = (g.withMem mm).setXmm r v := rfl
theorem withMem_setV (len : VLen) (r : XReg) (lo hi : BitVec 128) :
    (g.setV len r lo hi).withMem mm = (g.withMem mm).setV len r lo hi := rfl
theorem withMem_withMem (mm' : Mem) : (g.withMem mm).withMem mm' = g.withMem mm' := rfl
theorem gpr_withMem : (g.withMem mm).gpr = g.gpr := rfl
theorem mem_withMem : (g.withMem mm).mem = mm := rfl
theorem rd_withMem : (g.withMem mm).rd = g.rd := rfl
theorem wr_withMem : (g.withMem mm).wr = g.wr := rfl
theorem syms_withMem : (g.withMem mm).syms = g.syms := rfl
theorem xmm_withMem : (g.withMem mm).xmm = g.xmm := rfl
theorem ymmHi_withMem : (g.withMem mm).ymmHi = g.ymmHi := rfl
theorem zmmHi_withMem : (g.withMem mm).zmmHi = g.zmmHi := rfl
theorem spillAt_withMem : spillAt (g.withMem mm) d = spillAt g d := rfl
theorem store128_ok {a : Addr} {v : BitVec 128} (h : InRegions g.wr a 16) :
    g.store128 a v = some (g.withMem (g.mem.writeW a v)) := by
  simp only [VG.X86_64.State.store128, h, ↓reduceIte]; rfl
theorem store256_ok {a : Addr} {v : BitVec 256} (h : InRegions g.wr a 32) :
    g.store256 a v = some (g.withMem (g.mem.writeW a v)) := by
  simp only [VG.X86_64.State.store256, h, ↓reduceIte]; rfl
theorem mem_setXmm (r : XReg) (v : BitVec 128) : (g.setXmm r v).mem = g.mem := rfl
theorem gpr_setXmm (r : XReg) (v : BitVec 128) : (g.setXmm r v).gpr = g.gpr := rfl
theorem gpr_setV (len : VLen) (r : XReg) (lo hi : BitVec 128) : (g.setV len r lo hi).gpr = g.gpr := rfl
theorem rd_setXmm (r : XReg) (v : BitVec 128) : (g.setXmm r v).rd = g.rd := rfl
theorem wr_setXmm (r : XReg) (v : BitVec 128) : (g.setXmm r v).wr = g.wr := rfl
theorem mem_setV (len : VLen) (r : XReg) (lo hi : BitVec 128) : (g.setV len r lo hi).mem = g.mem := rfl
theorem rd_setV (len : VLen) (r : XReg) (lo hi : BitVec 128) : (g.setV len r lo hi).rd = g.rd := rfl
theorem wr_setV (len : VLen) (r : XReg) (lo hi : BitVec 128) : (g.setV len r lo hi).wr = g.wr := rfl
/-- A store under register writes is the store, then the writes. -/
theorem store128_setXmm (r : XReg) (v : BitVec 128) (a : Addr) (w : BitVec 128) :
    (g.setXmm r v).store128 a w = (g.store128 a w).map (·.setXmm r v) := by
  by_cases h : InRegions g.wr a 16
  · simp only [VG.X86_64.State.store128, wr_setXmm, h, ↓reduceIte, Option.map_some]
    rfl
  · simp only [VG.X86_64.State.store128, wr_setXmm, h, ↓reduceIte, Option.map_none]
theorem store256_setV (len : VLen) (r : XReg) (lo hi : BitVec 128) (a : Addr) (w : BitVec 256) :
    (g.setV len r lo hi).store256 a w = (g.store256 a w).map (·.setV len r lo hi) := by
  by_cases h : InRegions g.wr a 32
  · simp only [VG.X86_64.State.store256, wr_setV, h, ↓reduceIte, Option.map_some]
    rfl
  · simp only [VG.X86_64.State.store256, wr_setV, h, ↓reduceIte, Option.map_none]
theorem store128_withMem (a : Addr) (w : BitVec 128) :
    (g.withMem mm).store128 a w = if InRegions g.wr a 16 then some (g.withMem (mm.writeW a w)) else none := rfl
theorem store256_withMem (a : Addr) (w : BitVec 256) :
    (g.withMem mm).store256 a w = if InRegions g.wr a 32 then some (g.withMem (mm.writeW a w)) else none := rfl
@[simp] theorem spillAt_setXmm (r : XReg) (v : BitVec 128) : spillAt (g.setXmm r v) d = spillAt g d := rfl
@[simp] theorem spillAt_setV (len : VLen) (r : XReg) (lo hi : BitVec 128) :
    spillAt (g.setV len r lo hi) d = spillAt g d := rfl
end

/-- The AVX2 halves add the spilled row from memory, `vpaddd ymm8, ymm12,
[rbp+128]`, so they compute that sum the other way round. -/
theorem paddd_comm (a b : BitVec 128) : XBinOp.eval .paddd a b = XBinOp.eval .paddd b a := by
  simp only [XBinOp.eval, BitVec.add_comm]

/-- Runs a block of vector instructions that spill to the frame. -/
syntax "spill_run " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| spill_run [$xs,*]) => `(tactic|
    simp (config := { maxSteps := 8000000 }) only [$xs,*, execAcc_cons, execAcc_nil,
      Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec, VG.X86_64.addrs, XOp.exec, VOp.exec, VBinOp.sse,
      Rind.X86_64.ChaCha20Poly1305.x, Rind.X86_64.ChaCha20Poly1305.v, ea_k, ea_rbp, ea_op_rbp, Option.map_some,
      xmm_setXmm, syms_setXmm, xmm_setV, ymmHi_setV256, syms_setV, lane_0, lane_1, load128_setXmm, load256_setV,
      mem_setXmm, rd_setXmm, wr_setXmm, gpr_setXmm, mem_setV, rd_setV, wr_setV, gpr_setV, spillAt_fold,
      withMem_setXmm, withMem_setV, withMem_withMem, gpr_withMem, mem_withMem, rd_withMem, wr_withMem,
      syms_withMem, xmm_withMem, ymmHi_withMem, zmmHi_withMem, store128_ok, store256_ok, store128_setXmm,
      store256_setV, store128_withMem, store256_withMem, VG.X86_64.State.load128, VG.X86_64.State.load256,
      VG.X86_64.State.ymm, readW_writeW_128, readW_writeW_256, writeW_writeW, append_lo, append_hi,
      rot16y_lo, rot16y_hi, rot8y_lo, rot8y_hi, movdqa_eval, pshufb16, pshufb8, rot12a, rot12b, rot7a, rot7b,
      spillTrace, spillAt_mem, spillAt_setXmm, spillAt_setV, eq_self_iff_true, reduceCtorEq, ↓reduceIte,
      reduceIte, List.map_nil, List.map_cons, List.append_nil, List.nil_append, List.cons_append])

set_option maxHeartbeats 8000000 in
/-- `col4Sse` leaves `colV` of each group's rows. -/
theorem col4Sse_eq (s : S) (hm : Masks s.vg) (hs : Spill s.vg) :
    execBlock I col4Sse s = some ({ s with vg := half4Out colV s.vg }, spillTrace s.vg 80) := by
  obtain ⟨al8, al16, ld8, ld16⟩ := hm
  obtain ⟨i8, r8⟩ := load128_some ld8
  obtain ⟨i16, r16⟩ := load128_some ld16
  obtain ⟨sal, swr, srd, ⟨s8a, s8b⟩, ⟨s16a, s16b⟩⟩ := hs
  have w8 : ∀ (mm : Mem) (v : BitVec 128), (mm.writeW (spillAt s.vg 80) v).readW (kAt s.vg.syms 32) 128 =
      mm.readW (kAt s.vg.syms 32) 128 := fun mm v => readW_writeW_disj mm _ _ v 128 ⟨s8a, s8b⟩
  have w16 : ∀ (mm : Mem) (v : BitVec 128), (mm.writeW (spillAt s.vg 80) v).readW (kAt s.vg.syms 64) 128 =
      mm.readW (kAt s.vg.syms 64) 128 := fun mm v => readW_writeW_disj mm _ _ v 128 ⟨s16a, s16b⟩
  rw [execBlock_acc]
  spill_run [col4Sse, al8, al16, i8, i16, r8, r16, sal, swr, srd, w8, w16]
  refine congrArg (fun g : VG.X86_64.State => (some (({ s with vg := g } : S), spillTrace s.vg 80) :
    Option (S × List Leak))) ?_
  apply eq_of_vec
  · funext r
    cases r <;> simp only [half4Out, quad, colV, qrV, xmm_setXmm, xmm_withMem, reduceCtorEq, ↓reduceIte]
  · simp only [ymmHi_setXmm, ymmHi_withMem, half4Out]
  · simp only [zmmHi_setXmm, zmmHi_withMem, half4Out]
  · simp only [novec_setXmm]
    change novec (s.vg.withMem _) = novec (s.vg.withMem (s.vg.mem.writeW (spillAt s.vg 80) (spillRow s.vg.xmm)))
    simp only [writeW_writeW, spillRow, qrV]

set_option maxHeartbeats 8000000 in
/-- `diag4Sse` leaves `diagV` of each group's rows. -/
theorem diag4Sse_eq (s : S) (hm : Masks s.vg) (hs : Spill s.vg) :
    execBlock I diag4Sse s = some ({ s with vg := half4Out diagV s.vg }, spillTrace s.vg 80) := by
  obtain ⟨al8, al16, ld8, ld16⟩ := hm
  obtain ⟨i8, r8⟩ := load128_some ld8
  obtain ⟨i16, r16⟩ := load128_some ld16
  obtain ⟨sal, swr, srd, ⟨s8a, s8b⟩, ⟨s16a, s16b⟩⟩ := hs
  have w8 : ∀ (mm : Mem) (v : BitVec 128), (mm.writeW (spillAt s.vg 80) v).readW (kAt s.vg.syms 32) 128 =
      mm.readW (kAt s.vg.syms 32) 128 := fun mm v => readW_writeW_disj mm _ _ v 128 ⟨s8a, s8b⟩
  have w16 : ∀ (mm : Mem) (v : BitVec 128), (mm.writeW (spillAt s.vg 80) v).readW (kAt s.vg.syms 64) 128 =
      mm.readW (kAt s.vg.syms 64) 128 := fun mm v => readW_writeW_disj mm _ _ v 128 ⟨s16a, s16b⟩
  rw [execBlock_acc]
  spill_run [diag4Sse, al8, al16, i8, i16, r8, r16, sal, swr, srd, w8, w16]
  refine congrArg (fun g : VG.X86_64.State => (some (({ s with vg := g } : S), spillTrace s.vg 80) :
    Option (S × List Leak))) ?_
  apply eq_of_vec
  · funext r
    cases r <;> simp only [half4Out, quad, diagV, qrV, xmm_setXmm, xmm_withMem, reduceCtorEq, ↓reduceIte]
  · simp only [ymmHi_setXmm, ymmHi_withMem, half4Out]
  · simp only [zmmHi_setXmm, zmmHi_withMem, half4Out]
  · simp only [novec_setXmm]
    change novec (s.vg.withMem _) = novec (s.vg.withMem (s.vg.mem.writeW (spillAt s.vg 80) (spillRow s.vg.xmm)))
    simp only [writeW_writeW, spillRow, qrV]

/-! ## The AVX2 halves, a quarter at a time

The AVX2 halves are too long for the kernel to check in one run, so they are
run in four pieces: the spill of `ymm8`, the two halves of the quarter
round (`stepY`), and the reload and turns of the rows (`tailY`). -/

open Rind.X86_64.ChaCha20Poly1305 (m v) in
/-- Half of the quarter round on the four groups with AVX2: the mask at
`d` bytes into the constants, then `a += b; d ^= a; d <<<= ·; c += d;
b ^= c; b <<<= ·` on each group, the last group's `c` read from the
spill slot and written back to it, the rotation of `b` by shifts of `sr`
and `sl` with `ymm8` as scratch. -/
def stepY (d : Int) (sr sl : BitVec 8) : List Ins :=
  [.vmovdqaLoad .l256 .xmm8 (.sym (k d)),
   v (.vbin .vpaddd .l256 .xmm3 .xmm3 .xmm7),
   v (.vbin .vpaddd .l256 .xmm2 .xmm2 .xmm6),
   v (.vbin .vpaddd .l256 .xmm1 .xmm1 .xmm5),
   v (.vbin .vpaddd .l256 .xmm0 .xmm0 .xmm4),
   v (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm3),
   v (.vbin .vpxor .l256 .xmm14 .xmm14 .xmm2),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm1),
   v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm0),
   v (.vbin .vpshufb .l256 .xmm15 .xmm15 .xmm8),
   v (.vbin .vpshufb .l256 .xmm14 .xmm14 .xmm8),
   v (.vbin .vpshufb .l256 .xmm13 .xmm13 .xmm8),
   v (.vbin .vpshufb .l256 .xmm12 .xmm12 .xmm8),
   v (.vbin .vpaddd .l256 .xmm11 .xmm11 .xmm15),
   v (.vbin .vpaddd .l256 .xmm10 .xmm10 .xmm14),
   v (.vbin .vpaddd .l256 .xmm9 .xmm9 .xmm13),
   .vg (.vbinLoad .vpaddd .l256 .xmm8 .xmm12 (m .rbp 128)),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm11),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm10),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm9),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8),
   .vmovdqaStore .l256 (m .rbp 128) .xmm8,
   v (.vshift .psrld .l256 .xmm8 .xmm7 sr),
   v (.vshift .pslld .l256 .xmm7 .xmm7 sl),
   v (.vbin .vpxor .l256 .xmm7 .xmm7 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm6 sr),
   v (.vshift .pslld .l256 .xmm6 .xmm6 sl),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm5 sr),
   v (.vshift .pslld .l256 .xmm5 .xmm5 sl),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm8),
   v (.vshift .psrld .l256 .xmm8 .xmm4 sr),
   v (.vshift .pslld .l256 .xmm4 .xmm4 sl),
   v (.vbin .vpxor .l256 .xmm4 .xmm4 .xmm8)]

open Rind.X86_64.ChaCha20Poly1305 (m v) in
/-- The end of an AVX2 half: the last group's third row reloaded, and the
second, third, and fourth rows turned by `i`, `j`, and `l` bytes. -/
def tailY (i j l : BitVec 8) : List Ins :=
  [.vmovdqaLoad .l256 .xmm8 (.op (m .rbp 128)),
   v (.vpalignr .l256 .xmm7 .xmm7 .xmm7 i),
   v (.vpalignr .l256 .xmm11 .xmm11 .xmm11 j),
   v (.vpalignr .l256 .xmm15 .xmm15 .xmm15 l),
   v (.vpalignr .l256 .xmm6 .xmm6 .xmm6 i),
   v (.vpalignr .l256 .xmm10 .xmm10 .xmm10 j),
   v (.vpalignr .l256 .xmm14 .xmm14 .xmm14 l),
   v (.vpalignr .l256 .xmm5 .xmm5 .xmm5 i),
   v (.vpalignr .l256 .xmm9 .xmm9 .xmm9 j),
   v (.vpalignr .l256 .xmm13 .xmm13 .xmm13 l),
   v (.vpalignr .l256 .xmm4 .xmm4 .xmm4 i),
   v (.vpalignr .l256 .xmm8 .xmm8 .xmm8 j),
   v (.vpalignr .l256 .xmm12 .xmm12 .xmm12 l)]

open Rind.X86_64.ChaCha20Poly1305 (m) in
theorem col4Avx2_split :
    col4Avx2 = [.vmovdqaStore .l256 (m .rbp 128) .xmm8] ++ (stepY 64 20 12 ++ (stepY 32 25 7 ++ tailY 4 8 12)) :=
  rfl

open Rind.X86_64.ChaCha20Poly1305 (m) in
theorem diag4Avx2_split :
    diag4Avx2 = [.vmovdqaStore .l256 (m .rbp 128) .xmm8] ++ (stepY 64 20 12 ++ (stepY 32 25 7 ++ tailY 12 8 4)) :=
  rfl

/-- Half of the quarter round on one group's rows, rotating by `kr` then `n`. -/
def qh (kr n : Nat) (A B C D : BitVec 128) : BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let a := XBinOp.eval .paddd A B
  let d := rotV kr (XBinOp.eval .pxor D a)
  let c := XBinOp.eval .paddd C d
  let b := rotV n (XBinOp.eval .pxor B c)
  (a, b, c, d)

/-- `qh` as the last group computes it, adding its third row from memory
the other way round. -/
def qh4 (kr n : Nat) (A B C D : BitVec 128) : BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let a := XBinOp.eval .paddd A B
  let d := rotV kr (XBinOp.eval .pxor D a)
  let c := XBinOp.eval .paddd d C
  let b := rotV n (XBinOp.eval .pxor B c)
  (a, b, c, d)

/-- The rows `stepY` leaves in one lane, `f` the lane's registers and `c4`
the last group's third row from memory; `ymm8` holds the scratch. -/
def stepQ (kr n : Nat) (sr : BitVec 8) (f : XReg → BitVec 128) (c4 : BitVec 128) : XReg → BitVec 128
  | .xmm3 => (qh kr n (f .xmm3) (f .xmm7) (f .xmm11) (f .xmm15)).1
  | .xmm7 => (qh kr n (f .xmm3) (f .xmm7) (f .xmm11) (f .xmm15)).2.1
  | .xmm11 => (qh kr n (f .xmm3) (f .xmm7) (f .xmm11) (f .xmm15)).2.2.1
  | .xmm15 => (qh kr n (f .xmm3) (f .xmm7) (f .xmm11) (f .xmm15)).2.2.2
  | .xmm2 => (qh kr n (f .xmm2) (f .xmm6) (f .xmm10) (f .xmm14)).1
  | .xmm6 => (qh kr n (f .xmm2) (f .xmm6) (f .xmm10) (f .xmm14)).2.1
  | .xmm10 => (qh kr n (f .xmm2) (f .xmm6) (f .xmm10) (f .xmm14)).2.2.1
  | .xmm14 => (qh kr n (f .xmm2) (f .xmm6) (f .xmm10) (f .xmm14)).2.2.2
  | .xmm1 => (qh kr n (f .xmm1) (f .xmm5) (f .xmm9) (f .xmm13)).1
  | .xmm5 => (qh kr n (f .xmm1) (f .xmm5) (f .xmm9) (f .xmm13)).2.1
  | .xmm9 => (qh kr n (f .xmm1) (f .xmm5) (f .xmm9) (f .xmm13)).2.2.1
  | .xmm13 => (qh kr n (f .xmm1) (f .xmm5) (f .xmm9) (f .xmm13)).2.2.2
  | .xmm0 => (qh4 kr n (f .xmm0) (f .xmm4) c4 (f .xmm12)).1
  | .xmm4 => (qh4 kr n (f .xmm0) (f .xmm4) c4 (f .xmm12)).2.1
  | .xmm8 => XShiftOp.eval .psrld (XBinOp.eval .pxor (f .xmm4) (qh4 kr n (f .xmm0) (f .xmm4) c4 (f .xmm12)).2.2.1) sr
  | .xmm12 => (qh4 kr n (f .xmm0) (f .xmm4) c4 (f .xmm12)).2.2.2

/-- The last group's third row after `stepY`, in one lane. -/
def stepC (kr n : Nat) (f : XReg → BitVec 128) (c4 : BitVec 128) : BitVec 128 :=
  (qh4 kr n (f .xmm0) (f .xmm4) c4 (f .xmm12)).2.2.1

/-- The spill slot's 32 bytes. -/
def slotY (g : VG.X86_64.State) : BitVec 256 := g.mem.readW (spillAt g 128) 256

/-- The state `stepY` leaves. -/
def stepOutY (kr n : Nat) (sr : BitVec 8) (g : VG.X86_64.State) : VG.X86_64.State :=
  { g with
    xmm := stepQ kr n sr g.xmm ((slotY g).extractLsb' 0 128)
    ymmHi := stepQ kr n sr g.ymmHi ((slotY g).extractLsb' 128 128)
    zmmHi := fun _ => 0
    mem := g.mem.writeW (spillAt g 128)
      (stepC kr n g.ymmHi ((slotY g).extractLsb' 128 128) ++ stepC kr n g.xmm ((slotY g).extractLsb' 0 128)) }

/-- The rows `tailY` leaves in one lane, `v8` the lane of the slot. -/
def tailQ (i j l : BitVec 8) (f : XReg → BitVec 128) (v8 : BitVec 128) : XReg → BitVec 128
  | .xmm7 => alignRight (f .xmm7) (f .xmm7) i
  | .xmm11 => alignRight (f .xmm11) (f .xmm11) j
  | .xmm15 => alignRight (f .xmm15) (f .xmm15) l
  | .xmm6 => alignRight (f .xmm6) (f .xmm6) i
  | .xmm10 => alignRight (f .xmm10) (f .xmm10) j
  | .xmm14 => alignRight (f .xmm14) (f .xmm14) l
  | .xmm5 => alignRight (f .xmm5) (f .xmm5) i
  | .xmm9 => alignRight (f .xmm9) (f .xmm9) j
  | .xmm13 => alignRight (f .xmm13) (f .xmm13) l
  | .xmm4 => alignRight (f .xmm4) (f .xmm4) i
  | .xmm8 => alignRight v8 v8 j
  | .xmm12 => alignRight (f .xmm12) (f .xmm12) l
  | .xmm0 => f .xmm0
  | .xmm1 => f .xmm1
  | .xmm2 => f .xmm2
  | .xmm3 => f .xmm3

/-- The bits above 255 `tailY` leaves: cleared but in the first rows. -/
def tailZ (f : XReg → BitVec 256) : XReg → BitVec 256
  | .xmm0 => f .xmm0
  | .xmm1 => f .xmm1
  | .xmm2 => f .xmm2
  | .xmm3 => f .xmm3
  | _ => 0

/-- The state `tailY` leaves. -/
def tailOutY (i j l : BitVec 8) (g : VG.X86_64.State) : VG.X86_64.State :=
  { g with
    xmm := tailQ i j l g.xmm ((slotY g).extractLsb' 0 128)
    ymmHi := tailQ i j l g.ymmHi ((slotY g).extractLsb' 128 128)
    zmmHi := tailZ g.zmmHi }

section
variable (kr n : Nat) (sr i j l : BitVec 8) (g : VG.X86_64.State)
theorem xmm_stepOutY : (stepOutY kr n sr g).xmm = stepQ kr n sr g.xmm ((slotY g).extractLsb' 0 128) := rfl
theorem ymmHi_stepOutY : (stepOutY kr n sr g).ymmHi = stepQ kr n sr g.ymmHi ((slotY g).extractLsb' 128 128) :=
  rfl
theorem zmmHi_stepOutY : (stepOutY kr n sr g).zmmHi = fun _ => 0 := rfl
theorem mem_stepOutY : (stepOutY kr n sr g).mem = g.mem.writeW (spillAt g 128)
    (stepC kr n g.ymmHi ((slotY g).extractLsb' 128 128) ++ stepC kr n g.xmm ((slotY g).extractLsb' 0 128)) := rfl
theorem syms_stepOutY : (stepOutY kr n sr g).syms = g.syms := rfl
theorem rd_stepOutY : (stepOutY kr n sr g).rd = g.rd := rfl
theorem wr_stepOutY : (stepOutY kr n sr g).wr = g.wr := rfl
theorem spillAt_stepOutY (d : Int) : spillAt (stepOutY kr n sr g) d = spillAt g d := rfl
theorem novec_stepOutY : novec (stepOutY kr n sr g) = novec (g.withMem (stepOutY kr n sr g).mem) := rfl
theorem xmm_tailOutY : (tailOutY i j l g).xmm = tailQ i j l g.xmm ((slotY g).extractLsb' 0 128) := rfl
theorem ymmHi_tailOutY : (tailOutY i j l g).ymmHi = tailQ i j l g.ymmHi ((slotY g).extractLsb' 128 128) := rfl
theorem zmmHi_tailOutY : (tailOutY i j l g).zmmHi = tailZ g.zmmHi := rfl
theorem novec_tailOutY : novec (tailOutY i j l g) = novec g := rfl
theorem mem_tailOutY : (tailOutY i j l g).mem = g.mem := rfl
theorem novec_withMem_stepOutY (mm : Mem) : novec ((stepOutY kr n sr g).withMem mm) = novec (g.withMem mm) := rfl
theorem novec_half4OutY (h : Half) :
    novec (half4OutY h g) = novec (g.withMem (g.mem.writeW (spillAt g 128) (spillRow g.ymmHi ++ spillRow g.xmm))) :=
  rfl
theorem slotY_withMem (mm : Mem) : slotY (g.withMem mm) = mm.readW (spillAt g 128) 256 := rfl
theorem slotY_stepOutY : slotY (stepOutY kr n sr g) =
    stepC kr n g.ymmHi ((slotY g).extractLsb' 128 128) ++ stepC kr n g.xmm ((slotY g).extractLsb' 0 128) :=
  readW_writeW_256 _ _ _
end

/-- The spill of `ymm8` that starts each AVX2 half. -/
theorem storeY_eq (s : S) (sal : (spillAt s.vg 128).toNat % 32 = 0) (swr : InRegions s.vg.wr (spillAt s.vg 128) 32) :
    execBlock I [.vmovdqaStore .l256 (Rind.X86_64.ChaCha20Poly1305.m .rbp 128) .xmm8] s =
      some ({ s with vg := s.vg.withMem (s.vg.mem.writeW (spillAt s.vg 128) (s.vg.ymm .xmm8)) },
        [.addr (spillAt s.vg 128)]) := by
  rw [execBlock_acc]
  spill_run [sal, swr]

set_option maxHeartbeats 8000000 in
/-- `stepY` leaves `stepOutY`. -/
theorem stepY_eq (d : Int) (sr sl : BitVec 8) (kr n : Nat) (mv : BitVec 128)
    (hsh : ∀ x, XBinOp.eval .pshufb x mv = rotV kr x)
    (hrot : ∀ x, XBinOp.eval .pxor (XShiftOp.eval .pslld x sl) (XShiftOp.eval .psrld x sr) = rotV n x)
    (s : S) (hal : (kAt s.vg.syms d).toNat % 32 = 0) (hi : InRegions (s.vg.rd ++ s.vg.wr) (kAt s.vg.syms d) 32)
    (hr : s.vg.mem.readW (kAt s.vg.syms d) 256 = mv ++ mv) (sal : (spillAt s.vg 128).toNat % 32 = 0)
    (swr : InRegions s.vg.wr (spillAt s.vg 128) 32) (srd : InRegions (s.vg.rd ++ s.vg.wr) (spillAt s.vg 128) 32) :
    execBlock I (stepY d sr sl) s = some ({ s with vg := stepOutY kr n sr s.vg },
      [.addr (kAt s.vg.syms d), .addr (spillAt s.vg 128), .addr (spillAt s.vg 128)]) := by
  rw [execBlock_acc]
  spill_run [stepY, hal, hi, hr, sal, swr, srd, hsh, hrot]
  refine congrArg (fun g : VG.X86_64.State => (some (({ s with vg := g } : S),
    [.addr (kAt s.vg.syms d), .addr (spillAt s.vg 128), .addr (spillAt s.vg 128)]) : Option (S × List Leak))) ?_
  apply eq_of_vec
  · funext r
    cases r <;> simp only [xmm_stepOutY, stepQ, qh, qh4, slotY, xmm_setV, xmm_withMem, reduceCtorEq, ↓reduceIte]
  · funext r
    cases r <;> simp only [ymmHi_stepOutY, stepQ, qh, qh4, slotY, ymmHi_setV256, ymmHi_withMem, reduceCtorEq,
      ↓reduceIte]
  · funext r
    cases r <;> simp only [zmmHi_stepOutY, zmmHi_setV, zmmHi_withMem, reduceCtorEq, ↓reduceIte]
  · simp only [novec_setV, novec_stepOutY, mem_stepOutY, stepC, qh4, slotY]

set_option maxHeartbeats 2000000 in
/-- `tailY` leaves `tailOutY`. -/
theorem tailY_eq (i j l : BitVec 8) (s : S) (sal : (spillAt s.vg 128).toNat % 32 = 0)
    (srd : InRegions (s.vg.rd ++ s.vg.wr) (spillAt s.vg 128) 32) :
    execBlock I (tailY i j l) s = some ({ s with vg := tailOutY i j l s.vg }, [.addr (spillAt s.vg 128)]) := by
  rw [execBlock_acc]
  spill_run [tailY, sal, srd]
  refine congrArg (fun g : VG.X86_64.State => (some (({ s with vg := g } : S), [.addr (spillAt s.vg 128)]) :
    Option (S × List Leak))) ?_
  apply eq_of_vec
  · funext r
    cases r <;> simp only [xmm_tailOutY, tailQ, slotY, xmm_setV, reduceCtorEq, ↓reduceIte]
  · funext r
    cases r <;> simp only [ymmHi_tailOutY, tailQ, slotY, ymmHi_setV256, reduceCtorEq, ↓reduceIte]
  · funext r
    cases r <;> simp only [zmmHi_tailOutY, tailZ, zmmHi_setV, reduceCtorEq, ↓reduceIte]
  · simp only [novec_setV, novec_tailOutY]

theorem execBlock_append_y {a b : List Ins} {s s₁ s₂ : S} {t₁ t₂ : List Leak} (h₁ : execBlock I a s = some (s₁, t₁))
    (h₂ : execBlock I b s₁ = some (s₂, t₂)) : execBlock I (a ++ b) s = some (s₂, t₁ ++ t₂) := by
  rw [execBlock_append, h₁]
  simp only [Option.bind_some, h₂, Option.map_some]

/-- Runs an AVX2 half on four groups by its pieces. -/
theorem half4Y_pieces (i j l : BitVec 8) (s : S) (hm : MasksY s.vg) (hs : SpillY s.vg) :
    execBlock I ([.vmovdqaStore .l256 (Rind.X86_64.ChaCha20Poly1305.m .rbp 128) .xmm8] ++
        (stepY 64 20 12 ++ (stepY 32 25 7 ++ tailY i j l))) s =
      some ({ s with vg := tailOutY i j l (stepOutY 8 7 25 (stepOutY 16 12 20
        (s.vg.withMem (s.vg.mem.writeW (spillAt s.vg 128) (s.vg.ymm .xmm8))))) }, spillTrace s.vg 128) := by
  obtain ⟨ld8, ld16⟩ := hm
  obtain ⟨i8, r8⟩ := load256_some ld8
  obtain ⟨i16, r16⟩ := load256_some ld16
  obtain ⟨sal, swr, srd, ⟨s8a, s8b⟩, ⟨s16a, s16b⟩, al8, al16⟩ := hs
  have w8 : ∀ (mm : Mem) (v : BitVec 256), (mm.writeW (spillAt s.vg 128) v).readW (kAt s.vg.syms 32) 256 =
      mm.readW (kAt s.vg.syms 32) 256 := fun mm v => readW_writeW_disj mm _ _ v 256 ⟨s8a, s8b⟩
  have w16 : ∀ (mm : Mem) (v : BitVec 256), (mm.writeW (spillAt s.vg 128) v).readW (kAt s.vg.syms 64) 256 =
      mm.readW (kAt s.vg.syms 64) 256 := fun mm v => readW_writeW_disj mm _ _ v 256 ⟨s16a, s16b⟩
  have r8' : s.vg.mem.readW (kAt s.vg.syms 32) 256 = rot8 ++ rot8 := r8
  have r16' : s.vg.mem.readW (kAt s.vg.syms 64) 256 = rot16 ++ rot16 := r16
  have x0 := storeY_eq s sal swr
  have x1 := stepY_eq 64 20 12 16 12 rot16 pshufb16 rot12b
    { s with vg := s.vg.withMem (s.vg.mem.writeW (spillAt s.vg 128) (s.vg.ymm .xmm8)) } al16 i16
    (by simp only [mem_withMem, syms_withMem, w16, r16']) sal swr srd
  have x2 := stepY_eq 32 25 7 8 7 rot8 pshufb8 rot7b
    { s with vg := stepOutY 16 12 20 (s.vg.withMem (s.vg.mem.writeW (spillAt s.vg 128) (s.vg.ymm .xmm8))) } al8 i8
    (by simp only [mem_stepOutY, syms_stepOutY, mem_withMem, syms_withMem, spillAt_withMem, w8, r8']) sal swr srd
  have x3 := tailY_eq i j l
    { s with vg := stepOutY 8 7 25 (stepOutY 16 12 20
      (s.vg.withMem (s.vg.mem.writeW (spillAt s.vg 128) (s.vg.ymm .xmm8)))) } sal srd
  refine (execBlock_append_y x0 (execBlock_append_y x1 (execBlock_append_y x2 x3))).trans ?_
  simp only [spillTrace, spillAt_stepOutY, spillAt_withMem, syms_stepOutY, syms_withMem, List.cons_append,
    List.nil_append]

/-- The rows the pieces leave: `quad h` of the rows in each lane, when the
turns `i`, `j`, `l` are `h`'s. -/
theorem half4Y_rows (h : Half) (i j l : BitVec 8) (g : VG.X86_64.State)
    (hh : ∀ A B C D, h A B C D = let q := qrV A B C D
      (q.1, alignRight q.2.1 q.2.1 i, alignRight q.2.2.1 q.2.2.1 j, alignRight q.2.2.2 q.2.2.2 l)) :
    tailOutY i j l (stepOutY 8 7 25 (stepOutY 16 12 20 (g.withMem (g.mem.writeW (spillAt g 128) (g.ymm .xmm8))))) =
      half4OutY h g := by
  apply eq_of_vec
  · funext r
    cases r <;> simp only [half4OutY, quad, hh, qrV, xmm_tailOutY, tailQ, xmm_stepOutY, stepQ, slotY_stepOutY,
      slotY_withMem, stepC, qh, qh4, xmm_withMem, ymmHi_withMem, spillAt_withMem, readW_writeW_256, append_lo,
      append_hi, VG.X86_64.State.ymm, paddd_comm]
  · funext r
    cases r <;> simp only [half4OutY, quad, hh, qrV, ymmHi_tailOutY, tailQ, ymmHi_stepOutY, stepQ, slotY_stepOutY,
      slotY_withMem, stepC, qh, qh4, xmm_withMem, ymmHi_withMem, spillAt_withMem, readW_writeW_256, append_lo,
      append_hi, VG.X86_64.State.ymm, paddd_comm]
  · funext r
    cases r <;> rfl
  · simp only [novec_tailOutY, novec_stepOutY, novec_withMem_stepOutY, withMem_withMem, novec_half4OutY,
      mem_stepOutY, mem_withMem, spillAt_stepOutY, spillAt_withMem, writeW_writeW, slotY_stepOutY, slotY_withMem,
      stepC, qh4, xmm_stepOutY, ymmHi_stepOutY, stepQ, qh, spillRow, qrV, readW_writeW_256, append_lo, append_hi,
      VG.X86_64.State.ymm, xmm_withMem, ymmHi_withMem, paddd_comm]

/-- `col4Avx2` leaves `colV` of each group's rows in each lane. -/
theorem col4Avx2_eq (s : S) (hm : MasksY s.vg) (hs : SpillY s.vg) :
    execBlock I col4Avx2 s = some ({ s with vg := half4OutY colV s.vg }, spillTrace s.vg 128) := by
  rw [col4Avx2_split, half4Y_pieces 4 8 12 s hm hs, half4Y_rows colV 4 8 12 s.vg (fun _ _ _ _ => rfl)]

/-- `diag4Avx2` leaves `diagV` of each group's rows in each lane. -/
theorem diag4Avx2_eq (s : S) (hm : MasksY s.vg) (hs : SpillY s.vg) :
    execBlock I diag4Avx2 s = some ({ s with vg := half4OutY diagV s.vg }, spillTrace s.vg 128) := by
  rw [diag4Avx2_split, half4Y_pieces 12 8 4 s hm hs, half4Y_rows diagV 12 8 4 s.vg (fun _ _ _ _ => rfl)]

/-! ## What the halves keep -/

section
variable (h : Half)
  (g : VG.X86_64.State)
@[simp] theorem gpr_half4Out : (half4Out h g).gpr = g.gpr := rfl
@[simp] theorem syms_half4Out : (half4Out h g).syms = g.syms := rfl
@[simp] theorem rd_half4Out : (half4Out h g).rd = g.rd := rfl
@[simp] theorem wr_half4Out : (half4Out h g).wr = g.wr := rfl
@[simp] theorem ymmHi_half4Out : (half4Out h g).ymmHi = g.ymmHi := rfl
@[simp] theorem xmm_half4Out : (half4Out h g).xmm = quad h g.xmm := rfl
@[simp] theorem mem_half4Out : (half4Out h g).mem = g.mem.writeW (spillAt g 80) (spillRow g.xmm) := rfl
@[simp] theorem spillAt_half4Out (d : Int) : spillAt (half4Out h g) d = spillAt g d := rfl
@[simp] theorem spillTrace_half4Out (d : Int) : spillTrace (half4Out h g) d = spillTrace g d := rfl
@[simp] theorem gpr_half4OutY : (half4OutY h g).gpr = g.gpr := rfl
@[simp] theorem syms_half4OutY : (half4OutY h g).syms = g.syms := rfl
@[simp] theorem rd_half4OutY : (half4OutY h g).rd = g.rd := rfl
@[simp] theorem wr_half4OutY : (half4OutY h g).wr = g.wr := rfl
@[simp] theorem xmm_half4OutY : (half4OutY h g).xmm = quad h g.xmm := rfl
@[simp] theorem ymmHi_half4OutY : (half4OutY h g).ymmHi = quad h g.ymmHi := rfl
@[simp] theorem zmmHi_half4OutY : (half4OutY h g).zmmHi = fun _ => 0 := rfl
@[simp] theorem mem_half4OutY :
    (half4OutY h g).mem = g.mem.writeW (spillAt g 128) (spillRow g.ymmHi ++ spillRow g.xmm) := rfl
@[simp] theorem spillAt_half4OutY (d : Int) : spillAt (half4OutY h g) d = spillAt g d := rfl
@[simp] theorem spillTrace_half4OutY (d : Int) : spillTrace (half4OutY h g) d = spillTrace g d := rfl

theorem spill_half4Out (hs : Spill g) : Spill (half4Out h g) := ⟨hs.al, hs.wr, hs.rd, hs.sep8, hs.sep16⟩
theorem spillY_half4OutY (hs : SpillY g) : SpillY (half4OutY h g) :=
  ⟨hs.al, hs.wr, hs.rd, hs.sep8, hs.sep16, hs.al8, hs.al16⟩

theorem masks_half4Out (hm : Masks g) (hs : Spill g) : Masks (half4Out h g) := by
  obtain ⟨al8, al16, ld8, ld16⟩ := hm
  obtain ⟨i8, r8⟩ := load128_some ld8
  obtain ⟨i16, r16⟩ := load128_some ld16
  refine ⟨al8, al16, ?_, ?_⟩
  · simp only [VG.X86_64.State.load128, syms_half4Out, mem_half4Out, rd_half4Out, wr_half4Out, i8, ↓reduceIte]
    rw [readW_writeW_disj (w := 128) _ _ _ _ 128 hs.sep8, r8]
  · simp only [VG.X86_64.State.load128, syms_half4Out, mem_half4Out, rd_half4Out, wr_half4Out, i16, ↓reduceIte]
    rw [readW_writeW_disj (w := 128) _ _ _ _ 128 hs.sep16, r16]

theorem masksY_half4OutY (hm : MasksY g) (hs : SpillY g) : MasksY (half4OutY h g) := by
  obtain ⟨ld8, ld16⟩ := hm
  obtain ⟨i8, r8⟩ := load256_some ld8
  obtain ⟨i16, r16⟩ := load256_some ld16
  refine ⟨?_, ?_⟩
  · simp only [VG.X86_64.State.load256, syms_half4OutY, mem_half4OutY, rd_half4OutY, wr_half4OutY, i8, ↓reduceIte]
    rw [readW_writeW_disj (w := 256) _ _ _ _ 256 hs.sep8, r8]
  · simp only [VG.X86_64.State.load256, syms_half4OutY, mem_half4OutY, rd_half4OutY, wr_half4OutY, i16, ↓reduceIte]
    rw [readW_writeW_disj (w := 256) _ _ _ _ 256 hs.sep16, r16]
end

section
variable (g : VG.X86_64.State)
@[simp] theorem spillAt_decR (d : Int) : spillAt (decR g .r10) d = spillAt g d := by
  simp only [spillAt, gpr_decR, reduceCtorEq, ↓reduceIte]
@[simp] theorem spillTrace_decR (d : Int) : spillTrace (decR g .r10) d = spillTrace g d := by
  simp only [spillTrace, spillAt_decR, syms_decR]
theorem spill_decR (hs : Spill g) : Spill (decR g .r10) := by
  obtain ⟨a, b, c, d, e⟩ := hs
  exact ⟨by rw [spillAt_decR]; exact a, by rw [spillAt_decR]; exact b, by rw [spillAt_decR]; exact c,
    by rw [spillAt_decR]; exact d, by rw [spillAt_decR]; exact e⟩
theorem spillY_decR (hs : SpillY g) : SpillY (decR g .r10) := by
  obtain ⟨a, b, c, d, e, f, f'⟩ := hs
  exact ⟨by rw [spillAt_decR]; exact a, by rw [spillAt_decR]; exact b, by rw [spillAt_decR]; exact c,
    by rw [spillAt_decR]; exact d, by rw [spillAt_decR]; exact e, f, f'⟩
end

/-! ## The seals' init rounds -/

/-- The state `SealSse.initRounds` leaves: a double round on each of four
blocks, then `r10` counted down. -/
def initRoundsSseOut (g : VG.X86_64.State) : VG.X86_64.State := decR (half4Out diagV (half4Out colV g)) .r10

/-- The state `SealAvx2.initRounds` leaves: a double round on each lane of
four groups, then `r10` counted down. -/
def initRoundsAvx2Out (g : VG.X86_64.State) : VG.X86_64.State := decR (half4OutY diagV (half4OutY colV g)) .r10

theorem initRoundsSse_eq (s : S) (hm : Masks s.vg) (hs : Spill s.vg) :
    execBlock I Rind.X86_64.ChaCha20Poly1305.SealSse.initRounds s =
      some ({ s with vg := initRoundsSseOut s.vg }, spillTrace s.vg 80 ++ spillTrace s.vg 80) := by
  rw [Rind.X86_64.ChaCha20Poly1305.SealSse.initRounds, execBlock_append, execBlock_append, col4Sse_eq s hm hs]
  simp only [Option.bind_some]
  rw [diag4Sse_eq { s with vg := half4Out colV s.vg } (masks_half4Out colV s.vg hm hs) (spill_half4Out colV s.vg hs)]
  simp only [Option.bind_some, Option.map_some]
  rw [dec_eq]
  simp only [Option.map_some, List.append_nil, initRoundsSseOut, spillTrace_half4Out, List.append_assoc]

theorem initRoundsAvx2_eq (s : S) (hm : MasksY s.vg) (hs : SpillY s.vg) :
    execBlock I Rind.X86_64.ChaCha20Poly1305.SealAvx2.initRounds s =
      some ({ s with vg := initRoundsAvx2Out s.vg }, spillTrace s.vg 128 ++ spillTrace s.vg 128) := by
  rw [Rind.X86_64.ChaCha20Poly1305.SealAvx2.initRounds, execBlock_append, execBlock_append, col4Avx2_eq s hm hs]
  simp only [Option.bind_some]
  rw [diag4Avx2_eq { s with vg := half4OutY colV s.vg } (masksY_half4OutY colV s.vg hm hs)
    (spillY_half4OutY colV s.vg hs)]
  simp only [Option.bind_some, Option.map_some]
  rw [dec_eq]
  simp only [Option.map_some, List.append_nil, initRoundsAvx2Out, spillTrace_half4OutY, List.append_assoc]

/-- Ten double rounds on four blocks with SSE4.1, as seal's init rounds take
them past its first 128 bytes: `initRoundsSseOut` ten times. -/
theorem initRoundsSse_loop (s : S) (hm : Masks s.vg) (hs : Spill s.vg) (h10 : s.vg.gpr .r10 = 10) :
    Exec I (.loop (.block Rind.X86_64.ChaCha20Poly1305.SealSse.initRounds) (.vg .ne)) s
      (loopTrace (fun _ => spillTrace s.vg 80 ++ spillTrace s.vg 80) 1 0 9)
      { s with vg := initRoundsSseOut^[10] s.vg } :=
  rounds_loop (f := initRoundsSseOut) (tr := fun g => spillTrace g 80 ++ spillTrace g 80)
    (P := fun g => Masks g ∧ Spill g) (fun s hs => initRoundsSse_eq s hs.1 hs.2)
    (fun g hg => ⟨by
        simp only [initRoundsSseOut, masks_decR]
        exact masks_half4Out _ _ (masks_half4Out _ _ hg.1 hg.2) (spill_half4Out _ _ hg.2),
      spill_decR _ (spill_half4Out _ _ (spill_half4Out _ _ hg.2))⟩)
    (fun g => by simp only [initRoundsSseOut, spillTrace_decR, spillTrace_half4Out])
    (fun g => ⟨by simp only [initRoundsSseOut, gpr_decR, gpr_half4Out, ↓reduceIte],
      by simp only [initRoundsSseOut, zf_decR, gpr_half4Out]⟩) s ⟨hm, hs⟩ h10

/-- Ten double rounds on eight blocks with AVX2, as seal's init rounds take
them past its first 320 bytes. -/
theorem initRoundsAvx2_loop (s : S) (hm : MasksY s.vg) (hs : SpillY s.vg) (h10 : s.vg.gpr .r10 = 10) :
    Exec I (.loop (.block Rind.X86_64.ChaCha20Poly1305.SealAvx2.initRounds) (.vg .ne)) s
      (loopTrace (fun _ => spillTrace s.vg 128 ++ spillTrace s.vg 128) 1 0 9)
      { s with vg := initRoundsAvx2Out^[10] s.vg } :=
  rounds_loop (f := initRoundsAvx2Out) (tr := fun g => spillTrace g 128 ++ spillTrace g 128)
    (P := fun g => MasksY g ∧ SpillY g) (fun s hs => initRoundsAvx2_eq s hs.1 hs.2)
    (fun g hg => ⟨by
        simp only [initRoundsAvx2Out, masksY_decR]
        exact masksY_half4OutY _ _ (masksY_half4OutY _ _ hg.1 hg.2) (spillY_half4OutY _ _ hg.2),
      spillY_decR _ (spillY_half4OutY _ _ (spillY_half4OutY _ _ hg.2))⟩)
    (fun g => by simp only [initRoundsAvx2Out, spillTrace_decR, spillTrace_half4OutY])
    (fun g => ⟨by simp only [initRoundsAvx2Out, gpr_decR, gpr_half4OutY, ↓reduceIte],
      by simp only [initRoundsAvx2Out, zf_decR, gpr_half4OutY]⟩) s ⟨hm, hs⟩ h10

/-! ## The rows through the rounds -/

/-- `g` holds four blocks' states in rows, one to each group. -/
def Rows4 (g : VG.X86_64.State) (x y z w : List chacha20.Word) : Prop :=
  Rows g .xmm3 .xmm7 .xmm11 .xmm15 x ∧ Rows g .xmm2 .xmm6 .xmm10 .xmm14 y ∧
    Rows g .xmm1 .xmm5 .xmm9 .xmm13 z ∧ Rows g .xmm0 .xmm4 .xmm8 .xmm12 w

/-- `g` holds eight blocks' states in rows, two to each group, `x`'s in
lane 0 and `x'`'s in lane 1, and so on. -/
def Rows8 (g : VG.X86_64.State) (x x' y y' z z' w w' : List chacha20.Word) : Prop :=
  Rows2 g .xmm3 .xmm7 .xmm11 .xmm15 x x' ∧ Rows2 g .xmm2 .xmm6 .xmm10 .xmm14 y y' ∧
    Rows2 g .xmm1 .xmm5 .xmm9 .xmm13 z z' ∧ Rows2 g .xmm0 .xmm4 .xmm8 .xmm12 w w'

/-- A double round, `colV` then `diagV`, on one block's rows, as `quad`
runs it on each group. -/
theorem quad_rows (x : List chacha20.Word) (hx : x.length = 16) (A B C D : BitVec 128)
    (h : A = row x 0 ∧ B = row x 1 ∧ C = row x 2 ∧ D = row x 3) :
    let c := colV A B C D
    let q := diagV c.1 c.2.1 c.2.2.1 c.2.2.2
    q.1 = row (chacha20.innerBlock x) 0 ∧ q.2.1 = row (chacha20.innerBlock x) 1 ∧
      q.2.2.1 = row (chacha20.innerBlock x) 2 ∧ q.2.2.2 = row (chacha20.innerBlock x) 3 := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  have hx' : (colRound x).length = 16 := by rw [colRound_length, hx]
  simp only [colV_rows x hx, diagV_rows _ hx', innerBlock_eq, and_self]

set_option maxHeartbeats 1000000 in
theorem rows_initRoundsSseOut (g : VG.X86_64.State) (x y z w : List chacha20.Word) (hx : x.length = 16)
    (hy : y.length = 16) (hz : z.length = 16) (hw : w.length = 16) (h : Rows4 g x y z w) :
    Rows4 (initRoundsSseOut g) (chacha20.innerBlock x) (chacha20.innerBlock y) (chacha20.innerBlock z)
      (chacha20.innerBlock w) := by
  obtain ⟨hx4, hy4, hz4, hw4⟩ := h
  have ex := quad_rows x hx _ _ _ _ hx4
  have ey := quad_rows y hy _ _ _ _ hy4
  have ez := quad_rows z hz _ _ _ _ hz4
  have ew := quad_rows w hw _ _ _ _ hw4
  simp only [Rows4, Rows, initRoundsSseOut, xmm_decR, xmm_half4Out, quad] at ex ey ez ew ⊢
  exact ⟨ex, ey, ez, ew⟩

set_option maxHeartbeats 1000000 in
theorem rows_initRoundsAvx2Out (g : VG.X86_64.State) (x x' y y' z z' w w' : List chacha20.Word)
    (hx : x.length = 16) (hx' : x'.length = 16) (hy : y.length = 16) (hy' : y'.length = 16)
    (hz : z.length = 16) (hz' : z'.length = 16) (hw : w.length = 16) (hw' : w'.length = 16)
    (h : Rows8 g x x' y y' z z' w w') :
    Rows8 (initRoundsAvx2Out g) (chacha20.innerBlock x) (chacha20.innerBlock x') (chacha20.innerBlock y)
      (chacha20.innerBlock y') (chacha20.innerBlock z) (chacha20.innerBlock z') (chacha20.innerBlock w)
      (chacha20.innerBlock w') := by
  obtain ⟨⟨hx4, h0, h1, h2, h3⟩, ⟨hy4, h4, h5, h6, h7⟩, ⟨hz4, h8, h9, h10, h11⟩, ⟨hw4, h12, h13, h14, h15⟩⟩ := h
  have ex := quad_rows x hx _ _ _ _ hx4
  have ey := quad_rows y hy _ _ _ _ hy4
  have ez := quad_rows z hz _ _ _ _ hz4
  have ew := quad_rows w hw _ _ _ _ hw4
  have ex' := quad_rows x' hx' _ _ _ _ ⟨h0, h1, h2, h3⟩
  have ey' := quad_rows y' hy' _ _ _ _ ⟨h4, h5, h6, h7⟩
  have ez' := quad_rows z' hz' _ _ _ _ ⟨h8, h9, h10, h11⟩
  have ew' := quad_rows w' hw' _ _ _ _ ⟨h12, h13, h14, h15⟩
  simp only [Rows8, Rows2, Rows, initRoundsAvx2Out, xmm_decR, ymmHi_decR, xmm_half4OutY, ymmHi_half4OutY, quad]
    at ex ey ez ew ex' ey' ez' ew' ⊢
  exact ⟨⟨ex, ex'⟩, ⟨ey, ey'⟩, ⟨ez, ez'⟩, ⟨ew, ew'⟩⟩

/-- The rows after `j` double rounds on four blocks with SSE4.1, as
`initRoundsSse_loop` leaves them for `j` 10. -/
theorem rows_initRoundsSseOut_iter (g : VG.X86_64.State) (x y z w : List chacha20.Word) (hx : x.length = 16)
    (hy : y.length = 16) (hz : z.length = 16) (hw : w.length = 16) (h : Rows4 g x y z w) (j : Nat) :
    Rows4 (initRoundsSseOut^[j] g) (chacha20.innerBlock^[j] x) (chacha20.innerBlock^[j] y)
      (chacha20.innerBlock^[j] z) (chacha20.innerBlock^[j] w) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact rows_initRoundsSseOut _ _ _ _ _ (by rw [iterate_length, hx]) (by rw [iterate_length, hy])
      (by rw [iterate_length, hz]) (by rw [iterate_length, hw]) ih

/-- The rows after `j` double rounds on eight blocks with AVX2. -/
theorem rows_initRoundsAvx2Out_iter (g : VG.X86_64.State) (x x' y y' z z' w w' : List chacha20.Word)
    (hx : x.length = 16) (hx' : x'.length = 16) (hy : y.length = 16) (hy' : y'.length = 16)
    (hz : z.length = 16) (hz' : z'.length = 16) (hw : w.length = 16) (hw' : w'.length = 16)
    (h : Rows8 g x x' y y' z z' w w') (j : Nat) :
    Rows8 (initRoundsAvx2Out^[j] g) (chacha20.innerBlock^[j] x) (chacha20.innerBlock^[j] x')
      (chacha20.innerBlock^[j] y) (chacha20.innerBlock^[j] y') (chacha20.innerBlock^[j] z)
      (chacha20.innerBlock^[j] z') (chacha20.innerBlock^[j] w) (chacha20.innerBlock^[j] w') := by
  induction j with
  | zero => exact h
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact rows_initRoundsAvx2Out _ _ _ _ _ _ _ _ _ (by rw [iterate_length, hx]) (by rw [iterate_length, hx'])
      (by rw [iterate_length, hy]) (by rw [iterate_length, hy']) (by rw [iterate_length, hz])
      (by rw [iterate_length, hz']) (by rw [iterate_length, hw]) (by rw [iterate_length, hw']) ih

/-! ## What the init rounds leave alone -/

/-- The init rounds, run `j` times, change no general-purpose register but
`r10`, no static, and no memory but the spill slot. -/
theorem frame_initRoundsSseOut_iter (j : Nat) (g : VG.X86_64.State) (r : Reg) (hr : r ≠ .r10) :
    (initRoundsSseOut^[j] g).gpr r = g.gpr r ∧ (initRoundsSseOut^[j] g).syms = g.syms ∧
      (initRoundsSseOut^[j] g).rd = g.rd ∧ (initRoundsSseOut^[j] g).wr = g.wr ∧
      ∃ v : BitVec 128, (initRoundsSseOut^[j + 1] g).mem = g.mem.writeW (spillAt g 80) v := by
  have hg : ∀ g, (initRoundsSseOut g).gpr r = g.gpr r := fun g => by
    simp only [initRoundsSseOut, gpr_decR, gpr_half4Out, hr, ↓reduceIte]
  have hb : ∀ j, spillAt (initRoundsSseOut^[j] g) 80 = spillAt g 80 := fun j =>
    iter_eq_of (fun g => spillAt g 80) (fun g => by simp only [initRoundsSseOut, spillAt_decR, spillAt_half4Out]) j g
  refine ⟨iter_eq_of (fun g => g.gpr r) hg j g, iter_eq_of (f := initRoundsSseOut) (·.syms) (fun g => rfl) j g,
    iter_eq_of (f := initRoundsSseOut) (·.rd) (fun g => rfl) j g,
    iter_eq_of (f := initRoundsSseOut) (·.wr) (fun g => rfl) j g, ?_⟩
  have hm : ∀ g, (initRoundsSseOut g).mem = g.mem.writeW (spillAt g 80) (spillRow (quad colV g.xmm)) :=
    fun g => by
    simp only [initRoundsSseOut, mem_decR, mem_half4Out, spillAt_half4Out, xmm_half4Out, writeW_writeW]
  induction j with
  | zero => exact ⟨_, hm g⟩
  | succ j ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨spillRow (quad colV (initRoundsSseOut^[j + 1] g).xmm), ?_⟩
    rw [Function.iterate_succ_apply' _ (j + 1), hm, hv, hb (j + 1), writeW_writeW]

/-- The same with AVX2, the slot 32 bytes. -/
theorem frame_initRoundsAvx2Out_iter (j : Nat) (g : VG.X86_64.State) (r : Reg) (hr : r ≠ .r10) :
    (initRoundsAvx2Out^[j] g).gpr r = g.gpr r ∧ (initRoundsAvx2Out^[j] g).syms = g.syms ∧
      (initRoundsAvx2Out^[j] g).rd = g.rd ∧ (initRoundsAvx2Out^[j] g).wr = g.wr ∧
      ∃ v : BitVec 256, (initRoundsAvx2Out^[j + 1] g).mem = g.mem.writeW (spillAt g 128) v := by
  have hg : ∀ g, (initRoundsAvx2Out g).gpr r = g.gpr r := fun g => by
    simp only [initRoundsAvx2Out, gpr_decR, gpr_half4OutY, hr, ↓reduceIte]
  have hb : ∀ j, spillAt (initRoundsAvx2Out^[j] g) 128 = spillAt g 128 := fun j =>
    iter_eq_of (fun g => spillAt g 128) (fun g => by simp only [initRoundsAvx2Out, spillAt_decR, spillAt_half4OutY])
      j g
  refine ⟨iter_eq_of (fun g => g.gpr r) hg j g, iter_eq_of (f := initRoundsAvx2Out) (·.syms) (fun g => rfl) j g,
    iter_eq_of (f := initRoundsAvx2Out) (·.rd) (fun g => rfl) j g,
    iter_eq_of (f := initRoundsAvx2Out) (·.wr) (fun g => rfl) j g, ?_⟩
  have hm : ∀ g, (initRoundsAvx2Out g).mem =
      g.mem.writeW (spillAt g 128) (spillRow (quad colV g.ymmHi) ++ spillRow (quad colV g.xmm)) := fun g => by
    simp only [initRoundsAvx2Out, mem_decR, mem_half4OutY, spillAt_half4OutY, xmm_half4OutY, ymmHi_half4OutY,
      writeW_writeW]
  induction j with
  | zero => exact ⟨_, hm g⟩
  | succ j ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨spillRow (quad colV (initRoundsAvx2Out^[j + 1] g).ymmHi) ++
      spillRow (quad colV (initRoundsAvx2Out^[j + 1] g).xmm), ?_⟩
    rw [Function.iterate_succ_apply' _ (j + 1), hm, hv, hb (j + 1), writeW_writeW]

end rind.x86_64.chacha20poly1305asm
