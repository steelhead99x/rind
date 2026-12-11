module
public import Rind.X86_64.GcmInitAvx2
public import Rind.X86_64.VaesRound
public import Rind.GcmSpec
public import RindIsa.X86_64.AesGcmAvx2
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.vale
open Rind.X86_64.AesGcmAvx2

/-!
# AES round loops in the AVX2 update kernels

The first encrypting batch runs four vector rounds per iteration. The two
tail loops in both kernels run two. Each iteration broadcasts the same
round key into both lanes and advances its schedule pointer by 16 bytes.
-/

namespace rind.x86_64.aesgcmavx2asm

def roundRegs (four : Bool) : List XReg :=
  [.xmm12, .xmm13] ++ if four then [.xmm14, .xmm15] else []

def roundBody (four : Bool) : List Ins :=
  [.vg (.vbroadcasti128 .xmm2 (m .rax 0))] ++
    (roundRegs four).map (fun r => v (.vbin .vaesenc .l256 r r .xmm2)) ++
    [.vg (.alu .add .rax (.imm 16)), .vg (.alu .cmp .r11 (.reg .rax))]

theorem first_round_body : roundBody true = EncUpdate.vaesencLoopFirst4Vecs := rfl

theorem tail_round_bodies :
    roundBody false = EncUpdate.vaesencLoopTail1 ∧ roundBody false = EncUpdate.vaesencLoopTail2 ∧
    roundBody false = DecUpdate.vaesencLoopTail1 ∧ roundBody false = DecUpdate.vaesencLoopTail2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The mask that reverses the bytes of each GCTR counter block. -/
def counterMask : Quad32 := 0x000102030405060708090a0b0c0d0e0f#128

private theorem static_mask : Rind.X86_64.static128 bswapMask = some counterMask := rfl

private theorem static_pattern :
    Rind.X86_64.static256 ctrPattern = some ((0#96 ++ 1#32) ++ 0#128) := rfl

private theorem lane_setReg (s : G) (r : Reg) (x : BitVec 64) (v : XReg) (i : Nat) :
    (s.setReg r x).lane v i = s.lane v i := rfl

private theorem lane_arithFlags (s : G) (x : BitVec 64) (cf ofl : Bool) (v : XReg) (i : Nat) :
    (arithFlags s x cf ofl).lane v i = s.lane v i := rfl

private theorem initLo (x : Quad32) :
    XBinOp.eval .paddd x (((0#96 ++ 1#32) ++ 0#128).extractLsb' 0 128) = inc32 x 0 :=
  vaes.paddd_inc32 x 0

private theorem initHi (x : Quad32) :
    XBinOp.eval .paddd x (((0#96 ++ 1#32) ++ 0#128).extractLsb' 128 128) = inc32 x 1 :=
  vaes.paddd_inc32 x 1

/-- The entry block after the stack save, shared by encrypt and decrypt.
The input and output pointers alias, and the low dwords of the counter lanes
hold consecutive counters in the arithmetic byte order. -/
theorem setup (s : S)
    (hs : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8 + 16) 16)
    (hc : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8) 16)
    (hk : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rcx) 16)
    (hl : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rcx + s.vg.gpr .rsi * 4 + 96) 16) :
    ∃ out trace, execBlock I (EncUpdate.begin.drop 1) s = some (out, trace) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      out.vg.gpr .r12 = s.vg.gpr .r8 + 16 ∧ out.vg.gpr .r10 = s.vg.gpr .rsi ∧
      out.vg.gpr .rsi = s.vg.gpr .rdi ∧ out.vg.gpr .r11 = s.vg.gpr .rcx + s.vg.gpr .rsi * 4 + 96 ∧
      (∀ r, r ≠ .r12 → r ≠ .r10 → r ≠ .rsi → r ≠ .r11 → out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.lane .xmm1 0 = reverseBytesQuad32 (s.vg.mem.readW (s.vg.gpr .r8 + 16) 128) ∧
      out.vg.lane .xmm1 1 = 0 ∧
      (∀ i < 2, out.vg.lane .xmm0 i = counterMask ∧
        out.vg.lane .xmm9 i = s.vg.mem.readW (s.vg.gpr .rcx) 128 ∧
        out.vg.lane .xmm10 i = s.vg.mem.readW (s.vg.gpr .rcx + s.vg.gpr .rsi * 4 + 96) 128 ∧
        out.vg.lane .xmm11 i = inc32 (reverseBytesQuad32 (s.vg.mem.readW (s.vg.gpr .r8) 128)) i) ∧
      out.vg.cf = some (decide ((s.vg.gpr .rdx).toNat < 127)) ∧
      out.vg.zf = some (s.vg.gpr .rdx - 127 == 0) := by
  change InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8 + 16#64) 16 at hs
  change InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rcx + s.vg.gpr .rsi * 4#64 + 96#64) 16 at hl
  refine ⟨?_, ?_, ?_, ?_⟩
  pick_goal 3
  · run_block [EncUpdate.begin, List.drop_succ_cons, List.drop_zero, m, ms, v,
      State.ea, static_mask, static_pattern, gpr_setReg, setV_gpr, vexec_gpr,
      show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 16 = 16#64 from rfl,
      show BitVec.ofInt 64 96 = 96#64 from rfl, reduceCtorEq, ↓reduceIte,
      show ∀ x : BitVec 64, x + 0#64 = x from BitVec.add_zero,
      readSrc, srcAddrs, execAlu, Option.bind_some,
      State.load128, rd_setReg, wr_setReg, mem_setReg, vexec_rd, vexec_wr, vexec_mem,
      setV_rd, setV_wr, setV_mem, hs, hc, hk, hl, ite_true]
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · intro r h12 h10 hsi h11
      simp only [gpr_arithFlags, gpr_setReg, vexec_gpr, setV_gpr, h12, h10, hsi, h11, ↓reduceIte]
    · lanes [lane_arithFlags, lane_setReg, counterMask, vaes.pshufb_bswap]
      rfl
    · lanes [lane_arithFlags, lane_setReg]
    · intro i hi
      interval_cases i <;>
        lanes [lane_arithFlags, lane_setReg, initLo, initHi, counterMask, vaes.pshufb_bswap, true_and, and_true] <;>
        rfl

/-- The common counter setup before the first and later bulk batches. -/
def counterBatch : List Ins := EncUpdate.cryptLoop4x.take 13

theorem bulk_counter_batches :
    counterBatch = (EncUpdate.begin_1.drop 2).take 13 ∧
    counterBatch = DecUpdate.cryptLoop4x.take 13 := ⟨rfl, rfl⟩

private theorem inc2blocks_bits :
    Rind.X86_64.static256 inc2blocks = some ((0#96 ++ 2#32) ++ (0#96 ++ 2#32)) := rfl

private theorem stepLo (x : Quad32) :
    XBinOp.eval .paddd x (((0#96 ++ 2#32) ++ (0#96 ++ 2#32)).extractLsb' 0 128) = inc32 x 2 :=
  vaes.paddd_inc32 x 2

private theorem stepHi (x : Quad32) :
    XBinOp.eval .paddd x (((0#96 ++ 2#32) ++ (0#96 ++ 2#32)).extractLsb' 128 128) = inc32 x 2 :=
  vaes.paddd_inc32 x 2

private theorem counter_regs :
    (roundRegs true)[0]! = .xmm12 ∧ (roundRegs true)[1]! = .xmm13 ∧
    (roundRegs true)[2]! = .xmm14 ∧ (roundRegs true)[3]! = .xmm15 := ⟨rfl, rfl, rfl, rfl⟩

/-- The first and subsequent eight-block batches prepare the same sequence
of GCTR counters. The next counter pair remains in byte-reversed order. -/
theorem bulk_counter_batch (s : S) (icb : Quad32) (j : Nat) (key : Quad32)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = counterMask)
    (hc : ∀ i < 2, s.vg.lane .xmm11 i = inc32 icb (j + i))
    (hk : ∀ i < 2, s.vg.lane .xmm9 i = key) :
    ∃ out, execBlock I counterBatch s = some (out, [.addr 0]) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ r ∉ .xmm2 :: .xmm11 :: roundRegs true, ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      (∀ i < 2, out.vg.lane .xmm11 i = inc32 icb (j + 8 + i)) ∧
      ∀ k < 4, ∀ i < 2,
        out.vg.lane (roundRegs true)[k]! i = reverseBytesQuad32 (inc32 icb (j + 2 * k + i)) ^^^ key := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [counterBatch, EncUpdate.cryptLoop4x, v, List.take_succ_cons, List.take_zero, inc2blocks_bits]
    rfl
  · refine ⟨by keeps, by simp only [vexec_mem, setV_mem], ?_, ?_, ?_⟩
    · intro r hr i
      simp only [roundRegs, ite_true, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false, not_or] at hr
      obtain ⟨h2, h11, h12, h13, h14, h15⟩ := hr
      lanes
    · intro i hi
      interval_cases i <;>
        lanes [hc 0 (by decide), hc 1 (by decide)] <;>
        (repeat first | rw [stepLo] | rw [stepHi]) <;>
        simp only [inc32_inc32, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]
    · intro k hk' i hi
      interval_cases k <;> interval_cases i <;>
        lanes [counter_regs.1, counter_regs.2.1, counter_regs.2.2.1, counter_regs.2.2.2,
          hc 0 (by decide), hc 1 (by decide), hm 0 (by decide), hm 1 (by decide),
          hk 0 (by decide), hk 1 (by decide), counterMask, vaes.pshufb_bswap] <;>
        (repeat first | rw [stepLo] | rw [stepHi]) <;>
        simp only [Nat.reduceMul, inc32_inc32, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]

private theorem ea_rax (s : G) : s.ea (m .rax 0) = s.gpr .rax := by
  simp [State.ea, m]

private theorem load_round_key (s : G) (hp : InRegions (s.rd ++ s.wr) (s.gpr .rax) 16) :
    s.load128 (s.gpr .rax) = some (s.mem.readW (s.gpr .rax) 128) := by
  simp [State.load128, hp]

theorem cmp_eq (a b : BitVec 64) : (a - b == 0) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor <;> intro h <;> bv_omega

theorem shiftRows_subBytes (x : Quad32) :
    subBytes (shiftRows x) = shiftRows (subBytes x) := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_subBytes _ hi, byte_shiftRows _ hi, byte_shiftRows _ hi, byte_subBytes _ (by omega)]

/-- The schedule loop changes only the key cursor, flags, and its vector
registers. Its branch compares the advanced cursor to the final key. -/
theorem round_step (four : Bool) (s : S) (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rax) 16) :
    ∃ out, execBlock I (roundBody four) s = some (out, [.addr (s.vg.gpr .rax)]) ∧
      out.vg.gpr .rax = s.vg.gpr .rax + 16#64 ∧
      (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      I.eval (.vg .ne) out = some (s.vg.gpr .r11 != s.vg.gpr .rax + 16#64) ∧
      (∀ r ∉ .xmm2 :: roundRegs four, ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      (∀ r ∈ roundRegs four, ∀ i < 2,
        out.vg.lane r i = evalRound (s.vg.lane r i) (s.vg.mem.readW (s.vg.gpr .rax) 128)) ∧
      out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo := by
  cases four <;> refine ⟨?_, ?_, ?_⟩
  case false.refine_2 | true.refine_2 =>
    run_block [roundBody, roundRegs, v, ea_rax, load_round_key _ hp,
      List.map_cons, List.map_nil, ite_true, ite_false, Bool.false_eq_true,
      execAlu, readSrc, Option.bind_some, gpr_arithFlags, gpr_setReg, vexec_gpr, setV_gpr]
    rfl
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · simp
    · intro r hr
      simp [gpr_setReg, hr, gpr_arithFlags, vexec_gpr, setV_gpr]
    · simp only [mem_arithFlags, mem_setReg, setV_mem, vexec_mem]
    · simp only [rd_arithFlags, rd_setReg, setV_rd, vexec_rd]
    · simp only [wr_arithFlags, wr_setReg, setV_wr, vexec_wr]
    · simp only [Rind.X86_64.eval, VG.X86_64.eval, zf_arithFlags, Option.map_some, cmp_eq, bne,
        show Reg.r11 ≠ Reg.rax by decide, ite_false]
      rfl
    · intro r hr i
      simp [roundRegs, not_or] at hr
      obtain ⟨h2, h12, hrest⟩ := hr
      try obtain ⟨h13, h14, h15⟩ := hrest
      lanes [lane_setReg, lane_arithFlags]
    · intro r hr i hi
      simp [roundRegs] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        interval_cases i <;>
        lanes [lane_setReg, lane_arithFlags, vaes.aesenc_eq, evalRound, shiftRows_subBytes]

/-- The byte address of round key `j` in the AES-NI schedule. -/
def roundAddr (base : Addr) (j : Nat) : Addr := base + BitVec.ofNat 64 (16 * j)

private theorem roundAddr_succ (base : Addr) (j : Nat) :
    roundAddr base (j + 1) = roundAddr base j + 16#64 := by
  simp [roundAddr, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

private theorem roundAddr_inj (base : Addr) {j k : Nat} (hj : j ≤ 14) (hk : k ≤ 14) :
    roundAddr base j = roundAddr base k ↔ j = k := by
  constructor
  · intro h
    have he : BitVec.ofNat 64 (16 * j) = BitVec.ofNat 64 (16 * k) := by
      unfold roundAddr at h
      bv_omega
    have hn := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16 * j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 16 * k < 2 ^ 64 by omega)] at hn
    omega
  · exact fun h => congrArg (roundAddr base) h

structure RoundInvariant (readLane : S → XReg → Nat → Quad32) (frame : S → α) (regs : List XReg) (scratch : XReg)
    (width : Nat) (s₀ : S) (base : Addr) (ks : List Quad32) (j : Nat) (s : S) : Prop where
  cursor : s.vg.gpr .rax = roundAddr base (j + 1)
  gpr : ∀ r ≠ .rax, s.vg.gpr r = s₀.vg.gpr r
  mem : s.vg.mem = s₀.vg.mem
  rd : s.vg.rd = s₀.vg.rd
  wr : s.vg.wr = s₀.vg.wr
  frame_eq : frame s = frame s₀
  outside : ∀ r ∉ scratch :: regs, ∀ i, readLane s r i = readLane s₀ r i
  lanes : ∀ r ∈ regs, ∀ i < width, readLane s r i = evalRounds (readLane s₀ r i) ks j

/-- A round loop advancing a cursor through the middle keys of the schedule. -/
theorem schedule_loop (readLane : S → XReg → Nat → Quad32) (frame : S → α) (regs : List XReg) (scratch : XReg)
    (width : Nat) (body : List Ins)
    (runStep : ∀ st : S, InRegions (st.vg.rd ++ st.vg.wr) (st.vg.gpr .rax) 16 →
      ∃ out, execBlock I body st = some (out, [.addr (st.vg.gpr .rax)]) ∧
        out.vg.gpr .rax = st.vg.gpr .rax + 16#64 ∧
        (∀ r ≠ .rax, out.vg.gpr r = st.vg.gpr r) ∧
        out.vg.mem = st.vg.mem ∧ out.vg.rd = st.vg.rd ∧ out.vg.wr = st.vg.wr ∧
        frame out = frame st ∧
        I.eval (.vg .ne) out = some (st.vg.gpr .r11 != st.vg.gpr .rax + 16#64) ∧
        (∀ r ∉ scratch :: regs, ∀ i, readLane out r i = readLane st r i) ∧
        ∀ r ∈ regs, ∀ i < width, readLane out r i = evalRound (readLane st r i) (st.vg.mem.readW (st.vg.gpr .rax) 128))
    (s : S) (base : Addr) (alg : Algorithm) (ks : List Quad32)
    (hfirst : s.vg.gpr .rax = roundAddr base 1) (hlast : s.vg.gpr .r11 = roundAddr base (nr alg))
    (hread : ∀ j, 1 ≤ j → j < nr alg →
      InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base j) 16)
    (hkey : ∀ j, 1 ≤ j → j < nr alg → s.vg.mem.readW (roundAddr base j) 128 = ks[j]!) :
    ∃ out, Exec I (.loop (.block body) (.vg .ne)) s
        (loopTrace (fun j => [.addr (roundAddr base (j + 1))]) 1 0 (nr alg - 2)) out ∧
      out.vg.gpr .rax = roundAddr base (nr alg) ∧
      (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      frame out = frame s ∧
      (∀ r ∉ scratch :: regs, ∀ i, readLane out r i = readLane s r i) ∧
      ∀ r ∈ regs, ∀ i < width, readLane out r i = evalRounds (readLane s r i) ks (nr alg - 1) := by
  let inv := RoundInvariant readLane frame regs scratch width s base ks
  have hmin : 2 ≤ nr alg := by cases alg <;> decide
  have hmax : nr alg ≤ 14 := by cases alg <;> decide
  have step (j : Nat) (st : S) (h : inv j st) (hj : j + 1 < nr alg) :
      ∃ out, Exec I (.block body) st [.addr (roundAddr base (j + 1))] out ∧
        I.eval (.vg .ne) out = some (decide (j + 2 < nr alg)) ∧ inv (j + 1) out := by
    obtain ⟨out, hx, hp, hg, hm, hr, hw, hf, hc, ho, hl⟩ :=
      runStep st (by rw [h.rd, h.wr, h.cursor]; exact hread _ (by omega) hj)
    rw [h.cursor] at hx hp hc
    rw [← roundAddr_succ] at hp hc
    refine ⟨out, Exec.block hx, ?_, hp, fun r hr => (hg r hr).trans (h.gpr r hr),
      hm.trans h.mem, hr.trans h.rd, hw.trans h.wr, hf.trans h.frame_eq,
      fun r hr i => (ho r hr i).trans (h.outside r hr i), ?_⟩
    · rw [hc, h.gpr .r11 (by decide), hlast]
      have he := roundAddr_inj base hmax (by omega : j + 1 + 1 ≤ 14)
      by_cases hn : nr alg = j + 1 + 1
      · simp [he.mpr hn, show ¬ j + 2 < nr alg by omega]
      · have hne : roundAddr base (nr alg) ≠ roundAddr base (j + 1 + 1) := fun e => hn (he.mp e)
        simp [hne, show j + 2 < nr alg by omega]
    · intro r hr i hi
      rw [hl r hr i hi, h.lanes r hr i hi, h.mem, h.cursor, hkey _ (by omega) hj]
      rfl
  have hstart : inv 0 s := ⟨hfirst, fun _ _ => rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨out, hx, hf⟩ := loop_ok inv (fun j => j + 1 < nr alg) (fun j => decide (j + 2 < nr alg))
    (fun j => [.addr (roundAddr base (j + 1))]) 1 step (nr alg - 2) 0 s hstart
    (fun i hi => by omega) (fun i hi => by simp; omega) (by simp; omega)
  change inv (0 + 1 * (nr alg - 2 + 1)) out at hf
  rw [show 0 + 1 * (nr alg - 2 + 1) = nr alg - 1 by omega] at hf
  refine ⟨out, hx, ?_, hf.gpr, hf.mem, hf.rd, hf.wr, hf.frame_eq, hf.outside, hf.lanes⟩
  rw [hf.cursor, Nat.sub_add_cancel (by omega)]

/-- Each AVX2 schedule loop executes exactly the middle AES rounds for the
chosen key size on every active lane, without writing memory. -/
theorem round_loop (four : Bool) (s : S) (base : Addr) (alg : Algorithm) (ks : List Quad32)
    (hfirst : s.vg.gpr .rax = roundAddr base 1) (hlast : s.vg.gpr .r11 = roundAddr base (nr alg))
    (hread : ∀ j, 1 ≤ j → j < nr alg →
      InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base j) 16)
    (hkey : ∀ j, 1 ≤ j → j < nr alg → s.vg.mem.readW (roundAddr base j) 128 = ks[j]!) :
    ∃ out, Exec I (.loop (.block (roundBody four)) (.vg .ne)) s
        (loopTrace (fun j => [.addr (roundAddr base (j + 1))]) 1 0 (nr alg - 2)) out ∧
      out.vg.gpr .rax = roundAddr base (nr alg) ∧
      (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      (∀ r ∉ .xmm2 :: roundRegs four, ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      ∀ r ∈ roundRegs four, ∀ i < 2,
        out.vg.lane r i = evalRounds (s.vg.lane r i) ks (nr alg - 1) := by
  obtain ⟨out, run, ax, gp, mem, rd, wr, fr, outside, lanes⟩ :=
    schedule_loop (fun st => st.vg.lane) (fun st => (st.vg.mxcsr, st.lo)) (roundRegs four) .xmm2 2
      (roundBody four) (by
      intro st hr
      obtain ⟨out, run, ax, gp, mem, rd, wr, cond, outside, lanes, mx, lo⟩ := round_step four st hr
      exact ⟨out, run, ax, gp, mem, rd, wr, by rw [mx, lo], cond, outside, lanes⟩)
      s base alg ks hfirst hlast hread hkey
  exact ⟨out, run, ax, gp, mem, rd, wr, congrArg Prod.fst fr, congrArg Prod.snd fr, outside, lanes⟩

private theorem tail_final (s : S) :
    ∃ out, execBlock I (EncUpdate.vaesencLoopTail2_1.take 2) s = some (out, []) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ r ∉ roundRegs false, ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      ∀ r ∈ roundRegs false, ∀ i < 2,
        out.vg.lane r i = shiftRows (subBytes (s.vg.lane r i)) ^^^ s.vg.lane .xmm10 i := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.vaesencLoopTail2_1, v, List.take_succ_cons, List.take_zero]
    rfl
  · refine ⟨by keeps, by simp only [vexec_mem], ?_, ?_⟩
    · intro r hr i
      simp only [roundRegs, Bool.false_eq_true, ite_false, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or] at hr
      obtain ⟨h₁₂, h₁₃⟩ := hr
      lanes
    intro r hr i hi
    simp [roundRegs] at hr
    rcases hr with rfl | rfl <;> interval_cases i <;>
      lanes [vaes.aesenclast_eq, shiftRows_subBytes]

/-- After the initial key XOR, the middle round loop and final rounds of
each tail produce Vale's AES cipher on the four input blocks. -/
theorem tail_cipher (s : S) (base : Addr) (alg : Algorithm) (ks : List Quad32)
    (input : XReg → Nat → Quad32)
    (hfirst : s.vg.gpr .rax = roundAddr base 1) (hlast : s.vg.gpr .r11 = roundAddr base (nr alg))
    (hread : ∀ j, 1 ≤ j → j < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base j) 16)
    (hkey : ∀ j, 1 ≤ j → j < nr alg → s.vg.mem.readW (roundAddr base j) 128 = ks[j]!)
    (hinit : ∀ r ∈ roundRegs false, ∀ i < 2, s.vg.lane r i = input r i ^^^ ks[0]!)
    (hkeyLast : ∀ i < 2, s.vg.lane .xmm10 i = ks[nr alg]!) :
    ∃ mid out tr, Exec I (.loop (.block (roundBody false)) (.vg .ne)) s tr mid ∧
      execBlock I (EncUpdate.vaesencLoopTail2_1.take 2) mid = some (out, []) ∧
      out.vg.gpr .rax = roundAddr base (nr alg) ∧ (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      (∀ r ∉ .xmm2 :: roundRegs false, ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      ∀ r ∈ roundRegs false, ∀ i < 2, out.vg.lane r i = evalCipher alg (input r i) ks := by
  obtain ⟨st, hx, ax, gp, hm, rd, wr, mx, lo, ho, hr⟩ := round_loop false s base alg ks hfirst hlast hread hkey
  obtain ⟨out, hdone, k, hm', fo, hl⟩ := tail_final st
  refine ⟨st, out, _, hx, hdone,
    by rw [k.gpr, ax], fun r h => by rw [k.gpr, gp r h], hm'.trans hm, k.rd.trans rd, k.wr.trans wr,
    k.mxcsr.trans mx, k.lo.trans lo, fun r h i => by
      rw [fo r (fun h' => h (List.mem_cons_of_mem _ h')) i, ho r h i], ?_⟩
  intro r hreg i hi
  rw [hl r hreg i hi, hr r hreg i hi, hinit r hreg i hi, ho .xmm10 (by decide) i, hkeyLast i hi]
  rfl

def bulkRound (d : Int) : List Ins :=
  .vg (.vbroadcasti128 .xmm2 (m .r11 d)) ::
    (roundRegs true).map (fun r => v (.vbin .vaesenc .l256 r r .xmm2))

theorem bulkRound_run (s : S) (d : Int)
    (h : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r11 d)) 16) :
    let addr := s.vg.ea (m .r11 d)
    let key := s.vg.mem.readW addr 128
    ∃ out, execBlock I (bulkRound d) s = some (out, [.addr addr]) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧ out.vg.cf = s.vg.cf ∧ out.vg.zf = s.vg.zf ∧
      (∀ r ∉ .xmm2 :: roundRegs true, ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      ∀ r ∈ roundRegs true, ∀ i < 2,
        out.vg.lane r i = mixColumns (shiftRows (subBytes (s.vg.lane r i))) ^^^ key := by
  dsimp only
  have hl : s.vg.load128 (s.vg.ea (m .r11 d)) = some (s.vg.mem.readW (s.vg.ea (m .r11 d)) 128) :=
    by simp only [State.load128, h, ite_true]
  have regs : roundRegs true = [.xmm12, .xmm13, .xmm14, .xmm15] := rfl
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [bulkRound, roundRegs, v, hl]
    rfl
  · refine ⟨by keeps, by simp only [vexec_mem, setV_mem], rfl, rfl, ?_, ?_⟩
    · intro r hr i
      simp only [regs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h₂, h₁₂, h₁₃, h₁₄, h₁₅⟩ := hr
      lanes
    · intro r hr i hi
      simp [regs] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> interval_cases i <;>
        lanes [vaes.aesenc_eq, shiftRows_subBytes]

/-- The unrolled bulk schedule has two prefixes of two rounds each. The
first is used by AES-256, and the second by AES-192 and AES-256. -/
def bulkRoundPrefix (longest : Bool) : List Ins :=
  if longest then EncUpdate.cryptLoop4x_2 else EncUpdate.aes192

theorem bulk_round_prefix_eq (longest : Bool) :
    bulkRoundPrefix longest = (if longest then DecUpdate.cryptLoop4x_2 else DecUpdate.aes192) := by
  cases longest <;> rfl

theorem bulk_round_prefix (longest : Bool) (s : S)
    (h₁ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r11 (if longest then -208 else -176))) 16)
    (h₂ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r11 (if longest then -192 else -160))) 16) :
    let a₁ := s.vg.ea (m .r11 (if longest then -208 else -176))
    let a₂ := s.vg.ea (m .r11 (if longest then -192 else -160))
    let k₁ := s.vg.mem.readW a₁ 128
    let k₂ := s.vg.mem.readW a₂ 128
    ∃ out, execBlock I (bulkRoundPrefix longest) s = some (out, [.addr a₁, .addr a₂]) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧ out.vg.cf = s.vg.cf ∧ out.vg.zf = s.vg.zf ∧
      (∀ r ∉ .xmm2 :: roundRegs true, ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      ∀ r ∈ roundRegs true, ∀ i < 2,
        out.vg.lane r i =
          mixColumns (shiftRows (subBytes (mixColumns (shiftRows (subBytes (s.vg.lane r i))) ^^^ k₁))) ^^^ k₂ := by
  dsimp only
  let d₁ : Int := if longest then -208 else -176
  let d₂ : Int := if longest then -192 else -160
  have e : bulkRoundPrefix longest = bulkRound d₁ ++ bulkRound d₂ := by cases longest <;> rfl
  obtain ⟨a, ha, ka, ma, ca, za, fa, ra⟩ := bulkRound_run s d₁ h₁
  have ea : a.vg.ea (m .r11 d₂) = s.vg.ea (m .r11 d₂) := by simp only [State.ea, ka.gpr]
  obtain ⟨out, ho, ko, mo, co, zo, fo, ro⟩ := bulkRound_run a d₂ (by rwa [ka.rd, ka.wr, ea])
  rw [e]
  exact ⟨out, by simpa only [ea, List.cons_append, List.nil_append] using execBlock_app ha ho,
    ka.trans ko, mo.trans ma, co.trans ca, zo.trans za,
    fun r hr i => (fo r hr i).trans (fa r hr i),
    fun r hr i hi => by rw [ro r hr i hi, ra r hr i hi, ma, ea]⟩

/-- A nonempty AVX2 remainder selects the four-block tail with carry clear.
The power pointer skips the descending powers above the remainder's length. -/
theorem tail_select (s : S) :
    ∃ out, execBlock I EncUpdate.cryptLoop4xDone_1 s = some (out, []) ∧
      out.vg.gpr .r8 = s.vg.gpr .r9 + 128 - s.vg.gpr .rdx ∧
      (∀ r ≠ .r8, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.lo = s.lo ∧ out.vg.mxcsr = s.vg.mxcsr ∧
      out.vg.cf = some (decide ((s.vg.gpr .rdx).toNat < 64)) ∧
      out.vg.zf = some (s.vg.gpr .rdx == 64) ∧
      (∀ r ∉ [.xmm5, .xmm6, .xmm7], ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      ∀ i < 2, out.vg.lane .xmm5 i = 0#128 ∧ out.vg.lane .xmm6 i = 0#128 ∧ out.vg.lane .xmm7 i = 0#128 := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.cryptLoop4xDone_1, v, m, readSrc, srcAddrs, execAlu, State.ea,
      show BitVec.ofInt 64 128 = 128#64 from rfl, BitVec.add_zero, reduceCtorEq, ite_false,
      gpr_setReg, vexec_gpr, gpr_arithFlags]
    rfl
  · refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro r hr
      simp only [gpr_arithFlags, gpr_setReg, vexec_gpr, hr, ite_false]
    · exact congrArg some (cmp_eq _ _)
    · intro r hr i
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h₅, h₆, h₇⟩ := hr
      lanes [lane_arithFlags, lane_setReg]
    · intro i hi
      interval_cases i <;> lanes [lane_arithFlags, lane_setReg, BitVec.xor_self, and_self,
        show (0 : Quad32) = 0#128 from rfl]

def tailCounterPair (d : XReg) : List Ins :=
  [v (.vbin .vpshufb .l256 d .xmm11 .xmm0), .rip (.vbin .vpaddd .l256 .xmm11 .xmm11) inc2blocksName inc2blocks]

def tailShuffleState (s : S) (d : XReg) : S :=
  let vg := s.vg.setV .l256 d
    (reverseBytesQuad32 (s.vg.lane .xmm11 0)) (reverseBytesQuad32 (s.vg.lane .xmm11 1))
  { s with vg }

def tailPairState (s : S) (d : XReg) : S :=
  let vg := (tailShuffleState s d).vg.setV .l256 .xmm11
    (inc32 (s.vg.lane .xmm11 0) 2) (inc32 (s.vg.lane .xmm11 1) 2)
  { s with vg }

private theorem tailCounterPair_run (s : S) (d : XReg) (hd : .xmm11 ≠ d)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = counterMask) :
    execBlock I (tailCounterPair d) s = some (tailPairState s d, [.addr 0]) := by
  have hstatic : Rind.X86_64.static256 inc2blocks = some ((0#96 ++ 2#32) ++ (0#96 ++ 2#32)) := rfl
  have hstep0 (x : Quad32) : XBinOp.eval .paddd x (((0#96 ++ 2#32) ++ (0#96 ++ 2#32)).extractLsb' 0 128) =
      inc32 x 2 := vaes.paddd_inc32 x 2
  have hstep1 (x : Quad32) : XBinOp.eval .paddd x (((0#96 ++ 2#32) ++ (0#96 ++ 2#32)).extractLsb' 128 128) =
      inc32 x 2 := vaes.paddd_inc32 x 2
  run_block [tailCounterPair, v, hstatic]
  simp only [tailPairState, tailShuffleState, VOp.exec, VBinOp.sse, hm 0 (by decide), hm 1 (by decide), counterMask, vaes.pshufb_bswap,
    lane_setV_ne _ _ _ _ _ hd, hstep0, hstep1]

def tailFinish : List Ins :=
  [v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm9),
   v (.vbin .vpxor .l256 .xmm13 .xmm13 .xmm9),
   .lea .rax (m .rcx 16)]

def tailFinishState (s : S) : S :=
  let a := s.vg.setV .l256 .xmm12
    (s.vg.lane .xmm12 0 ^^^ s.vg.lane .xmm9 0) (s.vg.lane .xmm12 1 ^^^ s.vg.lane .xmm9 1)
  let b := a.setV .l256 .xmm13
    (s.vg.lane .xmm13 0 ^^^ s.vg.lane .xmm9 0) (s.vg.lane .xmm13 1 ^^^ s.vg.lane .xmm9 1)
  { s with vg := b.setReg .rax (s.vg.gpr .rcx + 16#64) }

private theorem tailFinish_run (s : S) : execBlock I tailFinish s = some (tailFinishState s, []) := by
  run_block [tailFinish, v, m, State.ea, vexec_gpr, setV_gpr,
    show BitVec.ofInt 64 16 = 16#64 from rfl, BitVec.add_zero, reduceCtorEq, ite_false]
  lanes [tailFinishState]

private theorem tailShuffle_run (s : S) (d : XReg) (hm : ∀ i < 2, s.vg.lane .xmm0 i = counterMask) :
    execBlock I [v (.vbin .vpshufb .l256 d .xmm11 .xmm0)] s = some (tailShuffleState s d, []) := by
  run_block [v]
  simp only [tailShuffleState, VOp.exec, VBinOp.sse, hm 0 (by decide), hm 1 (by decide),
    counterMask, vaes.pshufb_bswap]

/-- The assembly blocks that prepare the counters and the key cursor for
the four-block tail and for the last one to three blocks. -/
def tailCounterBatch (four : Bool) : List Ins :=
  if four then EncUpdate.cryptLoop4xDone_2 else EncUpdate.lessthan64bytes

theorem tail_counter_batches (four : Bool) :
    tailCounterBatch four = (if four then DecUpdate.cryptLoop4xDone_2 else DecUpdate.lessthan64bytes) := by
  cases four <;> rfl

def tailPrepared (four : Bool) (s : S) : S :=
  let a := tailPairState s .xmm12
  let b := if four then tailPairState a .xmm13 else tailShuffleState a .xmm13
  tailFinishState b

private theorem tailPrepared_run (four : Bool) (s : S) (hm : ∀ i < 2, s.vg.lane .xmm0 i = counterMask) :
    execBlock I (tailCounterBatch four) s = some (tailPrepared four s, if four then [.addr 0, .addr 0] else [.addr 0]) := by
  have hm' (i : Nat) (hi : i < 2) : (tailPairState s .xmm12).vg.lane .xmm0 i = counterMask := by
    lanes [tailPairState, tailShuffleState, hm i hi]
  have h1 := tailCounterPair_run s .xmm12 (by decide) hm
  cases four
  · have h2 := tailShuffle_run (tailPairState s .xmm12) .xmm13 hm'
    exact execBlock_app h1 (execBlock_app h2 (tailFinish_run _))
  · have h2 := tailCounterPair_run (tailPairState s .xmm12) .xmm13 (by decide) hm'
    exact execBlock_app h1 (execBlock_app h2 (tailFinish_run _))

set_option maxHeartbeats 600000 in
/-- Both tail entries form four consecutive AES inputs. Only the four-block
tail saves the following counter pair for another pass. -/
theorem tail_counter_batch (four : Bool) (s : S) (icb : Quad32) (j : Nat) (key : Quad32)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = counterMask)
    (hc : ∀ i < 2, s.vg.lane .xmm11 i = inc32 icb (j + i))
    (hk : ∀ i < 2, s.vg.lane .xmm9 i = key) :
    ∃ out trace, execBlock I (tailCounterBatch four) s = some (out, trace) ∧
      out.vg.gpr .rax = s.vg.gpr .rcx + 16#64 ∧
      (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      out.vg.cf = s.vg.cf ∧ out.vg.zf = s.vg.zf ∧
      (∀ r ∉ [.xmm11, .xmm12, .xmm13], ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      (∀ i < 2, out.vg.lane .xmm11 i = inc32 icb (j + (if four then 4 else 2) + i)) ∧
      (∀ i < 2, out.vg.lane .xmm12 i = reverseBytesQuad32 (inc32 icb (j + i)) ^^^ key ∧
        out.vg.lane .xmm13 i = reverseBytesQuad32 (inc32 icb (j + 2 + i)) ^^^ key) := by
  refine ⟨tailPrepared four s, _, tailPrepared_run four s hm, ?_⟩
  have lane_reg (g : G) (r : Reg) (x : BitVec 64) (v : XReg) (i : Nat) :
      (g.setReg r x).lane v i = g.lane v i := rfl
  cases four
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [tailPrepared, tailFinishState, tailPairState, tailShuffleState, gpr_setReg, setV_gpr,
        Bool.false_eq_true, ite_false, ite_true]
    · intro r hr
      simp only [tailPrepared, tailFinishState, tailPairState, tailShuffleState, gpr_setReg, setV_gpr,
        hr, Bool.false_eq_true, ite_false, ite_true]
    · simp only [tailPrepared, tailFinishState, tailPairState, tailShuffleState, mem_setReg, setV_mem,
        Bool.false_eq_true, ite_false, ite_true]
    · simp only [tailPrepared, tailFinishState, tailPairState, tailShuffleState, rd_setReg, setV_rd,
        Bool.false_eq_true, ite_false, ite_true]
    · simp only [tailPrepared, tailFinishState, tailPairState, tailShuffleState, wr_setReg, setV_wr,
        Bool.false_eq_true, ite_false, ite_true]
    · intro r hr i
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h11, h12, h13⟩ := hr
      simp (disch := assumption) only [tailPrepared, tailFinishState, tailPairState, tailShuffleState,
        lane_reg, lane_setV_ne, Bool.false_eq_true, ite_false, ite_true]
    · intro i hi
      interval_cases i <;>
        lanes [tailPrepared, tailFinishState, tailPairState, tailShuffleState, lane_reg, hc 0 (by decide),
          hc 1 (by decide), Bool.false_eq_true, ite_false, inc32_inc32, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]
    · intro i hi
      interval_cases i <;>
        lanes [tailPrepared, tailFinishState, tailPairState, tailShuffleState, lane_reg, hc 0 (by decide),
          hc 1 (by decide), hk 0 (by decide), hk 1 (by decide), Bool.false_eq_true, ite_false,
          inc32_inc32, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, and_self, true_and]

end rind.x86_64.aesgcmavx2asm
