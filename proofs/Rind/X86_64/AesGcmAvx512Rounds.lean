module
public import Rind.X86_64.GcmInitAvx512
public import Rind.X86_64.AesGcmAvx2Rounds
public import RindIsa.X86_64.AesGcmAvx512
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.x86_64.gcm_init_avx512 rind.vale
open Rind.X86_64.AesGcmAvx512
open rind.x86_64.aesgcmavx2asm (roundAddr schedule_loop cmp_eq shiftRows_subBytes)

namespace rind.x86_64.aesgcmavx512asm

def counterMask : Quad32 := 0x000102030405060708090a0b0c0d0e0f#128

/-- The counter and round loop leave the stack bound, opmasks, MXCSR, and
upper-register bank untouched. -/
def roundFrame (s : S) := (s.lo, s.k, s.vg.mxcsr, s.vg.ymmH, s.vg.zmmHiH)

/-- A block that keeps `roundFrame` keeps the high sixteen vector registers. -/
theorem vz_hi_of_frame {s t : S} (h : roundFrame t = roundFrame s) (r : HReg) (i : Nat) :
    t.vg.vz (.hi r) i = s.vg.vz (.hi r) i := by
  simp only [roundFrame, Prod.mk.injEq] at h
  obtain ⟨-, -, -, hy, hz⟩ := h
  simp only [State.vz, State.zlaneH, hy, hz]

def ctrLanes : BitVec 512 := (0#96 ++ 3#32) ++ (0#96 ++ 2#32) ++ (0#96 ++ 1#32) ++ 0#128

private theorem static_mask : Rind.X86_64.static128 bswapMask = some counterMask := rfl
private theorem static_poly : Rind.X86_64.static128 gfpoly = some gfv := rfl
private theorem static_inc : Rind.X86_64.static128 inc4blocks = some (0#96 ++ 4#32) := rfl
private theorem static_pattern : Rind.X86_64.static512 ctrPattern = some ctrLanes := rfl

private theorem zlane_arithFlags (s : G) (x : BitVec 64) (cf ofl : Bool) (v : XReg) (i : Nat) :
    (arithFlags s x cf ofl).zlane v i = s.zlane v i := rfl

private theorem setZH_frame (s : G) (r : HReg) (a b c d : Quad32) :
    (s.setZH r a b c d).gpr = s.gpr ∧ (s.setZH r a b c d).rd = s.rd ∧
    (s.setZH r a b c d).wr = s.wr ∧ (s.setZH r a b c d).mem = s.mem :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem zlane_setZH (s : G) (r : HReg) (a b c d : Quad32) (v : XReg) (i : Nat) :
    (s.setZH r a b c d).zlane v i = s.zlane v i := by rfl

private theorem lane_setZH (s : G) (r : HReg) (a b c d : Quad32) (v : XReg) (i : Nat) :
    (s.setZH r a b c d).lane v i = s.lane v i := by rfl

/-- A VEX-encoded 128-bit write zeroes every lane above the first. -/
theorem zlane_setV_128_hi (g : G) (r : XReg) (x y : Quad32) (i : Nat) (h1 : 1 ≤ i) :
    (g.setV .l128 r x y).zlane r i = 0 := by
  unfold State.zlane State.lane State.setV
  by_cases h2 : i < 2
  · simp [h2, show i ≠ 0 by omega]
  · simp only [h2, ite_false, ite_true]
    apply BitVec.eq_of_getLsbD_eq; intro k hk; simp

private theorem shuffle_counter (x : Quad32) : ZBinOp.vpshufb.sse.eval x counterMask = reverseBytesQuad32 x :=
  vaes.pshufb_bswap x

private theorem init_counter (x : Quad32) (i : Nat) (hi : i < 4) :
    ZBinOp.vpaddd.sse.eval x (ctrLanes.extractLsb' (128 * i) 128) = inc32 x i := by
  have h : ctrLanes.extractLsb' (128 * i) 128 = (0#96 ++ BitVec.ofNat 32 i) := by
    interval_cases i <;> decide +kernel
  rw [h]
  exact vaes.paddd_inc32 x i

/-- The entry instructions shared by encryption and decryption prepare the
counter lanes, key broadcasts, and initial accumulator after saving r12. -/
theorem setup (ENC : Bool) (s : S)
    (hs : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8 + 16) 16)
    (hc : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8) 16)
    (hk : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rcx) 16)
    (hl : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rcx + s.vg.gpr .rsi * 4 + 96) 16) :
    ∃ out trace, execBlock I ((if ENC then EncUpdate.begin else DecUpdate.begin).drop 1) s = some (out, trace) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      out.vg.gpr .r12 = s.vg.gpr .r8 + 16 ∧ out.vg.gpr .r10 = s.vg.gpr .rsi ∧
      out.vg.gpr .rsi = s.vg.gpr .rdi ∧ out.vg.gpr .r11 = s.vg.gpr .rcx + s.vg.gpr .rsi * 4 + 96 ∧
      (∀ r, r ≠ .r12 → r ≠ .r10 → r ≠ .rsi → r ≠ .r11 → out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.zlane .xmm10 0 = reverseBytesQuad32 (s.vg.mem.readW (s.vg.gpr .r8 + 16) 128) ∧
      (∀ i, 1 ≤ i → i < 4 → out.vg.zlane .xmm10 i = 0) ∧
      (∀ i < 4, out.vg.zlane .xmm8 i = counterMask ∧ out.vg.vz (.hi .xmm31) i = gfv ∧
        out.vg.zlane .xmm11 i = 0#96 ++ 4#32 ∧
        out.vg.zlane .xmm12 i = inc32 (reverseBytesQuad32 (s.vg.mem.readW (s.vg.gpr .r8) 128)) i ∧
        out.vg.zlane .xmm13 i = s.vg.mem.readW (s.vg.gpr .rcx) 128 ∧
        out.vg.zlane .xmm14 i = s.vg.mem.readW (s.vg.gpr .rcx + s.vg.gpr .rsi * 4 + 96) 128) ∧
      out.vg.cf = some (decide ((s.vg.gpr .rdx).toNat < 256)) ∧
      out.vg.zf = some (s.vg.gpr .rdx - 256 == 0) := by
  have he : (if ENC then EncUpdate.begin else DecUpdate.begin) = EncUpdate.begin := by cases ENC <;> rfl
  rw [he]
  change InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8 + 16#64) 16 at hs
  change InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rcx + s.vg.gpr .rsi * 4#64 + 96#64) 16 at hl
  refine ⟨?_, ?_, ?_, ?_⟩
  pick_goal 3
  · run_block [EncUpdate.begin, List.drop_succ_cons, List.drop_zero, m, ms, v, State.ea,
      static_mask, static_poly, static_inc, static_pattern, Rind.X86_64.zbinWith,
      gpr_setReg, setV_gpr, vexec_gpr, setZ_gpr, zvexec_gpr, (setZH_frame _ _ _ _ _ _).1,
      show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 16 = 16#64 from rfl,
      show BitVec.ofInt 64 96 = 96#64 from rfl, reduceCtorEq, ↓reduceIte,
      show ∀ x : BitVec 64, x + 0#64 = x from BitVec.add_zero,
      readSrc, srcAddrs, execAlu, Option.bind_some,
      State.load128, rd_setReg, wr_setReg, mem_setReg, vexec_rd, vexec_wr, vexec_mem,
      setV_rd, setV_wr, setV_mem, setZ_rd, setZ_wr, setZ_mem, zvexec_rd, zvexec_wr, zvexec_mem,
      (setZH_frame _ _ _ _ _ _).2.1, (setZH_frame _ _ _ _ _ _).2.2.1, (setZH_frame _ _ _ _ _ _).2.2.2,
      hs, hc, hk, hl, ite_true]
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · intro r h12 h10 hsi h11
      simp only [gpr_arithFlags, gpr_setReg, vexec_gpr, setV_gpr, setZ_gpr, zvexec_gpr,
        (setZH_frame _ _ _ _ _ _).1, h12, h10, hsi, h11, ↓reduceIte]
    · zlanes [zlane_arithFlags, zlane_setReg, Rind.X86_64.ZVOp.exec, zlane_setZH, lane_setZH,
        counterMask, vaes.pshufb_bswap]
      rfl
    · intro i h₁ h₄
      interval_cases i <;>
        zlanes [zlane_arithFlags, zlane_setReg, Rind.X86_64.ZVOp.exec, zlane_setZH, lane_setZH,
          zlane_setV_128_hi _ _ _ _ 1 (by decide), zlane_setV_128_hi _ _ _ _ 2 (by decide),
          zlane_setV_128_hi _ _ _ _ 3 (by decide)]
    · intro i hi
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      case refine_2 =>
        change (s.vg.setZH .xmm31 gfv gfv gfv gfv).zlaneH .xmm31 i = gfv
        interval_cases i <;>
          simp only [State.zlaneH, State.setZH, Nat.reduceLT, ↓reduceIte, Nat.reduceSub, Nat.reduceMul,
            ext_lo128, ext_hi128]
      all_goals
        interval_cases i <;>
          zlanes [zlane_arithFlags, zlane_setReg, zlane_setZH, lane_setZH, Rind.X86_64.ZVOp.exec,
            shuffle_counter, init_counter _ 0 (by decide), init_counter _ 1 (by decide),
            init_counter _ 2 (by decide), init_counter _ 3 (by decide)] <;>
          rfl

/-- The common transformations before the first and subsequent 16-block batches. -/
def counterBatch : List Ins := EncUpdate.cryptLoop4x.take 12

theorem bulk_counter_batches :
    counterBatch = (EncUpdate.begin_1.drop 4).take 12 ∧
    counterBatch = (DecUpdate.cryptLoop4x.drop 4).take 12 := ⟨rfl, rfl⟩

def counterRegs : List XReg := [.xmm0, .xmm1, .xmm2, .xmm3]

/-- The four counter vectors hold consecutive GCTR blocks after their first
key XOR. The saved vector advances by 16 blocks. -/
theorem bulk_counter_batch (s : S) (icb : Quad32) (j : Nat) (key : Quad32)
    (hm : ∀ i < 4, s.vg.zlane .xmm8 i = 0x000102030405060708090a0b0c0d0e0f#128)
    (hc : ∀ i < 4, s.vg.zlane .xmm12 i = inc32 icb (j + i))
    (hd : ∀ i < 4, s.vg.zlane .xmm11 i = 0#96 ++ 4#32)
    (hk : ∀ i < 4, s.vg.zlane .xmm13 i = key) :
    ∃ out, execBlock I counterBatch s = some (out, []) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ i < 4, out.vg.zlane .xmm12 i = inc32 icb (j + 16 + i)) ∧
      ∀ k < 4, ∀ i < 4,
        out.vg.zlane counterRegs[k]! i = reverseBytesQuad32 (inc32 icb (j + 4 * k + i)) ^^^ key := by
  have step (x : Quad32) : ZBinOp.vpaddd.sse.eval x (0#96 ++ 4#32) = inc32 x 4 := vaes.paddd_inc32 x 4
  have shuffle (x : Quad32) : ZBinOp.vpshufb.sse.eval x 0x000102030405060708090a0b0c0d0e0f#128 =
      reverseBytesQuad32 x := vaes.pshufb_bswap x
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [counterBatch, EncUpdate.cryptLoop4x, List.take_succ_cons, List.take_zero]
    rfl
  · refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [zvexec_gpr]
    · simp only [zvexec_rd]
    · simp only [zvexec_wr]
    · simp only [zvexec_mxcsr]
    · simp only [zvexec_mem]
    · intro i hi
      interval_cases i <;>
        zlanes [Rind.X86_64.ZVOp.exec, hc, hd, step, inc32_inc32]
    · intro k hki i hi
      interval_cases k <;> interval_cases i <;>
        zlanes [counterRegs, List.getElem!_cons_zero, List.getElem!_cons_succ, Rind.X86_64.ZVOp.exec,
          hc, hd, hm, hk, step, inc32_inc32, shuffle]

/-- The vector round registers for the initial batch or one tail vector. -/
def roundRegs (bulk : Bool) : List XReg := if bulk then counterRegs else [.xmm0]

def vectorRounds (bulk : Bool) : List Ins :=
  (roundRegs bulk).map (fun r => .zv (.bin .vaesenc (.lo r) (.lo r) (.lo .xmm9)))

def stepCursor : List Ins := [.vg (.alu .add .rax (.imm 16)), .vg (.alu .cmp .r11 (.reg .rax))]

/-- The broadcast, lane rounds, and cursor update shared by the schedule loops. -/
def roundBody (bulk : Bool) : List Ins :=
  [.vg (.vbroadcasti32x4 .xmm9 (m .rax 0))] ++ vectorRounds bulk ++ stepCursor

theorem first_round_body : roundBody true = EncUpdate.vaesencLoopFirst4Vecs := rfl

theorem tail_round_bodies :
    roundBody false = EncUpdate.vaesencLoopTailFullVec ∧ roundBody false = EncUpdate.vaesencLoopTailPartialvec ∧
    roundBody false = DecUpdate.vaesencLoopTailFullVec ∧ roundBody false = DecUpdate.vaesencLoopTailPartialvec :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A tail vector starts at the saved counter. The full-vector loop advances
it by four, while the masked vector leaves it available to finish the call. -/
theorem tail_counter (full : Bool) (s : S) (icb : Quad32) (j : Nat) (key : Quad32)
    (hm : ∀ i < 4, s.vg.zlane .xmm8 i = counterMask)
    (hc : ∀ i < 4, s.vg.zlane .xmm12 i = inc32 icb (j + i))
    (hd : ∀ i < 4, s.vg.zlane .xmm11 i = 0#96 ++ 4#32)
    (hk : ∀ i < 4, s.vg.zlane .xmm13 i = key) :
    ∃ out, execBlock I (if full then EncUpdate.cryptLoop1x else EncUpdate.partialVec.drop 8) s = some (out, []) ∧
      out.vg.gpr .rax = s.vg.gpr .rcx + 16#64 ∧ (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      roundFrame out = roundFrame s ∧
      (∀ r ∉ [.xmm0, .xmm12], ∀ i, out.vg.zlane r i = s.vg.zlane r i) ∧
      (∀ i < 4, out.vg.zlane .xmm12 i = inc32 icb (j + (if full then 4 else 0) + i)) ∧
      ∀ i < 4, out.vg.zlane .xmm0 i = reverseBytesQuad32 (inc32 icb (j + i)) ^^^ key := by
  have step (x : Quad32) : ZBinOp.vpaddd.sse.eval x (0#96 ++ 4#32) = inc32 x 4 := vaes.paddd_inc32 x 4
  have xor (x y : Quad32) : ZBinOp.vpxord.sse.eval x y = x ^^^ y := rfl
  cases full
  all_goals
    refine ⟨?_, ?_, ?_⟩
    pick_goal 2
    · run_block [EncUpdate.cryptLoop1x, EncUpdate.partialVec, List.drop_succ_cons, List.drop_zero,
        m, State.ea, zvexec_gpr, Bool.false_eq_true, ite_false, ite_true,
        show BitVec.ofInt 64 16 = 16#64 from rfl, BitVec.add_zero]
      rfl
    · refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · intro r hr
        simp only [gpr_setReg, zvexec_gpr, hr, ite_false]
      · intro r hr i
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        obtain ⟨h₀, h₁₂⟩ := hr
        zlanes [zlane_setReg, Rind.X86_64.ZVOp.exec]
      · intro i hi
        interval_cases i <;>
          zlanes [zlane_setReg, Rind.X86_64.ZVOp.exec, hc, hd, step, inc32_inc32, Nat.add_zero,
            Bool.false_eq_true, ite_false, ite_true]
      · intro i hi
        interval_cases i <;>
          zlanes [zlane_setReg, Rind.X86_64.ZVOp.exec, hc, hm, hk, shuffle_counter, xor]

private theorem ea_rax (s : G) : s.ea (m .rax 0) = s.gpr .rax := by simp [m, State.ea]

private theorem load_round_key (s : G) (hp : InRegions (s.rd ++ s.wr) (s.gpr .rax) 16) :
    s.load128 (s.gpr .rax) = some (s.mem.readW (s.gpr .rax) 128) := by simp [State.load128, hp]

private theorem broadcast_round_key (s : S) (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rax) 16) :
    let key := s.vg.mem.readW (s.vg.gpr .rax) 128
    execBlock I [.vg (.vbroadcasti32x4 .xmm9 (m .rax 0))] s =
      some ({ s with vg := s.vg.setZ .xmm9 key key key key }, [.addr (s.vg.gpr .rax)]) := by
  run_block [ea_rax, load_round_key _ hr]

private theorem vector_rounds (bulk : Bool) (s : S) (k : Quad32)
    (hk : ∀ i < 4, s.vg.zlane .xmm9 i = k) :
    ∃ out, execBlock I (vectorRounds bulk) s = some (out, []) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧ roundFrame out = roundFrame s ∧
      (∀ r ∉ roundRegs bulk, ∀ i, out.vg.zlane r i = s.vg.zlane r i) ∧
      ∀ r ∈ roundRegs bulk, ∀ i < 4, out.vg.zlane r i = evalRound (s.vg.zlane r i) k := by
  have roundEq (x k : Quad32) : ZBinOp.vaesenc.sse.eval x k = evalRound x k := by
    change XBinOp.eval .aesenc x k = _
    rw [vaes.aesenc_eq, evalRound, shiftRows_subBytes]
  cases bulk <;> refine ⟨?_, ?_, ?_⟩
  case false.refine_2 | true.refine_2 =>
    run_block [vectorRounds, roundRegs, counterRegs, List.map_cons, List.map_nil, ite_true, ite_false,
      Bool.false_eq_true]
    rfl
  all_goals
    refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, ?_, rfl, ?_, ?_⟩
    · simp only [zvexec_gpr]
    · simp only [zvexec_rd]
    · simp only [zvexec_wr]
    · simp only [zvexec_mxcsr]
    · simp only [zvexec_mem]
    · intro r hr i
      simp [roundRegs, counterRegs, not_or] at hr
      try obtain ⟨h0, h1, h2, h3⟩ := hr
      zlanes [Rind.X86_64.ZVOp.exec]
    · intro r hr i hi
      simp [roundRegs, counterRegs] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        interval_cases i <;> zlanes [Rind.X86_64.ZVOp.exec, roundEq, hk]

private theorem advance_cursor (s : S) :
    ∃ out, execBlock I stepCursor s = some (out, []) ∧
      out.vg.gpr .rax = s.vg.gpr .rax + 16#64 ∧
      (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ roundFrame out = roundFrame s ∧
      I.eval (.vg .ne) out = some (s.vg.gpr .r11 != s.vg.gpr .rax + 16#64) ∧
      ∀ r i, out.vg.zlane r i = s.vg.zlane r i := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [stepCursor, execAlu, readSrc, Option.bind_some, gpr_arithFlags, gpr_setReg]
    rfl
  · refine ⟨by simp, ?_, rfl, rfl, rfl, rfl, ?_, fun _ _ => rfl⟩
    · intro r hr
      simp [gpr_setReg, hr]
    · simp only [Rind.X86_64.eval, VG.X86_64.eval, zf_arithFlags, Option.map_some, cmp_eq, bne,
        show Reg.r11 ≠ Reg.rax by decide, ite_false]
      rfl

private theorem round_step (bulk : Bool) (s : S) (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rax) 16) :
    ∃ out, execBlock I (roundBody bulk) s = some (out, [.addr (s.vg.gpr .rax)]) ∧
      out.vg.gpr .rax = s.vg.gpr .rax + 16#64 ∧
      (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ roundFrame out = roundFrame s ∧
      I.eval (.vg .ne) out = some (s.vg.gpr .r11 != s.vg.gpr .rax + 16#64) ∧
      (∀ r ∉ .xmm9 :: roundRegs bulk, ∀ i, out.vg.zlane r i = s.vg.zlane r i) ∧
      ∀ r ∈ roundRegs bulk, ∀ i < 4,
        out.vg.zlane r i = evalRound (s.vg.zlane r i) (s.vg.mem.readW (s.vg.gpr .rax) 128) := by
  let k := s.vg.mem.readW (s.vg.gpr .rax) 128
  let a := { s with vg := s.vg.setZ .xmm9 k k k k }
  have ka : Keeps s a := ⟨rfl, setZ_gpr _ _ _ _ _ _, setZ_rd _ _ _ _ _ _, setZ_wr _ _ _ _ _ _, setZ_mxcsr _ _ _ _ _ _⟩
  obtain ⟨b, hb, kb, mb, fb, ob, lb⟩ := vector_rounds bulk a k (by
    intro i hi; interval_cases i <;> simp only [a, zlane_setZ_0, zlane_setZ_1, zlane_setZ_2, zlane_setZ_3])
  obtain ⟨out, hc, cax, cg, cm, cr, cw, cf, cc, cl⟩ := advance_cursor b
  have kp := ka.trans kb
  have run := execBlock_app (execBlock_app (broadcast_round_key s hp) hb) hc
  rw [List.append_assoc] at run
  refine ⟨out, run, ?_, ?_, cm.trans mb, cr.trans kp.rd, cw.trans kp.wr, cf.trans fb, ?_, ?_, ?_⟩
  · rw [cax, kp.gpr]
  · intro r hr; rw [cg r hr, kp.gpr]
  · rw [cc, kp.gpr]
  · intro r hr i
    rw [List.mem_cons, not_or] at hr
    rw [cl, ob r hr.2 i]
    exact zlane_setZ_ne _ _ _ _ _ _ hr.1
  · intro r hr i hi
    have h9 : r ≠ .xmm9 := by
      rintro rfl
      cases bulk <;> simp [roundRegs, counterRegs] at hr
    rw [cl, lb r hr i hi, zlane_setZ_ne _ _ _ _ _ _ h9]

/-- All AES key sizes run the exact middle-round schedule on each tail lane
and on every lane of the initial encrypting batch. -/
theorem round_loop (bulk : Bool) (s : S) (base : Addr) (alg : Algorithm) (ks : List Quad32)
    (hfirst : s.vg.gpr .rax = roundAddr base 1) (hlast : s.vg.gpr .r11 = roundAddr base (nr alg))
    (hread : ∀ j, 1 ≤ j → j < nr alg →
      InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base j) 16)
    (hkey : ∀ j, 1 ≤ j → j < nr alg → s.vg.mem.readW (roundAddr base j) 128 = ks[j]!) :
    ∃ out, Exec I (.loop (.block (roundBody bulk)) (.vg .ne)) s
        (loopTrace (fun j => [.addr (roundAddr base (j + 1))]) 1 0 (nr alg - 2)) out ∧
      out.vg.gpr .rax = roundAddr base (nr alg) ∧
      (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ roundFrame out = roundFrame s ∧
      (∀ r ∉ .xmm9 :: roundRegs bulk, ∀ i, out.vg.zlane r i = s.vg.zlane r i) ∧
      ∀ r ∈ roundRegs bulk, ∀ i < 4, out.vg.zlane r i = evalRounds (s.vg.zlane r i) ks (nr alg - 1) :=
  schedule_loop (fun st => st.vg.zlane) roundFrame (roundRegs bulk) .xmm9 4 (roundBody bulk) (round_step bulk)
    s base alg ks hfirst hlast hread hkey

/-- Counter preparation and the middle AES rounds of either tail-vector path. -/
def tailRoundProgram (full : Bool) : Prog I :=
  .seq (.block (if full then EncUpdate.cryptLoop1x else EncUpdate.partialVec.drop 8))
    (.loop (.block (roundBody false)) (.vg .ne))

/-- Both tail-vector paths prepare the four AES keystream lanes, ready
for the final round. Only a full vector advances the saved counter. -/
theorem tail_rounds (full : Bool) (s : S) (icb : Quad32) (j : Nat) (base : Addr)
    (alg : Algorithm) (kw : List (BitVec 32))
    (hbase : s.vg.gpr .rcx = base) (hlast : s.vg.gpr .r11 = roundAddr base (nr alg))
    (hread : ∀ k, 1 ≤ k → k < nr alg →
      InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base k) 16)
    (hkey : ∀ k, 1 ≤ k → k < nr alg → s.vg.mem.readW (roundAddr base k) 128 = (keyToRoundKeys alg kw)[k]!)
    (hm : ∀ i < 4, s.vg.zlane .xmm8 i = counterMask)
    (hc : ∀ i < 4, s.vg.zlane .xmm12 i = inc32 icb (j + i))
    (hd : ∀ i < 4, s.vg.zlane .xmm11 i = 0#96 ++ 4#32)
    (hk₀ : ∀ i < 4, s.vg.zlane .xmm13 i = (keyToRoundKeys alg kw)[0]!)
    (hkf : ∀ i < 4, s.vg.zlane .xmm14 i = (keyToRoundKeys alg kw)[nr alg]!) :
    ∃ out, Exec I (tailRoundProgram full) s
        (loopTrace (fun k => [.addr (roundAddr base (k + 1))]) 1 0 (nr alg - 2)) out ∧
      out.vg.gpr .rax = roundAddr base (nr alg) ∧ (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ roundFrame out = roundFrame s ∧
      (∀ r ∉ [.xmm0, .xmm9, .xmm12], ∀ i, out.vg.zlane r i = s.vg.zlane r i) ∧
      (∀ i < 4, out.vg.zlane .xmm12 i = inc32 icb (j + (if full then 4 else 0) + i)) ∧
      ∀ i < 4, subBytes (shiftRows (out.vg.zlane .xmm0 i)) ^^^ out.vg.zlane .xmm14 i =
        aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (j + i))) := by
  obtain ⟨start, run, ax, gp, mem, rd, wr, extra, frame, ctr, first⟩ :=
    tail_counter full s icb j (keyToRoundKeys alg kw)[0]! hm hc hd hk₀
  obtain ⟨out, aes, fin, gp', mem', rd', wr', extra', frame', lanes⟩ := round_loop false start base alg
    (keyToRoundKeys alg kw) (by rw [ax, hbase]; rfl) (by rw [gp .r11 (by decide), hlast])
    (by rw [rd, wr]; exact hread) (by rw [mem]; exact hkey)
  refine ⟨out, Exec.seq (Exec.block run) aes, fin, fun r h => (gp' r h).trans (gp r h),
    mem'.trans mem, rd'.trans rd, wr'.trans wr, extra'.trans extra, ?_, ?_, ?_⟩
  · intro r h i
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨h₀, h₉, h₁₂⟩ := h
    exact (frame' r (by simp [roundRegs, h₀, h₉]) i).trans (frame r (by simp [h₀, h₁₂]) i)
  · intro i hi
    exact (frame' .xmm12 (by decide) i).trans (ctr i hi)
  · intro i hi
    rw [lanes .xmm0 (by decide) i hi, first i hi, frame' .xmm14 (by decide) i,
      frame .xmm14 (by decide) i, hkf i hi, aesEncrypt, evalCipher, shiftRows_subBytes]

end rind.x86_64.aesgcmavx512asm
