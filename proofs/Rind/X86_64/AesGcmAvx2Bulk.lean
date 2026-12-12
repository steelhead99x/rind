module
public import Rind.X86_64.AesGcmAvx2Cipher
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.simd rind.vale
open Rind.X86_64.AesGcmAvx2

/-!
# The AVX2 kernels' interleaved bulk step

Each iteration of the AVX2 update kernels' main loop runs nine AES rounds on
eight counter blocks while it hashes eight earlier blocks: the encrypting
kernel's last ciphertext, the decrypting kernel's input. Between rounds it
runs the pieces of the GHASH batch `ghashLastCiphertext4x` runs at once.

The rounds touch only `xmm2` and the counter lanes, and the GHASH pieces only
`xmm1` to `xmm6`, so `Mid` tracks the two halves apart: the counter lanes as a
function of their values at the start, and each GHASH lane's terms, data, and
power. Each piece's run lemma moves `Mid` one piece on.
-/

namespace rind.x86_64.aesgcmavx2asm

/-! ## The pieces -/

/-- Loads two data blocks and reverses their bytes. -/
def ghashLoadData (src : Reg) (d : Int) : List Ins :=
  [.vg (.vmovdquLoad .l256 .xmm3 (m src d)), v (.vbin .vpshufb .l256 .xmm3 .xmm3 .xmm0)]

/-- Loads the two matching powers. -/
def ghashLoadPower (d : Int) : List Ins := [.vg (.vmovdquLoad .l256 .xmm4 (m .r9 d))]

/-- Adds the low and high products of the loaded pair. -/
def ghashMul : List Ins :=
  [v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 0),
   v (.vbin .vpxor .l256 .xmm5 .xmm5 .xmm2),
   v (.vpclmulqdq .l256 .xmm2 .xmm3 .xmm4 17),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm2)]

/-- Adds the Karatsuba middle product of the loaded pair, with the power's
halves XORed in `r`. -/
def ghashCross (r : XReg) (sel : BitVec 8) : List Ins :=
  [v (.vbin .vpunpckhqdq .l256 .xmm2 .xmm3 .xmm3),
   v (.vbin .vpxor .l256 .xmm2 .xmm2 .xmm3),
   v (.vpclmulqdq .l256 .xmm2 .xmm2 r sel),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm2)]

/-- The first pair, which takes in the accumulator and starts the terms. -/
def ghashFirst (src : Reg) : List Ins :=
  ghashLoadData src 0 ++ ghashLoadPower 0 ++
  [v (.vbin .vpxor .l256 .xmm3 .xmm3 .xmm1),
   v (.vpclmulqdq .l256 .xmm5 .xmm3 .xmm4 0),
   v (.vpclmulqdq .l256 .xmm1 .xmm3 .xmm4 17),
   v (.vbin .vpunpckhqdq .l256 .xmm2 .xmm3 .xmm3),
   v (.vbin .vpxor .l256 .xmm2 .xmm2 .xmm3),
   v (.vpclmulqdq .l256 .xmm6 .xmm2 .xmm7 0)]

/-- The first fold of the reduction. -/
def foldLow : List Ins :=
  [v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm5),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm1),
   .rip (.vbroadcasti128 .xmm4) gfpolyName gfpoly,
   v (.vpclmulqdq .l256 .xmm2 .xmm4 .xmm5 1),
   v (.vpshufd .l256 .xmm5 .xmm5 78),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm5),
   v (.vbin .vpxor .l256 .xmm6 .xmm6 .xmm2)]

/-- The second fold of the reduction. -/
def foldHigh : List Ins :=
  [v (.vpclmulqdq .l256 .xmm2 .xmm4 .xmm6 1),
   v (.vpshufd .l256 .xmm6 .xmm6 78),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm6),
   v (.vbin .vpxor .l256 .xmm1 .xmm1 .xmm2)]

/-- XORs the two lanes' reductions into the low lane. -/
def foldLanes : List Ins :=
  [v (.vextracti128 .xmm2 .xmm1 1), v (.vbin .vpxor .l128 .xmm1 .xmm1 .xmm2)]

/-- The prefetches of the input two batches on. -/
def prefetches : List Ins := [.prefetcht0 (m .rdi 512), .prefetcht0 (m .rdi 576)]

/-- The interleaved part of the loop body, hashing from `src`. -/
def interleaved (src : Reg) : List Ins :=
  prefetches ++ ghashFirst src ++ bulkRound (-144) ++ bulkRound (-128) ++
  ghashLoadData src 32 ++ ghashLoadPower 32 ++ ghashMul ++ ghashCross .xmm7 16 ++
  bulkRound (-112) ++ ghashLoadData src 64 ++ ghashLoadPower 64 ++
  bulkRound (-96) ++ ghashMul ++ bulkRound (-80) ++ ghashCross .xmm8 0 ++
  ghashLoadData src 96 ++ bulkRound (-64) ++ ghashLoadPower 96 ++ ghashMul ++ ghashCross .xmm8 16 ++
  bulkRound (-48) ++ foldLow ++ bulkRound (-32) ++ foldHigh ++ bulkRound (-16) ++ foldLanes

/-- The encrypting loop body hashes the last batch it wrote, then moves the
output on to the batch it stores. -/
theorem enc_aes128 :
    EncUpdate.aes128 =
      interleaved .rsi ++ .vg (.alu .sub .rsi (.imm (-128))) :: EncUpdate.vaesencLoopFirst4Vecs_1 := rfl

/-- The decrypting loop body hashes the batch it reads. -/
theorem dec_aes128 :
    DecUpdate.aes128 =
      interleaved .rdi ++ EncUpdate.vaesencLoopFirst4Vecs_1.take 13 ++
        .vg (.alu .sub .rsi (.imm (-128))) :: EncUpdate.vaesencLoopFirst4Vecs_1.drop 13 := rfl

/-- The encrypting kernel's final batch is the GHASH half alone. -/
theorem enc_last_batch :
    EncUpdate.ghashLastCiphertext4x =
      ghashFirst .rsi ++ ghashLoadData .rsi 32 ++ ghashLoadPower 32 ++ ghashMul ++ ghashCross .xmm7 16 ++
        ghashLoadData .rsi 64 ++ ghashLoadPower 64 ++ ghashMul ++ ghashCross .xmm8 0 ++
        ghashLoadData .rsi 96 ++ ghashLoadPower 96 ++ ghashMul ++ ghashCross .xmm8 16 ++
        foldLow ++ foldHigh ++ foldLanes ++ [.vg (.alu .sub .rsi (.imm (-128)))] := rfl

/-! ## Frames -/

/-- The vector registers neither half writes: the byte-swap mask, the
Karatsuba halves of the powers, the first and last round keys, and the
counter. -/
def ctxRegs : List XReg := [.xmm0, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11]

/-- What every piece keeps: all but the vector registers, memory, and the
registers neither half writes. -/
structure Ctx (s out : S) : Prop where
  keeps : Keeps s out
  mem : out.vg.mem = s.vg.mem
  lanes : ∀ r ∈ ctxRegs, ∀ i, out.vg.lane r i = s.vg.lane r i

theorem Ctx.refl (s : S) : Ctx s s := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ _ => rfl⟩

theorem Ctx.trans {s a b : S} (ha : Ctx s a) (hb : Ctx a b) : Ctx s b :=
  ⟨ha.keeps.trans hb.keeps, hb.mem.trans ha.mem, fun r hr i => (hb.lanes r hr i).trans (ha.lanes r hr i)⟩

theorem Ctx.ea {s out : S} (h : Ctx s out) (mo : MemOp) : out.vg.ea mo = s.vg.ea mo := by
  simp only [State.ea, h.keeps.gpr]

theorem Ctx.regions {s out : S} (h : Ctx s out) : out.vg.rd ++ out.vg.wr = s.vg.rd ++ s.vg.wr := by
  rw [h.keeps.rd, h.keeps.wr]

theorem Ctx.pair {s out : S} (h : Ctx s out) (r : Reg) (d : Int) (i : Nat) :
    pairLane out.vg r d i = pairLane s.vg r d i := by
  simp only [pairLane, h.mem, h.ea]

/-- A GHASH lane: its pending low, middle, and high terms, and its loaded data
and power. -/
@[ext] structure GLane where
  low : Quad32
  mid : Quad32
  high : Quad32
  data : Quad32
  power : Quad32

/-- The GHASH lane `i` of a state. -/
def gview (g : G) (i : Nat) : GLane :=
  ⟨g.lane .xmm5 i, g.lane .xmm6 i, g.lane .xmm1 i, g.lane .xmm3 i, g.lane .xmm4 i⟩

/-- The registers of the GHASH lanes. -/
def ghashRegs : List XReg := [.xmm1, .xmm3, .xmm4, .xmm5, .xmm6]

/-- `ghashMul`'s step. -/
def GLane.mul (x : GLane) : GLane :=
  { x with
    low := x.low ^^^ rind.simd.clmul (lo x.data) (lo x.power)
    high := x.high ^^^ rind.simd.clmul (hi x.data) (hi x.power) }

/-- `ghashCross`'s step, given the selected half of the power's halves XORed. -/
def GLane.cross (x : GLane) (k : BitVec 64) : GLane :=
  { x with mid := x.mid ^^^ rind.simd.clmul (hi x.data ^^^ lo x.data) k }

/-- `foldLow`'s step. -/
def GLane.foldLow (x : GLane) : GLane :=
  ⟨swap x.low, x.mid ^^^ x.low ^^^ x.high ^^^ swap x.low ^^^ rind.simd.clmul c64 (lo x.low), x.high, x.data, gfv⟩

/-- `foldHigh`'s step. -/
def GLane.foldHigh (x : GLane) : GLane :=
  { x with mid := swap x.mid, high := x.high ^^^ swap x.mid ^^^ rind.simd.clmul c64 (lo x.mid) }

/-- `st`, partway through a bulk step from `s`: the counter lanes hold `fa` of
their values in `s`, and GHASH lane `i` is `g i`. -/
structure Mid (s st : S) (fa : Quad32 → Quad32) (g : Nat → GLane) : Prop where
  ctx : Ctx s st
  aes : ∀ r ∈ roundRegs true, ∀ i < 2, st.vg.lane r i = fa (s.vg.lane r i)
  ghash : ∀ i < 2, gview st.vg i = g i

theorem Mid.start (s : S) : Mid s s id (gview s.vg) := ⟨Ctx.refl s, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

/-- A GHASH piece, writing only `W`, moves `Mid` on by its step `F`. -/
theorem Mid.piece {s st out : S} {fa : Quad32 → Quad32} {g : Nat → GLane} (M : Mid s st fa g)
    (k : Keeps st out) (mm : out.vg.mem = st.vg.mem) (W : List XReg)
    (hW : ∀ r ∈ W, r ∉ ctxRegs ∧ r ∉ roundRegs true)
    (fr : ∀ r ∉ W, ∀ i, out.vg.lane r i = st.vg.lane r i) (F : Nat → GLane → GLane)
    (hg : ∀ i < 2, gview out.vg i = F i (gview st.vg i)) : Mid s out fa (fun i => F i (g i)) :=
  ⟨M.ctx.trans ⟨k, mm, fun r hr i => fr r (fun hw => (hW r hw).1 hr) i⟩,
    fun r hr i hi => (fr r (fun hw => (hW r hw).2 hr) i).trans (M.aes r hr i hi),
    fun i hi => by rw [hg i hi, M.ghash i hi]⟩

/-- An AES round from `r11 + d` moves the counter lanes on by one round. -/
theorem Mid.round {s st : S} {fa : Quad32 → Quad32} {g : Nat → GLane} (M : Mid s st fa g) (d : Int)
    (h : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r11 d)) 16) :
    ∃ out tr, execBlock I (bulkRound d) st = some (out, tr) ∧
      Mid s out (fun x => evalRound (fa x) (s.vg.mem.readW (s.vg.ea (m .r11 d)) 128)) g := by
  obtain ⟨out, run, k, mm, -, -, fr, res⟩ := bulkRound_run st d (by rwa [M.ctx.regions, M.ctx.ea])
  have frame (r : XReg) (hr : r ∉ XReg.xmm2 :: roundRegs true) (i : Nat) := fr r hr i
  refine ⟨out, _, run, ⟨M.ctx.trans ⟨k, mm, fun r hr i => frame r ?_ i⟩, ?_, ?_⟩⟩
  · simp only [ctxRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro r hr i hi
    rw [res r hr i hi, M.aes r hr i hi, M.ctx.mem, M.ctx.ea]
    rfl
  · intro i hi
    rw [← M.ghash i hi]
    simp only [gview, frame .xmm5 (by decide), frame .xmm6 (by decide), frame .xmm1 (by decide),
      frame .xmm3 (by decide), frame .xmm4 (by decide)]

/-! ## The GHASH pieces -/

theorem prefetches_run (st : S) : ∃ tr, execBlock I prefetches st = some (st, tr) := by
  refine ⟨?_, ?_⟩
  pick_goal 2
  · run_block [prefetches]
    rfl

theorem load_data_run (src : Reg) (d : Int) (st : S)
    (hx : InRegions (st.vg.rd ++ st.vg.wr) (st.vg.ea (m src d)) 32)
    (hm : ∀ i < 2, st.vg.lane .xmm0 i = counterMask) :
    ∃ out tr, execBlock I (ghashLoadData src d) st = some (out, tr) ∧ Keeps st out ∧
      out.vg.mem = st.vg.mem ∧ (∀ r ∉ [XReg.xmm3], ∀ i, out.vg.lane r i = st.vg.lane r i) ∧
      ∀ i < 2, gview out.vg i = { gview st.vg i with data := reverseBytesQuad32 (pairLane st.vg src d i) } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  pick_goal 3
  · run_block [ghashLoadData, v, State.load256, hx, ite_true]
    rfl
  · refine ⟨by keeps, by simp only [vexec_mem, setV_mem], ?_, ?_⟩
    · intro r hr i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      lanes
    · intro i hi
      interval_cases i <;>
        simp only [gview] <;>
        lanes [hm 0 (by decide), hm 1 (by decide), counterMask, vaes.pshufb_bswap, vexec_mem, setV_mem,
          vexec_ea, setV_ea] <;>
        simp only [pairLane, Nat.reduceMul]

theorem load_power_run (d : Int) (st : S)
    (hp : InRegions (st.vg.rd ++ st.vg.wr) (st.vg.ea (m .r9 d)) 32) :
    ∃ out tr, execBlock I (ghashLoadPower d) st = some (out, tr) ∧ Keeps st out ∧
      out.vg.mem = st.vg.mem ∧ (∀ r ∉ [XReg.xmm4], ∀ i, out.vg.lane r i = st.vg.lane r i) ∧
      ∀ i < 2, gview out.vg i = { gview st.vg i with power := pairLane st.vg .r9 d i } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  pick_goal 3
  · run_block [ghashLoadPower, State.load256, hp, ite_true]
    rfl
  · refine ⟨by keeps, by simp only [setV_mem], ?_, ?_⟩
    · intro r hr i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      lanes
    · intro i hi
      interval_cases i <;> simp only [gview] <;> lanes <;> simp only [pairLane, Nat.reduceMul]

theorem mul_run (st : S) :
    ∃ out, execBlock I ghashMul st = some (out, []) ∧ Keeps st out ∧
      out.vg.mem = st.vg.mem ∧ (∀ r ∉ [XReg.xmm1, .xmm2, .xmm5], ∀ i, out.vg.lane r i = st.vg.lane r i) ∧
      ∀ i < 2, gview out.vg i = (gview st.vg i).mul := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [ghashMul, v]
    rfl
  · refine ⟨by keeps, by simp only [vexec_mem], ?_, ?_⟩
    · intro r hr i
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h1, h2, h5⟩ := hr
      lanes
    · intro i hi
      interval_cases i <;> simp only [gview, GLane.mul] <;> lanes

theorem cross_run (r : XReg) (b : Bool) (hr : r = .xmm7 ∨ r = .xmm8) (st : S) :
    ∃ out, execBlock I (ghashCross r (if b then 16 else 0)) st = some (out, []) ∧ Keeps st out ∧
      out.vg.mem = st.vg.mem ∧ (∀ r ∉ [XReg.xmm2, .xmm6], ∀ i, out.vg.lane r i = st.vg.lane r i) ∧
      ∀ i < 2, gview out.vg i = (gview st.vg i).cross ((if b then hi else lo) (st.vg.lane r i)) := by
  rcases hr with rfl | rfl <;> cases b
  all_goals
    refine ⟨?_, ?_, ?_⟩
    pick_goal 2
    · run_block [ghashCross, v, Bool.false_eq_true, ite_true, ite_false]
      rfl
    · refine ⟨by keeps, by simp only [vexec_mem], ?_, ?_⟩
      · intro r hr i
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        obtain ⟨h2, h6⟩ := hr
        lanes
      · intro i hi
        interval_cases i <;> simp only [gview, GLane.cross, Bool.false_eq_true, ite_true, ite_false] <;>
          lanes [lo_xor, lo_append, hi_append]

/-- `ghashFirst`'s step: the accumulator XORed into the first data pair, and
the pair's terms. -/
def GLane.first (x : GLane) (data power : Quad32) (k : BitVec 64) : GLane :=
  let d := data ^^^ x.high
  ⟨rind.simd.clmul (lo d) (lo power), rind.simd.clmul (hi d ^^^ lo d) k, rind.simd.clmul (hi d) (hi power), d, power⟩

theorem first_run (src : Reg) (st : S)
    (hx : InRegions (st.vg.rd ++ st.vg.wr) (st.vg.ea (m src 0)) 32)
    (hp : InRegions (st.vg.rd ++ st.vg.wr) (st.vg.ea (m .r9 0)) 32)
    (hm : ∀ i < 2, st.vg.lane .xmm0 i = counterMask) :
    ∃ out tr, execBlock I (ghashFirst src) st = some (out, tr) ∧ Keeps st out ∧
      out.vg.mem = st.vg.mem ∧
      (∀ r ∉ [XReg.xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6], ∀ i, out.vg.lane r i = st.vg.lane r i) ∧
      ∀ i < 2, gview out.vg i = (gview st.vg i).first (reverseBytesQuad32 (pairLane st.vg src 0 i))
        (pairLane st.vg .r9 0 i) (lo (st.vg.lane .xmm7 i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  pick_goal 3
  · run_block [ghashFirst, ghashLoadData, ghashLoadPower, v, State.load256, hx, hp, ite_true,
      vexec_ea, setV_ea, setV_rd, setV_wr, vexec_rd, vexec_wr]
    rfl
  · refine ⟨by keeps, by simp only [vexec_mem, setV_mem], ?_, ?_⟩
    · intro r hr i
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
      lanes
    · intro i hi
      interval_cases i <;> simp only [gview, GLane.first] <;>
        lanes [hm 0 (by decide), hm 1 (by decide), counterMask, vaes.pshufb_bswap, vexec_mem, setV_mem,
          vexec_ea, setV_ea, lo_xor, lo_append, hi_append] <;>
        simp only [pairLane, Nat.reduceMul]

private theorem gfpoly_static : Rind.X86_64.static128 gfpoly = some gfv := rfl

theorem fold_low_run (st : S) :
    ∃ out tr, execBlock I foldLow st = some (out, tr) ∧ Keeps st out ∧
      out.vg.mem = st.vg.mem ∧ (∀ r ∉ [XReg.xmm2, .xmm4, .xmm5, .xmm6], ∀ i, out.vg.lane r i = st.vg.lane r i) ∧
      ∀ i < 2, gview out.vg i = (gview st.vg i).foldLow := by
  refine ⟨?_, ?_, ?_, ?_⟩
  pick_goal 3
  · run_block [foldLow, v, gfpoly_static]
    rfl
  · refine ⟨by keeps, by simp only [vexec_mem, setV_mem], ?_, ?_⟩
    · intro r hr i
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h2, h4, h5, h6⟩ := hr
      lanes
    · intro i hi
      interval_cases i <;> simp only [gview, GLane.foldLow] <;> lanes

theorem fold_high_run (st : S) (hp : ∀ i < 2, st.vg.lane .xmm4 i = gfv) :
    ∃ out, execBlock I foldHigh st = some (out, []) ∧ Keeps st out ∧
      out.vg.mem = st.vg.mem ∧ (∀ r ∉ [XReg.xmm1, .xmm2, .xmm6], ∀ i, out.vg.lane r i = st.vg.lane r i) ∧
      ∀ i < 2, gview out.vg i = (gview st.vg i).foldHigh := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [foldHigh, v]
    rfl
  · refine ⟨by keeps, by simp only [vexec_mem], ?_, ?_⟩
    · intro r hr i
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h1, h2, h6⟩ := hr
      lanes
    · intro i hi
      interval_cases i <;> simp only [gview, GLane.foldHigh] <;> lanes [hp 0 (by decide), hp 1 (by decide)]

theorem fold_lanes_run (st : S) :
    ∃ out, execBlock I foldLanes st = some (out, []) ∧ Keeps st out ∧
      out.vg.mem = st.vg.mem ∧ (∀ r ∉ [XReg.xmm1, .xmm2], ∀ i, out.vg.lane r i = st.vg.lane r i) ∧
      out.vg.lane .xmm1 0 = st.vg.lane .xmm1 0 ^^^ st.vg.lane .xmm1 1 ∧ out.vg.lane .xmm1 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [foldLanes, v]
    rfl
  · refine ⟨by keeps, by simp only [vexec_mem], ?_, by lanes, by lanes⟩
    intro r hr i
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2⟩ := hr
    lanes

/-! ## Moving `Mid` through the pieces -/

theorem Mid.data {s st : S} {fa : Quad32 → Quad32} {g : Nat → GLane} (M : Mid s st fa g) (src : Reg) (d : Int)
    (hx : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m src d)) 32)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = counterMask) :
    ∃ out tr, execBlock I (ghashLoadData src d) st = some (out, tr) ∧
      Mid s out fa (fun i => { g i with data := reverseBytesQuad32 (pairLane s.vg src d i) }) := by
  obtain ⟨out, tr, run, k, mm, fr, eff⟩ := load_data_run src d st (by rwa [M.ctx.regions, M.ctx.ea])
    (fun i hi => by rw [M.ctx.lanes .xmm0 (by decide) i, hm i hi])
  exact ⟨out, tr, run, M.piece k mm [.xmm3] (by decide) fr
    (fun i x => { x with data := reverseBytesQuad32 (pairLane s.vg src d i) })
    (fun i hi => by rw [eff i hi, M.ctx.pair])⟩

theorem Mid.power {s st : S} {fa : Quad32 → Quad32} {g : Nat → GLane} (M : Mid s st fa g) (d : Int)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r9 d)) 32) :
    ∃ out tr, execBlock I (ghashLoadPower d) st = some (out, tr) ∧
      Mid s out fa (fun i => { g i with power := pairLane s.vg .r9 d i }) := by
  obtain ⟨out, tr, run, k, mm, fr, eff⟩ := load_power_run d st (by rwa [M.ctx.regions, M.ctx.ea])
  exact ⟨out, tr, run, M.piece k mm [.xmm4] (by decide) fr (fun i x => { x with power := pairLane s.vg .r9 d i })
    (fun i hi => by rw [eff i hi, M.ctx.pair])⟩

theorem Mid.mul {s st : S} {fa : Quad32 → Quad32} {g : Nat → GLane} (M : Mid s st fa g) :
    ∃ out, execBlock I ghashMul st = some (out, []) ∧ Mid s out fa (fun i => (g i).mul) := by
  obtain ⟨out, run, k, mm, fr, eff⟩ := mul_run st
  exact ⟨out, run, M.piece k mm [.xmm1, .xmm2, .xmm5] (by decide) fr (fun _ x => x.mul) eff⟩

theorem Mid.cross {s st : S} {fa : Quad32 → Quad32} {g : Nat → GLane} (M : Mid s st fa g) (r : XReg) (b : Bool)
    (hr : r = .xmm7 ∨ r = .xmm8) :
    ∃ out, execBlock I (ghashCross r (if b then 16 else 0)) st = some (out, []) ∧
      Mid s out fa (fun i => (g i).cross ((if b then hi else lo) (s.vg.lane r i))) := by
  obtain ⟨out, run, k, mm, fr, eff⟩ := cross_run r b hr st
  have hc : r ∈ ctxRegs := by rcases hr with rfl | rfl <;> decide
  exact ⟨out, run, M.piece k mm [.xmm2, .xmm6] (by decide) fr
    (fun i x => x.cross ((if b then hi else lo) (s.vg.lane r i)))
    (fun i hi => by rw [eff i hi, M.ctx.lanes r hc i])⟩

theorem Mid.first {s st : S} {fa : Quad32 → Quad32} {g : Nat → GLane} (M : Mid s st fa g) (src : Reg)
    (hx : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m src 0)) 32)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r9 0)) 32)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = counterMask) :
    ∃ out tr, execBlock I (ghashFirst src) st = some (out, tr) ∧
      Mid s out fa (fun i => (g i).first (reverseBytesQuad32 (pairLane s.vg src 0 i)) (pairLane s.vg .r9 0 i)
        (lo (s.vg.lane .xmm7 i))) := by
  obtain ⟨out, tr, run, k, mm, fr, eff⟩ := first_run src st (by rwa [M.ctx.regions, M.ctx.ea])
    (by rwa [M.ctx.regions, M.ctx.ea]) (fun i hi => by rw [M.ctx.lanes .xmm0 (by decide) i, hm i hi])
  exact ⟨out, tr, run, M.piece k mm [.xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6] (by decide) fr
    (fun i x => x.first (reverseBytesQuad32 (pairLane s.vg src 0 i)) (pairLane s.vg .r9 0 i) (lo (s.vg.lane .xmm7 i)))
    (fun i hi => by rw [eff i hi, M.ctx.pair, M.ctx.pair, M.ctx.lanes .xmm7 (by decide) i])⟩

theorem Mid.foldLow {s st : S} {fa : Quad32 → Quad32} {g : Nat → GLane} (M : Mid s st fa g) :
    ∃ out tr, execBlock I foldLow st = some (out, tr) ∧ Mid s out fa (fun i => (g i).foldLow) := by
  obtain ⟨out, tr, run, k, mm, fr, eff⟩ := fold_low_run st
  exact ⟨out, tr, run, M.piece k mm [.xmm2, .xmm4, .xmm5, .xmm6] (by decide) fr (fun _ x => x.foldLow) eff⟩

theorem Mid.foldHigh {s st : S} {fa : Quad32 → Quad32} {g : Nat → GLane} (M : Mid s st fa g)
    (hp : ∀ i < 2, (g i).power = gfv) :
    ∃ out, execBlock I foldHigh st = some (out, []) ∧ Mid s out fa (fun i => (g i).foldHigh) := by
  obtain ⟨out, run, k, mm, fr, eff⟩ := fold_high_run st (fun i hi => by
    rw [← hp i hi, ← M.ghash i hi]; rfl)
  exact ⟨out, run, M.piece k mm [.xmm1, .xmm2, .xmm6] (by decide) fr (fun _ x => x.foldHigh) eff⟩

/-! ## The interleaved part -/

/-- The displacements from `r11`, the last round key, of the nine round keys
the interleaved part runs. -/
def bulkOffsets : List Int := [-144, -128, -112, -96, -80, -64, -48, -32, -16]

/-- The nine AES rounds the interleaved part runs on each counter lane. -/
def bulkRounds (g : G) (x : Quad32) : Quad32 :=
  bulkOffsets.foldl (fun x d => evalRound x (g.mem.readW (g.ea (m .r11 d)) 128)) x

/-- One more data pair: its load, its low and high products, and its middle
product given the power's halves XORed. -/
def GLane.pair (x : GLane) (data power : Quad32) (k : BitVec 64) : GLane :=
  ({ x with data, power } : GLane).mul.cross k

/-- GHASH lane `i` at the end of the interleaved part, but for the final XOR of
the two lanes. -/
def bulkLane (g : G) (src : Reg) (i : Nat) : GLane :=
  ((((gview g i).first (reverseBytesQuad32 (pairLane g src 0 i)) (pairLane g .r9 0 i) (lo (g.lane .xmm7 i))).pair
    (reverseBytesQuad32 (pairLane g src 32 i)) (pairLane g .r9 32 i) (hi (g.lane .xmm7 i))).pair
    (reverseBytesQuad32 (pairLane g src 64 i)) (pairLane g .r9 64 i) (lo (g.lane .xmm8 i))).pair
    (reverseBytesQuad32 (pairLane g src 96 i)) (pairLane g .r9 96 i) (hi (g.lane .xmm8 i)) |>.foldLow.foldHigh

/-- The interleaved part runs nine AES rounds on the counter lanes and hashes
the four data pairs at `src` into `xmm1`, keeping the rest. -/
theorem interleaved_run (src : Reg) (s : S)
    (hread : ∀ j < 4, ∀ r ∈ [src, .r9], InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m r (bulkOffset j))) 32)
    (hkeys : ∀ d ∈ bulkOffsets, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r11 d)) 16)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = counterMask) :
    ∃ out tr, execBlock I (interleaved src) s = some (out, tr) ∧ Ctx s out ∧
      (∀ r ∈ roundRegs true, ∀ i < 2, out.vg.lane r i = bulkRounds s.vg (s.vg.lane r i)) ∧
      out.vg.lane .xmm1 0 = (bulkLane s.vg src 0).high ^^^ (bulkLane s.vg src 1).high ∧
      out.vg.lane .xmm1 1 = 0 := by
  have data (j : Nat) (hj : j < 4) := hread j hj src (by simp)
  have power (j : Nat) (hj : j < 4) := hread j hj .r9 (by simp)
  have key (d : Int) (hd : d ∈ bulkOffsets) := hkeys d hd
  obtain ⟨t0, e0⟩ := prefetches_run s
  obtain ⟨s1, t1, e1, M1⟩ := (Mid.start s).first src (data 0 (by decide)) (power 0 (by decide)) hm
  obtain ⟨s2, t2, e2, M2⟩ := M1.round (-144) (key _ (by decide))
  obtain ⟨s3, t3, e3, M3⟩ := M2.round (-128) (key _ (by decide))
  obtain ⟨s4, t4, e4, M4⟩ := M3.data src 32 (data 1 (by decide)) hm
  obtain ⟨s5, t5, e5, M5⟩ := M4.power 32 (power 1 (by decide))
  obtain ⟨s6, e6, M6⟩ := M5.mul
  obtain ⟨s7, e7, M7⟩ := M6.cross .xmm7 true (Or.inl rfl)
  obtain ⟨s8, t8, e8, M8⟩ := M7.round (-112) (key _ (by decide))
  obtain ⟨s9, t9, e9, M9⟩ := M8.data src 64 (data 2 (by decide)) hm
  obtain ⟨s10, t10, e10, M10⟩ := M9.power 64 (power 2 (by decide))
  obtain ⟨s11, t11, e11, M11⟩ := M10.round (-96) (key _ (by decide))
  obtain ⟨s12, e12, M12⟩ := M11.mul
  obtain ⟨s13, t13, e13, M13⟩ := M12.round (-80) (key _ (by decide))
  obtain ⟨s14, e14, M14⟩ := M13.cross .xmm8 false (Or.inr rfl)
  obtain ⟨s15, t15, e15, M15⟩ := M14.data src 96 (data 3 (by decide)) hm
  obtain ⟨s16, t16, e16, M16⟩ := M15.round (-64) (key _ (by decide))
  obtain ⟨s17, t17, e17, M17⟩ := M16.power 96 (power 3 (by decide))
  obtain ⟨s18, e18, M18⟩ := M17.mul
  obtain ⟨s19, e19, M19⟩ := M18.cross .xmm8 true (Or.inr rfl)
  obtain ⟨s20, t20, e20, M20⟩ := M19.round (-48) (key _ (by decide))
  obtain ⟨s21, t21, e21, M21⟩ := M20.foldLow
  obtain ⟨s22, t22, e22, M22⟩ := M21.round (-32) (key _ (by decide))
  obtain ⟨s23, e23, M23⟩ := M22.foldHigh (fun _ _ => rfl)
  obtain ⟨s24, t24, e24, M24⟩ := M23.round (-16) (key _ (by decide))
  obtain ⟨out, e25, k25, mm25, fr25, x0, x1⟩ := fold_lanes_run s24
  have run := execBlock_app (execBlock_app (execBlock_app (execBlock_app (execBlock_app (execBlock_app
    (execBlock_app (execBlock_app (execBlock_app (execBlock_app (execBlock_app (execBlock_app (execBlock_app
    (execBlock_app (execBlock_app (execBlock_app (execBlock_app (execBlock_app (execBlock_app (execBlock_app
    (execBlock_app (execBlock_app (execBlock_app (execBlock_app (execBlock_app e0 e1) e2) e3) e4) e5) e6) e7)
    e8) e9) e10) e11) e12) e13) e14) e15) e16) e17) e18) e19) e20) e21) e22) e23) e24) e25
  have frame (r : XReg) (hr : r ∉ [XReg.xmm1, .xmm2]) (i : Nat) := fr25 r hr i
  refine ⟨out, _, run, M24.ctx.trans ⟨k25, mm25, fun r hr i => frame r ?_ i⟩, ?_, ?_, x1⟩
  · simp only [ctxRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro r hr i hi
    have hn : r ∉ [XReg.xmm1, .xmm2] := by
      simp only [roundRegs, List.cons_append, List.nil_append, ite_true, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> decide
    rw [frame r hn i, M24.aes r hr i hi]
    rfl
  · rw [x0]
    exact congrArg₂ (· ^^^ ·) (congrArg GLane.high (M24.ghash 0 (by decide)))
      (congrArg GLane.high (M24.ghash 1 (by decide)))

/-! ## The GHASH half's result -/

/-- A lane's pending terms. -/
def GLane.terms (x : GLane) : Quad32 × Quad32 × Quad32 := (x.low, x.mid, x.high)

theorem GLane.pair_terms (x : GLane) (d p : Quad32) :
    (x.pair d p (hi p ^^^ lo p)).terms = accum x.terms [(d, p)] := by
  simp only [GLane.pair, GLane.mul, GLane.cross, GLane.terms, accum, karaTerms, lo_xor, lo_swap, Prod.mk.injEq]
  exact ⟨BitVec.xor_comm _ _, BitVec.xor_comm _ _, BitVec.xor_comm _ _⟩

theorem GLane.first_terms (x : GLane) (d p : Quad32) :
    (x.first d p (hi p ^^^ lo p)).terms = karaTerms (d ^^^ x.high) p := by
  simp only [GLane.first, GLane.terms, karaTerms, lo_xor, lo_swap]

theorem GLane.fold_high (x : GLane) : x.foldLow.foldHigh.high = reduceModel x.low x.mid x.high := rfl

theorem accum_zero_cons (a b : Quad32) (ps : List (Quad32 × Quad32)) :
    accum (0, 0, 0) ((a, b) :: ps) = accum (karaTerms a b) ps := by
  show accum ((karaTerms a b).1 ^^^ 0, (karaTerms a b).2.1 ^^^ 0, (karaTerms a b).2.2 ^^^ 0) ps = _
  simp only [xor_zero_quad]

/-- Four pairs, the first with the accumulator XORed in, reduced once. -/
theorem GLane.reduce_pairs (x : GLane) (d0 p0 d1 p1 d2 p2 d3 p3 : Quad32) :
    ((((x.first d0 p0 (hi p0 ^^^ lo p0)).pair d1 p1 (hi p1 ^^^ lo p1)).pair d2 p2 (hi p2 ^^^ lo p2)).pair d3 p3
      (hi p3 ^^^ lo p3)).foldLow.foldHigh.high =
      reduceAll [(d0 ^^^ x.high, p0), (d1, p1), (d2, p2), (d3, p3)] := by
  have ht : ((((x.first d0 p0 (hi p0 ^^^ lo p0)).pair d1 p1 (hi p1 ^^^ lo p1)).pair d2 p2
      (hi p2 ^^^ lo p2)).pair d3 p3 (hi p3 ^^^ lo p3)).terms =
      accum (karaTerms (d0 ^^^ x.high) p0) [(d1, p1), (d2, p2), (d3, p3)] := by
    rw [GLane.pair_terms, GLane.pair_terms, GLane.pair_terms, GLane.first_terms]
    rfl
  rw [GLane.fold_high]
  simp only [reduceAll, accum_zero_cons]
  simpa only [GLane.terms] using congrArg (fun t : Quad32 × Quad32 × Quad32 => reduceModel t.1 t.2.1 t.2.2) ht

theorem bulkLane_high (g : G) (src : Reg) (i : Nat) (d0 d1 d2 d3 p0 p1 p2 p3 : Quad32)
    (hd0 : reverseBytesQuad32 (pairLane g src 0 i) = d0) (hd1 : reverseBytesQuad32 (pairLane g src 32 i) = d1)
    (hd2 : reverseBytesQuad32 (pairLane g src 64 i) = d2) (hd3 : reverseBytesQuad32 (pairLane g src 96 i) = d3)
    (hp0 : pairLane g .r9 0 i = p0) (hp1 : pairLane g .r9 32 i = p1) (hp2 : pairLane g .r9 64 i = p2)
    (hp3 : pairLane g .r9 96 i = p3)
    (hk0 : lo (g.lane .xmm7 i) = hi p0 ^^^ lo p0) (hk1 : hi (g.lane .xmm7 i) = hi p1 ^^^ lo p1)
    (hk2 : lo (g.lane .xmm8 i) = hi p2 ^^^ lo p2) (hk3 : hi (g.lane .xmm8 i) = hi p3 ^^^ lo p3) :
    (bulkLane g src i).high = reduceAll [(d0 ^^^ g.lane .xmm1 i, p0), (d1, p1), (d2, p2), (d3, p3)] := by
  unfold bulkLane
  rw [hk0, hk1, hk2, hk3, hd0, hd1, hd2, hd3, hp0, hp1, hp2, hp3]
  exact GLane.reduce_pairs _ _ _ _ _ _ _ _ _

/-- The interleaved part advances GHASH from the incoming accumulator over the
eight blocks at `src`, with the descending powers in the kernel's table. -/
theorem interleaved_ghash (src : Reg) (s : S) (h c : Quad32) (b : Nat → Quad32)
    (hread : ∀ j < 4, ∀ r ∈ [src, .r9], InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m r (bulkOffset j))) 32)
    (hkeys : ∀ d ∈ bulkOffsets, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r11 d)) 16)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = counterMask)
    (hk : ∀ i < 2, ∀ j < 4,
      let p := pairLane s.vg .r9 (bulkOffset j) i
      (if j < 2 then
        if j = 0 then lo (s.vg.lane .xmm7 i) else hi (s.vg.lane .xmm7 i)
      else
        if j = 2 then lo (s.vg.lane .xmm8 i) else hi (s.vg.lane .xmm8 i)) = hi p ^^^ lo p)
    (hacc₀ : s.vg.lane .xmm1 0 = c) (hacc₁ : s.vg.lane .xmm1 1 = 0)
    (hdata : ∀ i < 2, ∀ j < 4, reverseBytesQuad32 (pairLane s.vg src (bulkOffset j) i) = b (2 * j + i))
    (hpower : ∀ i < 2, ∀ j < 4, pairLane s.vg .r9 (bulkOffset j) i = pw h (8 - (2 * j + i))) :
    ∃ out tr, execBlock I (interleaved src) s = some (out, tr) ∧ Ctx s out ∧
      (∀ r ∈ roundRegs true, ∀ i < 2, out.vg.lane r i = bulkRounds s.vg (s.vg.lane r i)) ∧
      toPoly (out.vg.lane .xmm1 0) = ghashPoly (toPoly h) (toPoly c) ((List.range 8).map fun j => toPoly (b j)) ∧
      out.vg.lane .xmm1 1 = 0 := by
  obtain ⟨out, tr, run, ctx, aes, x0, x1⟩ := interleaved_run src s hread hkeys hm
  refine ⟨out, tr, run, ctx, aes, ?_, x1⟩
  have key (i : Nat) (hil : i < 2) (j : Nat) (hj : j < 4) :
      (if j < 2 then if j = 0 then lo (s.vg.lane .xmm7 i) else hi (s.vg.lane .xmm7 i)
        else if j = 2 then lo (s.vg.lane .xmm8 i) else hi (s.vg.lane .xmm8 i)) =
        hi (pw h (8 - (2 * j + i))) ^^^ lo (pw h (8 - (2 * j + i))) := by
    rw [← hpower i hil j hj]
    exact hk i hil j hj
  have l0 := bulkLane_high s.vg src 0 (b 0) (b 2) (b 4) (b 6) (pw h 8) (pw h 6) (pw h 4) (pw h 2)
    (hdata 0 (by decide) 0 (by decide)) (hdata 0 (by decide) 1 (by decide)) (hdata 0 (by decide) 2 (by decide))
    (hdata 0 (by decide) 3 (by decide)) (hpower 0 (by decide) 0 (by decide)) (hpower 0 (by decide) 1 (by decide))
    (hpower 0 (by decide) 2 (by decide)) (hpower 0 (by decide) 3 (by decide))
    (key 0 (by decide) 0 (by decide)) (key 0 (by decide) 1 (by decide)) (key 0 (by decide) 2 (by decide))
    (key 0 (by decide) 3 (by decide))
  have l1 := bulkLane_high s.vg src 1 (b 1) (b 3) (b 5) (b 7) (pw h 7) (pw h 5) (pw h 3) (pw h 1)
    (hdata 1 (by decide) 0 (by decide)) (hdata 1 (by decide) 1 (by decide)) (hdata 1 (by decide) 2 (by decide))
    (hdata 1 (by decide) 3 (by decide)) (hpower 1 (by decide) 0 (by decide)) (hpower 1 (by decide) 1 (by decide))
    (hpower 1 (by decide) 2 (by decide)) (hpower 1 (by decide) 3 (by decide))
    (key 1 (by decide) 0 (by decide)) (key 1 (by decide) 1 (by decide)) (key 1 (by decide) 2 (by decide))
    (key 1 (by decide) 3 (by decide))
  rw [x0, l0, l1, hacc₀, hacc₁, ← eight_blocks h c b]
  simp only [reduceFour, show List.range 4 = [0, 1, 2, 3] by rfl, List.map_cons, List.map_nil, Nat.reduceMul,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, xor_zero_quad]

end rind.x86_64.aesgcmavx2asm

/-- info: 'rind.x86_64.aesgcmavx2asm.interleaved_ghash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx2asm.interleaved_ghash
