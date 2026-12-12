module
public import Rind.X86_64.AesGcmAvx2Bulk
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.vale
open Rind.X86_64.AesGcmAvx2

/-!
# The AVX2 kernels' main loop

Each pass of either kernel's main loop ciphers eight counter blocks in place
and hashes eight blocks: the previous pass's ciphertext when encrypting, and
the input it is about to overwrite when decrypting.
-/

namespace rind.x86_64.aesgcmavx2asm

/-- The main loop body of the encrypting (`ENC`) or decrypting kernel. -/
def loopBody (ENC : Bool) : Prog I :=
  seqs [.block [.align 16], .block EncUpdate.cryptLoop4x,
    .ite .l (.block []) (seqs [.ite (.vg .e) (.block []) (.block EncUpdate.cryptLoop4x_2), .block EncUpdate.aes192]),
    .block (if ENC then EncUpdate.aes128 else DecUpdate.aes128)]

/-! ## Selecting the rounds by key length -/

theorem key_cmp (s : S) (alg : Algorithm) (h : s.vg.gpr .r10 = BitVec.ofNat 64 (4 * nk alg)) :
    ∃ out, execBlock I [.vg (.alu32 .cmp .r10 (.imm 24))] s = some (out, []) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧ (∀ r i, out.vg.lane r i = s.vg.lane r i) ∧
      I.eval .l out = some (decide (alg = .AES_128)) ∧
      (alg ≠ .AES_128 → I.eval (.vg .e) out = some (decide (alg = .AES_192))) := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [execAlu32, readSrc32]
    rfl
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ => rfl, ?_, ?_⟩
    · cases alg <;> simp [Rind.X86_64.eval, h, arithFlags, State.setFlags, nk, subOverflow] <;> decide
    · cases alg <;> simp [Rind.X86_64.eval, VG.X86_64.eval, h, arithFlags, State.setFlags, nk]

/-- Round key `nr - k` sits `16 k` bytes below the last one. -/
theorem round_below (base : Addr) (n k : Nat) (hk : k ≤ n) (hn : n ≤ 14) :
    roundAddr base n + BitVec.ofInt 64 (-(16 * k : Int)) = roundAddr base (n - k) := by
  unfold roundAddr
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

theorem evalRounds_add (x : Quad32) (ks : List Quad32) (a b : Nat) :
    evalRounds x ks (a + b) = (List.range b).foldl (fun y j => evalRound y ks[a + j + 1]!) (evalRounds x ks a) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [List.range_succ, List.foldl_append, ← ih]
    rfl

theorem round_at (g : G) (base : Addr) (n k : Nat) (d : Int) (hd : d = -(16 * k : Int)) (hk : k ≤ n)
    (hn : n ≤ 14) (h : g.gpr .r11 = roundAddr base n) : g.ea (m .r11 d) = roundAddr base (n - k) := by
  subst hd
  change g.gpr .r11 + BitVec.ofInt 64 (-(16 * (k : Int))) = _
  rw [h, round_below _ _ _ hk hn]

/-- The rounds ahead of the nine interleaved ones: none for AES-128, two for
AES-192, and four for AES-256. -/
def roundPrefix : Prog I :=
  .ite .l (.block []) (seqs [.ite (.vg .e) (.block []) (.block EncUpdate.cryptLoop4x_2), .block EncUpdate.aes192])

theorem round_prefix (s : S) (base : Addr) (alg : Algorithm) (ks : List Quad32)
    (hl : I.eval .l s = some (decide (alg = .AES_128)))
    (he : alg ≠ .AES_128 → I.eval (.vg .e) s = some (decide (alg = .AES_192)))
    (hlast : s.vg.gpr .r11 = roundAddr base (nr alg))
    (keyRegion : ∀ k, 1 ≤ k → k < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base k) 16)
    (keyAt : ∀ k, 1 ≤ k → k < nr alg → s.vg.mem.readW (roundAddr base k) 128 = ks[k]!) :
    ∃ out tr, Exec I roundPrefix s tr out ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ r ∉ .xmm2 :: roundRegs true, ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      ∀ r ∈ roundRegs true, ∀ i < 2, out.vg.lane r i = evalRounds (s.vg.lane r i) ks (nr alg - 10) := by
  have at_ (g : G) (h : g.gpr .r11 = roundAddr base (nr alg)) (k : Nat) (d : Int) (hd : d = -(16 * k : Int))
      (hk : k ≤ nr alg) : g.ea (m .r11 d) = roundAddr base (nr alg - k) :=
    round_at g base _ k d hd hk (by cases alg <;> decide) h
  cases alg with
  | AES_128 =>
    exact ⟨s, _, Exec.iteT hl (Exec.block rfl), ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ _ => rfl,
      fun _ _ _ _ => rfl⟩
  | AES_192 =>
    have e₁ : s.vg.ea (m .r11 (-176)) = roundAddr base 1 := at_ s.vg hlast 11 (-176) (by decide) (by decide)
    have e₂ : s.vg.ea (m .r11 (-160)) = roundAddr base 2 := at_ s.vg hlast 10 (-160) (by decide) (by decide)
    obtain ⟨out, ho, ko, mo, -, -, fo, ro⟩ := bulk_round_prefix false s
      (by simp only [Bool.false_eq_true, ite_false, e₁]; exact keyRegion 1 (by decide) (by decide))
      (by simp only [Bool.false_eq_true, ite_false, e₂]; exact keyRegion 2 (by decide) (by decide))
    simp only [Bool.false_eq_true, ite_false, e₁, e₂] at ho ro
    refine ⟨out, _, Exec.iteF hl (Exec.seq (Exec.iteT (he (by decide)) (Exec.block rfl)) (Exec.block ho)),
      ko, mo, fo, fun r hr i hi => ?_⟩
    rw [ro r hr i hi, keyAt 1 (by decide) (by decide), keyAt 2 (by decide) (by decide)]
    rfl
  | AES_256 =>
    have e₁ : s.vg.ea (m .r11 (-208)) = roundAddr base 1 := at_ s.vg hlast 13 (-208) (by decide) (by decide)
    have e₂ : s.vg.ea (m .r11 (-192)) = roundAddr base 2 := at_ s.vg hlast 12 (-192) (by decide) (by decide)
    obtain ⟨a, ha, ka, ma, -, -, fa, ra⟩ := bulk_round_prefix true s
      (by simp only [ite_true, e₁]; exact keyRegion 1 (by decide) (by decide))
      (by simp only [ite_true, e₂]; exact keyRegion 2 (by decide) (by decide))
    simp only [ite_true, e₁, e₂] at ha ra
    have e₃ : a.vg.ea (m .r11 (-176)) = roundAddr base 3 :=
      at_ a.vg (by rw [ka.gpr]; exact hlast) 11 (-176) (by decide) (by decide)
    have e₄ : a.vg.ea (m .r11 (-160)) = roundAddr base 4 :=
      at_ a.vg (by rw [ka.gpr]; exact hlast) 10 (-160) (by decide) (by decide)
    obtain ⟨out, ho, ko, mo, -, -, fo, ro⟩ := bulk_round_prefix false a
      (by simp only [Bool.false_eq_true, ite_false, e₃, ka.rd, ka.wr]; exact keyRegion 3 (by decide) (by decide))
      (by simp only [Bool.false_eq_true, ite_false, e₄, ka.rd, ka.wr]; exact keyRegion 4 (by decide) (by decide))
    simp only [Bool.false_eq_true, ite_false, e₃, e₄] at ho ro
    refine ⟨out, _, Exec.iteF hl (Exec.seq (Exec.iteF (he (by decide)) (Exec.block ha)) (Exec.block ho)),
      ka.trans ko, mo.trans ma, fun r hr i => (fo r hr i).trans (fa r hr i), fun r hr i hi => ?_⟩
    rw [ro r hr i hi, ra r hr i hi, ma, keyAt 1 (by decide) (by decide), keyAt 2 (by decide) (by decide),
      keyAt 3 (by decide) (by decide), keyAt 4 (by decide) (by decide)]
    rfl

/-- The nine interleaved rounds finish the middle rounds of the schedule. -/
theorem bulkRounds_eq (g : G) (base : Addr) (alg : Algorithm) (ks : List Quad32)
    (hlast : g.gpr .r11 = roundAddr base (nr alg))
    (keyAt : ∀ k, 1 ≤ k → k < nr alg → g.mem.readW (roundAddr base k) 128 = ks[k]!) (x : Quad32) :
    bulkRounds g (evalRounds x ks (nr alg - 10)) = evalRounds x ks (nr alg - 1) := by
  have hn : 10 ≤ nr alg ∧ nr alg ≤ 14 := by cases alg <;> decide
  have hoff : bulkOffsets = (List.range 9).map fun j => -(16 * ((9 - j : Nat) : Int)) := by decide
  rw [show nr alg - 1 = nr alg - 10 + 9 by omega, evalRounds_add, bulkRounds, hoff, List.foldl_map]
  apply List.foldl_ext
  intro y j hj
  rw [List.mem_range] at hj
  rw [round_at g base (nr alg) (9 - j) _ rfl (by omega) hn.2 hlast, keyAt _ (by omega) (by omega),
    show nr alg - (9 - j) = nr alg - 10 + j + 1 by omega]

/-! ## Advancing the pointers -/

theorem sub_rsi (s : S) :
    ∃ out, execBlock I [.vg (.alu .sub .rsi (.imm (-128)))] s = some (out, []) ∧
      out.vg.gpr .rsi = s.vg.gpr .rsi + 128#64 ∧ (∀ r, r ≠ .rsi → out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.vg.xmm = s.vg.xmm ∧ out.vg.ymmHi = s.vg.ymmHi ∧ out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [readSrc, srcAddrs, execAlu, gpr_setReg, gpr_arithFlags, reduceCtorEq, ite_false, ite_true]
    rfl
  · refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · change s.vg.gpr .rsi - (-128#64) = s.vg.gpr .rsi + 128#64
      bv_omega
    · intro r h
      simp only [gpr_setReg, gpr_arithFlags, h, ite_false]

/-- The decrypting kernel's pointer and length updates, after its stores. -/
def decAdvance : List Ins :=
  [.vg (.alu .sub .rdi (.imm (-128))), .vg (.alu .sub .rsi (.imm (-128))),
   .vg (.alu .add .rdx (.imm (-128))), .vg (.alu .cmp .rdx (.imm 127))]

theorem dec_advance (s : S) :
    ∃ out, execBlock I decAdvance s = some (out, []) ∧
      out.vg.gpr .rdi = s.vg.gpr .rdi + 128#64 ∧ out.vg.gpr .rsi = s.vg.gpr .rsi + 128#64 ∧
      out.vg.gpr .rdx = s.vg.gpr .rdx - 128#64 ∧
      (∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.vg.xmm = s.vg.xmm ∧ out.vg.ymmHi = s.vg.ymmHi ∧
      out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      out.vg.cf = some (decide ((s.vg.gpr .rdx - 128#64).toNat < 127)) ∧
      out.vg.zf = some ((s.vg.gpr .rdx - 128#64) == 127#64) := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [decAdvance, readSrc, srcAddrs, execAlu, gpr_setReg, gpr_arithFlags, reduceCtorEq, ite_false,
      ite_true]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · change s.vg.gpr .rdi - (-128#64) = s.vg.gpr .rdi + 128#64
      bv_omega
    · change s.vg.gpr .rsi - (-128#64) = s.vg.gpr .rsi + 128#64
      bv_omega
    · change s.vg.gpr .rdx + (-128#64) = s.vg.gpr .rdx - 128#64
      rw [BitVec.sub_eq_add_neg]
    · intro r h₁ h₂ h₃
      simp only [gpr_setReg, gpr_arithFlags, h₁, h₂, h₃, ite_false]
    · change some (decide ((s.vg.gpr .rdx + (-128#64)).toNat < 127)) = _
      rw [BitVec.sub_eq_add_neg]
    · change some (((s.vg.gpr .rdx + (-128#64)) - 127#64) == 0) = _
      rw [cmp_eq, BitVec.sub_eq_add_neg]

theorem eval_above (out : S) (x : BitVec 64) (hc : out.vg.cf = some (decide (x.toNat < 127)))
    (hz : out.vg.zf = some (x == 127#64)) : I.eval .a out = some (decide (127 < x.toNat)) := by
  have e : (x == 127#64) = decide (x.toNat = 127) := by
    by_cases h : x = 127#64
    · subst h; rfl
    · have : x.toNat ≠ 127 := fun h' => h (BitVec.eq_of_toNat_eq h')
      simp [h, this]
  simp only [Rind.X86_64.eval, hc, hz, e, Option.bind_some, Option.map_some, Option.some.injEq]
  rcases Nat.lt_trichotomy x.toNat 127 with h | h | h <;> simp [h] <;> omega

/-! ## One pass -/

/-- Where either kernel's main loop hashes: the ciphertext it wrote on the
previous pass when encrypting, and its input when decrypting. -/
def ghashSrc (ENC : Bool) : Reg := if ENC then .rsi else .rdi

/-- What follows the interleaved part of a pass: the last round, the stores,
and the pointer updates. -/
def finish (ENC : Bool) : List Ins :=
  if ENC then .vg (.alu .sub .rsi (.imm (-128))) :: EncUpdate.vaesencLoopFirst4Vecs_1
  else EncUpdate.vaesencLoopFirst4Vecs_1.take 12 ++ decAdvance

theorem aes128_eq (ENC : Bool) :
    (if ENC then EncUpdate.aes128 else DecUpdate.aes128) = interleaved (ghashSrc ENC) ++ finish ENC := by
  cases ENC
  · exact dec_aes128
  · exact enc_aes128

theorem ea_congr {g g' : G} (h : g'.gpr = g.gpr) (mo : MemOp) : g'.ea mo = g.ea mo := by
  unfold State.ea; rw [h]

theorem pairLane_reg {g g' : G} {r : Reg} (hm : g'.mem = g.mem) (hr : g'.gpr r = g.gpr r) :
    pairLane g' r = pairLane g r := by
  funext d i
  simp only [pairLane, hm]
  change (g.mem.readW (g'.gpr r + _) 256).extractLsb' _ _ = (g.mem.readW (g.gpr r + _) 256).extractLsb' _ _
  rw [hr]

theorem inRegions_wr {rd wr : List Region} {a : Addr} {n : Nat} (h : InRegions wr a n) :
    InRegions (rd ++ wr) a n :=
  let ⟨r, hr, hc⟩ := h; ⟨r, List.mem_append_right _ hr, hc⟩

/-- The last round, stores, and pointer updates of either kernel's pass,
writing each counter pair XOR its input back over the input. -/
theorem finish_run (ENC : Bool) (s : S)
    (hio : (if ENC then s.vg.gpr .rsi + 128#64 else s.vg.gpr .rsi) = s.vg.gpr .rdi)
    (hw : ∀ k < 4, InRegions s.vg.wr (s.vg.ea (m .rdi (pairOffset k))) 32) :
    ∃ out tr, execBlock I (finish ENC) s = some (out, tr) ∧
      out.vg.gpr .rdi = s.vg.gpr .rdi + 128#64 ∧ out.vg.gpr .rsi = s.vg.gpr .rsi + 128#64 ∧
      out.vg.gpr .rdx = s.vg.gpr .rdx - 128#64 ∧
      (∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      (∀ r ∉ lastKeyRegs ++ roundRegs true, ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      (∀ k < 4, ∀ i < 2, out.vg.lane (roundRegs true)[k]! i =
        (subBytes (shiftRows (s.vg.lane (roundRegs true)[k]! i)) ^^^ s.vg.lane .xmm10 i) ^^^
          pairLane s.vg .rdi (pairOffset k) i) ∧
      out.vg.mem = (List.range 4).foldl (fun mem k =>
        mem.writeW (s.vg.ea (m .rdi (pairOffset k))) (out.vg.ymm (roundRegs true)[k]!)) s.vg.mem ∧
      I.eval .a out = some (decide (127 < (s.vg.gpr .rdx - 128#64).toNat)) := by
  have hr (k : Nat) (hk : k < 4) := inRegions_wr (rd := s.vg.rd) (hw k hk)
  cases ENC with
  | true =>
    simp only [ite_true] at hio
    obtain ⟨a, ha, sa, ga, ma, rda, wra, xa, ya, mxa, loa⟩ := sub_rsi s
    have gdi : a.vg.gpr .rdi = s.vg.gpr .rdi := ga _ (by decide)
    have src (d : Int) : a.vg.ea (m .rdi d) = s.vg.ea (m .rdi d) := by
      change a.vg.gpr .rdi + _ = s.vg.gpr .rdi + _; rw [gdi]
    have dst (d : Int) : a.vg.ea (m .rsi d) = s.vg.ea (m .rdi d) := by
      change a.vg.gpr .rsi + _ = s.vg.gpr .rdi + _; rw [sa, hio]; rfl
    have la (r : XReg) (i : Nat) : a.vg.lane r i = s.vg.lane r i := by simp only [State.lane, xa, ya]
    obtain ⟨b, hb, kb, fb, lb, mb⟩ := first_bulk_cipher a
      (fun k hk => by rw [rda, wra, src]; exact hr k hk) (fun k hk => by rw [wra, dst]; exact hw k hk)
    obtain ⟨out, ho, di, dx, go, mo, rdo, wro, xo, yo, mxo, loo, cfo, zfo⟩ := first_bulk_advance b
    have lo (r : XReg) (i : Nat) : out.vg.lane r i = b.vg.lane r i := by simp only [State.lane, xo, yo]
    have yo' (r : XReg) : out.vg.ymm r = b.vg.ymm r := by simp only [State.ymm, xo, yo]
    have pl : pairLane a.vg .rdi = pairLane s.vg .rdi := pairLane_reg ma gdi
    have bdx : b.vg.gpr .rdx = s.vg.gpr .rdx := by rw [kb.gpr]; exact ga _ (by decide)
    rw [bdx] at cfo zfo
    refine ⟨out, _, execBlock_app ha (execBlock_app hb ho), by rw [di, kb.gpr, gdi],
      by rw [go _ (by decide) (by decide), kb.gpr, sa], by rw [dx, bdx],
      fun r h₁ h₂ h₃ => by rw [go r h₁ h₃, kb.gpr, ga r h₂], rdo.trans (kb.rd.trans rda),
      wro.trans (kb.wr.trans wra), mxo.trans (kb.mxcsr.trans mxa), loo.trans (kb.lo.trans loa),
      fun r hr i => by rw [lo, fb r hr i, la], fun k hk i hi => by rw [lo, lb k hk i hi]; simp only [la, pl],
      ?_, eval_above out _ cfo zfo⟩
    rw [mo, mb, ma]
    simp only [dst, yo']
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hio
    have dst (d : Int) : s.vg.ea (m .rsi d) = s.vg.ea (m .rdi d) := by
      change s.vg.gpr .rsi + _ = s.vg.gpr .rdi + _; rw [hio]; rfl
    obtain ⟨b, hb, kb, fb, lb, mb⟩ := first_bulk_cipher s hr (fun k hk => by rw [dst]; exact hw k hk)
    obtain ⟨out, ho, di, si, dx, go, mo, rdo, wro, xo, yo, mxo, loo, cfo, zfo⟩ := dec_advance b
    have lo (r : XReg) (i : Nat) : out.vg.lane r i = b.vg.lane r i := by simp only [State.lane, xo, yo]
    have yo' (r : XReg) : out.vg.ymm r = b.vg.ymm r := by simp only [State.ymm, xo, yo]
    rw [kb.gpr] at di si dx cfo zfo
    refine ⟨out, _, execBlock_app hb ho, di, si, dx, fun r h₁ h₂ h₃ => by rw [go r h₁ h₂ h₃, kb.gpr],
      rdo.trans kb.rd, wro.trans kb.wr, mxo.trans kb.mxcsr, loo.trans kb.lo,
      fun r hr i => by rw [lo, fb r hr i], fun k hk i hi => by rw [lo, lb k hk i hi], ?_,
      eval_above out _ cfo zfo⟩
    rw [mo, mb]
    simp only [dst, yo']

theorem pairLane_congr {g g' : G} (hm : g'.mem = g.mem) (hg : g'.gpr = g.gpr) : pairLane g' = pairLane g := by
  funext r
  exact pairLane_reg hm (congrFun hg r)

/-- The 32 bytes a pass writes at pair `k`: two counter blocks' keystream XOR
the input pair. -/
def ctPair (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (j : Nat) (g : G) (k : Nat) : BitVec 256 :=
  (aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (j + 2 * k + 1))) ^^^ pairLane g .rdi (pairOffset k) 1) ++
    (aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (j + 2 * k))) ^^^ pairLane g .rdi (pairOffset k) 0)

/-- One pass of either AVX2 kernel's main loop: it ciphers the eight counter
blocks from `j` over the 128 bytes at `rdi`, folds eight blocks from
`ghashSrc ENC` into GHASH, and compares the remaining length with 128. -/
theorem loop_body (ENC : Bool) (s : S) (base : Addr) (alg : Algorithm) (kw : List (BitVec 32))
    (icb : Quad32) (j : Nat) (h c : Quad32) (b : Nat → Quad32)
    (hr10 : s.vg.gpr .r10 = BitVec.ofNat 64 (4 * nk alg))
    (hr11 : s.vg.gpr .r11 = roundAddr base (nr alg))
    (keyRegion : ∀ k, 1 ≤ k → k < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base k) 16)
    (keyAt : ∀ k, 1 ≤ k → k < nr alg → s.vg.mem.readW (roundAddr base k) 128 = (keyToRoundKeys alg kw)[k]!)
    (keyFirst : ∀ i < 2, s.vg.lane .xmm9 i = (keyToRoundKeys alg kw)[0]!)
    (keyLast : ∀ i < 2, s.vg.lane .xmm10 i = (keyToRoundKeys alg kw)[nr alg]!)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = counterMask)
    (hctr : ∀ i < 2, s.vg.lane .xmm11 i = inc32 icb (j + i))
    (hio : (if ENC then s.vg.gpr .rsi + 128#64 else s.vg.gpr .rsi) = s.vg.gpr .rdi)
    (hw : ∀ k < 4, InRegions s.vg.wr (s.vg.ea (m .rdi (pairOffset k))) 32)
    (hread : ∀ k < 4, ∀ r ∈ [ghashSrc ENC, .r9],
      InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m r (bulkOffset k))) 32)
    (hk : ∀ i < 2, ∀ k < 4,
      let p := pairLane s.vg .r9 (bulkOffset k) i
      (if k < 2 then
        if k = 0 then lo (s.vg.lane .xmm7 i) else hi (s.vg.lane .xmm7 i)
      else
        if k = 2 then lo (s.vg.lane .xmm8 i) else hi (s.vg.lane .xmm8 i)) = hi p ^^^ lo p)
    (hacc₀ : s.vg.lane .xmm1 0 = c) (hacc₁ : s.vg.lane .xmm1 1 = 0)
    (hdata : ∀ i < 2, ∀ k < 4,
      reverseBytesQuad32 (pairLane s.vg (ghashSrc ENC) (bulkOffset k) i) = b (2 * k + i))
    (hpower : ∀ i < 2, ∀ k < 4, pairLane s.vg .r9 (bulkOffset k) i = pw h (8 - (2 * k + i))) :
    ∃ out tr, Exec I (loopBody ENC) s tr out ∧
      out.vg.gpr .rdi = s.vg.gpr .rdi + 128#64 ∧ out.vg.gpr .rsi = s.vg.gpr .rsi + 128#64 ∧
      out.vg.gpr .rdx = s.vg.gpr .rdx - 128#64 ∧
      (∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      (∀ r ∈ [XReg.xmm0, .xmm7, .xmm8, .xmm9, .xmm10], ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      (∀ i < 2, out.vg.lane .xmm11 i = inc32 icb (j + 8 + i)) ∧
      toPoly (out.vg.lane .xmm1 0) =
        ghashPoly (toPoly h) (toPoly c) ((List.range 8).map fun k => toPoly (b k)) ∧
      out.vg.lane .xmm1 1 = 0 ∧
      out.vg.mem = (List.range 4).foldl (fun mem k =>
        mem.writeW (s.vg.ea (m .rdi (pairOffset k))) (ctPair alg kw icb j s.vg k)) s.vg.mem ∧
      I.eval .a out = some (decide (127 < (s.vg.gpr .rdx - 128#64).toNat)) := by
  obtain ⟨a, ha, ka, ma, fa, ca, la⟩ := bulk_counter_batch s icb j _ hm hctr keyFirst
  obtain ⟨a', ha', ka', ma', fa', hl, he⟩ := key_cmp a alg (by rw [ka.gpr]; exact hr10)
  have hcrypt : execBlock I EncUpdate.cryptLoop4x s = some (a', [.addr 0]) := execBlock_app ha ha'
  have ka2 := ka.trans ka'
  have ma2 : a'.vg.mem = s.vg.mem := ma'.trans ma
  obtain ⟨p, tp, hp, kp, mp, fp, lp⟩ := round_prefix a' base alg (keyToRoundKeys alg kw) hl he
    (by rw [ka2.gpr]; exact hr11) (fun k h₁ h₂ => by rw [ka2.rd, ka2.wr]; exact keyRegion k h₁ h₂)
    (fun k h₁ h₂ => by rw [ma2]; exact keyAt k h₁ h₂)
  have kp2 := ka2.trans kp
  have mp2 : p.vg.mem = s.vg.mem := mp.trans ma2
  have keepP (r : XReg) (hr : r ∉ XReg.xmm2 :: XReg.xmm11 :: roundRegs true) (i : Nat) :
      p.vg.lane r i = s.vg.lane r i := by
    rw [fp r (by intro h; apply hr; simp only [List.mem_cons] at h ⊢; tauto) i, fa' r i, fa r hr i]
  have pp : pairLane p.vg = pairLane s.vg := pairLane_congr mp2 kp2.gpr
  have hregp : p.vg.rd ++ p.vg.wr = s.vg.rd ++ s.vg.wr := by rw [kp2.rd, kp2.wr]
  have hn : 10 ≤ nr alg ∧ nr alg ≤ 14 := by cases alg <;> decide
  have hkeysP : ∀ d ∈ bulkOffsets, InRegions (p.vg.rd ++ p.vg.wr) (p.vg.ea (m .r11 d)) 16 := by
    intro d hd
    rw [hregp, ea_congr kp2.gpr]
    have hoff : bulkOffsets = (List.range 9).map fun j => -(16 * ((9 - j : Nat) : Int)) := by decide
    rw [hoff, List.mem_map] at hd
    obtain ⟨k, hk, rfl⟩ := hd
    rw [List.mem_range] at hk
    rw [round_at s.vg base (nr alg) (9 - k) _ rfl (by omega) hn.2 hr11]
    exact keyRegion _ (by omega) (by omega)
  obtain ⟨q, tq, hq, cq, rq, gq₀, gq₁⟩ := interleaved_ghash (ghashSrc ENC) p h c b
    (fun k hk r hr => by rw [hregp, ea_congr kp2.gpr]; exact hread k hk r hr) hkeysP
    (fun i hi => by rw [keepP _ (by decide) i]; exact hm i hi)
    (fun i hi k hk' => by
      simp only [pp, keepP .xmm7 (by decide) i, keepP .xmm8 (by decide) i]; exact hk i hi k hk')
    (by rw [keepP _ (by decide) 0]; exact hacc₀) (by rw [keepP _ (by decide) 1]; exact hacc₁)
    (fun i hi k hk' => by rw [pp]; exact hdata i hi k hk')
    (fun i hi k hk' => by rw [pp]; exact hpower i hi k hk')
  have kq := kp2.trans cq.keeps
  have mq : q.vg.mem = s.vg.mem := cq.mem.trans mp2
  obtain ⟨out, tr, ho, di, si, dx, go, rdo, wro, mxo, loo, fo, lo', mo, co⟩ := finish_run ENC q
    (by rw [kq.gpr]; exact hio) (fun k hk => by rw [kq.wr, ea_congr kq.gpr]; exact hw k hk)
  rw [kq.gpr] at di si dx co
  have hD : execBlock I (if ENC then EncUpdate.aes128 else DecUpdate.aes128) p = some (out, tq ++ tr) := by
    rw [aes128_eq]; exact execBlock_app hq ho
  have keepOut (r : XReg) (h₁ : r ∉ lastKeyRegs ++ roundRegs true) (h₂ : r ∈ ctxRegs) (i : Nat) :
      out.vg.lane r i = p.vg.lane r i := by
    rw [fo r h₁ i, cq.lanes r h₂ i]
  have lane_out (k : Nat) (hk : k < 4) (i : Nat) (hi : i < 2) :
      out.vg.lane (roundRegs true)[k]! i =
        aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (j + 2 * k + i))) ^^^
          pairLane s.vg .rdi (pairOffset k) i := by
    have hreg : (roundRegs true)[k]! ∈ roundRegs true := by interval_cases k <;> decide
    rw [lo' k hk i hi, rq _ hreg i hi, lp _ hreg i hi, fa' _ i, la k hk i hi,
      bulkRounds_eq p.vg base alg _ (by rw [kp2.gpr]; exact hr11) (fun k h₁ h₂ => by rw [mp2]; exact keyAt k h₁ h₂),
      cq.lanes _ (by decide) i, keepP _ (by decide) i, keyLast i hi, pairLane_congr mq kq.gpr,
      aesEncrypt, evalCipher, shiftRows_subBytes]
  have hy (k : Nat) (hk : k < 4) : out.vg.ymm (roundRegs true)[k]! = ctPair alg kw icb j s.vg k := by
    show out.vg.lane (roundRegs true)[k]! 1 ++ out.vg.lane (roundRegs true)[k]! 0 = ctPair alg kw icb j s.vg k
    rw [lane_out k hk 1 (by decide), lane_out k hk 0 (by decide)]
    rfl
  refine ⟨out, _, Exec.seq (Exec.block (rfl : execBlock I [.align 16] s = some (s, [])))
      (Exec.seq (Exec.block hcrypt) (Exec.seq hp (Exec.block hD))),
    di, si, dx, fun r h₁ h₂ h₃ => by rw [go r h₁ h₂ h₃, kq.gpr], rdo.trans kq.rd, wro.trans kq.wr,
    mxo.trans kq.mxcsr, loo.trans kq.lo, ?_, ?_, ?_, ?_, ?_, co⟩
  · intro r hr i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      rw [keepOut _ (by decide) (by decide) i, keepP _ (by decide) i]
  · intro i hi
    rw [keepOut _ (by decide) (by decide) i, fp _ (by decide) i, fa' _ i, ca i hi]
  · rw [fo _ (by decide) 0]; exact gq₀
  · rw [fo _ (by decide) 1]; exact gq₁
  · rw [mo, mq]
    simp only [ea_congr kq.gpr]
    apply List.foldl_ext
    intro mem k hk
    rw [hy k (List.mem_range.mp hk)]

end rind.x86_64.aesgcmavx2asm

/-- info: 'rind.x86_64.aesgcmavx2asm.loop_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx2asm.loop_body
