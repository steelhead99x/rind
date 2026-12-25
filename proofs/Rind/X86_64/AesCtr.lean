module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.AesCtrLayout
public import Rind.X86_64.AesNi
public import RindIsa.X86_64.AesCtr
@[expose] public section

/-!
# The AES-NI counter mode, proven

`ctr_correct` holds for five and eight blocks and for AES's three key sizes.
Block `i` of the data is XORed with FIPS 197's cipher of counter block `i`,
nothing else is written, and the time depends on the pointers and the number
of round keys alone.
-/

open VG VG.X86_64 rind.vale rind.x86_64.asm rind.x86_64.hashBlocks rind.x86_64.aesNi
open rind.x86_64.taint hiding step
open Rind.X86_64.Vpaes (m x)
open Rind.X86_64.AesCtr (lane load each counts outputs)

namespace rind.x86_64.aesCtr

/-! ## The registers -/

theorem lane_inj : ∀ i < 8, ∀ j < 8, lane i = lane j → i = j := by decide

theorem lane_ne (i : Nat) : lane i ≠ .xmm8 ∧ lane i ≠ .xmm9 ∧ lane i ≠ .xmm10 := by
  unfold lane; split <;> decide

/-- Outside memory and the three general registers it uses, the block changes
only vector registers and flags. -/
structure Keep (e s : S) : Prop where
  gpr : ∀ g, g ∉ [Reg.rcx, .rsi, .r8] → s.vg.gpr g = e.vg.gpr g
  rest : rest s = rest e
  rd : s.vg.rd = e.vg.rd
  wr : s.vg.wr = e.vg.wr

theorem Keep.of {e s t : S} (h : Keep e s) (gpr : t.vg.gpr = s.vg.gpr) (fix : fixed t = fixed s) : Keep e t :=
  ⟨fun g hg => (congrFun gpr g).trans (h.gpr g hg), (congrArg (·.2.2.2) fix).trans h.rest,
    (congrArg (·.2.1) fix).trans h.rd, (congrArg (·.2.2.1) fix).trans h.wr⟩

theorem row_add (mem : Mem) (a : Addr) (i j : Nat) : row mem (a + BitVec.ofNat 64 (16 * i)) j = row mem a (i + j) := by
  rw [row, row, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-- One instruction's `op` with XMM8 on each of the first `k` blocks. -/
theorem each_run (op : XBinOp) {n : Nat} (hn : n ≤ 8) {s : S} : ∀ k ≤ n, WP I (.block (each op k)) s fun t =>
    t.vg.gpr = s.vg.gpr ∧ fixed t = fixed s ∧ t.vg.xmm .xmm8 = s.vg.xmm .xmm8 ∧ ∀ i < n,
      t.vg.xmm (lane i) = if i < k then op.eval (s.vg.xmm (lane i)) (s.vg.xmm .xmm8) else s.vg.xmm (lane i)
  | 0, _ => WP.of_runBlock ⟨s, run_nil s, rfl, rfl, rfl, fun i _ => (ite_eq_right (Nat.not_lt_zero i)).symm⟩
  | k + 1, hk => by
    rw [each]
    refine WP.block_append (WP.mono (each_run op hn k (by omega)) fun t ⟨gpr, fix, key, val⟩ => start ?_)
    rw [x, run_x, run_nil]
    refine ⟨_, rfl, gpr, fix, ?_, fun i hi => ?_⟩
    · rw [vg_on, xmm_bin, ite_eq_right (lane_ne k).1.symm]
      exact key
    · rw [vg_on, xmm_bin, key]
      by_cases last : i = k
      · rw [ite_eq_left (congrArg lane last), ← last, val i hi, ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right fun same => last (lane_inj i (by omega) k (by omega) same), val i hi]
        by_cases below : i < k
        · rw [ite_eq_left below, ite_eq_left (by omega)]
        · rw [ite_eq_right below, ite_eq_right (by omega)]

/-! ## The counter blocks -/

/-- The shuffle that reverses each half, and the counter's one. -/
def halves : BitVec 128 := 0x08090a0b0c0d0e0f0001020304050607#128
def one : BitVec 128 := 0x10000000000000000#128

theorem imm_2 : (2 : BitVec 32).signExtend 64 = 2#64 := by decide

/-- XMM8 holds counter `k` with its halves reversed, and blocks 0 to `k` theirs. -/
structure Counted (y : BitVec 128) (k : Nat) (s : S) : Prop where
  rev : s.vg.xmm .xmm9 = halves
  one : s.vg.xmm .xmm10 = one
  next : s.vg.xmm .xmm8 = swap (inc32 (reverseBytesQuad32 y) k)
  lanes : ∀ i ≤ k, s.vg.xmm (lane i) = counter y i

theorem run_alu_add (r : Reg) (n : BitVec 32) (is : List Ins) (s : S) (g : VG.X86_64.State) :
    runBlock I (Rind.X86_64.AesCtr.alu .add r (.imm n) :: is) (on s g) =
      runBlock I is (on s (added g r (n.signExtend 64))) := run_add r n is s g
theorem run_alu_sub (r : Reg) (n : BitVec 32) (is : List Ins) (s : S) (g : VG.X86_64.State) :
    runBlock I (Rind.X86_64.AesCtr.alu .sub r (.imm n) :: is) (on s g) =
      runBlock I is (on s (subbed g r (n.signExtend 64))) := run_sub r n is s g

theorem enter_run (e : S) : WP I (.block Rind.X86_64.AesCtr.enter) e fun s =>
    Keep e s ∧ s.vg.mem = e.vg.mem ∧ s.vg.gpr .rsi = e.vg.gpr .rsi ∧ s.vg.gpr .rcx = e.vg.gpr .rcx - 2#64 ∧
      Counted (e.vg.gpr .rdx ++ e.vg.gpr .rax) 0 s := by
  have mov32 (is : List Ins) (g : VG.X86_64.State) : runBlock I (.vg (.mov32 .r8 (.imm 1)) :: is) (on e g) =
      runBlock I is (on e (g.setReg .r8 1#64)) := by rw [runBlock]; rfl
  have pair (u v : BitVec 64) : XBinOp.eval .punpcklqdq (0#64 ++ u) (0#64 ++ v) = v ++ u := joined u v
  have block (y : BitVec 128) : counter y 0 = y := by rw [counter, inc32_zero, reverseBytesQuad32_involutive]
  apply start
  simp only [Rind.X86_64.AesCtr.enter, x]
  rw [run_alu_sub, imm_2]
  repeat first | rw [run_x] | rw [run_imm] | rw [mov32]
  rw [run_nil]
  refine ⟨_, rfl, ⟨fun r hr => ?_, by rfl, by rfl, by rfl⟩, by rfl, by simp, by simp, ?_, ?_, ?_, fun i hi => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [hr]
  · simp only [vg_on, xmm_bin, xmm_movq, xmm_setReg, xmm_subbed, gpr_setReg, reduceCtorEq, ite_true, ite_false]
    exact (pair _ _).trans (by decide)
  · simp
    rw [pxor_eq, BitVec.xor_self]
    decide
  · have mask : XBinOp.eval .punpcklqdq 283686952306183#128 579005069656919567#128 = halves := by decide
    simp [pair, mask, movdqa_eq, halves, vaes.pshufb_halves, inc32_zero]
  · obtain rfl := Nat.le_zero.mp hi
    simp [pair, lane, block]

theorem counts_run {y : BitVec 128} {s : S} (h : Counted y 0 s) : ∀ k ≤ 7, WP I (.block (counts k)) s fun t =>
    t.vg.gpr = s.vg.gpr ∧ fixed t = fixed s ∧ Counted y k t
  | 0, _ => WP.of_runBlock ⟨s, run_nil s, rfl, rfl, h⟩
  | k + 1, hk => by
    rw [counts]
    refine WP.block_append (WP.mono (counts_run h k (by omega)) fun t ⟨gpr, fix, c⟩ => start ?_)
    have stepped : XBinOp.eval .paddd (t.vg.xmm .xmm8) (t.vg.xmm .xmm10) = swap (inc32 (reverseBytesQuad32 y) (k + 1)) := by
      rw [c.next, c.one, one, vaes.paddd_swap, inc32_inc32]
    obtain ⟨n8, n9, n10⟩ := lane_ne (k + 1)
    simp only [x]
    rw [run_x, run_x, run_x, run_nil]
    refine ⟨_, rfl, gpr, fix, ?_, ?_, ?_, fun i hi => ?_⟩
    · simp [n9.symm, c.rev]
    · simp [n10.symm, c.one]
    · simp [n8.symm, stepped]
    · by_cases last : i = k + 1
      · subst last
        simp [n9.symm, stepped, movdqa_eq, c.rev, halves, vaes.pshufb_swap, counter]
      · have other : lane i ≠ lane (k + 1) := fun same => last (lane_inj i (by omega) (k + 1) (by omega) same)
        simp [other, (lane_ne i).1, c.lanes i (by omega)]

/-! ## The rounds -/

section
variable {n r : Nat} {e : S} (he : Pre n r e)

/-- FIPS 197's rounds as the instructions compute them. -/
abbrev state (e : S) (t i : Nat) : BitVec 128 :=
  rounds (XBinOp.eval .aesenc) (row e.vg.mem (e.vg.gpr .rsi))
    (counter (e.vg.gpr .rdx ++ e.vg.gpr .rax) i ^^^ row e.vg.mem (e.vg.gpr .rsi) 0) t

/-- After `t` rounds of the loop. -/
structure Rounded (n r : Nat) (e : S) (t : Nat) (s : S) : Prop extends Keep e s where
  mem : s.vg.mem = e.vg.mem
  rsi : s.vg.gpr .rsi = e.vg.gpr .rsi + BitVec.ofNat 64 (16 * t)
  rcx : s.vg.gpr .rcx = BitVec.ofNat 64 (r - 1 - t)
  lanes : ∀ i < n, s.vg.xmm (lane i) = state e t i

include he in
/-- Round key `t + j`, `j` places past RSI. -/
theorem key_run {t j : Nat} (ht : t + j ≤ r) {g : VG.X86_64.State} (rd : g.rd = e.vg.rd) (mem : g.mem = e.vg.mem)
    (rsi : g.gpr .rsi = e.vg.gpr .rsi + BitVec.ofNat 64 (16 * t)) (is : List Ins) (s : S) :
    runBlock I (load .rsi j :: is) (on s g) =
      runBlock I is (on s (g.setXmm .xmm8 (row e.vg.mem (e.vg.gpr .rsi) (t + j)))) := by
  have at' : g.gpr .rsi + BitVec.ofNat 64 (16 * j) = e.vg.gpr .rsi + BitVec.ofNat 64 (16 * (t + j)) := by
    rw [rsi, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  rw [load, run_key (by
    rw [at', rd, he.rd]
    exact inside (List.mem_append_left _ (List.mem_singleton_self _)) ht), mem, rsi, row_add]

theorem down {k : Nat} (hk : k + 1 < 2 ^ 64) : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k ∧
    (BitVec.ofNat 64 (k + 1) - 1#64 == 0) = decide (k = 0) := by
  have less : BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨less, ?_⟩
  rw [less, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]
  omega

include he in
theorem first_run (pos : 0 < n) (hn : n ≤ 8) (hr : 2 ≤ r) :
    WP I (.block (Rind.X86_64.AesCtr.enter ++ (counts (n - 1) ++ load .rsi 0 :: each .pxor n))) e
      (Rounded n r e 0) := by
  refine WP.block_append (WP.mono (enter_run e) fun a ⟨ka, ma, sa, ca, ha⟩ => ?_)
  refine WP.block_append (WP.mono (counts_run ha (n - 1) (by omega)) fun b ⟨gb, fb, hb⟩ => ?_)
  have kb := ka.of gb fb
  have mb : b.vg.mem = e.vg.mem := (congrArg (·.1) fb).trans ma
  have sb : b.vg.gpr .rsi = e.vg.gpr .rsi := (congrFun gb _).trans sa
  -- The round key's load is a block of its own.
  rw [show load .rsi 0 :: each .pxor n = [load .rsi 0] ++ each .pxor n from rfl]
  refine WP.block_append (start ?_)
  rw [key_run he (t := 0) (j := 0) (by omega) kb.rd mb (by simp [sb]), run_nil]
  refine ⟨_, rfl, WP.mono (each_run .pxor hn n (Nat.le_refl _)) fun u ⟨gu, fu, _, hu⟩ => ?_⟩
  refine ⟨kb.of gu fu, (congrArg (·.1) fu).trans mb, ?_, ?_, fun i hi => ?_⟩
  · rw [gu]; simp [sb]
  · rw [gu, show r - 1 - 0 = r + 1 - 2 by omega]
    change b.vg.gpr .rcx = _
    rw [gb, ca, he.len]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · rw [hu i hi, ite_eq_left hi, vg_on, xmm_setXmm, xmm_setXmm, ite_eq_right (lane_ne i).1, ite_eq_left rfl,
      hb.lanes i (by omega), pxor_eq]
    rfl

include he in
theorem round_run (hn : n ≤ 8) (hr : r < 2 ^ 60) {t : Nat} (ht : t + 1 < r) {s : S} (h : Rounded n r e t s) :
    WP I (.block (Rind.X86_64.AesCtr.round n)) s fun u =>
      I.eval (.vg .ne) u = some (decide (t < r - 2)) ∧ Rounded n r e (t + 1) u := by
  have rsi : (added s.vg .rsi 16#64).gpr .rsi = e.vg.gpr .rsi + BitVec.ofNat 64 (16 * (t + 1)) := by
    rw [gpr_added, ite_eq_left rfl, h.rsi, next_row]
  rw [show Rind.X86_64.AesCtr.round n = [Rind.X86_64.AesCtr.alu .add .rsi (.imm 16), load .rsi 0] ++
    (each .aesenc n ++ [Rind.X86_64.AesCtr.alu .sub .rcx (.imm 1)]) from rfl]
  refine WP.block_append (start ?_)
  rw [run_alu_add, imm_16, key_run he (t := t + 1) (j := 0) (g := added s.vg .rsi 16#64) (by omega) h.rd h.mem rsi, run_nil]
  refine ⟨_, rfl, WP.block_append (WP.mono (each_run .aesenc hn n (Nat.le_refl _)) fun a ⟨ga, fa, _, ha⟩ => start ?_)⟩
  rw [run_alu_sub, imm_1, run_nil]
  have rcx : a.vg.gpr .rcx = BitVec.ofNat 64 (r - 1 - (t + 1) + 1) := by
    rw [ga, show r - 1 - (t + 1) + 1 = r - 1 - t by omega, ← h.rcx]
    simp
  obtain ⟨less, zero⟩ := down (k := r - 1 - (t + 1)) (by omega)
  have mem : a.vg.mem = e.vg.mem := (congrArg (·.1) fa).trans h.mem
  refine ⟨_, rfl, ?_, ⟨fun g hg => ?_, ?_, ?_, ?_⟩, mem, ?_, ?_, fun i hi => ?_⟩
  · rw [eval_ne, vg_on, zf_subbed, rcx, zero, Option.map_some, ← decide_not]
    exact congrArg some (decide_eq_decide.mpr (by omega))
  · have others := hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at others
    simp [ga, others, h.gpr g hg]
  · exact (congrArg (·.2.2.2) fa).trans h.rest
  · exact (congrArg (·.2.1) fa).trans h.rd
  · exact (congrArg (·.2.2.1) fa).trans h.wr
  · rw [vg_on, gpr_subbed, ite_eq_right (by decide), ga]
    exact rsi
  · rw [vg_on, gpr_subbed, ite_eq_left rfl, rcx, less]
  · rw [vg_on, xmm_subbed, ha i hi, ite_eq_left hi, vg_on, xmm_setXmm, xmm_setXmm, ite_eq_right (lane_ne i).1,
      ite_eq_left rfl, xmm_added, h.lanes i hi]
    rfl

/-! ## The data -/

/-- The cipher of counter block `i`, as the instructions compute it. -/
abbrev stream (r : Nat) (e : S) (i : Nat) : BitVec 128 :=
  aesNi.cipher (XBinOp.eval .aesenc) (XBinOp.eval .aesenclast) r (row e.vg.mem (e.vg.gpr .rsi))
    (counter (e.vg.gpr .rdx ++ e.vg.gpr .rax) i)

/-- The first `k` blocks are written. -/
structure Written (n r : Nat) (e : S) (k : Nat) (s : S) : Prop extends Keep e s where
  mem : abi.Outside [⟨e.vg.gpr .rdi, 16 * n⟩] e.vg.mem s.vg.mem
  data : ∀ i < n, row s.vg.mem (e.vg.gpr .rdi) i =
    if i < k then row e.vg.mem (e.vg.gpr .rdi) i ^^^ stream r e i else row e.vg.mem (e.vg.gpr .rdi) i
  lanes : ∀ i < n, k ≤ i → s.vg.xmm (lane i) = stream r e i

include he in
theorem last_run (hn : n ≤ 8) (hr : 2 ≤ r) {s : S} (h : Rounded n r e (r - 1) s) :
    WP I (.block (load .rsi 1 :: each .aesenclast n)) s (Written n r e 0) := by
  rw [show load .rsi 1 :: each .aesenclast n = [load .rsi 1] ++ each .aesenclast n from rfl]
  refine WP.block_append (start ?_)
  rw [key_run he (t := r - 1) (j := 1) (by omega) h.rd h.mem h.rsi, run_nil, show r - 1 + 1 = r by omega]
  refine ⟨_, rfl, WP.mono (each_run .aesenclast hn n (Nat.le_refl _)) fun u ⟨gu, fu, _, hu⟩ => ?_⟩
  have mem : u.vg.mem = e.vg.mem := (congrArg (·.1) fu).trans h.mem
  refine ⟨h.toKeep.of gu fu, fun a _ => congrFun mem a, fun i _ => ?_, fun i hi _ => ?_⟩
  · rw [mem, ite_eq_right (Nat.not_lt_zero i)]
  · rw [hu i hi, ite_eq_left hi, vg_on, xmm_setXmm, xmm_setXmm, ite_eq_right (lane_ne i).1, ite_eq_left rfl,
      h.lanes i hi]
    rfl

include he in
theorem output_run (hn : n ≤ 8) {k : Nat} (hk : k < n) {s : S} (h : Written n r e k s) :
    WP I (.block [load .rdi k, x .pxor (lane k) .xmm8, .vg (.movdquStore (m .rdi (16 * k)) (lane k))]) s
      (Written n r e (k + 1)) := by
  have rdi : s.vg.gpr .rdi = e.vg.gpr .rdi := h.gpr _ (by simp)
  have dst : InRegions s.vg.wr (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * k)) 16 := by
    rw [h.wr, he.wr, rdi]
    exact inRegions_sub (len := 16 * n) ⟨_, List.mem_singleton_self _, by simp [Region.Contains]⟩ (by omega)
  have src : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi + BitVec.ofNat 64 (16 * k)) 16 := by
    obtain ⟨w, hw, inside⟩ := dst
    exact ⟨w, List.mem_append_right _ hw, inside⟩
  let v := s.vg.setXmm .xmm8 (row s.vg.mem (s.vg.gpr .rdi) k)
  have value : ((XOp.bin .pxor (lane k) .xmm8).exec v).xmm (lane k) =
      row e.vg.mem (e.vg.gpr .rdi) k ^^^ stream r e k := by
    rw [xmm_bin, ite_eq_left rfl, xmm_setXmm, xmm_setXmm, ite_eq_right (lane_ne k).1, ite_eq_left rfl, pxor_eq, rdi,
      h.data k hk, ite_eq_right (Nat.lt_irrefl k), h.lanes k hk (Nat.le_refl k), BitVec.xor_comm]
  apply start
  rw [load, run_key src, x, run_x, run_put (g := (XOp.bin .pxor (lane k) .xmm8).exec v) dst, run_nil]
  refine ⟨_, rfl, ⟨h.gpr, h.rest, h.rd, h.wr⟩, fun a ha => ?_, fun i hi => ?_, fun i hi hi' => ?_⟩
  · have ha' := ha _ (List.mem_singleton_self _)
    change s.vg.mem.writeW (s.vg.gpr .rdi + _) _ a = _
    rw [rdi]
    refine (Mem.write_apply fun inRow => ha' ?_).trans (h.mem a ha)
    have start : (e.vg.gpr .rdi + BitVec.ofNat 64 (16 * k) - e.vg.gpr .rdi).toNat = 16 * k := by
      rw [rind.asm.add_sub_left, BitVec.toNat_ofNat]; omega
    exact Region.Contains.byte (r := ⟨e.vg.gpr .rdi, 16 * n⟩) (by simp only [Region.Contains, start]; omega) inRow
  · change row (s.vg.mem.writeW (s.vg.gpr .rdi + _) _) _ _ = _
    rw [rdi]
    by_cases last : i = k
    · subst last
      rw [row, Mem.readW_writeW_self _ _ 16 _ (by decide), ite_eq_left (Nat.lt_succ_self _)]
      exact value
    · rw [row, asm.readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega) (by omega)]
      refine (h.data i hi).trans ?_
      by_cases below : i < k
      · rw [ite_eq_left below, ite_eq_left (by omega)]
      · rw [ite_eq_right below, ite_eq_right (by omega)]
  · change (if lane i = lane k then _ else if lane i = .xmm8 then _ else s.vg.xmm (lane i)) = _
    rw [ite_eq_right fun same => absurd (lane_inj i (by omega) k (by omega) same) (by omega),
      ite_eq_right (lane_ne i).1]
    exact h.lanes i hi (by omega)

include he in
theorem outputs_run (hn : n ≤ 8) {s : S} (h : Written n r e 0 s) :
    ∀ k ≤ n, WP I (.block (outputs k)) s (Written n r e k)
  | 0, _ => WP.of_runBlock ⟨s, run_nil s, h⟩
  | k + 1, hk => by
    rw [outputs]
    exact WP.block_append (WP.mono (outputs_run hn h k (by omega)) fun _ hs => output_run he hn (by omega) hs)

include he in
theorem run (pos : 0 < n) (hn : n ≤ 8) (hr : 2 ≤ r) (hr' : r < 2 ^ 60) :
    WP I (Rind.X86_64.AesCtr.prog n) e (Post n r e) := by
  have middle : XBinOp.eval .aesenc = evalRound := by
    funext s k; rw [vaes.aesenc_eq, evalRound, subBytes_shiftRows]
  have last : XBinOp.eval .aesenclast = fun s k => shiftRows (subBytes s) ^^^ k := by
    funext s k; rw [vaes.aesenclast_eq, subBytes_shiftRows]
  refine WP.seq (WP.mono (first_run he pos hn hr) fun a ha => WP.seq ?_)
  refine WP.mono (loop_wp (Rounded n r e) (r - 2) (fun t s ht h => round_run he hn hr' (by omega) h) ha)
    fun b hb => ?_
  rw [show r - 2 + 1 = r - 1 by omega] at hb
  rw [show load .rsi 1 :: (each .aesenclast n ++ outputs n) = (load .rsi 1 :: each .aesenclast n) ++ outputs n from rfl]
  refine WP.block_append (WP.mono (last_run he hn hr hb) fun c hc => ?_)
  refine WP.mono (outputs_run he hn hc n (Nat.le_refl _)) fun u hu => ⟨hu.gpr, hu.rest, hu.mem, fun i hi => ?_⟩
  rw [hu.data i hi, ite_eq_left hi, stream, middle, last]
  rfl

end

/-! ## Constant time -/

theorem constant_time_of {n r : Nat} {code : Prog I} (hc : (check [] code (entry [.rdi, .rsi, .rcx])).isSome = true) :
    ConstantTime I (Pre n r) Public code :=
  aesNi.constant_time_of hc
    (fun s t pub r hr => by
      obtain ⟨hdi, hsi, hcx⟩ := pub
      cases r <;> first | assumption | exact absurd hr (by decide))
    ⟨by decide, by decide, by decide⟩

/-- A state Rust can enter with, all of its memory zero. -/
def initial (n r : Nat) : S where
  vg := {
    gpr := fun g => if g = .rdi then 0 else if g = .rcx then BitVec.ofNat 64 (r + 1) else 0x100000000
    cf := none, zf := none, of := none, sf := none
    mem := fun _ => 0
    rd := [⟨0x100000000, 16 * (r + 1)⟩]
    wr := [⟨0, 16 * n⟩] }
  lo := 0

set_option maxRecDepth 100000 in
theorem ctr_correct {n r : Nat} (hn : n = 5 ∨ n = 8) (hr : Rounds r) :
    (∀ s, Pre n r s → ∃ t u, Exec I (Rind.X86_64.AesCtr.prog n) s t u ∧ Post n r s u) ∧
      ConstantTime I (Pre n r) Public (Rind.X86_64.AesCtr.prog n) ∧ ∃ s, Pre n r s := by
  have small : 2 ≤ r ∧ r < 2 ^ 60 := by rcases hr with rfl | rfl | rfl <;> decide
  refine ⟨fun s h => run h (by omega) (by omega) small.1 small.2, ?_, initial n r, rfl, rfl, rfl⟩
  rcases hn with rfl | rfl <;> exact constant_time_of (by decide +kernel)

/-- info: 'rind.x86_64.aesCtr.ctr_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ctr_correct

end rind.x86_64.aesCtr
