module
public import Rind.X86_64.Sqr8xSpec
public import Rind.X86_64.Sqrx8xShift
public import Rind.X86_64.Sqrx8xRedLoop
@[expose] public section

/-! # bn_sqr8x_internal's shift-and-add blocks, run

`triEndB`, which doubles `t`'s first four words and adds the squares of `a`'s first two; `shift`, a run of the
loop, which does so for eight words and four squares; and `shiftEnd`, the last four words, which then sets up the
reduction. Each doubled word takes the top bit of the word below it, `dw`. -/

open VG VG.X86_64 Rind.X86_64.Mul4x rind.x86_64.asm rind.x86_64.acct rind.x86_64.mul4x rind.x86_64.mulx4x
  rind.x86_64.sqrx8x

set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 4096

namespace rind.x86_64.sqr8x

/-- `x` doubled, with the top bit of `y`, the word below it, shifted in. -/
def dw (x y : BitVec 64) : BitVec 64 := y >>> 63 + x * 2#64

/-- `lea`'s `y >> 63 + 2x`, as `dw`. -/
theorem fold_dw (x y : BitVec 64) : y >>> 63 + x * 2#64 = dw x y := rfl

/-- `2x | y >> 63`, as `lea` then `or` leave it, is `dw`: `2x`'s low bit is clear. -/
theorem fold_dwo (x y : BitVec 64) : x * 2#64 ||| y >>> 63 = dw x y := by
  have h : x * 2#64 &&& y >>> 63 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have hy : y.toNat / 2 ^ 63 ≤ 1 := by have := y.isLt; omega
    simp only [BitVec.toNat_and, BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]
    rcases (by omega : y.toNat / 2 ^ 63 = 0 ∨ y.toNat / 2 ^ 63 = 1) with e | e <;> rw [e]
    · simp
    · rw [Nat.and_one_is_mod]; simp
  rw [dw, BitVec.add_comm, BitVec.add_eq_or_of_and_eq_zero _ _ h]

/-- What doubling keeps: `x`'s top bit carries out, `y`'s comes in. -/
theorem dw_fact (x y : BitVec 64) :
    (dw x y).toNat + 2 ^ 64 * (x >>> 63).toNat = 2 * x.toNat + (y >>> 63).toNat := by
  have := x.isLt; have := y.isLt
  simp only [dw, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  omega

/-- `neg` of zero clears the carry. -/
theorem zero_ne_dec : decide ((0 : BitVec 64) ≠ 0) = false := by decide

/-- `add`'s immediate 32, sign-extended. -/
theorem sext32 : (32 : BitVec 32).signExtend 64 = 32#64 := by decide

/-- The carry out of `shiftEnd`'s chain: the last four words `x0` to `x3` doubled, `y` the word below them, plus
the squares of `A` and `B` and the carry `c`. -/
def seC (x0 x1 x2 x3 y A B : BitVec 64) (c : Bool) : Bool :=
  adcC (dw x3 x2) (mulHi B B) (adcC (dw x2 x1) (mulLo B B) (adcC (dw x1 x0) (mulHi A A) (adcC (dw x0 y) (mulLo A A) c)))

/-- Runs a block, then splits its lemma's claims, leaving those the run's lemmas don't close. -/
syntax "shift_block " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| shift_block [$xs,*]) => `(tactic| (
    apply ex_of_eq
    · rw [execBlock_acc]
      sqr_run [$xs,*]
      rfl
    · rfl
    repeat' (first | apply And.intro | apply Exists.intro)
    all_goals try refine Frame.mk (fun r hr => ?_) ?_ ?_ ?_ rfl
    all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    all_goals try simp (config := { maxSteps := 4000000 }) only [gpr_setReg, mem_setReg, wr_setReg, xmm_setReg,
      others_setReg, gpr_arithFlags, mem_arithFlags, wr_arithFlags, xmm_arithFlags, others_arithFlags, gpr_setFlags,
      mem_setFlags, wr_setFlags, xmm_setFlags, others_setFlags, gpr_setMem, mem_setMem, wr_setMem, xmm_setMem,
      others_setMem, gpr_execMul, mem_execMul, wr_execMul, xmm_execMul, others_execMul, cf_arithFlags, cf_setReg,
      cf_setFlags, cf_setMem, cf_execMul, of_setReg, of_setFlags, of_arithFlags, of_setMem, zf_setReg, zf_setFlags,
      zf_arithFlags, zf_setMem, reduceCtorEq, ↓reduceIte, *]
    all_goals first
      | with_reducible rfl
      | skip))

/-- The words `triEndB` reads and writes, from `a`'s word `z`, 0. -/
def tbTrace (ap fp : Addr) (z : Nat) : List Leak :=
  [.addr (wa ap z), .addr (wa fp 8), .addr (wa fp 9), .addr (wa fp 10), .addr (wa ap (z + 1)), .addr (wa fp 7),
   .addr (wa fp 8), .addr (wa fp 11), .addr (wa fp 12), .addr (wa ap (z + 2)), .addr (wa fp 9), .addr (wa fp 10)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `triEndB`: `t`'s words 1 to 3 doubled, word 0 taken as zero, plus the squares of `a`'s first two words, stored
at `t`'s words 0 to 3, the carry out in `r15`'s mask; it loads `t`'s next two words, `a`'s third, and keeps the
top bit of `t`'s word 3. Its `a` index `z`, 0, is a variable so that the run's address arithmetic stays in
`wa`'s form. -/
theorem tb_ok (s : S) (k z : Nat) (ap np fp : Addr) (a : Nat → BitVec 64) (hz : z = 0) (hk : 8 ≤ k)
    (ar : Arr s k ap np fp)
    (hrsp : s.vg.gpr .rsp = fp) (hb : s.vg.gpr .rsi + s.vg.gpr .rbp * 1#64 = wa ap (z + 2))
    (hrcx : s.vg.gpr .rcx = 0) (hr14 : s.vg.gpr .r14 = 0) (hr15 : s.vg.gpr .r15 = 0)
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) :
    ∃ s', execBlock I triEndB s = some (s', tbTrace ap fp z) ∧
      ∃ (o0 o1 o2 o3 : BitVec 64) (c : Bool),
      s'.vg.mem = (((s.vg.mem.writeW (wa fp 7) o0).writeW (wa fp 8) o1).writeW (wa fp 9) o2).writeW (wa fp 10) o3 ∧
      s'.vg.gpr .rdi = wa fp 15 ∧ s'.vg.gpr .rbp = wa (s.vg.gpr .rbp) 2 ∧ s'.vg.gpr .rax = a (z + 2) ∧
      s'.vg.gpr .r10 = s.vg.mem.readW (wa fp 11) 64 ∧ s'.vg.gpr .r11 = s.vg.mem.readW (wa fp 12) 64 ∧
      s'.vg.gpr .r14 = s.vg.mem.readW (wa fp 10) 64 >>> 63 ∧ s'.vg.gpr .r15 = 0 - (BitVec.ofBool c).setWidth 64 ∧
      o0.toNat + o1.toNat * 2 ^ 64 + o2.toNat * 2 ^ 128 + o3.toNat * 2 ^ 192 + c.toNat * 2 ^ 256 =
        (dw (s.vg.mem.readW (wa fp 8) 64) 0).toNat * 2 ^ 64 +
        (dw (s.vg.mem.readW (wa fp 9) 64) (s.vg.mem.readW (wa fp 8) 64)).toNat * 2 ^ 128 +
        (dw (s.vg.mem.readW (wa fp 10) 64) (s.vg.mem.readW (wa fp 9) 64)).toNat * 2 ^ 192 +
        (a z).toNat * (a z).toNat + (a (z + 1)).toNat * (a (z + 1)).toNat * 2 ^ 128 ∧
      Frame s s' [.rax, .rbx, .rdx, .rdi, .rbp, .r8, .r10, .r11, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk, hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  shift_block [triEndB, hrsp, hb, hrcx, hr14, hr15, hA, execShift, Nat.reduceLeDiff, and_self, fold_dw, fold_dwo,
    neg_mask_ne, neg_neg', BitVec.sub_self, zero_ne_dec, ↓BitVec.ofNat_add_ofNat]
  all_goals (simp only [wa]; acct)

/-- The words a run of `shift` reads and writes, its `j`th: `t`'s words `8j + 4` on and `a`'s `4j + 3` on. -/
def shTrace (ap fp : Addr) (j : Nat) : List Leak :=
  [.addr (wa fp (8 * j + 13)), .addr (wa fp (8 * j + 14)), .addr (wa ap (4 * j + 3)), .addr (wa fp (8 * j + 11)),
   .addr (wa fp (8 * j + 12)), .addr (wa fp (8 * j + 15)), .addr (wa fp (8 * j + 16)), .addr (wa ap (4 * j + 4)),
   .addr (wa fp (8 * j + 13)), .addr (wa fp (8 * j + 14)), .addr (wa fp (8 * j + 17)), .addr (wa fp (8 * j + 18)),
   .addr (wa ap (4 * j + 5)), .addr (wa fp (8 * j + 15)), .addr (wa fp (8 * j + 16)), .addr (wa fp (8 * j + 19)),
   .addr (wa fp (8 * j + 20)), .addr (wa ap (4 * j + 6)), .addr (wa fp (8 * j + 17)), .addr (wa fp (8 * j + 18))]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- Run `j` of `shift`: `t`'s words `8j + 4` to `8j + 11` doubled, the first two in `r10` and `r11` and the top bit
of the word below in `r14`, plus the squares of `a`'s words `4j + 2` to `4j + 5` and the carry `r15`'s mask holds,
stored in place, the carry out the new mask; it loads the next two words, `a`'s next, and keeps the top bit of the
last word it doubled. -/
theorem sh_ok (s : S) (k j : Nat) (ap np fp : Addr) (a : Nat → BitVec 64) (y : BitVec 64) (c : Bool)
    (hj : 4 * j + 8 ≤ k) (ar : Arr s k ap np fp)
    (hb : s.vg.gpr .rsi + s.vg.gpr .rbp * 1#64 = wa ap (4 * j + 4)) (hrdi : s.vg.gpr .rdi = wa fp (8 * j + 15))
    (hrcx : s.vg.gpr .rcx = 0) (hrax : s.vg.gpr .rax = a (4 * j + 2)) (hr14 : s.vg.gpr .r14 = y >>> 63)
    (hr15 : s.vg.gpr .r15 = 0 - (BitVec.ofBool c).setWidth 64)
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) :
    ∃ s', execBlock I Rind.X86_64.Sqr8x.shift s = some (s', shTrace ap fp j) ∧
      ∃ (o0 o1 o2 o3 o4 o5 o6 o7 : BitVec 64) (c' : Bool),
      s'.vg.mem = (((((((s.vg.mem.writeW (wa fp (8 * j + 11)) o0).writeW (wa fp (8 * j + 12)) o1).writeW
        (wa fp (8 * j + 13)) o2).writeW (wa fp (8 * j + 14)) o3).writeW (wa fp (8 * j + 15)) o4).writeW
        (wa fp (8 * j + 16)) o5).writeW (wa fp (8 * j + 17)) o6).writeW (wa fp (8 * j + 18)) o7 ∧
      s'.vg.gpr .rdi = wa fp (8 * j + 23) ∧ s'.vg.gpr .rbp = wa (s.vg.gpr .rbp) 4 ∧
      s'.vg.zf = some (wa (s.vg.gpr .rbp) 4 == 0) ∧ s'.vg.gpr .rax = a (4 * j + 6) ∧
      s'.vg.gpr .r10 = s.vg.mem.readW (wa fp (8 * j + 19)) 64 ∧
      s'.vg.gpr .r11 = s.vg.mem.readW (wa fp (8 * j + 20)) 64 ∧
      s'.vg.gpr .r14 = s.vg.mem.readW (wa fp (8 * j + 18)) 64 >>> 63 ∧
      s'.vg.gpr .r15 = 0 - (BitVec.ofBool c').setWidth 64 ∧
      o0.toNat + o1.toNat * 2 ^ 64 + o2.toNat * 2 ^ 128 + o3.toNat * 2 ^ 192 + o4.toNat * 2 ^ 256 +
        o5.toNat * 2 ^ 320 + o6.toNat * 2 ^ 384 + o7.toNat * 2 ^ 448 + c'.toNat * 2 ^ 512 =
        (dw (s.vg.gpr .r10) y).toNat + (dw (s.vg.gpr .r11) (s.vg.gpr .r10)).toNat * 2 ^ 64 +
        (dw (s.vg.mem.readW (wa fp (8 * j + 13)) 64) (s.vg.gpr .r11)).toNat * 2 ^ 128 +
        (dw (s.vg.mem.readW (wa fp (8 * j + 14)) 64) (s.vg.mem.readW (wa fp (8 * j + 13)) 64)).toNat * 2 ^ 192 +
        (dw (s.vg.mem.readW (wa fp (8 * j + 15)) 64) (s.vg.mem.readW (wa fp (8 * j + 14)) 64)).toNat * 2 ^ 256 +
        (dw (s.vg.mem.readW (wa fp (8 * j + 16)) 64) (s.vg.mem.readW (wa fp (8 * j + 15)) 64)).toNat * 2 ^ 320 +
        (dw (s.vg.mem.readW (wa fp (8 * j + 17)) 64) (s.vg.mem.readW (wa fp (8 * j + 16)) 64)).toNat * 2 ^ 384 +
        (dw (s.vg.mem.readW (wa fp (8 * j + 18)) 64) (s.vg.mem.readW (wa fp (8 * j + 17)) 64)).toNat * 2 ^ 448 +
        (a (4 * j + 2)).toNat * (a (4 * j + 2)).toNat + (a (4 * j + 3)).toNat * (a (4 * j + 3)).toNat * 2 ^ 128 +
        (a (4 * j + 4)).toNat * (a (4 * j + 4)).toNat * 2 ^ 256 +
        (a (4 * j + 5)).toNat * (a (4 * j + 5)).toNat * 2 ^ 384 + c.toNat ∧
      Frame s s' [.rax, .rbx, .rdx, .rdi, .rbp, .r8, .r10, .r11, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk, hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  shift_block [Rind.X86_64.Sqr8x.shift, hb, hrdi, hrcx, hrax, hr14, hr15, hA, execShift, Nat.reduceLeDiff,
    and_self, fold_dw, fold_dwo, neg_mask_ne, neg_neg', BitVec.sub_self, sext32, ↓BitVec.ofNat_add_ofNat]
  all_goals (simp only [wa]; acct)

/-- The words `shiftEnd` reads and writes, after `j` runs: `t`'s last four, `a`'s last, and slots 1 and 2. -/
def seTrace (ap fp : Addr) (j : Nat) : List Leak :=
  [.addr (wa fp (8 * j + 13)), .addr (wa fp (8 * j + 14)), .addr (wa ap (4 * j + 3)), .addr (wa fp (8 * j + 11)),
   .addr (wa fp (8 * j + 12)), .addr (wa fp (8 * j + 13)), .addr (wa fp (8 * j + 14)), .addr (wa fp 1),
   .addr (wa fp 2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `shiftEnd` at `t`'s last four words, `4j + 4 = k`: as a run of `shift`, but for two squares, its carry out
not kept; then `rbp` `np`, `rax` zero, `rdi` and `rdx` at `t`'s upper half and end, slots 1 and 2 `np`'s and `t`'s
ends, and `r9` `-8k`. -/
theorem se_ok (s : S) (k j : Nat) (ap np fp : Addr) (a : Nat → BitVec 64) (y : BitVec 64) (c : Bool)
    (hj : 4 * j + 4 = k) (ar : Arr s k ap np fp) (hrsp : s.vg.gpr .rsp = fp)
    (hrsi : s.vg.gpr .rsi = wa ap (4 * j + 4)) (hrdi : s.vg.gpr .rdi = wa fp (8 * j + 15))
    (hrcx : s.vg.gpr .rcx = 0) (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 (8 * k))
    (hx2 : (s.vg.xmm .xmm2).extractLsb' 0 64 = np)
    (hrax : s.vg.gpr .rax = a (4 * j + 2)) (hr14 : s.vg.gpr .r14 = y >>> 63)
    (hr15 : s.vg.gpr .r15 = 0 - (BitVec.ofBool c).setWidth 64)
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) :
    ∃ s', execBlock I Rind.X86_64.Sqr8x.shiftEnd s = some (s', seTrace ap fp j) ∧
      ∃ (o0 o1 o2 o3 : BitVec 64),
      s'.vg.mem = (((((s.vg.mem.writeW (wa fp (8 * j + 11)) o0).writeW (wa fp (8 * j + 12)) o1).writeW
        (wa fp (8 * j + 13)) o2).writeW (wa fp (8 * j + 14)) o3).writeW (wa fp 1) (s'.vg.gpr .rcx)).writeW
        (wa fp 2) (s'.vg.gpr .rdx) ∧
      s'.vg.gpr .rcx = wa np k ∧ s'.vg.gpr .rdx = wa fp (2 * k + 7) ∧ s'.vg.gpr .rdi = wa fp (k + 7) ∧
      s'.vg.gpr .rbp = np ∧ s'.vg.gpr .rax = 0 ∧ s'.vg.gpr .r9 = BitVec.ofNat 64 (2 ^ 64 - 8 * k) ∧
      o0.toNat + o1.toNat * 2 ^ 64 + o2.toNat * 2 ^ 128 + o3.toNat * 2 ^ 192 +
        (seC (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.mem.readW (wa fp (8 * j + 13)) 64)
          (s.vg.mem.readW (wa fp (8 * j + 14)) 64) y (a (4 * j + 2)) (a (4 * j + 3)) c).toNat * 2 ^ 256 =
        (dw (s.vg.gpr .r10) y).toNat + (dw (s.vg.gpr .r11) (s.vg.gpr .r10)).toNat * 2 ^ 64 +
        (dw (s.vg.mem.readW (wa fp (8 * j + 13)) 64) (s.vg.gpr .r11)).toNat * 2 ^ 128 +
        (dw (s.vg.mem.readW (wa fp (8 * j + 14)) 64) (s.vg.mem.readW (wa fp (8 * j + 13)) 64)).toNat * 2 ^ 192 +
        (a (4 * j + 2)).toNat * (a (4 * j + 2)).toNat + (a (4 * j + 3)).toNat * (a (4 * j + 3)).toNat * 2 ^ 128 +
        c.toNat ∧
      Frame s s' [.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk, hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  shift_block [Rind.X86_64.Sqr8x.shiftEnd, hrsp, hrsi, hrdi, hrcx, hr9, hx2, hrax, hr14, hr15, hA, execShift,
    Nat.reduceLeDiff, and_self, fold_dw, fold_dwo, neg_mask_ne, neg_neg', BitVec.sub_self, BitVec.xor_self,
    xmm_setReg, xmm_arithFlags, xmm_setFlags, xmm_setMem, xmm_execMul, ↓BitVec.ofNat_add_ofNat]
  all_goals first | (simp only [seC, wa]; acct) | (simp only [wa]; clear_state; bv_omega) | (clear_state; bv_omega)

end rind.x86_64.sqr8x
