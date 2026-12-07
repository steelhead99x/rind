module
public import Rind.X86_64.Sqr8xSpec
public import Rind.X86_64.Sqrx8xRed
@[expose] public section

/-! # bn_sqr8x_internal's reduction blocks, run

Each block of the reduction run symbolically, as `Sqrx8xRedAsm` runs `bn_sqrx8x_internal`'s: the frame's words
are a function `g` of their index from the stack pointer, the slots at 1 to 6 and `t`'s word `i` at `i + 7`. This
routine's carry chains are one `mul` and two `add`s a word, `rstep`, whose carries out of the high word cannot
overflow, so a step's sum is exact (`rstep_nat`). -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.acct rind.x86_64.mul4x rind.x86_64.mulx4x rind.x86_64.sqrx8x

set_option linter.unusedSimpArgs false

namespace rind.x86_64.sqr8xred

/-- `imul r64, m64`'s product, the low word of the signed one, which is the unsigned one's. -/
theorem ofInt_mul_toInt (x y : BitVec 64) : BitVec.ofInt 64 (x.toInt * y.toInt) = x * y := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

set_option hygiene false in
/-- Discharges a reduction block's side conditions, as `red_disch` does, through `mul` and `imul` too. -/
macro "sred_disch" : tactic => `(tactic| no_recover first
  | decide
  | (try simp only [rd_setReg, wr_setReg, rd_execMul, wr_execMul, rd_execImul, wr_execImul, rd_arithFlags,
        wr_arithFlags, rd_setFlags, wr_setFlags, rd_setMem, wr_setMem]) <;>
     first
      | (refine inR (List.mem_append_right _ rF) ?_; simp only; red_clear; bv_omega)
      | (refine inR rF ?_; simp only; red_clear; bv_omega)
      | (refine inR rA ?_; simp only; red_clear; bv_omega)
      | (refine inR rN ?_; simp only; red_clear; bv_omega)
      | (unfold Apart; red_clear; constructor <;> bv_omega)
      | omega)

set_option hygiene false in
/-- Proves a reduction block's lemma, as `red_block` does, with `mul`, `imul`, `neg`, and the 32-bit `mov` and
`dec`. -/
syntax "sred_block " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| sred_block [$xs,*]) => `(tactic| (
    apply ex_of_eq
    · rw [execBlock_acc]
      simp (config := { maxSteps := 4000000 }) (disch := sred_disch) only [$xs,*, execAcc_cons, execAcc_nil,
        load64_of, store64_of, ↓ofInt_mul_toInt, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.addrs, srcAddrs,
        VG.X86_64.exec, execAlu, execAlu32, readSrc, readSrc32, Option.map_some,
        Option.bind_some, State.ea, Rind.X86_64.Mul4x.m, Rind.X86_64.Mul4x.mx, ofInt_lit, Int.reduceNeg,
        Int.reduceMod, Int.reduceToNat, Int.reducePow, ea_pos, ea_neg, disp_pos, ea_comb, ofNat_add_pos,
        ofNat_sub_ofNat, BitVec.xor_self, BitVec.sub_self, BitVec.zero_add, BitVec.add_sub_cancel,
        BitVec.reduceSub, VG.X86_64.State.setReg32, setWidth_zero32, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv,
        Nat.reducePow, Nat.add_zero, ofNat_zero, BitVec.add_zero, add_zero', zero_add', signExtend_zero,
        signExtend_zero', readW_writeW_eq, readW_writeW_sep, gpr_setReg, mem_setReg, rd_setReg, wr_setReg,
        cf_setReg, of_setReg, gpr_arithFlags, mem_arithFlags, rd_arithFlags, wr_arithFlags, cf_arithFlags,
        of_arithFlags, gpr_setFlags, mem_setFlags, rd_setFlags, wr_setFlags, cf_setFlags, of_setFlags, gpr_setMem,
        mem_setMem, rd_setMem, wr_setMem, cf_setMem, of_setMem, zf_setReg, zf_setFlags, zf_arithFlags, zf_setMem,
        sf_setReg, sf_setFlags, sf_arithFlags, sf_setMem, gpr_execMul, mem_execMul, rd_execMul, wr_execMul,
        cf_execMul, gpr_execImul, mem_execImul, rd_execImul, wr_execImul, xmm_setReg, xmm_setFlags,
        xmm_arithFlags, xmm_setMem, xmm_execMul, xmm_execImul, extract_lo,
        fold_addC, fold_addC', fold_mulLo,
        fold_mulHi, fold_mulHi', reduceCtorEq, ↓reduceIte, List.map_nil, List.map_cons, List.append_nil,
        List.nil_append, List.cons_append]
      rfl
    · rfl
    · repeat' apply And.intro
      all_goals try refine Frame.mk (fun r hr => ?_) ?_ ?_ ?_ rfl
      all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      all_goals try simp (config := { maxSteps := 4000000 }) only [gpr_setReg, mem_setReg, wr_setReg, xmm_setReg,
        others_setReg, gpr_arithFlags, mem_arithFlags, wr_arithFlags, xmm_arithFlags, others_arithFlags,
        gpr_setFlags, mem_setFlags, wr_setFlags, xmm_setFlags, others_setFlags, gpr_setMem, mem_setMem,
        wr_setMem, xmm_setMem, others_setMem, gpr_execMul, mem_execMul, wr_execMul, xmm_execMul, others_execMul,
        gpr_execImul, mem_execImul, wr_execImul, xmm_execImul, others_execImul, cf_arithFlags, cf_setReg,
        cf_setFlags, cf_setMem, cf_execMul, zf_setReg, zf_setFlags, zf_arithFlags, zf_setMem, reduceCtorEq,
        ↓reduceIte, *]
      all_goals first
        | rfl
        | (simp only [wa]; red_clear; bv_omega)
        | skip))

/-! ## The first multiplier -/

/-- The words `redHead` reads: the window's eight, the top carry's word, which it writes, slot 5, and `n`'s
first. -/
def redHeadTrace (np fp : Addr) (p T : Nat) : List Leak :=
  [.addr (wa fp p), .addr (wa fp (p + 1)), .addr (wa fp (p + 2)), .addr (wa fp (p + 3)), .addr (wa fp (p + 4)),
   .addr (wa fp (p + 5)), .addr (wa fp (p + 6)), .addr (wa fp (p + 7)), .addr (wa fp T), .addr (wa fp 5),
   .addr np]

set_option maxHeartbeats 4000000 in
/-- `redHead`, `rdi` at the frame's word `e` and `rdi + r9` at the window's, its word `p`: loads the window, its
first word into `r8` and that times slot 5's `n0` into `rbx`, and stores `rax`, the top carry, at the frame's word
`T`, where `rdx` points, and `n`'s first word into `rax`. -/
theorem redHead_ok (s : S) (k e p T : Nat) (ap np fp X : Addr) (n g : Nat → BitVec 64)
    (hk8 : 8 ≤ k) (hp : p + 8 ≤ 2 * k + 9) (hT : T < 2 * k + 9) (hTp : p + 8 ≤ T) (ar : Arr s k ap np fp)
    (hrsp : s.vg.gpr .rsp = fp) (hrdi : s.vg.gpr .rdi = wa fp e) (hr9 : s.vg.gpr .r9 = X)
    (hlea : wa fp e + X * 1#64 = wa fp p) (hrdx : s.vg.gpr .rdx = wa fp T) (hrbp : s.vg.gpr .rbp = np)
    (hN0 : s.vg.mem.readW np 64 = n 0) (hG : ∀ i < 2 * k + 9, s.vg.mem.readW (wa fp i) 64 = g i) :
    ∃ s', execBlock I Rind.X86_64.Sqr8x.redHead s = some (s', redHeadTrace np fp p T) ∧
      s'.vg.gpr .r8 = g p ∧ s'.vg.gpr .r9 = g (p + 1) ∧ s'.vg.gpr .r10 = g (p + 2) ∧
      s'.vg.gpr .r11 = g (p + 3) ∧ s'.vg.gpr .r12 = g (p + 4) ∧ s'.vg.gpr .r13 = g (p + 5) ∧
      s'.vg.gpr .r14 = g (p + 6) ∧ s'.vg.gpr .r15 = g (p + 7) ∧ s'.vg.gpr .rbx = g p * g 5 ∧
      s'.vg.gpr .rdi = wa fp (p + 8) ∧ s'.vg.gpr .rcx = 8#64 ∧ s'.vg.gpr .rax = n 0 ∧
      s'.vg.mem = s.vg.mem.writeW (wa fp T) (s.vg.gpr .rax) ∧
      Frame s s' [.rax, .rbx, .rcx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk, hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  sred_block [Rind.X86_64.Sqr8x.redHead, hrsp, hrdi, hr9, hlea, hrdx, hrbp, hN0, hG]

/-! ## A word of a step -/

/-- A word of a step: `n·m + w + c` as `mul`, `add` of `w` to the low word, `adc rdx, 0`, `add` of `c`, and `adc
r, 0` leave it: the word, and the carry word into the next. -/
def rstep (n m w c : BitVec 64) : BitVec 64 × BitVec 64 := acc (c, (mac n m w).2) (mac n m w).1

/-- A step's word and carry word are its sum exactly, since `n·m + w + c < 2^128`. -/
theorem rstep_nat (n m w c : BitVec 64) :
    (rstep n m w c).1.toNat + 2 ^ 64 * (rstep n m w c).2.toNat = n.toNat * m.toNat + w.toNat + c.toNat := by
  have hA := mac_toNat n m w
  have := mul_le n m; have := w.isLt; have := c.isLt; have := (mac n m w).1.isLt
  have hN := acc_toNat (c, (mac n m w).2) (mac n m w).1 (by simp only; linarith)
  simp only [rstep] at hN ⊢
  linarith

/-! ## The multipliers -/

/-- A run of `red`: the window `w` plus `m` times `n`'s first eight words, its low word dropped, taking the carry
out of that word as whether `w0` is not zero. That is the sum's when `m` makes the low word zero, which `redA_val`
assumes. -/
def redA (m n0 n1 n2 n3 n4 n5 n6 n7 w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) : Acc :=
  let c0 := mulHi n0 m + (BitVec.ofBool (decide (w0 ≠ 0))).setWidth 64
  let s1 := rstep n1 m w1 c0
  let s2 := rstep n2 m w2 s1.2
  let s3 := rstep n3 m w3 s2.2
  let s4 := rstep n4 m w4 s3.2
  let s5 := rstep n5 m w5 s4.2
  let s6 := rstep n6 m w6 s5.2
  let s7 := rstep n7 m w7 s6.2
  { r8 := s1.1, r9 := s2.1, r10 := s3.1, r11 := s4.1, r12 := s5.1, r13 := s6.1, r14 := s7.1, r15 := s7.2,
    c := false }

/-- The trace of `red`'s run `j`: `n`'s words 1 to 7, the multiplier's word, slot 5, and `n`'s first. -/
def redTraceJ (np fp : Addr) (j : Nat) : List Leak :=
  [.addr (wa np 1), .addr (wa np 2), .addr (wa fp (14 - j)), .addr (wa np 3), .addr (wa fp 5), .addr (wa np 4),
   .addr (wa np 5), .addr (wa np 6), .addr (wa np 7), .addr np]

set_option maxHeartbeats 4000000 in
/-- A run of `red`: adds `m`, in `rbx`, times `n`'s first eight words to the window, drops its low word, stores
`m` at the frame's word `14 - j`, and takes the next multiplier from the new low word and slot 5's `n0`. -/
theorem redBlock_ok (s : S) (k j : Nat) (ap np fp m : BitVec 64) (n g : Nat → BitVec 64)
    (hj : j < 8) (hk : 8 ≤ k) (ar : Arr s k ap np fp)
    (hrsp : s.vg.gpr .rsp = fp) (hrbp : s.vg.gpr .rbp = np) (hrbx : s.vg.gpr .rbx = m)
    (hrax : s.vg.gpr .rax = n 0) (hq : fp + (s.vg.gpr .rcx + 6#64) * 8#64 = wa fp (14 - j))
    (hN0 : s.vg.mem.readW np 64 = n 0) (hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i)
    (hG : ∀ i < 2 * k + 9, s.vg.mem.readW (wa fp i) 64 = g i) :
    let F := redA m (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (s.vg.gpr .r8) (s.vg.gpr .r9)
      (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) (s.vg.gpr .r13) (s.vg.gpr .r14) (s.vg.gpr .r15)
    ∃ s', execBlock I Rind.X86_64.Sqr8x.red s = some (s', redTraceJ np fp j) ∧
      s'.vg.mem = s.vg.mem.writeW (wa fp (14 - j)) m ∧
      s'.vg.gpr .rcx = ((s.vg.gpr .rcx).setWidth 32 - 1).setWidth 64 ∧
      s'.vg.zf = some ((s.vg.gpr .rcx).setWidth 32 - 1 == 0) ∧
      s'.vg.gpr .rbx = g 5 * F.r8 ∧ s'.vg.gpr .rax = n 0 ∧
      s'.vg.gpr .r8 = F.r8 ∧ s'.vg.gpr .r9 = F.r9 ∧ s'.vg.gpr .r10 = F.r10 ∧ s'.vg.gpr .r11 = F.r11 ∧
      s'.vg.gpr .r12 = F.r12 ∧ s'.vg.gpr .r13 = F.r13 ∧ s'.vg.gpr .r14 = F.r14 ∧ s'.vg.gpr .r15 = F.r15 ∧
      Frame s s' [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk', hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  intro F
  sred_block [Rind.X86_64.Sqr8x.red, hrsp, hrbp, hrbx, hrax, hq, hN0, hN, hG]

/-! ## The products with the rest of `n` -/

/-- The form `simp` leaves a step of a pointer past eight words in, folded. -/
theorem ofNat_add_8 (e : Nat) : BitVec.ofNat 64 e + 1#64 * 8#64 = BitVec.ofNat 64 (e + 8) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_mul]

/-- A run of `tail`: the window `w` plus `m` times `n`'s eight words, its low word, which it stores, and the
window it leaves. -/
def tailA (m n0 n1 n2 n3 n4 n5 n6 n7 w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) : BitVec 64 × Acc :=
  let s0 := mac n0 m w0
  let s1 := rstep n1 m w1 s0.2
  let s2 := rstep n2 m w2 s1.2
  let s3 := rstep n3 m w3 s2.2
  let s4 := rstep n4 m w4 s3.2
  let s5 := rstep n5 m w5 s4.2
  let s6 := rstep n6 m w6 s5.2
  let s7 := rstep n7 m w7 s6.2
  let A : Acc :=
    { r8 := s1.1, r9 := s2.1, r10 := s3.1, r11 := s4.1, r12 := s5.1, r13 := s6.1, r14 := s7.1, r15 := s7.2,
      c := false }
  (s0.1, A)

/-- The trace of `tail`'s run `j`, at `n`'s word `c`, storing at the frame's word `d`. -/
def tailTraceJ (np fp : Addr) (c d j : Nat) : List Leak :=
  [.addr (wa np (c + 1)), .addr (wa fp d), .addr (wa np (c + 2)), .addr (wa np (c + 3)), .addr (wa np (c + 4)),
   .addr (wa np (c + 5)), .addr (wa np (c + 6)), .addr (wa np (c + 7)), .addr (wa fp (13 - j)), .addr (wa np c)]

set_option maxHeartbeats 4000000 in
/-- A run of `tail`: adds `m`, in `rbx`, times `n`'s eight words from `c` to the window, stores its low word at the
frame's word `d`, and loads the next multiplier from the frame's word `13 - j`. -/
theorem tailBlock_ok (s : S) (k c d j : Nat) (ap np fp m : BitVec 64) (n g : Nat → BitVec 64)
    (hj : j < 8) (hc : c + 8 ≤ k) (hd : 15 ≤ d) (hd' : d < 2 * k + 9) (ar : Arr s k ap np fp)
    (hrsp : s.vg.gpr .rsp = fp) (hrbp : s.vg.gpr .rbp = wa np c) (hrdi : s.vg.gpr .rdi = wa fp d)
    (hrbx : s.vg.gpr .rbx = m) (hrax : s.vg.gpr .rax = n c)
    (hld : fp + (s.vg.gpr .rcx + 5#64) * 8#64 = wa fp (13 - j))
    (hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i)
    (hG : ∀ i < 2 * k + 9, s.vg.mem.readW (wa fp i) 64 = g i) :
    let F := tailA m (n c) (n (c + 1)) (n (c + 2)) (n (c + 3)) (n (c + 4)) (n (c + 5)) (n (c + 6)) (n (c + 7))
      (s.vg.gpr .r8) (s.vg.gpr .r9) (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) (s.vg.gpr .r13)
      (s.vg.gpr .r14) (s.vg.gpr .r15)
    ∃ s', execBlock I Rind.X86_64.Sqr8x.tail s = some (s', tailTraceJ np fp c d j) ∧
      s'.vg.mem = s.vg.mem.writeW (wa fp d) F.1 ∧
      s'.vg.gpr .rcx = ((s.vg.gpr .rcx).setWidth 32 - 1).setWidth 64 ∧
      s'.vg.zf = some ((s.vg.gpr .rcx).setWidth 32 - 1 == 0) ∧
      s'.vg.gpr .rbx = g (13 - j) ∧ s'.vg.gpr .rax = n c ∧ s'.vg.gpr .rdi = wa fp (d + 1) ∧
      s'.vg.gpr .r8 = F.2.r8 ∧ s'.vg.gpr .r9 = F.2.r9 ∧ s'.vg.gpr .r10 = F.2.r10 ∧ s'.vg.gpr .r11 = F.2.r11 ∧
      s'.vg.gpr .r12 = F.2.r12 ∧ s'.vg.gpr .r13 = F.2.r13 ∧ s'.vg.gpr .r14 = F.2.r14 ∧
      s'.vg.gpr .r15 = F.2.r15 ∧
      Frame s s' [.rax, .rbx, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk', hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  intro F
  sred_block [Rind.X86_64.Sqr8x.tail, hrsp, hrbp, hrdi, hrbx, hrax, hld, hN, hG]

/-- The words `tailHead` reads: the eight of `t` at the frame's word `d`, the first multiplier, and `n`'s word
`c`. -/
def tailHeadTrace (np fp : Addr) (c d : Nat) : List Leak :=
  [.addr (wa fp d), .addr (wa fp (d + 1)), .addr (wa fp (d + 2)), .addr (wa fp (d + 3)), .addr (wa fp (d + 4)),
   .addr (wa fp (d + 5)), .addr (wa fp (d + 6)), .addr (wa fp (d + 7)), .addr (wa fp 14), .addr (wa np c)]

set_option maxHeartbeats 4000000 in
/-- `tailHead`, `rdi` at the frame's word `d` and `rbp` at `n`'s word `c`: adds the eight words there to the
window, keeps their carry's mask in `rsi`, and loads the first multiplier and `n`'s word `c`. -/
theorem tailHead_ok (s : S) (k c d : Nat) (ap np fp : BitVec 64) (n g : Nat → BitVec 64)
    (hk8 : 8 ≤ k) (hd : d + 8 ≤ 2 * k + 9) (hc : c < k) (ar : Arr s k ap np fp)
    (hrsp : s.vg.gpr .rsp = fp) (hrdi : s.vg.gpr .rdi = wa fp d) (hrbp : s.vg.gpr .rbp = wa np c)
    (hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i)
    (hG : ∀ i < 2 * k + 9, s.vg.mem.readW (wa fp i) 64 = g i) :
    let A := add8' (s.vg.gpr .r8) (s.vg.gpr .r9) (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12)
      (s.vg.gpr .r13) (s.vg.gpr .r14) (s.vg.gpr .r15) (g d) (g (d + 1)) (g (d + 2)) (g (d + 3)) (g (d + 4))
      (g (d + 5)) (g (d + 6)) (g (d + 7))
    ∃ s', execBlock I Rind.X86_64.Sqr8x.tailHead s = some (s', tailHeadTrace np fp c d) ∧
      s'.vg.mem = s.vg.mem ∧
      s'.vg.gpr .r8 = A.r8 ∧ s'.vg.gpr .r9 = A.r9 ∧ s'.vg.gpr .r10 = A.r10 ∧ s'.vg.gpr .r11 = A.r11 ∧
      s'.vg.gpr .r12 = A.r12 ∧ s'.vg.gpr .r13 = A.r13 ∧ s'.vg.gpr .r14 = A.r14 ∧ s'.vg.gpr .r15 = A.r15 ∧
      s'.vg.gpr .rsi = mask A.c ∧ s'.vg.gpr .rbx = g 14 ∧ s'.vg.gpr .rcx = 8#64 ∧ s'.vg.gpr .rax = n c ∧
      Frame s s' [.rax, .rbx, .rcx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk', hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  intro A
  sred_block [Rind.X86_64.Sqr8x.tailHead, fold_adcS, fold_adcC, fold_adcC', hrsp, hrdi, hrbp, hN, hG]

/-- The words `tailEnd` reads: slots 2 and 1. -/
def tailEndTrace (fp : Addr) : List Leak := [.addr (wa fp 2), .addr (wa fp 1)]

set_option maxHeartbeats 4000000 in
/-- `tailEnd`: steps `rbp` on eight words of `n`, loads slot 2, and compares `rbp` with slot 1. -/
theorem tailEnd_ok (s : S) (k c : Nat) (ap np fp : BitVec 64) (g : Nat → BitVec 64) (ar : Arr s k ap np fp)
    (hrsp : s.vg.gpr .rsp = fp) (hrbp : s.vg.gpr .rbp = wa np c)
    (hG : ∀ i < 2 * k + 9, s.vg.mem.readW (wa fp i) 64 = g i) :
    ∃ s', execBlock I Rind.X86_64.Sqr8x.tailEnd s = some (s', tailEndTrace fp) ∧
      s'.vg.gpr .rbp = wa np (c + 8) ∧ s'.vg.gpr .rdx = g 2 ∧
      s'.vg.cf = some (decide ((wa np (c + 8)).toNat < (g 1).toNat)) ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.rdx, .rbp] := by
  obtain ⟨hk', hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  sred_block [Rind.X86_64.Sqr8x.tailEnd, ofNat_add_8, hrsp, hrbp, hG]

/-- The words `tailNext` reads: the first multiplier, `n`'s word `c`, and the eight of `t` at the frame's word
`d`. -/
def tailNextTrace (np fp : Addr) (c d : Nat) : List Leak :=
  [.addr (wa fp 14), .addr (wa np c), .addr (wa fp d), .addr (wa fp (d + 1)), .addr (wa fp (d + 2)),
   .addr (wa fp (d + 3)), .addr (wa fp (d + 4)), .addr (wa fp (d + 5)), .addr (wa fp (d + 6)),
   .addr (wa fp (d + 7))]

set_option maxHeartbeats 4000000 in
/-- `tailNext`, `rdi` at the frame's word `d` and `rbp` at `n`'s word `c`: adds the eight words there and the
carry `rsi`'s mask keeps to the window, keeps their carry's mask in `rsi`, and loads the first multiplier and `n`'s
word `c`. -/
theorem tailNext_ok (s : S) (k c d : Nat) (ap np fp : BitVec 64) (n g : Nat → BitVec 64)
    (hk8 : 8 ≤ k) (hd : d + 8 ≤ 2 * k + 9) (hc : c < k) (ar : Arr s k ap np fp)
    (hrsp : s.vg.gpr .rsp = fp) (hrdi : s.vg.gpr .rdi = wa fp d) (hrbp : s.vg.gpr .rbp = wa np c)
    (hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i)
    (hG : ∀ i < 2 * k + 9, s.vg.mem.readW (wa fp i) 64 = g i) :
    let A := add8 (s.vg.gpr .r8) (s.vg.gpr .r9) (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12)
      (s.vg.gpr .r13) (s.vg.gpr .r14) (s.vg.gpr .r15) (g d) (g (d + 1)) (g (d + 2)) (g (d + 3)) (g (d + 4))
      (g (d + 5)) (g (d + 6)) (g (d + 7)) (decide (s.vg.gpr .rsi ≠ 0))
    ∃ s', execBlock I Rind.X86_64.Sqr8x.tailNext s = some (s', tailNextTrace np fp c d) ∧
      s'.vg.mem = s.vg.mem ∧
      s'.vg.gpr .r8 = A.r8 ∧ s'.vg.gpr .r9 = A.r9 ∧ s'.vg.gpr .r10 = A.r10 ∧ s'.vg.gpr .r11 = A.r11 ∧
      s'.vg.gpr .r12 = A.r12 ∧ s'.vg.gpr .r13 = A.r13 ∧ s'.vg.gpr .r14 = A.r14 ∧ s'.vg.gpr .r15 = A.r15 ∧
      s'.vg.gpr .rsi = mask A.c ∧ s'.vg.gpr .rbx = g 14 ∧ s'.vg.gpr .rcx = 8#64 ∧ s'.vg.gpr .rax = n c ∧
      Frame s s' [.rax, .rbx, .rcx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk', hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  intro A
  sred_block [Rind.X86_64.Sqr8x.tailNext, fold_adcS, fold_adcC, fold_adcC', hrsp, hrdi, hrbp, hN, hG]

/-- The words `tailDone` reads: the top carry's, at the frame's word `T`. -/
def tailDoneTrace (fp : Addr) (T : Nat) : List Leak := [.addr (wa fp T)]

set_option maxHeartbeats 4000000 in
/-- `tailDone`, `rdx` at the frame's word `T`: adds the top carry there to the window, its carry into `rax`, and
takes `rsi`'s carry. -/
theorem tailDone_ok (s : S) (k T : Nat) (ap np fp : BitVec 64) (g : Nat → BitVec 64) (hT : T < 2 * k + 9)
    (ar : Arr s k ap np fp) (hrdx : s.vg.gpr .rdx = wa fp T)
    (hG : ∀ i < 2 * k + 9, s.vg.mem.readW (wa fp i) 64 = g i) :
    let A := add8' (s.vg.gpr .r8) (s.vg.gpr .r9) (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12)
      (s.vg.gpr .r13) (s.vg.gpr .r14) (s.vg.gpr .r15) (g T) 0 0 0 0 0 0 0
    ∃ s', execBlock I Rind.X86_64.Sqr8x.tailDone s = some (s', tailDoneTrace fp T) ∧
      s'.vg.mem = s.vg.mem ∧
      s'.vg.gpr .r8 = A.r8 ∧ s'.vg.gpr .r9 = A.r9 ∧ s'.vg.gpr .r10 = A.r10 ∧ s'.vg.gpr .r11 = A.r11 ∧
      s'.vg.gpr .r12 = A.r12 ∧ s'.vg.gpr .r13 = A.r13 ∧ s'.vg.gpr .r14 = A.r14 ∧ s'.vg.gpr .r15 = A.r15 ∧
      s'.vg.gpr .rax = (BitVec.ofBool A.c).setWidth 64 ∧ s'.vg.cf = some (decide (s.vg.gpr .rsi ≠ 0)) ∧
      Frame s s' [.rax, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk', hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  intro A
  sred_block [Rind.X86_64.Sqr8x.tailDone, fold_adcS, fold_adcC, fold_adcC', hrdx, hG]

/-! ## The round's last words -/


/-- The words `noTail` reads and writes, `rdi` at the frame's word `e`: the eight there, `n`'s last, and the eight
again. -/
def noTailTrace (np fp : Addr) (k e : Nat) : List Leak :=
  [.addr (wa fp e), .addr (wa fp (e + 1)), .addr (wa fp (e + 2)), .addr (wa fp (e + 3)), .addr (wa fp (e + 4)),
   .addr (wa fp (e + 5)), .addr (wa fp (e + 6)), .addr (wa fp (e + 7)), .addr (wa np (k - 1)), .addr (wa fp e),
   .addr (wa fp (e + 1)), .addr (wa fp (e + 2)), .addr (wa fp (e + 3)), .addr (wa fp (e + 4)),
   .addr (wa fp (e + 5)), .addr (wa fp (e + 6)), .addr (wa fp (e + 7))]

set_option maxHeartbeats 4000000 in
/-- `noTail`, `rdi` at the frame's word `e` and `rbp` at `n`'s end: adds the eight words there and the carry to the
window, its carry into `rax`, stores it there, restores `rbp` and `r9` from `xmm2` and `xmm3`, and compares the end
of what it stored with `rdx`. -/
theorem noTail_ok (s : S) (k e : Nat) (ap np fp R Y Z : BitVec 64) (g : Nat → BitVec 64) (cf : Bool)
    (hk : 8 ≤ k) (he : 7 ≤ e) (he' : e + 8 ≤ 2 * k + 9) (ar : Arr s k ap np fp)
    (hrdi : s.vg.gpr .rdi = wa fp e) (hrbp : s.vg.gpr .rbp = Y) (hnl : Y + 18446744073709551608#64 = wa np (k - 1))
    (hrdx : s.vg.gpr .rdx = Z) (hrax : s.vg.gpr .rax = R) (hcf : s.vg.cf = some cf)
    (hG : ∀ i < 2 * k + 9, s.vg.mem.readW (wa fp i) 64 = g i) :
    let A := add8 (s.vg.gpr .r8) (s.vg.gpr .r9) (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12)
      (s.vg.gpr .r13) (s.vg.gpr .r14) (s.vg.gpr .r15) (g e) (g (e + 1)) (g (e + 2)) (g (e + 3)) (g (e + 4))
      (g (e + 5)) (g (e + 6)) (g (e + 7)) cf
    ∃ s', execBlock I Rind.X86_64.Sqr8x.noTail s = some (s', noTailTrace np fp k e) ∧
      s'.vg.mem = store8 s.vg.mem fp e A ∧
      s'.vg.gpr .rax = adcS R 0 A.c ∧ s'.vg.gpr .rsi = 0 ∧
      s'.vg.gpr .rbp = xlo s .xmm2 ∧ s'.vg.gpr .r9 = xlo s .xmm3 ∧ s'.vg.gpr .rdi = wa fp (e + 8) ∧
      s'.vg.cf = some (decide ((wa fp (e + 8)).toNat < Z.toNat)) ∧
      Frame s s' [.rax, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk', hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  intro A
  sred_block [Rind.X86_64.Sqr8x.noTail, fold_adcS, fold_adcC, fold_adcC', ofNat_add_8, hrdi, hrbp, hnl, hrdx, hrax, hcf, hG]

end rind.x86_64.sqr8xred
