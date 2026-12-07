module
public import Rind.X86_64.Sqr8xSpec
@[expose] public section

/-! # bn_sqr8x_internal's triangle, block by block

The blocks that add the products `a_i·a_j`, `i < j`, two rows at a time, into `t`: each run symbolically, its
stores and its registers related to its inputs by `acct`'s linear arithmetic. -/

open VG VG.X86_64 Rind.X86_64.Mul4x rind.x86_64.asm rind.x86_64.acct rind.x86_64.mul4x rind.x86_64.sqrx8x

set_option linter.unusedSimpArgs false

namespace rind.x86_64.sqr8x

/-- A product's high half plus the carries of adding two words to its low half does not carry, since
`x·y + r + s < 2^128`: the second `adc` of `mul`, `add`, `adc 0`, `add`, `adc 0` loses no carry. -/
theorem lost_int (x y r s : BitVec 64) :
    ((adcS (adcS (mulHi x y) 0#64 (addC r (mulLo x y))) 0#64 (addC (r + mulLo x y) s)).toNat : ℤ) =
      (mulHi x y).toNat + (addC r (mulLo x y)).toNat + (addC (r + mulLo x y) s).toNat := by
  have h1 := mul_fact x y
  have h2 := add_fact r (mulLo x y)
  have h3 := add_fact (r + mulLo x y) s
  have h4 := adc_fact (mulHi x y) 0#64 (addC r (mulLo x y))
  have h5 := adc_fact (adcS (mulHi x y) 0#64 (addC r (mulLo x y))) 0#64 (addC (r + mulLo x y) s)
  have h6 : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by have := x.isLt; omega) (by have := y.isLt; omega)
  have := r.isLt; have := s.isLt; have := (r + s).isLt
  have := (r + mulLo x y + s).isLt
  have := Bool.toNat_le (addC r (mulLo x y)); have := Bool.toNat_le (addC (r + mulLo x y) s)
  have := Bool.toNat_le (adcC (mulHi x y) 0#64 (addC r (mulLo x y)))
  have := Bool.toNat_le (adcC (adcS (mulHi x y) 0#64 (addC r (mulLo x y))) 0#64 (addC (r + mulLo x y) s))
  have h0 : (0#64).toNat = 0 := rfl
  rw [h0] at h4 h5
  omega

/-- `lost_int` where the first word added is a register `xor` cleared, which the run drops. -/
theorem lost_int0 (x y s : BitVec 64) :
    ((adcS (adcS (mulHi x y) 0#64 (addC 0#64 (mulLo x y))) 0#64 (addC (mulLo x y) s)).toNat : ℤ) =
      (mulHi x y).toNat + (addC 0#64 (mulLo x y)).toNat + (addC (mulLo x y) s).toNat := by
  have h := lost_int x y 0#64 s
  rwa [show 0#64 + mulLo x y = mulLo x y from BitVec.zero_add _] at h

/-- Adding to zero does not carry. -/
theorem addC_zero (x : BitVec 64) : addC 0#64 x = false := by
  have := x.isLt
  have h0 : (0#64).toNat = 0 := rfl
  simp only [addC, decide_eq_false_iff_not, not_le, h0]
  omega

/-- `acct`, with the carries that `lost_int` shows zero dropped. -/
macro "tacct" : tactic => `(tactic| set_option exponentiation.threshold 4096 in (
  zify
  push_cast
  simp only [↓lost_int, ↓lost_int0, addC_zero, ↓add_ofBool_int, adcS_int,
    add_int, mulLo_int, adcC_mulHi, adcC_mulHi0, ofBool_toNat,
    Bool.toNat_false, BitVec.toNat_zero, BitVec.ofNat_eq_ofNat, Nat.cast_zero, Nat.cast_ofNat, mul_zero, sub_zero]
  ring))

/-- Runs a block as `sqr_block` does, opening existentials, whose witnesses the memory's equation, first, fixes,
and proves its sums by `tacct`. -/
syntax "tri_block " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| tri_block [$xs,*]) => `(tactic| (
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
      others_setMem, gpr_execMul, mem_execMul, wr_execMul, xmm_execMul, others_execMul, gpr_execImul,
      mem_execImul, wr_execImul, xmm_execImul, others_execImul, cf_arithFlags, cf_setReg, cf_setFlags, cf_setMem,
      cf_execMul, mulx4x.of_setReg, mulx4x.of_setFlags, mulx4x.of_arithFlags, mulx4x.of_setMem,
      zf_setReg, zf_setFlags, zf_arithFlags,
      zf_setMem, reduceCtorEq, ↓reduceIte, *]
    all_goals first
      | with_reducible rfl
      | tacct
      | skip))

/-- An index past a constant, moved on by another: the constants summed, as the run leaves them. -/
theorem ofNat_idx3 (n a b : Nat) : BitVec.ofNat 64 (n + a + b) = BitVec.ofNat 64 (n + (a + b)) := by
  rw [Nat.add_assoc]

/-- `entry`'s loads, `a`'s words `b` to `b + 3`, and stores, frame words `p` to `p + 2`. -/
def entryTrace (ap fp : Addr) (b p : Nat) : List Leak :=
  [.addr (wa ap b), .addr (wa ap (b + 1)), .addr (wa ap (b + 2)), .addr (wa fp p), .addr (wa fp (p + 1)),
   .addr (wa ap (b + 3)), .addr (wa fp (p + 2))]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `entry`: the first row pair's first products, `a_b` times `a_{b+1}` to `a_{b+3}` and `a_{b+1}·a_{b+2}`, the
low three words stored at frame words `p` on, the rest left in `r11` and `r13`. Its addresses are the sums the
run leaves, `rbp` and `rcx` both `r10 + 32`. -/
theorem entry_ok (s : S) (k b p r : Nat) (ap np fp : Addr) (a : Nat → BitVec 64)
    (hb : b + 3 < k) (hp : p + 2 < 2 * k + 9) (ar : Arr s k ap np fp)
    (hsb : s.vg.gpr .rsi + s.vg.gpr .r9 * 1#64 + (s.vg.gpr .r10 + 4#64 * 8#64) * 1#64 = wa ap (b + 4))
    (hd0 : s.vg.gpr .rsp + s.vg.gpr .r9 * 2#64 = wa fp (2 * k))
    (hdb : wa fp (2 * k + 7) + (s.vg.gpr .r10 + 4#64 * 8#64) * 1#64 = wa fp (r + 4))
    (hdb2 : wa fp r + (s.vg.gpr .r10 + 4#64 * 8#64) * 1#64 = wa fp (p + 3))
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) :
    ∃ s', execBlock I Rind.X86_64.Sqr8x.entry s = some (s', entryTrace ap fp b p) ∧
      ∃ w0 w1 w2 : BitVec 64,
      s'.vg.mem = ((s.vg.mem.writeW (wa fp p) w0).writeW (wa fp (p + 1)) w1).writeW (wa fp (p + 2)) w2 ∧
      s'.vg.gpr .rsi = s.vg.gpr .rsi + s.vg.gpr .r9 * 1#64 ∧
      s'.vg.gpr .rbp = s.vg.gpr .r10 + 4#64 * 8#64 ∧ s'.vg.gpr .rcx = s.vg.gpr .r10 + 4#64 * 8#64 ∧
      s'.vg.gpr .rdi = wa fp r ∧ s'.vg.gpr .rax = a (b + 3) ∧ s'.vg.gpr .r14 = a b ∧
      s'.vg.gpr .r15 = a (b + 1) ∧ s'.vg.gpr .r10 = w2 ∧
      w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 +
        ((s'.vg.gpr .r11).toNat + (s'.vg.gpr .r13).toNat) * 2 ^ 192 =
        (a b).toNat * ((a (b + 1)).toNat + (a (b + 2)).toNat * 2 ^ 64 + (a (b + 3)).toNat * 2 ^ 128) +
        (a (b + 1)).toNat * (a (b + 2)).toNat * 2 ^ 128 ∧
      Frame s s' [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk, hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  tri_block [Rind.X86_64.Sqr8x.entry, hsb, hd0, hdb, hdb2, hA, ↓BitVec.ofNat_add_ofNat, ofNat_idx3]

/-- `first`'s loads and stores: `a`'s words `j` to `j + 3`, and frame words `q` to `q + 3`. -/
def firstTrace (ap fp : Addr) (j q : Nat) : List Leak :=
  [.addr (wa ap j), .addr (wa ap (j + 1)), .addr (wa fp q), .addr (wa ap (j + 2)), .addr (wa fp (q + 1)),
   .addr (wa ap (j + 3)), .addr (wa fp (q + 2)), .addr (wa fp (q + 3))]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- A run of `first`: `a_0` (`r14`) times `a_j` to `a_{j+3}` and `a_1` (`r15`) times `a_{j-1}` (`rax`) to
`a_{j+2}`, with `r11` and `r13`, the low four words stored at frame words `q` on, the rest left in `r11` and
`r13`; `rcx` steps by 32. -/
theorem first_ok (s : S) (k j q : Nat) (ap np fp : Addr) (a : Nat → BitVec 64)
    (hj : j + 3 < k) (hq : q + 3 < 2 * k + 9) (ar : Arr s k ap np fp)
    (hsc : s.vg.gpr .rsi + s.vg.gpr .rcx * 1#64 = wa ap j) (hdc : s.vg.gpr .rdi + s.vg.gpr .rcx * 1#64 = wa fp q)
    (hdc' : s.vg.gpr .rdi + (s.vg.gpr .rcx + 4#64 * 8#64) * 1#64 = wa fp (q + 4))
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) :
    ∃ s', execBlock I Rind.X86_64.Sqr8x.first s = some (s', firstTrace ap fp j q) ∧
      ∃ w0 w1 w2 w3 : BitVec 64,
      s'.vg.mem = (((s.vg.mem.writeW (wa fp q) w0).writeW (wa fp (q + 1)) w1).writeW (wa fp (q + 2)) w2).writeW
        (wa fp (q + 3)) w3 ∧
      s'.vg.gpr .rcx = s.vg.gpr .rcx + 4#64 * 8#64 ∧
      s'.vg.zf = some (s.vg.gpr .rcx + 4#64 * 8#64 - 0 == 0) ∧
      s'.vg.gpr .rax = a (j + 3) ∧ s'.vg.gpr .r10 = w3 ∧
      w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192 +
        ((s'.vg.gpr .r11).toNat + (s'.vg.gpr .r13).toNat) * 2 ^ 256 =
        (s.vg.gpr .r11).toNat + (s.vg.gpr .r13).toNat +
        (s.vg.gpr .r15).toNat * ((s.vg.gpr .rax).toNat + (a j).toNat * 2 ^ 64 + (a (j + 1)).toNat * 2 ^ 128 +
          (a (j + 2)).toNat * 2 ^ 192) +
        (s.vg.gpr .r14).toNat * ((a j).toNat + (a (j + 1)).toNat * 2 ^ 64 + (a (j + 2)).toNat * 2 ^ 128 +
          (a (j + 3)).toNat * 2 ^ 192) ∧
      Frame s s' [.rax, .rbx, .rcx, .rdx, .r10, .r11, .r12, .r13] := by
  obtain ⟨hk, hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  tri_block [Rind.X86_64.Sqr8x.first, hsc, hdc, hdc', hA, ↓BitVec.ofNat_add_ofNat, ofNat_idx3]

/-- The words `outerTail` and `firstEnd` store, frame words `q` and `q + 1`. -/
def tailTrace (fp : Addr) (q : Nat) : List Leak := [.addr (wa fp q), .addr (wa fp (q + 1))]

set_option maxHeartbeats 4000000 in
/-- `firstEnd`: the first row pair's last product, `rax` times `r15`, with `r13` and `r11`, stored at frame
words `q` and `q + 1`, the high word also in `r12`; `rbp` steps by 16. -/
theorem firstEnd_ok (s : S) (k q : Nat) (ap np fp : Addr) (hq : q + 1 < 2 * k + 9) (ar : Arr s k ap np fp)
    (hrdi : s.vg.gpr .rdi = wa fp q) :
    ∃ s', execBlock I Rind.X86_64.Sqr8x.firstEnd s = some (s', tailTrace fp q) ∧
      ∃ w0 w1 : BitVec 64,
      s'.vg.mem = (s.vg.mem.writeW (wa fp q) w0).writeW (wa fp (q + 1)) w1 ∧
      s'.vg.gpr .r13 = w0 ∧ s'.vg.gpr .r12 = w1 ∧ s'.vg.gpr .rbp = s.vg.gpr .rbp + 2#64 * 8#64 ∧
      w0.toNat + w1.toNat * 2 ^ 64 =
        (s.vg.gpr .r13).toNat + (s.vg.gpr .r11).toNat + (s.vg.gpr .rax).toNat * (s.vg.gpr .r15).toNat ∧
      Frame s s' [.rax, .rdx, .rbp, .r12, .r13] := by
  obtain ⟨hk, hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  tri_block [Rind.X86_64.Sqr8x.firstEnd, hrdi]

set_option maxHeartbeats 4000000 in
/-- `outerTail`: as `firstEnd`, and `zf` whether `rbp`, stepped by 16, is zero. -/
theorem tail_ok (s : S) (k q : Nat) (ap np fp : Addr) (hq : q + 1 < 2 * k + 9) (ar : Arr s k ap np fp)
    (hrdi : s.vg.gpr .rdi = wa fp q) :
    ∃ s', execBlock I Rind.X86_64.Sqr8x.outerTail s = some (s', tailTrace fp q) ∧
      ∃ w0 w1 : BitVec 64,
      s'.vg.mem = (s.vg.mem.writeW (wa fp q) w0).writeW (wa fp (q + 1)) w1 ∧
      s'.vg.gpr .r13 = w0 ∧ s'.vg.gpr .r12 = w1 ∧
      s'.vg.gpr .rbp = s.vg.gpr .rbp + 2#64 * 8#64 ∧ s'.vg.zf = some (s.vg.gpr .rbp + 2#64 * 8#64 == 0) ∧
      w0.toNat + w1.toNat * 2 ^ 64 =
        (s.vg.gpr .r13).toNat + (s.vg.gpr .r11).toNat + (s.vg.gpr .rax).toNat * (s.vg.gpr .r15).toNat ∧
      Frame s s' [.rax, .rdx, .rbp, .r12, .r13] := by
  obtain ⟨hk, hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  tri_block [Rind.X86_64.Sqr8x.outerTail, hrdi, BitVec.reduceSignExtend]

/-- `outerHead`'s loads and stores: `a`'s words `b` to `b + 3`, and frame words `p` to `p + 2`, each loaded and
stored. -/
def headTrace (ap fp : Addr) (b p : Nat) : List Leak :=
  [.addr (wa ap b), .addr (wa ap (b + 1)), .addr (wa ap (b + 2)), .addr (wa fp p), .addr (wa fp p),
   .addr (wa fp (p + 1)), .addr (wa fp (p + 1)), .addr (wa ap (b + 3)), .addr (wa fp (p + 2)),
   .addr (wa fp (p + 2))]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `outerHead`: a row pair's first products, `a_b` times `a_{b+1}` to `a_{b+3}` and `a_{b+1}·a_{b+2}`, added to
frame words `p` to `p + 2`, the rest left in `r11` and `r13`; `rcx` is `rbp`. -/
theorem head_ok (s : S) (k b p r : Nat) (ap np fp : Addr) (a : Nat → BitVec 64)
    (hb : b + 3 < k) (hp : p + 2 < 2 * k + 9) (ar : Arr s k ap np fp)
    (hsb : s.vg.gpr .rsi + s.vg.gpr .rbp * 1#64 = wa ap (b + 4))
    (hd0 : s.vg.gpr .rsp + s.vg.gpr .r9 * 2#64 = wa fp (2 * k))
    (hdb : wa fp (2 * k + 7) + s.vg.gpr .rbp * 1#64 = wa fp (r + 4))
    (hdb2 : wa fp r + s.vg.gpr .rbp * 1#64 = wa fp (p + 3))
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) :
    ∃ s', execBlock I Rind.X86_64.Sqr8x.outerHead s = some (s', headTrace ap fp b p) ∧
      ∃ w0 w1 w2 : BitVec 64,
      s'.vg.mem = ((s.vg.mem.writeW (wa fp p) w0).writeW (wa fp (p + 1)) w1).writeW (wa fp (p + 2)) w2 ∧
      s'.vg.gpr .rcx = s.vg.gpr .rbp ∧ s'.vg.gpr .rdi = wa fp r ∧ s'.vg.gpr .rax = a (b + 3) ∧
      s'.vg.gpr .r14 = a b ∧ s'.vg.gpr .r15 = a (b + 1) ∧ s'.vg.gpr .r10 = w2 ∧
      w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 +
        ((s'.vg.gpr .r11).toNat + (s'.vg.gpr .r13).toNat) * 2 ^ 192 =
        (s.vg.mem.readW (wa fp p) 64).toNat + (s.vg.mem.readW (wa fp (p + 1)) 64).toNat * 2 ^ 64 +
        (s.vg.mem.readW (wa fp (p + 2)) 64).toNat * 2 ^ 128 +
        (a b).toNat * ((a (b + 1)).toNat + (a (b + 2)).toNat * 2 ^ 64 + (a (b + 3)).toNat * 2 ^ 128) +
        (a (b + 1)).toNat * (a (b + 2)).toNat * 2 ^ 128 ∧
      Frame s s' [.rax, .rbx, .rcx, .rdx, .rdi, .r10, .r11, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk, hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  tri_block [Rind.X86_64.Sqr8x.outerHead, hsb, hd0, hdb, hdb2, hA, ↓BitVec.ofNat_add_ofNat, ofNat_idx3]

/-- `inner`'s loads and stores: `a`'s words `j` and `j + 1`, and frame words `q` and `q + 1`, each loaded and
stored. -/
def innerTrace (ap fp : Addr) (j q : Nat) : List Leak :=
  [.addr (wa ap j), .addr (wa fp q), .addr (wa ap (j + 1)), .addr (wa fp q), .addr (wa fp (q + 1)),
   .addr (wa fp (q + 1))]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- A run of `inner`: `a_i` (`r14`) times `a_j` and `a_{j+1}` and `a_{i+1}` (`r15`) times `a_{j-1}` (`rax`) and
`a_j`, with `r11`, `r13`, and frame words `q` and `q + 1`, the low two words stored back, the rest left in `r11`
and `r13`; `rcx` steps by 16. -/
theorem inner_ok (s : S) (k j q : Nat) (ap np fp : Addr) (a : Nat → BitVec 64)
    (hj : j + 1 < k) (hq : q + 1 < 2 * k + 9) (ar : Arr s k ap np fp)
    (hsc : s.vg.gpr .rsi + s.vg.gpr .rcx * 1#64 = wa ap j) (hdc : s.vg.gpr .rdi + s.vg.gpr .rcx * 1#64 = wa fp q)
    (hdc' : s.vg.gpr .rdi + (s.vg.gpr .rcx + 2#64 * 8#64) * 1#64 = wa fp (q + 2))
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) :
    ∃ s', execBlock I Rind.X86_64.Sqr8x.inner s = some (s', innerTrace ap fp j q) ∧
      ∃ w0 w1 : BitVec 64,
      s'.vg.mem = (s.vg.mem.writeW (wa fp q) w0).writeW (wa fp (q + 1)) w1 ∧
      s'.vg.gpr .rcx = s.vg.gpr .rcx + 2#64 * 8#64 ∧
      s'.vg.zf = some (s.vg.gpr .rcx + 2#64 * 8#64 - 0 == 0) ∧
      s'.vg.gpr .rax = a (j + 1) ∧ s'.vg.gpr .r10 = w1 ∧
      w0.toNat + w1.toNat * 2 ^ 64 + ((s'.vg.gpr .r11).toNat + (s'.vg.gpr .r13).toNat) * 2 ^ 128 =
        (s.vg.gpr .r11).toNat + (s.vg.gpr .r13).toNat + (s.vg.mem.readW (wa fp q) 64).toNat +
        (s.vg.mem.readW (wa fp (q + 1)) 64).toNat * 2 ^ 64 +
        (s.vg.gpr .r15).toNat * ((s.vg.gpr .rax).toNat + (a j).toNat * 2 ^ 64) +
        (s.vg.gpr .r14).toNat * ((a j).toNat + (a (j + 1)).toNat * 2 ^ 64) ∧
      Frame s s' [.rax, .rbx, .rcx, .rdx, .r10, .r11, .r12, .r13] := by
  obtain ⟨hk, hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  tri_block [Rind.X86_64.Sqr8x.inner, hsc, hdc, hdc', hA, ↓BitVec.ofNat_add_ofNat, ofNat_idx3]

/-- `triEndA`'s loads and stores: `a`'s words `m` to `m + 3`, and frame words `p` to `p + 6`. -/
def endATrace (ap fp : Addr) (m p : Nat) : List Leak :=
  [.addr (wa ap m), .addr (wa ap (m + 1)), .addr (wa ap (m + 2)), .addr (wa fp p), .addr (wa ap (m + 3)),
   .addr (wa fp (p + 1)), .addr (wa fp (p + 2)), .addr (wa ap (m + 2)), .addr (wa fp (p + 3)),
   .addr (wa fp (p + 4)), .addr (wa fp (p + 4)), .addr (wa fp (p + 5)), .addr (wa fp (p + 6))]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- `triEndA`: the last two row pairs, `a_m` times `a_{m+1}` to `a_{m+3}`, `a_{m+1}` times `a_{m+2}` and
`a_{m+3}`, and `a_{m+2}·a_{m+3}`, with `r10`, `r13`, and `r12`, stored at frame words `p` to `p + 5`, and zero
at `p + 6`; `rbp` is `rbp + 16 - r9`, and `r14` and `r15` zero. -/
theorem endA_ok (s : S) (k m p : Nat) (ap np fp : Addr) (a : Nat → BitVec 64)
    (hm : m + 3 < k) (hp : p + 6 < 2 * k + 9) (ar : Arr s k ap np fp)
    (hrsi : s.vg.gpr .rsi = wa ap (m + 4))
    (hd0 : s.vg.gpr .rsp + s.vg.gpr .r9 * 2#64 = wa fp (2 * k))
    (hdb : wa fp (2 * k + 7) + s.vg.gpr .rbp * 1#64 = wa fp (p + 7))
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) :
    ∃ s', execBlock I triEndA s = some (s', endATrace ap fp m p) ∧
      ∃ w0 w1 w2 w3 v w4 w5 z : BitVec 64,
      s'.vg.mem = (((((((s.vg.mem.writeW (wa fp p) w0).writeW (wa fp (p + 1)) w1).writeW (wa fp (p + 2))
        w2).writeW (wa fp (p + 3)) w3).writeW (wa fp (p + 4)) v).writeW (wa fp (p + 4)) w4).writeW
        (wa fp (p + 5)) w5).writeW (wa fp (p + 6)) z ∧
      z = 0 ∧ s'.vg.gpr .rbp = s.vg.gpr .rbp + 2#64 * 8#64 - s.vg.gpr .r9 ∧
      s'.vg.gpr .r14 = 0 ∧ s'.vg.gpr .r15 = 0 ∧
      w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192 + w4.toNat * 2 ^ 256 +
        w5.toNat * 2 ^ 320 =
        (s.vg.gpr .r10).toNat + (s.vg.gpr .r13).toNat * 2 ^ 64 + (s.vg.gpr .r12).toNat * 2 ^ 128 +
        (a m).toNat * ((a (m + 1)).toNat + (a (m + 2)).toNat * 2 ^ 64 + (a (m + 3)).toNat * 2 ^ 128) +
        (a (m + 1)).toNat * ((a (m + 2)).toNat * 2 ^ 128 + (a (m + 3)).toNat * 2 ^ 192) +
        (a (m + 2)).toNat * (a (m + 3)).toNat * 2 ^ 256 ∧
      Frame s s' [.rax, .rbx, .rdx, .rdi, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk, hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  tri_block [triEndA, hrsi, hd0, hdb, hA, ↓BitVec.ofNat_add_ofNat, ofNat_idx3, BitVec.reduceSignExtend]

end rind.x86_64.sqr8x
