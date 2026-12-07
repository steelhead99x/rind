module
public import Rind.Spec
public import VerifiedGarbage.TCB.X86_64.Sse
public import Mathlib.Tactic
public import Std.Tactic.BVDecide
@[expose] public section

open VG VG.X86_64 rind.spec

set_option linter.unusedSimpArgs false

/-!
# ChaCha20's rounds on 128-bit lanes of VG's x86_64 registers

rind's copies of aws-lc's x86_64 ChaCha20-Poly1305 keep each row of a
ChaCha20 state in a 128-bit lane, one quarter round to each of its four
32-bit words: an `xmm` register with SSE4.1, each half of a `ymm` register
with AVX2, whose instructions VG's model runs as the SSE ones on each lane.
`qrV` is the quarter round as those instructions compute it on four rows,
whole lanes at a time: `paddd`, `pxor`, the `pshufb` masks of `consts`
(`rot16`, `rot8`), which rotate each word by 16 and 8, and a shift each way
and an XOR, which rotate it by 12 and 7 (`rotV`). `colV` is the column round
then the rows turned by `palignr` so the diagonal round's quarter rounds
take the diagonals, and `diagV` that round then the rows turned back.

So a block of rounds runs symbolically on rows that are any 128-bit values,
and only `colV_rows` and `diagV_rows` take a row as its four words
(`ofDwords`), to show that the two halves are RFC 8439's column and
diagonal rounds (`Rind/Spec.lean`), `innerBlock` between them.
-/

namespace rind.x86_64.chacha20poly1305asm

local notation "W" => ofDwords

/-! ## Rows as four 32-bit words -/

@[simp] theorem dword_W0 (a b c d : BitVec 32) : dword (W a b c d) 0 = a := by
  simp only [dword, ofDwords]; bv_decide
@[simp] theorem dword_W1 (a b c d : BitVec 32) : dword (W a b c d) 1 = b := by
  simp only [dword, ofDwords]; bv_decide
@[simp] theorem dword_W2 (a b c d : BitVec 32) : dword (W a b c d) 2 = c := by
  simp only [dword, ofDwords]; bv_decide
@[simp] theorem dword_W3 (a b c d : BitVec 32) : dword (W a b c d) 3 = d := by
  simp only [dword, ofDwords]; bv_decide

theorem paddd_W (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    XBinOp.eval .paddd (W a0 a1 a2 a3) (W b0 b1 b2 b3) = W (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  simp only [XBinOp.eval, dword_W0, dword_W1, dword_W2, dword_W3]

theorem pxor_W (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    XBinOp.eval .pxor (W a0 a1 a2 a3) (W b0 b1 b2 b3) = W (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) := by
  simp only [XBinOp.eval, ofDwords]; bv_decide

theorem palignr4_W (a b c d : BitVec 32) : alignRight (W a b c d) (W a b c d) 4 = W b c d a := by
  simp only [alignRight, ofDwords]; bv_decide
theorem palignr8_W (a b c d : BitVec 32) : alignRight (W a b c d) (W a b c d) 8 = W c d a b := by
  simp only [alignRight, ofDwords]; bv_decide
theorem palignr12_W (a b c d : BitVec 32) : alignRight (W a b c d) (W a b c d) 12 = W d a b c := by
  simp only [alignRight, ofDwords]; bv_decide

/-! ## The rotations -/

/-- Each 32-bit word of `x` rotated left by `n`. -/
def rotV (n : Nat) (x : BitVec 128) : BitVec 128 :=
  W ((dword x 0).rotateLeft n) ((dword x 1).rotateLeft n) ((dword x 2).rotateLeft n) ((dword x 3).rotateLeft n)

theorem rotV_W (n : Nat) (a b c d : BitVec 32) :
    rotV n (W a b c d) = W (a.rotateLeft n) (b.rotateLeft n) (c.rotateLeft n) (d.rotateLeft n) := by
  simp only [rotV, dword_W0, dword_W1, dword_W2, dword_W3]

/-- `consts`' `pshufb` mask at byte 64, which rotates each 32-bit word left by 16. -/
def rot16 : BitVec 128 := 0x0d0c0f0e09080b0a0504070601000302#128
/-- `consts`' `pshufb` mask at byte 32, which rotates each 32-bit word left by 8. -/
def rot8 : BitVec 128 := 0x0e0d0c0f0a09080b0605040702010003#128

theorem pshufb16 (x : BitVec 128) : XBinOp.eval .pshufb x rot16 = rotV 16 x := by
  simp only [XBinOp.eval, ofBytes, byte, rot16, rotV, ofDwords, dword]
  bv_decide

theorem pshufb8 (x : BitVec 128) : XBinOp.eval .pshufb x rot8 = rotV 8 x := by
  simp only [XBinOp.eval, ofBytes, byte, rot8, rotV, ofDwords, dword]
  bv_decide

theorem pslld12 (x : BitVec 128) :
    XShiftOp.eval .pslld x 12 = W (dword x 0 <<< 12) (dword x 1 <<< 12) (dword x 2 <<< 12) (dword x 3 <<< 12) :=
  rfl
theorem pslld7 (x : BitVec 128) :
    XShiftOp.eval .pslld x 7 = W (dword x 0 <<< 7) (dword x 1 <<< 7) (dword x 2 <<< 7) (dword x 3 <<< 7) :=
  rfl
theorem psrld20 (x : BitVec 128) :
    XShiftOp.eval .psrld x 20 = W (dword x 0 >>> 20) (dword x 1 >>> 20) (dword x 2 >>> 20) (dword x 3 >>> 20) :=
  rfl
theorem psrld25 (x : BitVec 128) :
    XShiftOp.eval .psrld x 25 = W (dword x 0 >>> 25) (dword x 1 >>> 25) (dword x 2 >>> 25) (dword x 3 >>> 25) :=
  rfl

/-- A shift each way and an XOR rotate each word by 12, in either order. -/
theorem rot12a (x : BitVec 128) :
    XBinOp.eval .pxor (XShiftOp.eval .psrld x 20) (XShiftOp.eval .pslld x 12) = rotV 12 x := by
  rw [psrld20, pslld12]; simp only [XBinOp.eval, rotV, ofDwords, dword]; bv_decide
theorem rot12b (x : BitVec 128) :
    XBinOp.eval .pxor (XShiftOp.eval .pslld x 12) (XShiftOp.eval .psrld x 20) = rotV 12 x := by
  rw [psrld20, pslld12]; simp only [XBinOp.eval, rotV, ofDwords, dword]; bv_decide
/-- The same, by 7. -/
theorem rot7a (x : BitVec 128) :
    XBinOp.eval .pxor (XShiftOp.eval .psrld x 25) (XShiftOp.eval .pslld x 7) = rotV 7 x := by
  rw [psrld25, pslld7]; simp only [XBinOp.eval, rotV, ofDwords, dword]; bv_decide
theorem rot7b (x : BitVec 128) :
    XBinOp.eval .pxor (XShiftOp.eval .pslld x 7) (XShiftOp.eval .psrld x 25) = rotV 7 x := by
  rw [psrld25, pslld7]; simp only [XBinOp.eval, rotV, ofDwords, dword]; bv_decide

/-! ## The quarter round and the two halves of a double round -/

/-- RFC 8439's quarter round in each 32-bit word of the rows `A`, `B`, `C`,
and `D`, as the rounds compute it. -/
def qrV (A B C D : BitVec 128) : BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let a := XBinOp.eval .paddd A B
  let d := rotV 16 (XBinOp.eval .pxor D a)
  let c := XBinOp.eval .paddd C d
  let b := rotV 12 (XBinOp.eval .pxor B c)
  let a := XBinOp.eval .paddd a b
  let d := rotV 8 (XBinOp.eval .pxor d a)
  let c := XBinOp.eval .paddd c d
  let b := rotV 7 (XBinOp.eval .pxor b c)
  (a, b, c, d)

/-- The column round, then the rows turned, `B` by one word, `C` by two,
and `D` by three, so that the next round's quarter rounds take the
diagonals. -/
def colV (A B C D : BitVec 128) : BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let q := qrV A B C D
  (q.1, alignRight q.2.1 q.2.1 4, alignRight q.2.2.1 q.2.2.1 8, alignRight q.2.2.2 q.2.2.2 12)

/-- The diagonal round on rows `colV` turned, then the rows turned back. -/
def diagV (A B C D : BitVec 128) : BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let q := qrV A B C D
  (q.1, alignRight q.2.1 q.2.1 12, alignRight q.2.2.1 q.2.2.1 8, alignRight q.2.2.2 q.2.2.2 4)

/-! ## RFC 8439's rounds -/

/-- Row `k` of a block's state, as one 128-bit lane holds it. -/
def row (x : List chacha20.Word) (k : Nat) : BitVec 128 := W x[4 * k]! x[4 * k + 1]! x[4 * k + 2]! x[4 * k + 3]!

/-- Row `k` of a block's state turned `k` words down, as the diagonal round takes it. -/
def drow (x : List chacha20.Word) (k : Nat) : BitVec 128 :=
  W x[4 * k + k % 4]! x[4 * k + (k + 1) % 4]! x[4 * k + (k + 2) % 4]! x[4 * k + (k + 3) % 4]!

/-- RFC 8439's column rounds, the first half of `innerBlock`. -/
def colRound (x : List chacha20.Word) : List chacha20.Word :=
  let x := chacha20.quarterRound x 0 4 8 12
  let x := chacha20.quarterRound x 1 5 9 13
  let x := chacha20.quarterRound x 2 6 10 14
  chacha20.quarterRound x 3 7 11 15

/-- RFC 8439's diagonal rounds, the second half. -/
def diagRound (x : List chacha20.Word) : List chacha20.Word :=
  let x := chacha20.quarterRound x 0 5 10 15
  let x := chacha20.quarterRound x 1 6 11 12
  let x := chacha20.quarterRound x 2 7 8 13
  chacha20.quarterRound x 3 4 9 14

theorem innerBlock_eq (x : List chacha20.Word) : chacha20.innerBlock x = diagRound (colRound x) := rfl

theorem quarterRound_length (x : List chacha20.Word) (a b c d : Nat) :
    (chacha20.quarterRound x a b c d).length = x.length := by
  simp [chacha20.quarterRound]

theorem colRound_length (x : List chacha20.Word) : (colRound x).length = x.length := by
  simp [colRound, quarterRound_length]

theorem diagRound_length (x : List chacha20.Word) : (diagRound x).length = x.length := by
  simp [diagRound, quarterRound_length]

theorem innerBlock_length (x : List chacha20.Word) : (chacha20.innerBlock x).length = x.length := by
  rw [innerBlock_eq, diagRound_length, colRound_length]

theorem iterate_length (x : List chacha20.Word) (j : Nat) : (chacha20.innerBlock^[j] x).length = x.length := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', innerBlock_length, ih]

/-- A state is its sixteen words. -/
theorem list16 {α : Type} [Inhabited α] (x : List α) (h : x.length = 16) :
    x = [x[0]!, x[1]!, x[2]!, x[3]!, x[4]!, x[5]!, x[6]!, x[7]!, x[8]!, x[9]!, x[10]!, x[11]!, x[12]!,
      x[13]!, x[14]!, x[15]!] := by
  apply List.ext_getElem (by simp [h])
  intro i h1 _
  rw [h] at h1
  interval_cases i <;> simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem, h]

/-- `colV` of a block's rows is RFC 8439's column round, in the turned rows the diagonal round takes. -/
theorem colV_rows (x : List chacha20.Word) (hx : x.length = 16) :
    colV (row x 0) (row x 1) (row x 2) (row x 3) =
      (drow (colRound x) 0, drow (colRound x) 1, drow (colRound x) 2, drow (colRound x) 3) := by
  rw [list16 x hx]
  simp only [colV, qrV, row, drow, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, paddd_W, pxor_W, rotV_W,
    palignr4_W, palignr8_W, palignr12_W]
  simp only [colRound, chacha20.quarterRound, chacha20.qr, List.getElem!_cons_succ, List.getElem!_cons_zero,
    List.set_cons_succ, List.set_cons_zero]

/-- `diagV` of turned rows is RFC 8439's diagonal round, in the rows turned back. -/
theorem diagV_rows (x : List chacha20.Word) (hx : x.length = 16) :
    diagV (drow x 0) (drow x 1) (drow x 2) (drow x 3) =
      (row (diagRound x) 0, row (diagRound x) 1, row (diagRound x) 2, row (diagRound x) 3) := by
  rw [list16 x hx]
  simp only [diagV, qrV, row, drow, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, paddd_W, pxor_W, rotV_W,
    palignr4_W, palignr8_W, palignr12_W]
  simp only [diagRound, chacha20.quarterRound, chacha20.qr, List.getElem!_cons_succ, List.getElem!_cons_zero,
    List.set_cons_succ, List.set_cons_zero]

end rind.x86_64.chacha20poly1305asm
