import RindIsa.AArch64.ChaCha20Poly1305
import Rind.ChaCha20Spec
import Std.Tactic.BVDecide

open VG VG.AArch64 Rind.AArch64 rind.spec.chacha20

/-!
Lane semantics of the NEON operations in `doubleRound1`. Kept apart from the
block proof so the bit-blasting does not run again on every edit.
-/

namespace rind.aarch64.chacha20poly1305asm

/-- The rotate-left-8 table, the third vector of `CHACHA20_CONSTS` (`v26`). -/
def rol8Idx : BitVec 128 :=
  let words := Rind.AArch64.ChaCha20Poly1305.consts
  ofVWords words[8]! words[9]! words[10]! words[11]!

-- Keep the lane proofs on a literal vector. This equality fails when the
-- byte-checked data changes without a matching update to the lane proofs.
private theorem rol8Idx_eq :
    rol8Idx = ofVWords 0x02010003 0x06050407 0x0a09080b 0x0e0d0c0f := rfl

def add4 (x y : BitVec 128) : BitVec 128 :=
  VArr.s4.map2 (fun _ a b => a + b) x y

def rev16 (x : BitVec 128) : BitVec 128 :=
  VRevOp.eval .rev32h x

/-- `USHR` ignores its destination. -/
def ushr4 (sh : Nat) (src : BitVec 128) : BitVec 128 :=
  VArr.s4.map2 (fun _ _ b => b >>> sh) src src

def sli4 (sh : Nat) (dst src : BitVec 128) : BitVec 128 :=
  VArr.s4.map2 (fun w a b => (a &&& ~~~(BitVec.allOnes w <<< sh)) ||| (b <<< sh)) dst src

def rotl12 (x : BitVec 128) : BitVec 128 :=
  sli4 12 (ushr4 20 x) x

def rotl7 (x : BitVec 128) : BitVec 128 :=
  sli4 7 (ushr4 25 x) x

/-- `TBL` with `rol8Idx`: rotate each lane left by 8. -/
def rot8 (x : BitVec 128) : BitVec 128 :=
  ofVBytes fun i =>
    let idx := (vbyte rol8Idx i).toNat
    if idx < 16 then vbyte x idx else 0

/-- `EXT` of a register with itself, a left rotate by `imm` bytes. -/
def extSelf (imm : Nat) (x : BitVec 128) : BitVec 128 :=
  ((x ++ x) >>> (imm * 8)).extractLsb' 0 128

@[simp] theorem vword_ofVWords_0 (a b c d : BitVec 32) : vword (ofVWords a b c d) 0 = a := by
  simp only [vword, ofVWords]; bv_decide
@[simp] theorem vword_ofVWords_1 (a b c d : BitVec 32) : vword (ofVWords a b c d) 1 = b := by
  simp only [vword, ofVWords]; bv_decide
@[simp] theorem vword_ofVWords_2 (a b c d : BitVec 32) : vword (ofVWords a b c d) 2 = c := by
  simp only [vword, ofVWords]; bv_decide
@[simp] theorem vword_ofVWords_3 (a b c d : BitVec 32) : vword (ofVWords a b c d) 3 = d := by
  simp only [vword, ofVWords]; bv_decide

theorem map2_add (x y : BitVec 128) :
    VArr.s4.map2 (fun _ a b => a + b) x y =
      ofVWords (vword x 0 + vword y 0) (vword x 1 + vword y 1)
        (vword x 2 + vword y 2) (vword x 3 + vword y 3) := rfl

@[simp] theorem vword_add4 (x y : BitVec 128) (i : Nat) (hi : i < 4) :
    vword (add4 x y) i = vword x i + vword y i := by
  simp only [add4, map2_add]
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | _ + 4 => omega

@[simp] theorem vword_xor (x y : BitVec 128) (i : Nat) :
    vword (x ^^^ y) i = vword x i ^^^ vword y i := by
  simp [vword, BitVec.extractLsb'_xor]

@[simp] theorem vword_rev16 (x : BitVec 128) (i : Nat) (hi : i < 4) :
    vword (rev16 x) i = (vword x i).rotateLeft 16 := by
  match i with
  | 0 => simp only [rev16, VRevOp.eval, vword, ofVBytes, vbyte, BitVec.rotateLeft_def]; bv_decide
  | 1 => simp only [rev16, VRevOp.eval, vword, ofVBytes, vbyte, BitVec.rotateLeft_def]; bv_decide
  | 2 => simp only [rev16, VRevOp.eval, vword, ofVBytes, vbyte, BitVec.rotateLeft_def]; bv_decide
  | 3 => simp only [rev16, VRevOp.eval, vword, ofVBytes, vbyte, BitVec.rotateLeft_def]; bv_decide
  | _ + 4 => omega

@[simp] theorem vword_rotl12 (x : BitVec 128) (i : Nat) (hi : i < 4) :
    vword (rotl12 x) i = (vword x i).rotateLeft 12 := by
  match i with
  | 0 => simp only [rotl12, sli4, ushr4, VArr.map2, vword_ofVWords_0, BitVec.rotateLeft_def]; bv_decide
  | 1 => simp only [rotl12, sli4, ushr4, VArr.map2, vword_ofVWords_1, BitVec.rotateLeft_def]; bv_decide
  | 2 => simp only [rotl12, sli4, ushr4, VArr.map2, vword_ofVWords_2, BitVec.rotateLeft_def]; bv_decide
  | 3 => simp only [rotl12, sli4, ushr4, VArr.map2, vword_ofVWords_3, BitVec.rotateLeft_def]; bv_decide
  | _ + 4 => omega

@[simp] theorem vword_rotl7 (x : BitVec 128) (i : Nat) (hi : i < 4) :
    vword (rotl7 x) i = (vword x i).rotateLeft 7 := by
  match i with
  | 0 => simp only [rotl7, sli4, ushr4, VArr.map2, vword_ofVWords_0, BitVec.rotateLeft_def]; bv_decide
  | 1 => simp only [rotl7, sli4, ushr4, VArr.map2, vword_ofVWords_1, BitVec.rotateLeft_def]; bv_decide
  | 2 => simp only [rotl7, sli4, ushr4, VArr.map2, vword_ofVWords_2, BitVec.rotateLeft_def]; bv_decide
  | 3 => simp only [rotl7, sli4, ushr4, VArr.map2, vword_ofVWords_3, BitVec.rotateLeft_def]; bv_decide
  | _ + 4 => omega

@[simp] theorem vword_rot8 (x : BitVec 128) (i : Nat) (hi : i < 4) :
    vword (rot8 x) i = (vword x i).rotateLeft 8 := by
  match i with
  | 0 => simp only [rot8, rol8Idx_eq, vword, ofVBytes, ofVWords, vbyte, BitVec.rotateLeft_def]; bv_decide
  | 1 => simp only [rot8, rol8Idx_eq, vword, ofVBytes, ofVWords, vbyte, BitVec.rotateLeft_def]; bv_decide
  | 2 => simp only [rot8, rol8Idx_eq, vword, ofVBytes, ofVWords, vbyte, BitVec.rotateLeft_def]; bv_decide
  | 3 => simp only [rot8, rol8Idx_eq, vword, ofVBytes, ofVWords, vbyte, BitVec.rotateLeft_def]; bv_decide
  | _ + 4 => omega

@[simp] theorem vword_ext4 (x : BitVec 128) (i : Nat) (hi : i < 4) :
    vword (extSelf 4 x) i = vword x ((i + 1) % 4) := by
  match i with
  | 0 => simp only [extSelf, vword]; bv_decide
  | 1 => simp only [extSelf, vword]; bv_decide
  | 2 => simp only [extSelf, vword]; bv_decide
  | 3 => simpa [extSelf, vword] using
      show vword (extSelf 4 x) 3 = vword x 0 by simp only [extSelf, vword]; bv_decide
  | _ + 4 => omega

@[simp] theorem vword_ext8 (x : BitVec 128) (i : Nat) (hi : i < 4) :
    vword (extSelf 8 x) i = vword x ((i + 2) % 4) := by
  match i with
  | 0 => simp only [extSelf, vword]; bv_decide
  | 1 => simp only [extSelf, vword]; bv_decide
  | 2 => simpa [extSelf, vword] using
      show vword (extSelf 8 x) 2 = vword x 0 by simp only [extSelf, vword]; bv_decide
  | 3 => simpa [extSelf, vword] using
      show vword (extSelf 8 x) 3 = vword x 1 by simp only [extSelf, vword]; bv_decide
  | _ + 4 => omega

@[simp] theorem vword_ext12 (x : BitVec 128) (i : Nat) (hi : i < 4) :
    vword (extSelf 12 x) i = vword x ((i + 3) % 4) := by
  match i with
  | 0 => simp only [extSelf, vword]; bv_decide
  | 1 => simpa [extSelf, vword] using
      show vword (extSelf 12 x) 1 = vword x 0 by simp only [extSelf, vword]; bv_decide
  | 2 => simpa [extSelf, vword] using
      show vword (extSelf 12 x) 2 = vword x 1 by simp only [extSelf, vword]; bv_decide
  | 3 => simpa [extSelf, vword] using
      show vword (extSelf 12 x) 3 = vword x 2 by simp only [extSelf, vword]; bv_decide
  | _ + 4 => omega

structure Rows where
  a : BitVec 128
  b : BitVec 128
  c : BitVec 128
  d : BitVec 128

/-- One quarter round, in every lane at once: the column (or diagonal) round. -/
def qrVec (a b c d : BitVec 128) : Rows :=
  let a := add4 a b
  let d := rev16 (d ^^^ a)
  let c := add4 c d
  let b := rotl12 (b ^^^ c)
  let a := add4 a b
  let d := rot8 (d ^^^ a)
  let c := add4 c d
  let b := rotl7 (b ^^^ c)
  ⟨a, b, c, d⟩

/-- `doubleRound1`'s dataflow: column round, the diagonal shuffle, diagonal
round, and the shuffle back. -/
def doubleVec (a b c d : BitVec 128) : Rows :=
  let r := qrVec a b c d
  let r := qrVec r.a (extSelf 4 r.b) (extSelf 8 r.c) (extSelf 12 r.d)
  ⟨r.a, extSelf 12 r.b, extSelf 8 r.c, extSelf 4 r.d⟩

theorem qrVec_lane (a b c d : BitVec 128) (i : Nat) (hi : i < 4) :
    vword (qrVec a b c d).a i = (qr (vword a i) (vword b i) (vword c i) (vword d i)).1 ∧
    vword (qrVec a b c d).b i = (qr (vword a i) (vword b i) (vword c i) (vword d i)).2.1 ∧
    vword (qrVec a b c d).c i = (qr (vword a i) (vword b i) (vword c i) (vword d i)).2.2.1 ∧
    vword (qrVec a b c d).d i = (qr (vword a i) (vword b i) (vword c i) (vword d i)).2.2.2 := by
  simp (discharger := assumption) only [qrVec, qr, vword_add4, vword_xor,
    vword_rev16, vword_rotl12, vword_rot8, vword_rotl7]
  exact ⟨trivial, trivial, trivial, trivial⟩

end rind.aarch64.chacha20poly1305asm
