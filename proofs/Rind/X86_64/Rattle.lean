module
@[expose] public section

/-!
# Rattle's vpmadd52 and AES round definitions

Written by `admin/import-proof-quotes rattle`: do not edit. This is a modified
copy of parts of https://github.com/anthropics/rattle at 3237c1496bb7566637d2bacf51c67d8c984d4e56:
`proofs/upstream-statements/rattle`'s excerpts, unchanged and in dependency
order, in one `Rattle` namespace without their module headers. Rind treats it as
LLM-generated and unaudited, so no proof mark may rest on it.
-/

namespace Rattle

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

/-! Boolean comparisons, for use in definitions. -/

namespace X86

/-- A decidable order, as tests that return `Bool`. -/
class Compare (α : Type) where
  lt : α → α → Bool
  le : α → α → Bool

scoped infix:50 " <ᵇ " => Compare.lt
scoped infix:50 " ≤ᵇ " => Compare.le

instance compareNat : Compare Nat := ⟨fun a b => decide (a < b), fun a b => decide (a ≤ b)⟩
instance compareInt : Compare Int := ⟨fun a b => decide (a < b), fun a b => decide (a ≤ b)⟩

attribute [default_instance] compareNat

@[simp] theorem ltb_iff {a b : Nat} : (a <ᵇ b) = true ↔ a < b := decide_eq_true_iff
@[simp] theorem leb_iff {a b : Nat} : (a ≤ᵇ b) = true ↔ a ≤ b := decide_eq_true_iff

end X86

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
namespace X86

/-- An `n`-bit word. The model uses the functions below, negation, literals such as `5#64`, and
`+ - * / % &&& ||| ^^^ ~~~ <<< >>> ++ == !=`. -/
abbrev Bits (n : Nat) := BitVec n

abbrev Byte := Bits 8

namespace Bits
variable {n m : Nat}

abbrev toNat (x : Bits n) : Nat := BitVec.toNat x

abbrev ofNat (n v : Nat) : Bits n := BitVec.ofNat n v

def ofBool (n : Nat) (b : Bool) : Bits n := ofNat n (if b then 1 else 0)

def allOnes (n : Nat) : Bits n := BitVec.allOnes n

def bit (x : Bits n) (i : Nat) : Bool := BitVec.getLsbD x i

def msb (x : Bits n) : Bool := bit x (n - 1)

/-- The two's-complement value. -/
def toInt (x : Bits n) : Int := BitVec.toInt x

def ofInt (n : Nat) (v : Int) : Bits n := BitVec.ofInt n v

def ult (x y : Bits n) : Bool := toNat x <ᵇ toNat y

def ule (x y : Bits n) : Bool := toNat x ≤ᵇ toNat y

def slt (x y : Bits n) : Bool := toInt x <ᵇ toInt y

def sle (x y : Bits n) : Bool := toInt x ≤ᵇ toInt y

/-- Shift right, filling with the sign bit. -/
def sshiftRight (x : Bits n) (k : Nat) : Bits n := BitVec.sshiftRight x k

/-- Zero-extend or truncate. -/
def zext (m : Nat) (x : Bits n) : Bits m := BitVec.setWidth m x

/-- Sign-extend or truncate. -/
def sext (m : Nat) (x : Bits n) : Bits m := BitVec.signExtend m x

/-- The `len` bits of `x` starting at bit `lo`. -/
def slice (x : Bits n) (lo len : Nat) : Bits len := zext len (x >>> lo)

def field (x : Bits n) (lo len : Nat) : Nat := toNat (slice x lo len)

/-- `x` with `y` written at bit `lo`. -/
def splice (x : Bits n) (lo : Nat) (y : Bits m) : Bits n :=
  x ^^^ (zext n (slice x lo m ^^^ y) <<< lo)

def setBit (x : Bits n) (i : Nat) (b : Bool) : Bits n := splice x i (ofBool 1 b)

/-- The word with the listed bits, and zero elsewhere. -/
def ofFlags (n : Nat) (bits : List (Nat × Bool)) : Bits n :=
  List.foldl (fun x p => setBit x p.1 p.2) (0#n) bits

/-- Element `i` of `x`, seen as a vector of `w`-bit elements. -/
def lane (x : Bits n) (w i : Nat) : Bits w := slice x (w * i) w

/-- The word whose `w`-bit elements are `xs`, lowest first. -/
def ofList (n : Nat) {w : Nat} (xs : List (Bits w)) : Bits n :=
  ofNat n (List.foldr (fun x v => toNat x + 2 ^ w * v) 0 xs)

def ofLanes (n w : Nat) (f : Nat → Bits w) : Bits n := ofList n (List.map f (List.range (n / w)))

/-- Little-endian bytes. -/
def toBytes (x : Bits n) : List Byte := List.map (lane x 8) (List.range (n / 8))

def ofBytes (n : Nat) (bs : List Byte) : Bits n := ofList n bs

def subsetOf (x y : Bits 64) : Bool := x &&& ~~~y == 0#64

def onePositions (x : Bits n) : List Nat := (List.range n).filter (bit x)

/-- Move the low bits of `x` to the positions set in `mask`. -/
def pdep (x mask : Bits n) : Bits n :=
  ofFlags n ((onePositions mask).zipIdx.map fun p => (p.1, x.bit p.2))

def pext (x mask : Bits n) : Bits n := ofList n ((onePositions mask).map (x.lane 1))

end Bits
end X86

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
namespace X86.Insn

inductive Sign | unsigned | signed

inductive ShiftOp | shl | shr | sar | rol | ror

end X86.Insn

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
namespace X86.Insn

/-- The low or high half of a value, or the end that a bit scan starts from. -/
inductive Half | low | high

end X86.Insn

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
namespace X86.Insn

inductive AesRound | aesenc | aesenclast | aesdec | aesdeclast

end X86.Insn

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
namespace X86.Insn

def Half.index : Half → Nat
  | .low => 0
  | .high => 1

end X86.Insn

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

/-! Pure functions on lanes and bits. -/

namespace X86.Insn

variable {n w : Nat}

def setLanes (x : Bits n) (lanes : List (Nat × Bits w)) : Bits n :=
  lanes.foldl (fun y l => y.splice (w * l.1) l.2) x

/-- An index counts lanes modulo their number. -/
def laneAt (w i : Nat) (x : Bits n) : Bits w := x.slice (w * i % n) w

def setLaneAt (i : Nat) (x : Bits n) (y : Bits w) : Bits n := x.splice (w * i % n) y

def mapLanes (w : Nat) (f : Bits w → Bits w) (x : Bits n) : Bits n :=
  Bits.ofLanes n w fun i => f (x.lane w i)

def zipLanes (w : Nat) (f : Bits w → Bits w → Bits w) (x y : Bits n) : Bits n :=
  Bits.ofLanes n w fun i => f (x.lane w i) (y.lane w i)

def zipLanes3 (w : Nat) (f : Bits w → Bits w → Bits w → Bits w) (x y z : Bits n) : Bits n :=
  Bits.ofLanes n w fun i => f (x.lane w i) (y.lane w i) (z.lane w i)

def reverseLanes (w : Nat) (x : Bits n) : Bits n :=
  Bits.ofLanes n w fun i => x.lane w (n / w - 1 - i)

/-- The width of the blocks that most shuffles stay inside. -/
abbrev blockBits (n : Nat) : Nat := min n 128

def clamp (low high v : Int) : Int := if v <ᵇ low then low else if high <ᵇ v then high else v

def saturateSigned (w : Nat) (v : Int) : Bits w :=
  Bits.ofInt w (clamp (-Int.ofNat (2 ^ (w - 1))) (Int.ofNat (2 ^ (w - 1) - 1)) v)

def saturateUnsigned (w : Nat) (v : Int) : Bits w :=
  Bits.ofInt w (clamp (Int.ofNat 0) (Int.ofNat (2 ^ w - 1)) v)

def trailingZeros (x : Bits n) : Nat := (Bits.onePositions x).headD n

def leadingZeros (x : Bits n) : Nat := if x == 0#n then n else n - 1 - Nat.log2 x.toNat

end X86.Insn

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
namespace X86.Insn
variable {n : Nat}

def ShiftOp.apply (a : Bits n) (k : Nat) : ShiftOp → Bits n
  | .shl => a <<< min k n
  | .shr => a >>> k
  | .sar => Bits.sshiftRight a k
  | .rol => (a <<< (k % n)) ||| (a >>> (n - k % n))
  | .ror => (a >>> (k % n)) ||| (a <<< (n - k % n))

def Sign.extend (m : Nat) (x : Bits n) : Sign → Bits m
  | .unsigned => Bits.zext m x
  | .signed => Bits.sext m x

def Sign.product (sign : Sign) (a b : Bits n) : Bits (2 * n) :=
  sign.extend (2 * n) a * sign.extend (2 * n) b

end X86.Insn

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
namespace X86.Insn

variable {n w : Nat}

def rotateLeft (k : Nat) (x : Bits n) : Bits n := ShiftOp.apply x k .rol

def rotateRight (k : Nat) (x : Bits n) : Bits n := ShiftOp.apply x k .ror

def xorAll (xs : List (Bits n)) : Bits n := xs.foldl (fun x y => x ^^^ y) 0#n

def xorLeftRotations (ks : List Nat) (x : Bits n) : Bits n :=
  xorAll (ks.map fun k => rotateLeft k x)

end X86.Insn

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

/-! Polynomials over the field of two elements. Bit `i` of a word is the coefficient of `x ^ i`,
so addition is exclusive or. A modulus `x ^ d + low` is given by `low`. -/

namespace X86.Insn
namespace Polynomial

variable {n d : Nat}

def mul (a b : Bits n) : Bits (2 * n) :=
  xorAll ((Bits.onePositions b).map fun i => Bits.zext (2 * n) a <<< i)

def timesX (low a : Bits d) : Bits d := (a <<< 1) ^^^ (if Bits.msb a then low else 0#d)

/-- The remainder, by Horner's rule. -/
def reduce (low : Bits d) (a : Bits n) : Bits d :=
  (List.range n).foldr (fun i r => timesX low r ^^^ Bits.ofBool d (a.bit i)) 0#d

def mulReduce (low a b : Bits d) : Bits d := reduce low (mul a b)

def square (low a : Bits d) : Bits d := mulReduce low a a

/-- `a ^ (2 ^ d - 2)`: the inverse if the modulus is irreducible, and zero for zero. -/
def inverse (low a : Bits d) : Bits d :=
  (List.range (d - 1)).foldl (fun r _ => square low (mulReduce low r a)) 1#d

end Polynomial
end X86.Insn

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

/-! AES, FIPS 197. The state is a 4 by 4 matrix of bytes; each 32-bit lane is a column. -/

namespace X86.Insn
namespace Aes

variable {n : Nat}

/-- Bytes are polynomials modulo `x ^ 8 + x ^ 4 + x ^ 3 + x + 1`. -/
def modulus : Byte := 0x1B#8

def mul (a b : Byte) : Byte := Polynomial.mulReduce modulus a b

def inverse (a : Byte) : Byte := Polynomial.inverse modulus a

/-- The rotations and the constant are the affine map of FIPS 197 5.1.1. -/
def subBytes (x : Bits n) : Bits n :=
  mapLanes 8 (fun b => xorLeftRotations [0, 1, 2, 3, 4] (inverse b) ^^^ 0x63#8) x

def invSubBytes (x : Bits n) : Bits n :=
  mapLanes 8 (fun b => inverse (xorLeftRotations [1, 3, 6] (b ^^^ 0x63#8))) x

/-- Row `r` turns left by `r * step` columns. -/
def turnRows (step : Nat) (x : Bits 128) : Bits 128 :=
  Bits.ofLanes 128 8 fun i => x.lane 8 ((i + 4 * (i % 4 * step)) % 16)

def shiftRows (x : Bits 128) : Bits 128 := turnRows 1 x

def invShiftRows (x : Bits 128) : Bits 128 := turnRows 3 x

/-- Multiply by the circulant matrix with the given first row. -/
def circulant (row : List Byte) (column : Bits 32) : Bits 32 :=
  xorAll (row.zipIdx.map fun c => mapLanes 8 (mul c.1) (rotateRight (8 * c.2) column))

def mixColumns (x : Bits 128) : Bits 128 := mapLanes 32 (circulant [2#8, 3#8, 1#8, 1#8]) x

def invMixColumns (x : Bits 128) : Bits 128 := mapLanes 32 (circulant [14#8, 11#8, 13#8, 9#8]) x

/-- The upper word substituted, and above it that word rotated, xor the round constant. -/
def keyWords (roundConstant : Byte) (x : Bits 64) : Bits 64 :=
  let word := subBytes (x.lane 32 1)
  (rotateRight 8 word ^^^ Bits.zext 32 roundConstant) ++ word

end Aes

open Aes in
/-- A round before its key is added. Decryption is the equivalent inverse cipher, FIPS 197 5.3.5. -/
def AesRound.apply (state : Bits 128) : AesRound → Bits 128
  | .aesenc => mixColumns (shiftRows (subBytes state))
  | .aesenclast => shiftRows (subBytes state)
  | .aesdec => invMixColumns (invShiftRows (invSubBytes state))
  | .aesdeclast => invShiftRows (invSubBytes state)

end X86.Insn

-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
namespace X86.Insn
variable {n : Nat}

def product52 (a b : Bits 64) : Bits 104 := Sign.unsigned.product (Bits.zext 52 a) (Bits.zext 52 b)

end X86.Insn

end Rattle
