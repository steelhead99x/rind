module
@[expose] public section

/-!
# RFC 9380 message expansion with a fixed-output hash

Sections 5.3.1 and 5.3.3 of <https://www.rfc-editor.org/rfc/rfc9380.html>.
The message is one byte string. The first digest block uses b₀ directly,
and subsequent blocks use its XOR with the previous block.
-/

namespace rind.spec.xmd

abbrev Bytes := List (BitVec 8)

/-- I2OSP for a one-byte integer. -/
def octet (n : Nat) : BitVec 8 := BitVec.ofNat 8 n

/-- I2OSP for a two-byte integer. -/
def lengthBytes (n : Nat) : Bytes := [octet (n / 256), octet (n % 256)]

def oversizeLabel : Bytes :=
  "H2C-OVERSIZE-DST-".toUTF8.toList.map (·.toBitVec)

/-- Section 5.3.3's reduction of a long domain separation tag. -/
def shortDst (hash : Bytes → Bytes) (dst : Bytes) : Bytes :=
  if dst.length > 255 then hash (oversizeLabel ++ dst) else dst

def dstPrime (dst : Bytes) : Bytes := dst ++ [octet dst.length]

def msgPrime (blockSize : Nat) (msg dst' : Bytes) (len : Nat) : Bytes :=
  List.replicate blockSize 0 ++ msg ++ lengthBytes len ++ [0] ++ dst'

/-- RFC block b_(i+1), indexed from zero. -/
def block (hash : Bytes → Bytes) (b₀ dst' : Bytes) : Nat → Bytes
  | 0 => hash (b₀ ++ [octet 1] ++ dst')
  | i + 1 => hash (List.zipWith (· ^^^ ·) b₀ (block hash b₀ dst' i) ++ [octet (i + 2)] ++ dst')

/-- Concatenation of `count` successive RFC blocks starting at b_(i+1). -/
def blocks (hash : Bytes → Bytes) (b₀ dst' : Bytes) (i : Nat) : Nat → Bytes
  | 0 => []
  | count + 1 => block hash b₀ dst' i ++ blocks hash b₀ dst' (i + 1) count

/-- The ceiling of len / digestSize for a positive digest size. -/
def blockCount (len digestSize : Nat) : Nat := (len + digestSize - 1) / digestSize

/-- The accepted length domain, including rind's rejection of an empty DST. -/
def valid (len digestSize dstLen : Nat) : Prop :=
  len < 65536 ∧ dstLen ≠ 0 ∧ blockCount len digestSize ≤ 255

instance (len digestSize dstLen : Nat) : Decidable (valid len digestSize dstLen) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- RFC 9380's result over a flat message, with rind's length checks. -/
def expand (hash : Bytes → Bytes) (blockSize digestSize : Nat) (msg dst : Bytes)
    (len : Nat) : Option Bytes :=
  if valid len digestSize dst.length then
    let dst' := dstPrime (shortDst hash dst)
    let b₀ := hash (msgPrime blockSize msg dst' len)
    some ((blocks hash b₀ dst' 0 (blockCount len digestSize)).take len)
  else none

end rind.spec.xmd
