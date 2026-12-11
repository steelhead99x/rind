module
public import Rind.Vale
@[expose] public section

/-!
# FIPS 197's equivalent inverse cipher

Vale's AES spec, `Rind.Vale`, encrypts alone, so this transliterates FIPS 197's
decryption from the standard itself (FIPS 197 Upd1, May 2023): the inverses of
the round functions (sections 5.3.1 to 5.3.3), the equivalent inverse cipher
`EqInvCipher`, and its key schedule `KeyExpansionEIC` (section 5.3.5), on the
state laid out as `Rind.Vale` lays it out: row `r` of column `c` is byte
`r + 4c` of a `quad32`, least significant first. The instruction models
use the irreducible inverse S-box and `InvMixColumns` definitions. The
equations below relate them to their FIPS 197 definitions, which the known
answers for `rind.vale.aesDecrypt` in `Rind.Aes` evaluate.
-/

namespace rind.vale

/-- FIPS 197's inverse S-box (section 5.3.2): the inverse of the affine
transformation, then the field inverse, `b ^ 254`. -/
def fips197InvSbox (b : BitVec 8) : BitVec 8 :=
  let a := b.rotateLeft 1 ^^^ b.rotateLeft 3 ^^^ b.rotateLeft 6 ^^^ 0x05
  (List.range 254).foldl (fun p _ => gfMul p a) 1

/-- FIPS 197's `InvMixColumns` (section 5.3.3), row `r` of column `c` being byte `r + 4c`. -/
def fips197InvMixColumns (q : Quad32) : Quad32 := ofBytes fun i =>
  let a k := byte q (i / 4 * 4 + (i % 4 + k) % 4)
  gfMul (a 0) 0x0e ^^^ gfMul (a 1) 0x0b ^^^ gfMul (a 2) 0x0d ^^^ gfMul (a 3) 0x09

/-- `fips197InvSbox`'s 256 values, as `sboxTable` holds `fips197Sbox`'s. -/
def invSboxTable : Array (BitVec 8) :=
  (Array.range 256).map fun i => fips197InvSbox (BitVec.ofNat 8 i)

/-- `fips197InvSbox`, looked up in `invSboxTable`, as `sboxFast` is. -/
def invSboxFast (b : BitVec 8) : BitVec 8 := invSboxTable[b.toNat]!

theorem invSboxFast_eq : invSboxFast = fips197InvSbox := by
  funext b
  simp [invSboxFast, invSboxTable, b.isLt]

/-- FIPS 197's inverse S-box, irreducible. `fips197InvSbox` is what
Lean runs, through `invSboxFast`, which `invSboxFast_eq` proves equal to it. -/
@[implemented_by invSboxFast]
def invSbox : BitVec 8 → BitVec 8 := fips197InvSbox

theorem invSbox_eq : invSbox = fips197InvSbox := rfl

attribute [irreducible] invSbox

/-- FIPS 197's `InvMixColumns`, irreducible. `fips197InvMixColumns`
is what Lean runs. -/
def invMixColumns : Quad32 → Quad32 := fips197InvMixColumns

theorem invMixColumns_eq : invMixColumns = fips197InvMixColumns := rfl

attribute [irreducible] invMixColumns

/-- FIPS 197's `InvSubBytes` (section 5.3.2): the inverse S-box on each byte. -/
def invSubBytes (q : Quad32) : Quad32 := ofBytes fun i => invSbox (byte q i)

/-- FIPS 197's `InvShiftRows` (section 5.3.1): row `r` of column `c` takes row
`r` of column `c - r`. -/
def invShiftRows (q : Quad32) : Quad32 := ofBytes fun i => byte q (i % 4 + 4 * ((i / 4 + 4 - i % 4) % 4))

/-- `EqInvCipher`'s rounds `n` down to 1, each `InvSubBytes`, `InvShiftRows`,
and `InvMixColumns`, then its round key XORed. -/
def eqInvRounds (dw : List Quad32) (state : Quad32) : Nat → Quad32
  | 0 => state
  | round + 1 => eqInvRounds dw (invMixColumns (invShiftRows (invSubBytes state)) ^^^ dw[round + 1]!) round

/-- FIPS 197's `EqInvCipher` (section 5.3.5), under the round keys `dw`
`KeyExpansionEIC` expands, first `dw[nr]` and last `dw[0]`. -/
def eqInvCipher (alg : Algorithm) (input : Quad32) (dw : List Quad32) : Quad32 :=
  let state := input ^^^ dw[nr alg]!
  let state := eqInvRounds dw state (nr alg - 1)
  invShiftRows (invSubBytes state) ^^^ dw[0]!

/-- FIPS 197's `KeyExpansionEIC` (section 5.3.5) from the cipher's round keys
`w`: `InvMixColumns` of each but the first and last. -/
def eqInvRoundKeys (alg : Algorithm) (w : List Quad32) : List Quad32 :=
  (List.range (nr alg + 1)).map fun r => if r = 0 ∨ r = nr alg then w[r]! else invMixColumns w[r]!

/-- FIPS 197's decryption of `input` under the key `key`, by the equivalent inverse cipher. -/
def aesDecrypt (alg : Algorithm) (key : List (BitVec 32)) (input : Quad32) : Quad32 :=
  eqInvCipher alg input (eqInvRoundKeys alg (keyToRoundKeys alg key))

end rind.vale
