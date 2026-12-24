-- Copyright (c) 2010-2018, Galois Inc.
-- Copyright (c) 2020, Galois Inc.
-- SPDX-License-Identifier: BSD-3-Clause

module
@[expose] public section

/-!
# cryptol-specs' AES-256 key wrap

What the Cryptol specs aws-lc-verification 797302470c17's `SAW/proof/AES_KW`
proves aws-lc's `AES_wrap_key`, `AES_unwrap_key`, `AES_wrap_key_padded` and
`AES_unwrap_key_padded` against compute, transliterated definition by
definition from its cryptol-specs submodule,
fba861b858fc62e6f77e7bc033d81eff6c0af9df:

- `Primitive/Symmetric/Cipher/Block/AES.cry`, whose `type Nk = AES256` fixes
  AES-256;
- `Primitive/Symmetric/Cipher/Block/AESKeyWrap.cry`, RFC 3394;
- `Primitive/Symmetric/Cipher/Block/AESKeyWrapPadded.cry`, RFC 5649.

A sequence `[n]a` is a `List`, whose length is Cryptol's type argument `n`,
but a word `[w]` of bits is a `BitVec w`. So Cryptol's `split` and `join` are
`split` and `join` between a word and a list of words, and `splitSeq` and
`List.flatten` between lists. Words are big-endian: a word's first bits are
its most significant. `xs @ i` is `xs[i]!`, `xs ! 0` the last element,
`take`, `drop`, `#` and `zero` are `List`'s, `<<<` and `>>>` rotate, and a
sequence comprehension that names itself, such as
`rounds = [state0] # [ f x s | x <- xs | s <- rounds ]`, is, at `rounds ! 0`, a
`List.foldl`. The types' bounds on lengths are hypotheses of the theorems in
`Rind.CryptolAesKwEq`, which proves these equal to `Rind.Aes`'s AES-256 and
`Rind.Exec.AesKw`'s `kwAE256`, `kwAD256`, `kwpAE256` and `kwpAD256`.
-/

namespace rind.cryptol

/-! ## Cryptol's primitives -/

/-- `join : [parts][w] -> [parts * w]`, to `n = parts * w` bits. -/
def join {w : Nat} (n : Nat) (xs : List (BitVec w)) : BitVec n :=
  BitVec.ofNat n (xs.foldl (fun a x => 2 ^ w * a + x.toNat) 0)

/-- ``split`{parts, each} : [parts * each] -> [parts][each]``. -/
def split {n : Nat} (parts each : Nat) (x : BitVec n) : List (BitVec each) :=
  (List.range parts).map fun i => x.extractLsb' (each * (parts - 1 - i)) each

/-- ``split`{parts, each}`` of a sequence, and `groupBy`. -/
def splitSeq {α : Type} (parts each : Nat) (xs : List α) : List (List α) :=
  (List.range parts).map fun i => (xs.drop (each * i)).take each

/-- `transpose` of `m` columns. -/
def transpose {α : Type} [Inhabited α] (m : Nat) (xss : List (List α)) : List (List α) :=
  (List.range m).map fun c => xss.map (·[c]!)

/-- `pmult`: the carryless product. -/
def pmult (x y : BitVec 8) : BitVec 15 :=
  (List.range 8).foldl (fun p i => if y.getLsbD i then p ^^^ x.setWidth 15 <<< i else p) 0

/-- `pmod`: the remainder of polynomial division by `y`, of degree 8. -/
def pmod (x : BitVec 15) (y : BitVec 9) : BitVec 8 :=
  ((List.range 7).foldl (fun r i =>
    if r.getLsbD (14 - i) then r ^^^ y.setWidth 15 <<< (6 - i) else r) x).setWidth 8

/-! ## `AES.cry` -/

/-- `Nk`, `AES256`. -/
def Nk : Nat := 8

/-- `Nr`. -/
def Nr : Nat := 6 + Nk

/-- `GF28`. -/
abbrev GF28 := BitVec 8

/-- `State`, four rows of four, and `RoundKey`. -/
abbrev State := List (List GF28)

/-- `gf28Add`: the last of its running sums. -/
def gf28Add (ps : List GF28) : GF28 := ps.foldl (fun s p => p ^^^ s) 0

/-- `irreducible`: `x^^8 + x^^4 + x^^3 + x + 1`. -/
def irreducible : BitVec 9 := 0b100011011

/-- `gf28Mult`. -/
def gf28Mult (x y : GF28) : GF28 := pmod (pmult x y) irreducible

/-- `gf28Pow`. -/
def gf28Pow (n : GF28) (i : BitVec 8) : GF28 :=
  let sq (x : GF28) := gf28Mult x x
  if _h : i = 0 then 1
  else if i.getLsbD 0 then gf28Mult n (sq (gf28Pow n (i >>> 1)))
  else sq (gf28Pow n (i >>> 1))
termination_by i.toNat
decreasing_by
  all_goals
    have : i.toNat ≠ 0 := fun h' => _h (BitVec.eq_of_toNat_eq h')
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

/-- `gf28Inverse`. -/
def gf28Inverse (x : GF28) : GF28 := gf28Pow x 254

/-- `gf28DotProduct`. -/
def gf28DotProduct (xs ys : List GF28) : GF28 := gf28Add (List.zipWith gf28Mult xs ys)

/-- `gf28VectorMult`. -/
def gf28VectorMult (v : List GF28) (ms : List (List GF28)) : List GF28 := ms.map (gf28DotProduct v)

/-- `gf28MatrixMult`, for four columns. -/
def gf28MatrixMult (xss yss : List (List GF28)) : List (List GF28) :=
  let yss' := transpose 4 yss
  xss.map fun xs => gf28VectorMult xs yss'

/-- `xformByte'`, the inverse affine transform. -/
def xformByte' (b : GF28) : GF28 := gf28Add [b.rotateRight 2, b.rotateRight 5, b.rotateRight 7, 0x05]

/-- `sbox`. -/
def sbox : List GF28 := [
  0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
  0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
  0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
  0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
  0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
  0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
  0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
  0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
  0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
  0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
  0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
  0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
  0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
  0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
  0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
  0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16]

/-- `SubByte'`. -/
def SubByte' (b : GF28) : GF28 := sbox[b.toNat]!

/-- `SubBytes`. -/
def SubBytes (state : State) : State := state.map (·.map SubByte')

/-- `InvSubByte`. -/
def InvSubByte (b : GF28) : GF28 := gf28Inverse (xformByte' b)

/-- `InvSubBytes`. -/
def InvSubBytes (state : State) : State := state.map (·.map InvSubByte)

/-- `ShiftRows`. -/
def ShiftRows (state : State) : State := List.zipWith (fun row i => row.rotateLeft i) state [0, 1, 2, 3]

/-- `InvShiftRows`. -/
def InvShiftRows (state : State) : State := List.zipWith (fun row i => row.rotateRight i) state [0, 1, 2, 3]

/-- `MixColumns`. -/
def MixColumns (state : State) : State :=
  gf28MatrixMult [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]] state

/-- `InvMixColumns`. -/
def InvMixColumns (state : State) : State :=
  gf28MatrixMult [[0x0e, 0x0b, 0x0d, 0x09], [0x09, 0x0e, 0x0b, 0x0d], [0x0d, 0x09, 0x0e, 0x0b],
    [0x0b, 0x0d, 0x09, 0x0e]] state

/-- `AddRoundKey`. -/
def AddRoundKey (rk s : State) : State := List.zipWith (List.zipWith (· ^^^ ·)) rk s

/-- `Rcon`. -/
def Rcon (i : BitVec 8) : List GF28 := [gf28Pow 0b10 (i - 1), 0, 0, 0]

/-- `SubWord`. -/
def SubWord (bs : List GF28) : List GF28 := bs.map SubByte'

/-- `RotWord`: `[a0, a1, a2, a3]` to `[a1, a2, a3, a0]`. -/
def RotWord (a : List GF28) : List GF28 := [a[1]!, a[2]!, a[3]!, a[0]!]

/-- `NextWord`. -/
def NextWord (i : BitVec 8) (prev old : List GF28) : List GF28 :=
  let mask :=
    if i % BitVec.ofNat 8 Nk = 0 then
      List.zipWith (· ^^^ ·) (SubWord (RotWord prev)) (Rcon (i / BitVec.ofNat 8 Nk))
    else if Nk > 6 ∧ i % BitVec.ofNat 8 Nk = 4 then SubWord prev
    else prev
  List.zipWith (· ^^^ ·) old mask

/-- The first `Nk + len` words of `keyWS`'s infinite sequence, each from the
ones before: word `i = Nk + j` from `prev`, element `j` of
``drop`{Nk-1} xs``, and `old`, element `j` of `xs`. -/
def keyWS (seed : List (List GF28)) (len : Nat) : List (List GF28) :=
  (List.range len).foldl (fun xs j =>
    xs ++ [NextWord (BitVec.ofNat 8 (Nk + j)) (xs.drop (Nk - 1))[j]! xs[j]!]) seed

/-- The first `Nr + 1` round keys of `ExpandKeyForever`, all that `ExpandKey`
reads. -/
def ExpandKeyForever (seed : List (List GF28)) : List State :=
  (splitSeq (Nr + 1) 4 (keyWS seed (4 * (Nr + 1) - Nk))).map (transpose 4)

/-- `ExpandKey`. -/
def ExpandKey (key : BitVec 256) : State × List State × State :=
  let seed := splitSeq Nk 4 (split 32 8 key)
  let keys := ExpandKeyForever seed
  (keys[0]!, (List.range' 1 (Nr - 1)).map (keys[·]!), keys[Nr]!)

/-- `AESRound`. -/
def AESRound (rk s : State) : State := AddRoundKey rk (MixColumns (ShiftRows (SubBytes s)))

/-- `AESFinalRound`. -/
def AESFinalRound (rk s : State) : State := AddRoundKey rk (ShiftRows (SubBytes s))

/-- `AESInvRound`. -/
def AESInvRound (rk s : State) : State := InvMixColumns (AddRoundKey rk (InvSubBytes (InvShiftRows s)))

/-- `AESFinalInvRound`. -/
def AESFinalInvRound (rk s : State) : State := AddRoundKey rk (InvSubBytes (InvShiftRows s))

/-- `msgToState`. -/
def msgToState (msg : BitVec 128) : State := transpose 4 (splitSeq 4 4 (split 16 8 msg))

/-- `stateToMsg`. -/
def stateToMsg (st : State) : BitVec 128 := join 128 (transpose 4 st).flatten

/-- `aesEncrypt`, with `aesEncryptWithKeySchedule`. -/
def aesEncrypt (pt : BitVec 128) (key : BitVec 256) : BitVec 128 :=
  let (kInit, ks, kFinal) := ExpandKey key
  let state0 := AddRoundKey kInit (msgToState pt)
  let last := ks.foldl (fun s rk => AESRound rk s) state0
  stateToMsg (AESFinalRound kFinal last)

/-- `aesDecrypt`. -/
def aesDecrypt (ct : BitVec 128) (key : BitVec 256) : BitVec 128 :=
  let (kFinal, ks, kInit) := ExpandKey key
  let state0 := AddRoundKey kInit (msgToState ct)
  let last := ks.reverse.foldl (fun s rk => AESInvRound rk s) state0
  stateToMsg (AESFinalInvRound kFinal last)

/-! ## `AESKeyWrap.cry`, RFC 3394 -/

/-- `DefaultIV`. -/
def DefaultIV : List (BitVec 8) := [0xa6, 0xa6, 0xa6, 0xa6, 0xa6, 0xa6, 0xa6, 0xa6]

/-- `wrapBlock`, for `n` semiblocks. ``take`{64}`` is the high half. -/
def wrapBlock (n : Nat) (key : BitVec 256) (s : BitVec 64 × List (BitVec 64)) (j i : BitVec 64) :
    BitVec 64 × List (BitVec 64) :=
  let (A, R) := s
  let B := aesEncrypt (A ++ R[(i - 1).toNat]!) key
  (B.extractLsb' 64 64 ^^^ (BitVec.ofNat 64 n * j + i), R.set (i - 1).toNat (B.extractLsb' 0 64))

/-- `unwrapBlock`, for `n` semiblocks. -/
def unwrapBlock (n : Nat) (key : BitVec 256) (s : BitVec 64 × List (BitVec 64)) (j i : BitVec 64) :
    BitVec 64 × List (BitVec 64) :=
  let (A, R) := s
  let B := aesDecrypt ((A ^^^ (BitVec.ofNat 64 n * j + i)) ++ R[(i - 1).toNat]!) key
  (B.extractLsb' 64 64, R.set (i - 1).toNat (B.extractLsb' 0 64))

/-- `wrapRound`: `i` from 1 to `n`. -/
def wrapRound (n : Nat) (key : BitVec 256) (s : BitVec 64 × List (BitVec 64)) (j : BitVec 64) :
    BitVec 64 × List (BitVec 64) :=
  ((List.range' 1 n).map (BitVec.ofNat 64)).foldl (fun s i => wrapBlock n key s j i) s

/-- `unwrapRound`: `i` from `n` to 1. -/
def unwrapRound (n : Nat) (key : BitVec 256) (s : BitVec 64 × List (BitVec 64)) (j : BitVec 64) :
    BitVec 64 × List (BitVec 64) :=
  ((List.range' 1 n).reverse.map (BitVec.ofNat 64)).foldl (fun s i => unwrapBlock n key s j i) s

/-- `aesWrapKey`. -/
def aesWrapKey (key : BitVec 256) (iv plaintext : List (BitVec 8)) : List (BitVec 8) :=
  let n := plaintext.length
  let A := join 64 iv
  let R := split (n / 8) 64 (join (8 * n) plaintext)
  let (A', R') := ([0, 1, 2, 3, 4, 5] : List (BitVec 64)).foldl (wrapRound (n / 8) key) (A, R)
  let C := [A'] ++ R'
  split (n + 8) 8 (join (8 * (n + 8)) C)

/-- `aesUnwrapKeyUnchecked`. -/
def aesUnwrapKeyUnchecked (key : BitVec 256) (ciphertext : List (BitVec 8)) :
    BitVec 64 × List (BitVec 64) :=
  let n := ciphertext.length
  let A := join 64 (ciphertext.take 8)
  let R := split ((n - 8) / 8) 64 (join (8 * (n - 8)) (ciphertext.drop 8))
  ([5, 4, 3, 2, 1, 0] : List (BitVec 64)).foldl (unwrapRound (n / 8 - 1) key) (A, R)

/-- `aesUnwrapKey`: whether the integrity check passed, and the plaintext, or
zeros if not. -/
def aesUnwrapKey (key : BitVec 256) (iv ciphertext : List (BitVec 8)) : Bool × List (BitVec 8) :=
  let n := ciphertext.length
  let (A', R') := aesUnwrapKeyUnchecked key ciphertext
  if join 64 iv = A' then (true, split (n - 8) 8 (join (8 * (n - 8)) R'))
  else (false, List.replicate (n - 8) 0)

/-! ## `AESKeyWrapPadded.cry`, RFC 5649 -/

/-- `AlternativeIV`. -/
def AlternativeIV : List (BitVec 8) := [0xa6, 0x59, 0x59, 0xa6]

/-- ``padPlaintext`{n, m}``, where `(n + m) % 8 == 0` and `m <= 7`. -/
def padPlaintext (m : Nat) (p : List (BitVec 8)) : List (BitVec 8) := p ++ List.replicate m 0

/-- ``aesWrapKeyPadded`{n, m}``. Its `drop`s and `zero`s fit each branch to
the other's type, as the Cryptol says. -/
def aesWrapKeyPadded (m : Nat) (key : BitVec 256) (iv plaintext : List (BitVec 8)) : List (BitVec 8) :=
  let n := plaintext.length
  let P := padPlaintext m plaintext
  let AIV := iv ++ split 4 8 (BitVec.ofNat 32 n)
  if n ≤ 8 then
    split 16 8 (aesEncrypt ((join (8 * (8 + (n + m))) (AIV ++ P)).setWidth 128) key) ++
      List.replicate (n + m + 8 - 16) 0
  else (aesWrapKey key AIV (P ++ List.replicate (max 16 (n + m) - (n + m)) 0)).drop
    (max 16 (n + m) + 8 - (n + m + 8))

/-- `aesUnwrapKeyPadded`: whether the integrity check passed, the plaintext's
size, and the plaintext with its padding, both zeros if not. -/
def aesUnwrapKeyPadded (key : BitVec 256) (iv ciphertext : List (BitVec 8)) :
    Bool × List (BitVec 8) × List (BitVec 8) :=
  let n := ciphertext.length
  let S :=
    if n = 16 then
      split 16 8 (aesDecrypt ((join (8 * n) ciphertext).setWidth 128) key) ++ List.replicate (n - 16) 0
    else
      let (A', R') := aesUnwrapKeyUnchecked key (ciphertext ++ List.replicate (max 24 n - n) 0)
      (split (max 24 n) 8 (join (8 * max 24 n) ([A'] ++ R'))).drop (max 24 n - n)
  let iv' := S.take 4
  let size := (S.drop 4).take 4
  let P := S.drop 8
  let valid := iv' == iv &&
    decide (BitVec.ofNat 32 n - 16 < join 32 size) &&
    decide (join 32 size ≤ BitVec.ofNat 32 n - 8) &&
    P.zipIdx.all fun (x, i) => decide (BitVec.ofNat 32 i < join 32 size) || x == 0
  if valid then (true, size, P) else (false, List.replicate 4 0, List.replicate (n - 8) 0)

/-! ## Known answers

FIPS 197's appendix C.3, then properties cryptol-specs states over these
definitions in `Block/Tests/TestAESKeyWrap.cry` and
`Block/Tests/TestAESKeyWrapPadded.cry`. -/
private def hex (s : String) : List (BitVec 8) :=
  let d (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let rec go : List Char → List (BitVec 8)
    | a :: b :: rest => BitVec.ofNat 8 (16 * d a + d b) :: go rest
    | _ => []
  go s.toList

#guard split 16 8 (aesEncrypt 0x00112233445566778899aabbccddeeff
  0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f) == hex "8ea2b7ca516745bfeafc49904b496089"
#guard aesDecrypt 0x8ea2b7ca516745bfeafc49904b496089
  0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f == 0x00112233445566778899aabbccddeeff

-- `testWrap256_256` and `testUnwrap256_256`.
#guard aesWrapKey 0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f DefaultIV
  (hex "00112233445566778899aabbccddeeff000102030405060708090a0b0c0d0e0f") ==
  hex "28c9f404c4b810f4cbccb35cfb87f8263f5786e2d80ed326cbc7f0e71a99f43bfb988b9b7a02dd21"
#guard aesUnwrapKey 0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f DefaultIV
  (hex "28c9f404c4b810f4cbccb35cfb87f8263f5786e2d80ed326cbc7f0e71a99f43bfb988b9b7a02dd21") ==
  (true, hex "00112233445566778899aabbccddeeff000102030405060708090a0b0c0d0e0f")
-- `Count4Unwrap`.
#guard aesUnwrapKey 0x08c936b25b567a0aa679c29f201bf8b190327df0c2563e39cee061f149f4d91b DefaultIV
  (hex "e227eb8ae9d239ccd8928adec39c28810ca9b3dc1f366444") == (false, List.replicate 16 0)

-- `TV_00K` and `TV_02K`, one block and more.
#guard aesWrapKeyPadded 7 0x95da2700ca6fd9a52554ee2a8df1386f5b94a1a60ed8a4aef60a8d61ab5f225a AlternativeIV
  (hex "d1") == hex "06ba7ae6f3248cfdcf267507fa001bc4"
#guard aesUnwrapKeyPadded 0x95da2700ca6fd9a52554ee2a8df1386f5b94a1a60ed8a4aef60a8d61ab5f225a AlternativeIV
  (hex "06ba7ae6f3248cfdcf267507fa001bc4") == (true, hex "00000001", hex "d100000000000000")
#guard aesWrapKeyPadded 7 0x70da43aac823c6dd37d1109f5b18feb4503c973288989745e2cc1cc21d9570c6 AlternativeIV
  (hex "edf17d966ed896aee3") == hex "d67b5b2ad15c645450e23b5e7b6d682f8ae20e716d470db7"
#guard aesUnwrapKeyPadded 0x70da43aac823c6dd37d1109f5b18feb4503c973288989745e2cc1cc21d9570c6 AlternativeIV
  (hex "d67b5b2ad15c645450e23b5e7b6d682f8ae20e716d470db7") ==
  (true, hex "00000009", hex "edf17d966ed896aee300000000000000")
-- `TV_INV_00KUnwrap'` and `TV_INV_02KUnwrap'`.
#guard aesUnwrapKeyPadded 0x20e4ff6a88ffa9a2818b81702793d8a016722c2fa1ff445f24b9db293cb12069 AlternativeIV
  (hex "deadbeef27b167f411b0b8e21b11d819") == (false, List.replicate 4 0, List.replicate 8 0)
#guard aesUnwrapKeyPadded 0x0e6d542f960c7e61ca190d7fd719fda157030a0a013164613a8c522b52ae685d AlternativeIV
  (hex "deadbeef2095abb3478ab167dbc0201d2f4dfc5f81bbe44e") == (false, List.replicate 4 0, List.replicate 16 0)

end rind.cryptol
