module
public import Rind.X86_64.AesKey
@[expose] public section
open Aeneas Aeneas.Std rind.vale rind.simd
namespace rind.x86_64

/-! ## HOL Light's specs, over Lean's models of the instructions -/

/-- HOL Light's `aes_hw_encrypt`: the block XORed with the first round key,
`AESENC` with each round key but the first and last, then `AESENCLAST` with
the last. `evalRound` is `_mm_aesenc_si128` (`aesenc_eq`), and
`shiftRows (subBytes s) ^^^ k` is `_mm_aesenclast_si128` (`aesenclast_eq`). -/
def aesHwEncrypt (ks : List Quad32) (b : Quad32) : Quad32 :=
  shiftRows (subBytes (ks.tail.dropLast.foldl evalRound (b ^^^ ks.head!))) ^^^ ks.getLast!

/-- HOL Light's `aes_hw_decrypt`: the same with `AESDEC` and `AESDECLAST`.
`eqInvRound` is `_mm_aesdec_si128` (`aesdec_eq`), and
`invShiftRows (invSubBytes s) ^^^ k` is `_mm_aesdeclast_si128`
(`invSubBytes_invShiftRows`). -/
def aesHwDecrypt (ks : List Quad32) (b : Quad32) : Quad32 :=
  invShiftRows (invSubBytes (ks.tail.dropLast.foldl eqInvRound (b ^^^ ks.head!))) ^^^ ks.getLast!

/-- HOL Light's `word_bytereverse` on a 32-bit word. -/
def bswap32 (w : BitVec 32) : BitVec 32 :=
  w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8

/-- HOL Light's `aes_ctr32_block`: the counter block `i` after `iv`, whose top
32 bits, bytes 12 to 15 read big-endian, add `i` modulo `2^32`. -/
def aesCtr32Block (iv : Quad32) (i : Nat) : Quad32 :=
  bswap32 (bswap32 (iv.extractLsb' 96 32) + BitVec.ofNat 32 i) ++ iv.extractLsb' 0 96

/-- An `AES_KEY`'s round keys and round count, as the HOL Light theorems
require them: `r + 2` round keys, `r` being 9, 11, or 13. -/
def HwSchedule (ks : List Quad32) (r : Nat) : Prop :=
  ks.length = r + 2 ∧ (r = 9 ∨ r = 11 ∨ r = 13)

/-- An AES-NI encryption key's `rounds`, its `AES_KEY`'s round count. -/
def hwRounds : low.x86_64.aes.HwKey → Nat
  | .Aes128 k => k.rounds.val
  | .Aes192 k => k.rounds.val
  | .Aes256 k => k.rounds.val

/-- The round keys an AES-NI decryption key holds, as its `AES_KEY` holds them. -/
def hwDecRoundKeys : low.x86_64.aes.HwDecKey → List Quad32
  | .Aes128 k => k.round_keys.val
  | .Aes192 k => k.round_keys.val
  | .Aes256 k => k.round_keys.val

/-- An AES-NI decryption key's `rounds`, its `AES_KEY`'s round count. -/
def hwDecRounds : low.x86_64.aes.HwDecKey → Nat
  | .Aes128 k => k.rounds.val
  | .Aes192 k => k.rounds.val
  | .Aes256 k => k.rounds.val

end rind.x86_64
