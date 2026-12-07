module
public import Rind.S2nSha512
@[expose] public section

/-!
# s2n-bignum's SHA-512, with its schedule computed once

`msgSchedule` computes word `t` of the schedule from the four before it by
recursion, with no word kept, so each word costs exponentially many calls
in `t`: an s2n SHA-512 vector took 7 s where `Rind.Sha2`'s took 20 ms.
`compressRoundsC` reads `Rind.Sha2`'s schedule list instead, which
`schedule_getElem` proves holds `msgSchedule`'s words, and keeps s2n's
`round`, `constants`, and `block` unchanged. `hashBlocksC_eq` proves the twin is
s2n's `hashBlocks` on the blocks the spec tests (`Rind.SpecTest.Server`) pass.
-/

open Aeneas Aeneas.Std

namespace rind.spec.s2n.sha512

/-- `compressRounds`, reading word `n` of the schedule `W`. -/
def compressRoundsC (W hsh : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => hsh
  | n + 1 => round (compressRoundsC W hsh n) constants[n]! W[n]!

/-- `block`, over `compressRoundsC` and `Rind.Sha2`'s schedule. -/
def blockC (m hsh : List (BitVec 64)) : List (BitVec 64) :=
  let res := compressRoundsC (fips512.schedule m) hsh 80
  [res[0]! + hsh[0]!, res[1]! + hsh[1]!, res[2]! + hsh[2]!, res[3]! + hsh[3]!,
   res[4]! + hsh[4]!, res[5]! + hsh[5]!, res[6]! + hsh[6]!, res[7]! + hsh[7]!]

/-- `hashBlocks`, over `blockC`. -/
def hashBlocksC (m : Nat → List (BitVec 64)) (hsh : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => hsh
  | n + 1 => blockC (m n) (hashBlocksC m hsh n)

theorem compressRoundsC_eq (m hsh : List (BitVec 64)) (hm : m.length = 16) (n : Nat) (hn : n ≤ 80) :
    compressRoundsC (fips512.schedule m) hsh n = compressRounds m hsh n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [compressRoundsC, compressRounds, ih (by omega), schedule_getElem m hm (by omega)]

theorem blockC_eq (m hsh : List (BitVec 64)) (hm : m.length = 16) : blockC m hsh = block m hsh := by
  rw [blockC, block, compressRoundsC_eq m hsh hm 80 le_rfl]

/-- The twin is s2n's hash of blocks of 16 words, such as those of the spec
tests, each the big-endian words of 128 bytes. -/
theorem hashBlocksC_eq (m : Nat → List (BitVec 64)) (hm : ∀ i, (m i).length = 16)
    (hsh : List (BitVec 64)) (n : Nat) : hashBlocksC m hsh n = hashBlocks m hsh n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hashBlocksC, hashBlocks, ih, blockC_eq _ _ (hm n)]

theorem hashBlocksC_bytes_eq (bytes : List U8) (hsh : List (BitVec 64)) (n : Nat) :
    hashBlocksC (fun i => (blockWords ((bytes.drop (128 * i)).take 128)).map (·.bv)) hsh n =
      hashBlocks (fun i => (blockWords ((bytes.drop (128 * i)).take 128)).map (·.bv)) hsh n :=
  hashBlocksC_eq _ (fun _ => by simp [length_blockWords]) hsh n

end rind.spec.s2n.sha512
