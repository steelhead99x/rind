module
public import Rind.S2nSha256
@[expose] public section
namespace rind.x86_64.shaext

/-! ## HOL Light's terms

Transliterated from `sha256_finish_shaext.ml`: `word_bytereverse` is `bytereverse`,
`word_subword x (i,32)` is `x.extractLsb' i 32`, `EL j t` is `t[j]!`, and `word 0` is `0`. -/

/-- `word_bytereverse` on a 32-bit word. -/
def bytereverse (w : BitVec 32) : BitVec 32 :=
  w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8

/-- `sha256_shaext_lane`: a lane held as two little-endian registers, as its four words. -/
def shaextLane (x y : BitVec 64) : List (BitVec 32) :=
  [bytereverse (x.extractLsb' 0 32), bytereverse (x.extractLsb' 32 32),
   bytereverse (y.extractLsb' 0 32), bytereverse (y.extractLsb' 32 32)]

/-- `sha256_shaext_padded`: `r` of `t`'s lanes, at most three, the lane `x` and `y` hold,
zeros, and `l` as the last lane's top word unless that lane is `x` and `y`. -/
def shaextPadded (r : Nat) (t : List (BitVec 32)) (x y l : BitVec 64) : List (BitVec 32) :=
  if r = 0 then
    shaextLane x y ++ (shaextLane 0 0 ++ (shaextLane 0 0 ++ shaextLane 0 l))
  else if r = 1 then
    [t[0]!, t[1]!, t[2]!, t[3]!] ++ (shaextLane x y ++ (shaextLane 0 0 ++ shaextLane 0 l))
  else if r = 2 then
    [t[0]!, t[1]!, t[2]!, t[3]!, t[4]!, t[5]!, t[6]!, t[7]!] ++ (shaextLane x y ++ shaextLane 0 l)
  else
    [t[0]!, t[1]!, t[2]!, t[3]!, t[4]!, t[5]!, t[6]!, t[7]!, t[8]!, t[9]!, t[10]!, t[11]!] ++
      shaextLane x y

/-- `sha256_shaext_finish_blocks`: the message's `n` blocks, the padded one, and, when `r` is
4, one of zeros and the length. -/
def shaextFinishBlocks (m : Nat → List (BitVec 32)) (n r : Nat) (x y l : BitVec 64) (i : Nat) :
    List (BitVec 32) :=
  if i < n then m i else if i = n then shaextPadded r (m n) x y l else shaextPadded 0 (m n) 0 0 l

end rind.x86_64.shaext
