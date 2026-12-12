module
public import Rind.MlKemPacking
@[expose] public section
open Aeneas Aeneas.Std rind.spec rind.spec.s2n

namespace rind.x86_64.MlKemRoutines

/-- The coefficients rejection sampling keeps from `bytes`: the first 256 of
its 12-bit words, least significant first, that are below `q`. -/
def rejOut (bytes : List U8) : List ℕ :=
  ((wordsOfNum 12 (2 * bytes.length / 3) (leNat bytes)).filter (· < 3329)).take 256

end rind.x86_64.MlKemRoutines

namespace rind.x86_64.MlDsaRoutines

/-- The coefficients `REJ_SAMPLE` keeps from `bytes`: the first 256 of its
24-bit words, least significant first, each reduced modulo `2 ^ 23`, that are
below `q`. -/
def rejOut (bytes : List U8) : List ℕ :=
  (((wordsOfNum 24 (bytes.length / 3) (rind.spec.leNat bytes)).map (· % 2 ^ 23)).filter
    (· < 8380417)).take 256

/-- The nibbles of `bytes`, least significant first. -/
def nibbles (bytes : List U8) : List ℕ := wordsOfNum 4 (2 * bytes.length) (rind.spec.leNat bytes)

/-- `REJ_SAMPLE_ETA2`'s first 256: the nibbles below 15, each `x` as `2 - x mod 5`. -/
def rejEta2Out (bytes : List U8) : List ℤ :=
  (((nibbles bytes).filter (· < 15)).map fun x => 2 - ((x % 5 : ℕ) : ℤ)).take 256

/-- `REJ_SAMPLE_ETA4`'s first 256: the nibbles below 9, each `x` as `4 - x`. -/
def rejEta4Out (bytes : List U8) : List ℤ :=
  (((nibbles bytes).filter (· < 9)).map fun x => 4 - (x : ℤ)).take 256

end rind.x86_64.MlDsaRoutines
