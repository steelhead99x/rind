module
public import Rind.Portable.MlKemCoding
public import Rind.MlKemPacking
@[expose] public section
open Aeneas Aeneas.Std Spec.MLKEM rind.spec rind.spec.s2n

/-! The portable arithmetic shares these definitions with the x86_64
fallback. It needs no assembly contracts. -/

namespace rind.portable.MlKemRoutines

/-- The first 256 little-endian 12-bit candidates below q. -/
def rejOut (bytes : List U8) : List ℕ :=
  ((wordsOfNum 12 (2 * bytes.length / 3) (leNat bytes)).filter (· < 3329)).take 256

theorem add_get (f g : Polynomial) (p : ℕ) (hp : p < 256) : (f + g)[p]! = f[p]! + g[p]! := by
  rw [getElem!_pos (f + g) p hp, getElem!_pos f p hp, getElem!_pos g p hp]
  show (Vector.zipWith (· + ·) f g)[p] = _
  simp

end rind.portable.MlKemRoutines
