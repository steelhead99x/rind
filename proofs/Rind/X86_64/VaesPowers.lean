module
public import Rind.GhashSpec
@[expose] public section

open rind.simd rind.vale

/-! The powers as each BoringSSL initializer computes them. -/

namespace rind.x86_64.gcm_init_avx2

/-- The routine's powers of the key `h`: H^1, `h` times `x`; H^2, its square; and from H^3 each the one two below
times H^2. -/
def pw (h : BitVec 128) : Nat → BitVec 128
  | 0 => 0
  | 1 => skBV h
  | 2 => mulModel (skBV h) (skBV h)
  | n + 3 => mulModel (pw h (n + 1)) (mulModel (skBV h) (skBV h))

/-- The block whose halves XORed the table's word `j` past its 128 bytes of powers holds: BoringSSL's order for
its 256-bit Karatsuba multiplies. -/
def karaBlock : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 7

/-- A Karatsuba word pair: `x`'s halves XORed, then `y`'s. -/
def kv (x y : BitVec 128) : BitVec 128 := (lo y ++ lo x) ^^^ (hi y ++ hi x)

end rind.x86_64.gcm_init_avx2

namespace rind.x86_64.gcm_init_avx512

/-- H^1, the key times `x`. -/
def p1 (h : BitVec 128) : BitVec 128 := skBV h

/-- H^2, H^1 squared. -/
def p2 (h : BitVec 128) : BitVec 128 := mulModel (p1 h) (p1 h)

/-- H^4, H^2 squared. -/
def p4 (h : BitVec 128) : BitVec 128 := mulModel (p2 h) (p2 h)

/-- The routine's powers of the key `h`: H^1 and H^2; H^3 and H^4, H^1 and H^2 times H^2; and from H^5 each the one
four below times H^4. -/
def pz (h : BitVec 128) : Nat → BitVec 128
  | 0 => 0
  | 1 => p1 h
  | 2 => p2 h
  | 3 => mulModel (p1 h) (p2 h)
  | 4 => p4 h
  | n + 5 => mulModel (pz h (n + 1)) (p4 h)

end rind.x86_64.gcm_init_avx512
