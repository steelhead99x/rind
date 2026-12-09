module
public import Rind.Ed25519
public import Rind.SpecTest.Nist
@[expose] public section

/-!
# Executable Ed25519 group operations

`edPow` transliterates HOL Light's `group_pow`, which adds its point once per
unit of the exponent. The Ed25519 spec tests use these executable versions
of `edwards_add` and `group_pow` to exercise hashing and encodings.

-/

namespace rind.spec.upstream

/-- `edwards_add` on `edwards25519_group`: `group_mul`. -/
def edMul (P Q : EdPoint) : EdPoint :=
  let p := p25519
  let x1 := P.1.toNat % p; let y1 := P.2.toNat % p
  let x2 := Q.1.toNat % p; let y2 := Q.2.toNat % p
  let t := d25519 * x1 % p * x2 % p * y1 % p * y2 % p
  let x3 := (x1 * y2 + y1 * x2) % p * nist.invC p ((1 + t) % p) % p
  let y3 := (y1 * y2 + x1 * x2) % p * nist.invC p ((1 + p - t) % p) % p
  ((x3 : Int), (y3 : Int))

/-- `group_pow` on `edwards25519_group`, by doubling and adding. -/
def edPow (P : EdPoint) (n : Nat) : EdPoint :=
  if n = 0 then (0, 1)
  else
    let h := edPow P (n / 2)
    let d := edMul h h
    if n % 2 = 0 then d else edMul P d
termination_by n
decreasing_by omega

end rind.spec.upstream
