module
public import Rind.Exec.Ed25519
public import Rind.Exec.Nist
@[expose] public section

namespace rind.spec

/-- RFC 7748 §5's projective ladder. Only the last step needs an inverse.
`Rind.SpecTest.Montgomery` relates it to the field ladder. -/
def ladderC {F : Type} [Add F] [Sub F] [Mul F] (a24 u : F) (k : Nat) :
    Nat → F → F → F → F → Bool → F × F
  | 0, x, z, x', z', swap => if swap then (x', z') else (x, z)
  | t + 1, x, z, x', z', swap =>
    let bit := k.testBit t
    let (x, z, x', z') := if swap ^^ bit then (x', z', x, z) else (x, z, x', z')
    let a := x + z
    let aa := a * a
    let b := x - z
    let bb := b * b
    let e := aa - bb
    let da := (x' - z') * a
    let cb := (x' + z') * b
    ladderC a24 u k t (aa * bb) (e * (aa + a24 * e))
      ((da + cb) * (da + cb)) (u * ((da - cb) * (da - cb))) bit

def rfcx25519C (k u : Nat) : Nat :=
  letI : NeZero p25519 := ⟨by decide⟩
  let u : Fin p25519 := Fin.ofNat _ (u % 2 ^ 255)
  let r := ladderC 121665 u (2 ^ 254 + 8 * (k % 2 ^ 254 / 8)) 255 1 0 u 1 false
  nist.mulInv p25519 r.1.val r.2.val

end rind.spec
