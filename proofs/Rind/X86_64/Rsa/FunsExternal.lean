module
public import Rind.X86_64.Rsa.AssemblyExternal
@[expose] public section

/-! The functions the x86_64 RSA translation leaves opaque, which it reaches
as the target's translation, `Rind.X86_64.FunsExternal`, and
`Rind.X86_64.Rsa.AssemblyExternal` define them, in the namespace above its
own: hashes, random sources, constant-time compare and wipes, DER decoding,
and the Montgomery and assembly routines. -/

open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64.rsa

/- The encoder's Type instances carry Debug, which encoding never calls. -/
opaque high.asn1.Integer.Insts.CoreFmtDebug.fmt :
  high.asn1.Integer → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

opaque high.asn1.pkix.RSAPublicKey.Insts.CoreFmtDebug.fmt :
  high.asn1.pkix.RSAPublicKey → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- `is_prime`, Miller-Rabin over the witness source. No theorem assumes
anything of it: `RsaGenerate`'s say what holds of a returned key whichever
candidates it accepts. -/
opaque mid.rsa_priv.generate.is_prime {T0 : Type} (inst : mid.rng.RandomSource T0) :
  low.posint.PosInt 64#usize → mid.rsa_key_size.RsaKeySize → T0 →
    Result ((core.result.Result Bool error.Error) × T0)

/- The page offset is unknown. Both choices permute three identical zero
buffers. The mask bounds the addition by 4415, so the test always returns.

```rust
fn storage_crosses_page(storage: &Storage) -> bool {
    (&raw const *storage as usize & 4095) + 320 > 4095
}

```
-/
opaque low.x86_64.rsaz.crossesPage : Bool

def low.x86_64.rsaz.storage_crosses_page (_ : low.x86_64.rsaz.Storage) : Result Bool :=
  ok low.x86_64.rsaz.crossesPage

end rind.x86_64.rsa
