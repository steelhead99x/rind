module

public import VerifiedGarbage.Impl.X25519.X86_64.Adx
public import VerifiedGarbage.Impl.Ed25519.X86_64.ScalarBase
public import VerifiedGarbage.Impl.Ed25519.X86_64.VerifyWindow
public import VerifiedGarbage.Impl.Ed25519.X86_64.Recover
public import VerifiedGarbage.Impl.Ed25519.X86_64.PointEncode
import VerifiedGarbage.Proof.X25519.X86_64.Adx.Lit
public import VerifiedGarbage.Proof.X25519.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Impl.X25519.X86_64.Adx
meta import VerifiedGarbage.Impl.Ed25519.X86_64.ScalarBase
meta import VerifiedGarbage.Impl.Ed25519.X86_64.VerifyWindow
meta import VerifiedGarbage.Impl.Ed25519.X86_64.Recover
meta import VerifiedGarbage.Impl.Ed25519.X86_64.PointEncode
meta import VerifiedGarbage.Proof.X25519.X86_64.Adx.Lit
meta import VerifiedGarbage.Proof.X25519.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-! The point arithmetic and the inversions, for each field arithmetic, as literals
(`materialize_value`, `materialize_code`), which the literals of the code
that contains them read rather than build each field multiplication again. -/

@[expose] public section

namespace VG.Proof.Ed25519.X86_64

open VG VG.X86_64 VG.Impl.Ed25519.X86_64

materialize_value pointAddLit := pointAdd Impl.X25519.X86_64.baseline
materialize_value pointAddAdxLit := pointAdd Impl.X25519.X86_64.adx
materialize_value pointDoubleLit := pointDouble Impl.X25519.X86_64.baseline
materialize_value pointDoubleAdxLit := pointDouble Impl.X25519.X86_64.adx
materialize_value pointAddCachedLit := pointAddCached Impl.X25519.X86_64.baseline
materialize_value pointAddCachedAdxLit := pointAddCached Impl.X25519.X86_64.adx
materialize_code invertLit := Impl.X25519.X86_64.invertDS Impl.X25519.X86_64.baseline
materialize_code invertAdxLit := Impl.X25519.X86_64.invertDS Impl.X25519.X86_64.adx
materialize_code rootPower2Lit := rootPower2 Impl.X25519.X86_64.baseline
materialize_code rootPower2AdxLit := rootPower2 Impl.X25519.X86_64.adx
materialize_code double4Lit := double4 Impl.X25519.X86_64.baseline
materialize_code double4AdxLit := double4 Impl.X25519.X86_64.adx

end VG.Proof.Ed25519.X86_64

/-! Checked literals for the pieces of the relational constant-time proof. -/

namespace VG.Proof.Ed25519.X86_64

open VG VG.X86_64 VG.Impl.Ed25519.X86_64

materialize_code pointEncodeLit := (pointEncode Impl.X25519.X86_64.baseline : Prog isa)
materialize_code pointEncodeAdxLit := (pointEncode Impl.X25519.X86_64.adx : Prog isa)
materialize_code scalarBasePrepareLit := (scalarBasePrepare Impl.X25519.X86_64.baseline : Prog isa)
materialize_code scalarBasePrepareAdxLit := (scalarBasePrepare Impl.X25519.X86_64.adx : Prog isa)
materialize_code baseInit := (.block (scalarBaseInit Impl.X25519.X86_64.baseline) : Prog isa)
materialize_code baseInitAdx := (.block (scalarBaseInit Impl.X25519.X86_64.adx) : Prog isa)
materialize_code identityInit := (.block (constPoint Impl.X25519.X86_64.baseline Spec.Ed25519.identity) : Prog isa)
materialize_code identityInitAdx := (.block (constPoint Impl.X25519.X86_64.adx Spec.Ed25519.identity) : Prog isa)

end VG.Proof.Ed25519.X86_64
