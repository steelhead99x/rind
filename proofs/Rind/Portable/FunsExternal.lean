module
public import Aeneas
public import Curve25519Dalek.Funs
public import Rind.Hide
public import Rind.Portable.DerLink
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The functions the portable translation leaves opaque. No proof assumes anything
about them beyond what each theorem takes as a hypothesis.

The value barriers below, `low::ct::opaque`'s, are identities written by hand,
not translated. `admin/prove` fails unless these quotes are still their Rust: the
empty assembly on a 32-bit and a 64-bit word, the two halves a 32-bit target
hides, and the `black_box` where rind has no assembly.

```rust
        fn opaque_u32(mut v: u32) -> u32 {
            // SAFETY: the assembly is empty, so it reads, writes, and
            // clobbers nothing but returns `v` in the register it took it in.
            unsafe {
                core::arch::asm!("/* {0} */", inout(reg) v, options(pure, nomem, nostack, preserves_flags));
            }
            v
        }

        fn opaque_u64(mut v: u64) -> u64 {
            // SAFETY: as in `opaque_u32`.
            unsafe {
                core::arch::asm!("/* {0} */", inout(reg) v, options(pure, nomem, nostack, preserves_flags));
            }
            v
        }

        fn opaque_u64(v: u64) -> u64 {
            (u64::from(opaque_u32((v >> 32) as u32)) << 32) | u64::from(opaque_u32(v as u32))
        }

        fn opaque_u32(v: u32) -> u32 {
            core::hint::black_box(v)
        }

```
-/

namespace rind.portable

/-- `low::ct::opaque_u64`, the value barrier `low::ct::opaque` runs: an empty
inline assembly block, or `core::hint::black_box` where rind has none, that
hides its operand from the compiler and returns it unchanged, so the identity
here. -/
def low.ct.opaque_u64 (x : Std.U64) : Result Std.U64 :=
  ok x

/-- `low::ct::opaque_u32`, `opaque_u64`'s barrier on a 32-bit word, which the
ML-KEM reduction's sign mask and the byte compare run: the identity. -/
def low.ct.opaque_u32 (x : Std.U32) : Result Std.U32 :=
  ok x

/-! The entry guard, which reads no input. The values here only let
`Rind.SpecTest.PortableCheck` run the models; no proof can see an `opaque`'s. -/

opaque low.entry.Entry.new_secret : Result low.entry.Entry := ok {}

/-- Whether an entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_held : Result Unit := ok ()

/-- Whether a secret entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_secret_held : Result Unit := ok ()

opaque low.entry.Entry.new_public : Result low.entry.Entry := ok {}

/-- The ML-DSA entry guard takes no input. -/
opaque low.mcdt.Mcdt.enter : Result low.mcdt.Mcdt

/-- `low::generic::hide::hide`, the barrier MD5's steps run, which
`Rind.Hide` models. -/
abbrev low.generic.hide.hide := rind.hide

/-- `ZeroableRef::new`: its value, as `low.generic.zeroise.ZeroableRef` models
it. -/
def low.generic.zeroise.ZeroableRef.new {T : Type} (value : T) :
    Result (low.generic.zeroise.ZeroableRef T) :=
  ok value

/-! The NIST curves share the agreement enum but lie outside the X25519 proof. -/

opaque high.curve.P256.Insts.RindHighAgreementAgreePrivateKey :
    high.agreement.Agree high.curve.P256 mid.p256.PrivateKey := by
  constructor <;> exact default

opaque high.curve.P384.Insts.RindHighAgreementAgreePrivateKey :
    high.agreement.Agree high.curve.P384 mid.p384.PrivateKey := by
  constructor <;> exact default

opaque high.curve.P521.Insts.RindHighAgreementAgreePrivateKey :
    high.agreement.Agree high.curve.P521 mid.p521.PrivateKey := by
  constructor <;> exact default

opaque high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.x25519.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_scalar
  : mid.x25519.PrivateKey → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

noncomputable def curve25519_dalek.montgomery.MontgomeryPoint.mul_clamped :=
  Curve25519Dalek.montgomery.MontgomeryPoint.mul_clamped

noncomputable def curve25519_dalek.montgomery.MontgomeryPoint.mul_base_clamped :=
  Curve25519Dalek.montgomery.MontgomeryPoint.mul_base_clamped

end rind.portable
