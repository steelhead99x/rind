module
public import Rind.Aarch64.Funs
public import Rind.Aarch64.ChaCha20.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.aarch64.chacha20

/-! ChaCha20-Poly1305's one pass: pyca/verified-garbage's SVE2 and NEON
routines, behind one wrapper each, whose contracts
`Rind.Aarch64.VgChaCha20Poly1305` restates, and rind's copy of aws-lc's NEON
routines, whose Lean proofs `Rind.Aarch64.ChaCha20Poly1305` restates. -/

opaque low.aarch64.cpu.HaveSve2.check : Result (Option low.aarch64.cpu.HaveSve2)

opaque low.aarch64.chacha20poly1305.seal_sve2
  : low.aarch64.cpu.HaveSve2 → Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize →
    Slice Std.U8 → Slice Std.U8 → Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

opaque low.aarch64.chacha20poly1305.open_sve2
  : low.aarch64.cpu.HaveSve2 → Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize →
    Slice Std.U8 → Slice Std.U8 → Std.Array Std.U8 16#usize → Result (Bool × (Slice Std.U8))

opaque low.aarch64.chacha20poly1305.seal_neon
  : Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

opaque low.aarch64.chacha20poly1305.open_neon
  : Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Std.Array Std.U8 16#usize → Result (Bool × (Slice Std.U8))

opaque low.aarch64.chacha20poly1305.seal_aws_lc
  : Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

opaque low.aarch64.chacha20poly1305.open_aws_lc
  : Std.Array Std.U8 32#usize → Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

/-! `cipher::ChaCha20`'s pyca/verified-garbage routines, behind one wrapper
each, whose contracts `Rind.Aarch64.VgChaCha20` restates. -/

/-- The bytes Rust leaves in a new state, which it does not say, so no proof can
read them. -/
opaque low.aarch64.chacha20.VgState.unspecified : low.aarch64.chacha20.VgState := Std.Array.repeat 768#usize 0#u8

/-- `VgState::uninit`, which only names the memory `init` writes.
`admin/prove` fails unless this quote is still its body:

```rust
    fn uninit() -> Self {
        Self(MaybeUninit::uninit())
    }

```
-/
def low.aarch64.chacha20.VgState.uninit : Result low.aarch64.chacha20.VgState := ok low.aarch64.chacha20.VgState.unspecified

opaque low.aarch64.chacha20.VgState.init
  : low.aarch64.chacha20.VgState → Std.Array Std.U32 8#usize → Std.Array Std.U32 4#usize →
    Result low.aarch64.chacha20.VgState

opaque low.aarch64.chacha20.VgState.apply_neon
  : low.aarch64.chacha20.VgState → Slice Std.U8 →
    Result (Std.U32 × low.aarch64.chacha20.VgState × (Slice Std.U8))

opaque low.aarch64.chacha20.VgState.apply_sve2
  : low.aarch64.chacha20.VgState → low.aarch64.cpu.HaveSve2 → Slice Std.U8 →
    Result (Std.U32 × low.aarch64.chacha20.VgState × (Slice Std.U8))

end rind.aarch64.chacha20
