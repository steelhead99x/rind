module
public import Rind.X86_64.Funs
public import Rind.X86_64.ChaCha20.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64.chacha20

/-! `Rind.X86_64.VgChaCha20Poly1305` restates the contracts of
pyca/verified-garbage's AVX-512 IFMA seal and open wrappers.
`Rind.X86_64.ChaCha20Poly1305` proves `OnePass` from the four SSE4.1 and
AVX2 theorems in `Rind.X86_64.ChaCha20Poly1305Correct` through the
shared SysV rule in `one_pass_abi`.
When dispatch selects neither IFMA nor SSE4.1, the separate passes use the
translated glue and Graviola's scalar Poly1305.
`Rind.X86_64.ChaCha20Poly1305Separate` proves the glue from
`cipher_all_spec`, `cipher_short_spec`, and `Rind.X86_64.Poly1305Scalar`. -/

opaque low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal
  : Std.Usize → Result (Option low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305)

opaque low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_open
  : Std.Usize → Result (Option low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305)

opaque low.x86_64.chacha20poly1305.seal_ifma
  : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305 → Std.Array Std.U8 32#usize →
    Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 →
    Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

opaque low.x86_64.chacha20poly1305.open_ifma
  : low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305 → Std.Array Std.U8 32#usize →
    Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 → Std.Array Std.U8 16#usize →
    Result (Bool × (Slice Std.U8))

opaque low.x86_64.chacha20poly1305.one_pass
  : low.x86_64.cpu.HaveSse41 → Option low.x86_64.cpu.HaveAvx2 → Std.Array Std.U8 32#usize →
    Std.Array Std.U8 12#usize → Slice Std.U8 → Slice Std.U8 → Bool →
    Result ((Std.Array Std.U8 16#usize) × (Slice Std.U8))

/-! `cipher::ChaCha20`'s routines: pyca/verified-garbage's, behind one
wrapper each, whose contracts `Rind.X86_64.VgChaCha20` restates, and aws-lc's
SSSE3 routine, whose generated Lean binding `Rind.X86_64.ChaCha20Cipher`
uses. -/

/-- The bytes Rust leaves in a new state, which it does not say, so no proof can
read them. -/
opaque low.x86_64.chacha20.VgState.unspecified : low.x86_64.chacha20.VgState := Std.Array.repeat 768#usize 0#u8

/-- `VgState::uninit`, which only names the memory `init` writes.
`admin/prove` fails unless this quote is still its body:

```rust
    fn uninit() -> Self {
        Self(MaybeUninit::uninit())
    }

```
-/
def low.x86_64.chacha20.VgState.uninit : Result low.x86_64.chacha20.VgState := ok low.x86_64.chacha20.VgState.unspecified

opaque low.x86_64.chacha20.VgState.init
  : low.x86_64.chacha20.VgState → Std.Array Std.U32 8#usize → Std.Array Std.U32 4#usize →
    Result low.x86_64.chacha20.VgState

opaque low.x86_64.chacha20.VgState.apply_avx2
  : low.x86_64.chacha20.VgState → low.x86_64.cpu.HaveAvx2 → Slice Std.U8 →
    Result (Std.U32 × low.x86_64.chacha20.VgState × (Slice Std.U8))

opaque low.x86_64.chacha20.VgState.apply_avx512vl
  : low.x86_64.chacha20.VgState → low.x86_64.cpu.HaveAvx512Vl → Slice Std.U8 →
    Result (Std.U32 × low.x86_64.chacha20.VgState × (Slice Std.U8))

opaque low.x86_64.chacha20.cipher_ssse3_4x
  : low.x86_64.cpu.HaveSsse3 → Std.Array Std.U32 8#usize → Std.Array Std.U32 4#usize →
    Slice Std.U8 → Result (Slice Std.U8)

opaque low.x86_64.cpu.HaveSse41.check : Result (Option low.x86_64.cpu.HaveSse41)

/-! `aead::Sealer`'s Poly1305: pyca/verified-garbage's AVX-512 IFMA and AVX2
updates of whole blocks, behind one wrapper each, whose contracts
`Rind.X86_64.Generated.VgPoly1305` restates. -/

opaque low.x86_64.cpu.HaveIfmaForVgPoly1305.check : Result (Option low.x86_64.cpu.HaveIfmaForVgPoly1305)

opaque low.x86_64.poly1305.update_ifma
  : low.x86_64.cpu.HaveIfmaForVgPoly1305 → Std.Array Std.U64 3#usize → Std.Array Std.U64 2#usize →
    Std.U64 → Slice (Std.Array Std.U8 16#usize) → Result (Std.Array Std.U64 3#usize)

opaque low.x86_64.poly1305.update_avx2
  : low.x86_64.cpu.HaveAvx2 → Std.Array Std.U64 3#usize → Std.Array Std.U64 2#usize →
    Std.U64 → Slice (Std.Array Std.U8 16#usize) → Result (Std.Array Std.U64 3#usize)

end rind.x86_64.chacha20
