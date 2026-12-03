module
public import Aeneas
public import Rind.Aarch64.Types
public import Rind.Aarch64.Neon
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
# rind's NEON ChaCha20's transmutes, modelled by hand

`low::aarch64::chacha20::core_x4` builds a vector from a word array, takes
its rotate-by-8 table as a byte array, and XORs a vector into 16 bytes of the
output through `u128`, each by `mem::transmute`, which Aeneas cannot
translate, so the translation leaves these three opaque and this file models
them. A `u128`, a word array, and the vector transmuted to or from it are the
same 128 bits, lane 0 least significant, as all are little endian on aarch64.
`admin/prove` fails unless these quotes are still that Rust, so a change to
it is a change to this model:

```rust
const ROTATE_LEFT_8: uint8x16_t =
    // SAFETY: the memory layout of [u8; 16] is compatible with uint8x16_t.
    unsafe {
        mem::transmute::<[u8; 16], uint8x16_t>([
            3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14,
        ])
    };

    fn xor(value: uint32x4_t, dst: &mut [u8]) {
        // SAFETY: the memory layout of `uint32x4_t` is compatible with `u128`.
        let value128: u128 = unsafe { mem::transmute(value) };
        let current = u128::from_le_bytes(dst.try_into().unwrap());
        let result = value128 ^ current;
        dst.copy_from_slice(&result.to_le_bytes());
    }

const fn u32_slice_to_uint32x4_t(value: &[u32; 4]) -> uint32x4_t {
    // SAFETY: the memory layout of [u32; 4] is compatible with uint32x4_t.
    unsafe { mem::transmute(*value) }
}

```
-/

namespace rind.aarch64

open rind.simd rind.vale

/-- `ROTATE_LEFT_8`: `TBL`'s indices 3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10,
15, 12, 13, 14, byte lane 0 lowest. -/
def low.aarch64.chacha20.ROTATE_LEFT_8 : Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok 0x0e0d0c0f_0a09080b_06050407_02010003#128

/-- `u32_slice_to_uint32x4_t`: the words, the first in lane 0. -/
def low.aarch64.chacha20.u32_slice_to_uint32x4_t (value : Std.Array Std.U32 4#usize) :
    Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (ofLanes32 fun i => value.val[i]!.bv)

/-- `xor`: 16 bytes XORed with the vector's, byte lane 0 first; it panics
on any other length, as `try_into().unwrap()` does. -/
def low.aarch64.chacha20.core_x4.xor (value : core.core_arch.arm_shared.neon.uint32x4_t)
    (dst : Slice Std.U8) : Result (Slice Std.U8) :=
  if dst.length = 16 then
    ok (Slice.from (storeBytes (value ^^^ loadBytes dst.val)).val (by simp; scalar_tac))
  else fail .panic

end rind.aarch64
