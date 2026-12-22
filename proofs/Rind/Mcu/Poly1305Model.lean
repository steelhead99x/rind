module
public import Rind.Core
public import Rind.Hide
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
# Xtensa's word load and optimization barrier

Aeneas has no address for a slice and cannot read inline assembly.
`admin/prove` compares this quote to the Rust; `Rind.Hide` models the barrier.

```rust
pub(super) fn aligned(bytes: &[u8]) -> Option<&[u32]> {
    let ptr = bytes.as_ptr();
    if (ptr.addr() | bytes.len()) & 3 != 0 {
        return None;
    }
    // SAFETY: `ptr` is aligned for `u32` and points at `bytes.len()`
    // initialized bytes, which are `bytes.len() / 4` words, and every bit
    // pattern is a `u32`. The words borrow `bytes`.
    Some(unsafe { core::slice::from_raw_parts(ptr.cast::<u32>(), bytes.len() / 4) })
}

```
-/

namespace rind.mcu

/-- The empty assembly passes its input register through unchanged. -/
abbrev low.generic.hide.hide := rind.hide

/-- The unknown alignment of this borrow. Either result is allowed. -/
opaque poly.addressAligned : Slice Std.U8 → Bool

/-- Xtensa is little-endian. A successful cast reads one word per four bytes. -/
def low.generic.poly1305_32.words.aligned (s : Slice Std.U8) : Result (Option (Slice Std.U32)) := do
  if poly.addressAligned s && s.length % 4 == 0 then
    let (words, _) ← core.slice.Slice.as_chunks 4#usize s
    ok (some (Slice.from (words.val.map core.num.U32.from_le_bytes)
      (by rw [List.length_map]; exact words.property)))
  else ok none

end rind.mcu
