module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# The optimiser barrier `low::generic::hide`

Aeneas cannot read inline assembly, so the translations leave `hide` opaque
and each target's `FunsExternal` takes this model of it, which quotes its Rust,
as `admin/prove` checks against the source: the assembly is empty, so it
returns its input, as `black_box` does on WebAssembly and under Miri.

```rust
pub(crate) fn hide(mut v: u32) -> u32 {
    // SAFETY: the assembly is empty, so it reads, writes, and clobbers
    // nothing but returns `v` in the register it took it in.
    unsafe {
        core::arch::asm!("/* {0} */", inout(reg) v, options(pure, nomem, nostack, preserves_flags));
    }
    v
}

pub(crate) fn hide(v: u32) -> u32 {
    core::hint::black_box(v)
}

```
-/

namespace rind

/-- `low::generic::hide::hide`: its input, unchanged. -/
def hide (x : Std.U32) : Result Std.U32 := ok x

end rind
