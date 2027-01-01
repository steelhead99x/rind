module
public import Rind.Aarch64.Rsa.AssemblyExternal




-- quote: rind/src/low/generic/wait_once.rs|    pub(crate) const fn new(placeholder: T)
-- quote: rind/src/low/generic/zeroise.rs|pub(crate) fn zeroise<

@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! RSA models `low::zeroise` on the exponentiation table's `u64` words here.
The enclosing namespace supplies hashes, constant-time comparison, DER decoding,
Montgomery products and pyca/verified-garbage's `R² mod n` through
`Rind.Aarch64.FunsExternal` and `Rind.Aarch64.Rsa.AssemblyExternal`. -/

namespace rind.aarch64.rsa

/-- `WaitOnce::new`, an empty cell holding `placeholder`:

```rust
    pub(crate) const fn new(placeholder: T) -> Self {
        Self {
            state: AtomicU32::new(EMPTY),
            value: UnsafeCell::new(placeholder),
        }
    }

```
-/
def low.generic.wait_once.WaitOnce.new {T : Type} (placeholder : T) :
    Result (low.generic.wait_once.WaitOnce T) :=
  ok ⟨placeholder⟩

/-- `low::zeroise` replaces each table word with zero.

```rust
pub(crate) fn zeroise<T: Zeroable>(v: &mut [T]) {
    check_zeroable::<T>();
    // SAFETY: `v` is `size_of_val(v)` writable bytes, and `T: Zeroable`
    // makes all-zero bytes a valid `T`.
    unsafe { zero_bytes(v.as_mut_ptr().cast(), size_of_val(v)) };
}

```
-/
def low.generic.zeroise.zeroise (_inst : low.generic.zeroise.Zeroable Std.U64)
    (s : Slice Std.U64) : Result (Slice Std.U64) :=
  ok (Slice.from (List.replicate s.length 0#u64) (by simp))

end rind.aarch64.rsa
