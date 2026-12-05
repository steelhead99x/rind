module
public import Aeneas
@[expose] public section

open Aeneas Aeneas.Std Result

/-!
Aeneas cannot translate a zip that borrows one of its two slices mutably.
See “Aeneas cannot translate several kinds of Rust” in `UPSTREAM.md`.
The two arrays have equal static width. Each output limb is updated once
from the corresponding input limb. `admin/prove` checks this source quote.

```rust
fn merge_row(point: &mut [u64; 16], row: &[u64; 16], mask: u64) {
    for (out, word) in point.iter_mut().zip(row) {
        *out |= word & mask;
    }
}

```
-/
namespace rind.ristretto

/-- The pointwise OR of the accumulator with the masked row. -/
def mergeRow (point row : Std.Array U64 16#usize) (mask : U64) : Result (Std.Array U64 16#usize) :=
  ok (Std.Array.from (List.zipWith (fun out word => out ||| (word &&& mask)) point.val row.val) (by simp))

end rind.ristretto
