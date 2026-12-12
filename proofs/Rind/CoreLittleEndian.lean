module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

/-! The native-endian Rust operations on the little-endian proof targets. -/

/-- `u64::to_ne_bytes`, little-endian on rind's proven targets, x86_64 and
aarch64. -/
def core.num.U64.to_ne_bytes (x : Std.U64) : Result (Array Std.U8 8#usize) :=
  Std.Result.ok (core.num.U64.to_le_bytes x)

/-- `u64::from_ne_bytes`, little-endian on rind's proven targets. -/
def core.num.U64.from_ne_bytes (a : Array Std.U8 8#usize) : Result Std.U64 :=
  Std.Result.ok (core.num.U64.from_le_bytes a)

/-- `u64::to_be`, which swaps the bytes on rind's little-endian targets. -/
def core.num.U64.to_be (x : Std.U64) : Result Std.U64 :=
  Std.Result.ok (core.num.U64.from_le_bytes (core.num.U64.to_be_bytes x))
