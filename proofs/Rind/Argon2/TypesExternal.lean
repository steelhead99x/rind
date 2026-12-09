module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The types the Argon2 translation leaves opaque. `Rind.Argon2.FunsExternal`
quotes the Rust they model. -/

namespace rind.argon2

/-- The compression kernel each 64-bit target picks once per call. The kernels'
agreement on G is left to a proof of G. -/
opaque low.Argon2Kernel : Type

/-- `Argon2Memory`: the length of every lane, how many blocks from the start
of each lane are set, one count per lane, and every block's contents, of which
only the set ones are ever read. -/
structure low.generic.argon2.Argon2Memory where
  lane_len : Usize
  set : List Usize
  blocks : Nat → Nat → Std.Array U64 128#usize

end rind.argon2
