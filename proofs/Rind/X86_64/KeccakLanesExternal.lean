module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The assembly of `sha3_keccak_lanes`, which `KeccakLanesBridge` proves. -/

namespace rind.x86_64

opaque low.x86_64.sha3_keccak_lanes.permute4 :
  Array (Array U64 4#usize) 25#usize → Array U64 104#usize → Result (Array (Array U64 4#usize) 25#usize)

opaque low.x86_64.sha3_keccak_lanes.permute8 :
  Array (Array U64 8#usize) 25#usize → Array U64 104#usize → Result (Array (Array U64 8#usize) 25#usize)

opaque low.x86_64.sha3_keccak_lanes.absorb8 :
  Array (Array U64 8#usize) 17#usize → Array U64 104#usize → Result (Array (Array U64 8#usize) 17#usize)

opaque low.x86_64.sha3_keccak_lanes.digests4 :
  Array (Array U8 32#usize) 4#usize → Array (Array U64 4#usize) 25#usize → Result (Array (Array U8 32#usize) 4#usize)

opaque low.x86_64.sha3_keccak_lanes.digests8 :
  Array (Array U8 32#usize) 8#usize → Array (Array U64 8#usize) 17#usize → Result (Array (Array U8 32#usize) 8#usize)

opaque low.x86_64.sha3_keccak_lanes.interleave :
  Array (Array U64 8#usize) 25#usize → Array (Array U64 25#usize) 8#usize → Result (Array (Array U64 8#usize) 25#usize)

opaque low.x86_64.sha3_keccak_lanes.deinterleave :
  Array (Array U64 25#usize) 8#usize → Array (Array U64 8#usize) 25#usize → Result (Array (Array U64 25#usize) 8#usize)

end rind.x86_64
