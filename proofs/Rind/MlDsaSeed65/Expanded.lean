module
public import Rind.MlDsaSeedWitnesses
@[expose] public section

open rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

/-- The bytes key generation expands the zero seed to, which every shard shares. -/
def bytes65 : List Byte :=
  [66, 75, 47, 38, 126, 88, 213, 179, 180, 77, 113, 172, 252, 106, 101, 107,
   178, 105, 80, 213, 124, 97, 219, 28, 136, 11, 207, 161, 254, 171, 68, 63,
   205, 13, 174, 225, 147, 130, 67, 20, 202, 248, 238, 64, 99, 127, 27, 223,
   106, 36, 224, 25, 229, 154, 132, 244, 159, 253, 148, 138, 173, 25, 127, 136,
   153, 255, 104, 180, 192, 45, 238, 35, 54, 223, 95, 154, 77, 30, 61, 145,
   90, 253, 16, 69, 137, 117, 255, 1, 217, 219, 248, 188, 188, 117, 181, 225,
   74, 246, 88, 232, 173, 151, 44, 27, 88, 173, 218, 171, 231, 11, 77, 166,
   85, 65, 135, 98, 229, 26, 152, 172, 207, 95, 179, 201, 94, 28, 69, 86]

set_option maxRecDepth 4096 in
theorem expanded65 : expanded mlDsa65 seed = bytes65 := by
  unfold expanded H
  decide +kernel

end rind.witness.mlDsa
