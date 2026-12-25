module
public import Rind.MlDsaSeedWitnesses
@[expose] public section

open rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

/-- The bytes key generation expands the zero seed to, which every shard shares. -/
def bytes44 : List Byte :=
  [186, 113, 249, 246, 78, 17, 186, 235, 88, 250, 156, 111, 187, 110, 20, 230,
   31, 24, 100, 61, 171, 73, 91, 71, 83, 154, 145, 102, 202, 1, 152, 19,
   193, 170, 32, 212, 203, 183, 231, 1, 44, 0, 171, 235, 242, 200, 90, 146,
   4, 163, 161, 171, 89, 111, 206, 39, 231, 130, 60, 182, 9, 243, 123, 41,
   121, 49, 17, 90, 218, 43, 116, 132, 183, 82, 123, 187, 209, 94, 114, 42,
   167, 211, 91, 196, 227, 239, 176, 190, 61, 2, 185, 6, 237, 210, 23, 107,
   197, 193, 97, 10, 64, 119, 79, 14, 186, 51, 52, 248, 181, 190, 86, 232,
   120, 113, 179, 195, 167, 114, 192, 114, 15, 163, 118, 102, 174, 23, 53, 253]

set_option maxRecDepth 4096 in
theorem expanded44 : expanded mlDsa44 seed = bytes44 := by
  unfold expanded H
  decide +kernel

end rind.witness.mlDsa
