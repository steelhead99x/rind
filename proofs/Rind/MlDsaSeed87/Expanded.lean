module
public import Rind.MlDsaSeedWitnesses
@[expose] public section

open rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

/-- The bytes key generation expands the zero seed to, which every shard shares. -/
def bytes87 : List Byte :=
  [228, 95, 252, 140, 199, 61, 184, 133, 220, 102, 46, 98, 161, 140, 216, 227,
   128, 50, 151, 17, 127, 165, 101, 136, 20, 169, 133, 181, 255, 29, 183, 180,
   28, 200, 196, 0, 223, 27, 83, 21, 66, 213, 204, 237, 165, 193, 139, 93,
   160, 210, 207, 127, 175, 6, 245, 169, 197, 66, 82, 61, 50, 85, 149, 235,
   47, 46, 197, 202, 245, 129, 38, 123, 76, 240, 0, 127, 94, 191, 220, 38,
   112, 217, 133, 32, 188, 253, 236, 75, 157, 191, 64, 33, 143, 49, 174, 252,
   139, 75, 29, 147, 176, 211, 49, 71, 79, 250, 183, 153, 214, 90, 137, 47,
   221, 71, 186, 202, 220, 150, 35, 35, 163, 47, 184, 186, 21, 73, 209, 97]

set_option maxRecDepth 4096 in
theorem expanded87 : expanded mlDsa87 seed = bytes87 := by
  unfold expanded H
  decide +kernel

end rind.witness.mlDsa
