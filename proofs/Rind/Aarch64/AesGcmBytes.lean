module
public import Rind.GcmSpec
@[expose] public section
open Aeneas Aeneas.Std rind.simd rind.vale

/-! # Vectors as the byte and word arrays AES-GCM's Rust holds them in -/

namespace rind.aarch64.aes

/-- A vector's 16 bytes, the first least significant. -/
def bytesOf (v : BitVec 128) : Std.Array U8 16#usize :=
  Std.Array.make 16#usize (storeBytes v) (by simp [storeBytes, leQuad32ToBytes])

/-- A vector's two words, the first least significant. -/
def wordsOf (v : BitVec 128) : Std.Array U64 2#usize :=
  Std.Array.make 2#usize [⟨lo v⟩, ⟨hi v⟩] (by simp)

@[simp] theorem loadBytes_bytesOf (v : BitVec 128) : loadBytes (bytesOf v).val = v := by
  change loadBytes (storeBytes v).val = v
  exact rind.vale.load_store v

@[simp] theorem bytesOf_loadBytes (b : Std.Array U8 16#usize) : bytesOf (loadBytes b.val) = b := by
  apply Std.Array.ext
  simp only [bytesOf, Std.Array.make_val, storeBytes, Std.Array.from_val]
  change (leQuad32ToBytes (leBytesToQuad32 (b.val.map U8.bv))).map (fun b => (⟨b⟩ : Std.U8)) = b.val
  rw [leQuad32ToBytes_leBytesToQuad32' _ (by simp)]
  simp [List.map_map, Function.comp_def]

end rind.aarch64.aes
