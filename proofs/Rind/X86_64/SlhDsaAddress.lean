module
public import Rind.X86_64.Funs
public import Rind.SlhDsa
import Rind.Bytes
@[expose] public section

/-! SLH-DSA addresses follow FIPS 205, table 1 and figures 2 and 18. -/

open Aeneas Aeneas.Std Result

namespace rind.x86_64.SlhDsaAddress

open mid.slhdsa rind.spec.slhdsa

private theorem toByte_toBEBytes (m : Nat) (x : BitVec (8 * m)) :
    toByte x.toNat m = x.toBEBytes := by
  rw [rind.spec.toBEBytes_eq m rfl]
  unfold toByte
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

/-- The address bytes seen by FIPS 205. -/
def bytes (addr : Address) : List Byte := addr.val.map (·.bv)

theorem bytes_length (addr : Address) : (bytes addr).length = 32 := by
  simp [bytes]

/-- The setter writes the type byte. Its callers supply the lower fields. -/
theorem set_type_spec (addr : Address) (kind : U8) :
    addr.set_type kind ⦃ out => bytes out = (bytes addr).set 19 kind.bv ⦄ := by
  unfold Address.set_type
  have h : addr.val.length = 32 := addr.property
  step*
  simp [bytes, a_post]

/-- A newly allocated address has the requested type and all other bytes zero. -/
theorem new_spec (kind : U8) :
    Address.new kind ⦃ out => bytes out = setTypeAndClear adrs0 kind.val ⦄ := by
  unfold Address.new
  step with set_type_spec
  rw [out_post]
  have hk : kind.val < 256 := kind.hBounds
  have hb : BitVec.ofNat 8 kind.val = kind.bv := by simp
  simp [bytes, adrs0, setTypeAndClear, put, toByte, List.range_succ, hb,
    Nat.div_eq_of_lt (show kind.val < 16777216 by omega),
    Nat.div_eq_of_lt (show kind.val < 65536 by omega), Nat.div_eq_of_lt hk]

/-- SHA-2 hashes encode an address using FIPS 205's 22-byte compression. -/
theorem compressed_spec (addr : Address) :
    addr.compressed ⦃ out => out.val.map (·.bv) = compress (bytes addr) ⦄ := by
  unfold Address.compressed
  have h : addr.val.length = 32 := addr.property
  step*
  simp_all [Slice.length, bytes]
  rw [compress, getElem!_pos _ 3 (by simp [addr.property]), getElem!_pos _ 19 (by simp [addr.property])]
  simp [List.setSlice!, List.slice, List.take_append, List.take_of_length_le, addr.property]

/-- The layer setter writes all four big-endian bytes. -/
theorem set_layer_spec (addr : Address) (layer : U32) :
    addr.set_layer layer ⦃ out => bytes out = setLayerAddress (bytes addr) layer.val ⦄ := by
  unfold Address.set_layer
  have h : addr.val.length = 32 := addr.property
  have hbe : toByte layer.val 4 = layer.bv.toBEBytes := toByte_toBEBytes 4 layer.bv
  step*
  simp_all [Slice.length, bytes, setLayerAddress, put, List.setSlice!, List.take_of_length_le]

/-- The upper four bytes of a 64-bit tree index's 12-byte encoding are zero. -/
private theorem toByte_tree (tree : U64) : toByte tree.val 12 = toByte 0 4 ++ toByte tree.val 8 := by
  have ht : tree.val < 2 ^ 64 := tree.hBounds
  have hz (k : Nat) (hk : tree.val < k) : BitVec.ofNat 8 (tree.val / k) = 0 := by
    rw [Nat.div_eq_of_lt hk]
    rfl
  simp [toByte, List.range_succ]
  exact ⟨hz _ (by omega), hz _ (by omega), hz _ (by omega), hz _ (by omega)⟩

/-- The tree setter matches FIPS 205 when its reserved upper bytes are zero. -/
theorem set_tree_spec (addr : Address) (tree : U64) (hz : ((bytes addr).drop 4).take 4 = toByte 0 4) :
    addr.set_tree tree ⦃ out => bytes out = setTreeAddress (bytes addr) tree.val ⦄ := by
  have hprefix : (bytes addr).take 8 = (bytes addr).take 4 ++ toByte 0 4 := by
    have hs := List.take_append_drop 4 ((bytes addr).take 8)
    simpa [List.take_take, List.drop_take, hz] using hs.symm
  unfold Address.set_tree
  have h : addr.val.length = 32 := addr.property
  have hbe : toByte tree.val 8 = tree.bv.toBEBytes := toByte_toBEBytes 8 tree.bv
  step*
  simp_all [Slice.length, bytes, setTreeAddress, put, List.setSlice!, toByte_tree,
    show toByte 0 4 = [0, 0, 0, 0] by rfl, List.take_of_length_le, List.append_assoc]

/-- The key-pair setter writes all four big-endian bytes. -/
theorem set_keypair_spec (addr : Address) (keypair : U32) :
    addr.set_keypair keypair ⦃ out => bytes out = setKeyPairAddress (bytes addr) keypair.val ⦄ := by
  unfold Address.set_keypair
  have h : addr.val.length = 32 := addr.property
  have hbe : toByte keypair.val 4 = keypair.bv.toBEBytes := toByte_toBEBytes 4 keypair.bv
  step*
  simp_all [Slice.length, bytes, setKeyPairAddress, put, List.setSlice!, List.take_of_length_le]

/-- Copying the subtree preserves the type and the three lower fields. -/
theorem copy_subtree_spec (addr src : Address) :
    addr.copy_subtree src ⦃ out => bytes out = (bytes src).take 16 ++ (bytes addr).drop 16 ⦄ := by
  unfold Address.copy_subtree
  have ha : addr.val.length = 32 := addr.property
  have hs : src.val.length = 32 := src.property
  step*
  simp_all [Slice.length, bytes, List.setSlice!]

/-- Copying the key pair also replaces the layer and tree, preserving the other fields. -/
theorem copy_keypair_spec (addr src : Address) :
    addr.copy_keypair src ⦃ out => bytes out =
      put ((bytes src).take 16 ++ (bytes addr).drop 16) 20 (((bytes src).drop 20).take 4) ⦄ := by
  unfold Address.copy_keypair
  have ha : addr.val.length = 32 := addr.property
  have hs : src.val.length = 32 := src.property
  step with copy_subtree_spec
  step*
  simp_all [Slice.length, bytes, List.setSlice!, List.slice, put]

/-- The chain setter writes all four big-endian bytes. -/
theorem set_chain_spec (addr : Address) (chain : U32) :
    addr.set_chain chain ⦃ out => bytes out = setChainAddress (bytes addr) chain.val ⦄ := by
  unfold Address.set_chain
  have h : addr.val.length = 32 := addr.property
  have hbe : toByte chain.val 4 = chain.bv.toBEBytes := toByte_toBEBytes 4 chain.bv
  step*
  simp_all [Slice.length, bytes, setChainAddress, put, List.setSlice!, List.take_of_length_le]

/-- The tree height uses the chain setter's field. -/
theorem set_tree_height_spec (addr : Address) (height : U32) :
    addr.set_tree_height height ⦃ out => bytes out = setTreeHeight (bytes addr) height.val ⦄ :=
  set_chain_spec addr height

/-- The hash setter writes all four big-endian bytes. -/
theorem set_hash_spec (addr : Address) (hash : U32) :
    addr.set_hash hash ⦃ out => bytes out = setHashAddress (bytes addr) hash.val ⦄ := by
  unfold Address.set_hash
  have h : addr.val.length = 32 := addr.property
  have hbe : toByte hash.val 4 = hash.bv.toBEBytes := toByte_toBEBytes 4 hash.bv
  step*
  simp_all [Slice.length, bytes, setHashAddress, put, List.setSlice!, List.take_of_length_le]

/-- The tree index uses the hash setter's field. -/
theorem set_tree_index_spec (addr : Address) (index : U32) :
    addr.set_tree_index index ⦃ out => bytes out = setTreeIndex (bytes addr) index.val ⦄ :=
  set_hash_spec addr index

end rind.x86_64.SlhDsaAddress
