module
public import Rind.Aarch64.Aes.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.aarch64.aes

/- `Generated.AssemblyLinked` describes the calls of the AES instructions'
routines below, the AAPCS64 bindings in `VpaesBinding`, `GhashPmullBinding`,
`AesGcmShortBinding` and `AesGcm192Binding` quote the other raw-pointer calls,
and `Generated.S2nAesGcm` states s2n-bignum's theorems about the other AES-GCM
kernels.
Aeneas translates the key constructors, block operations, CTR and CBC
wrappers, the GHASH table and fold, and AES-GCM around them. -/

/-- A key schedule of `N` round keys. -/
abbrev Keys (N : Usize) : Type := Std.Array (Std.Array U8 16#usize) N

namespace low.aarch64.aes

/-- The block, the round keys, and the output's contents before the call. -/
abbrev Encrypt (N : Usize) : Type :=
  Std.Array U8 16#usize → Keys N → Std.Array U8 16#usize → Result (Std.Array U8 16#usize)
opaque aes128_block_asm : Encrypt 11#usize
opaque aes192_block_asm : Encrypt 13#usize
opaque aes256_block_asm : Encrypt 15#usize

abbrev Decrypt (N : Usize) : Type := Std.Array U8 16#usize → Keys N → Result (Std.Array U8 16#usize)
opaque aes128_block_dec_asm : Decrypt 11#usize
opaque aes192_block_dec_asm : Decrypt 13#usize
opaque aes256_block_dec_asm : Decrypt 15#usize


opaque aes128_expand : Std.Array U8 16#usize → Result (Keys 11#usize)
opaque aes192_expand : Std.Array U8 24#usize → Result (Keys 13#usize)
opaque aes256_expand : Std.Array U8 32#usize → Result (Keys 15#usize)
opaque aes128_expand_inverse : Std.Array U8 16#usize → Result (Keys 11#usize)
opaque aes192_expand_inverse : Std.Array U8 24#usize → Result (Keys 13#usize)
opaque aes256_expand_inverse : Std.Array U8 32#usize → Result (Keys 15#usize)

end low.aarch64.aes

/-- The nonce, the round keys, the chunks XORed in place, and the counter. -/
abbrev low.aarch64.aes_ctr.Ctr8 (N : Usize) : Type :=
  Std.Array U8 12#usize → Keys N → Slice (Std.Array U8 128#usize) → U32 → Result (Slice (Std.Array U8 128#usize))
opaque low.aarch64.aes_ctr.aes128_ctr8 : low.aarch64.aes_ctr.Ctr8 11#usize
opaque low.aarch64.aes_ctr.aes192_ctr8 : low.aarch64.aes_ctr.Ctr8 13#usize
opaque low.aarch64.aes_ctr.aes256_ctr8 : low.aarch64.aes_ctr.Ctr8 15#usize

namespace low.aarch64.aes_cbc

/-- The IV, the round keys, and the blocks replaced in place. -/
abbrev Cbc (N : Usize) : Type :=
  Std.Array U8 16#usize → Keys N → Slice (Std.Array U8 16#usize) → Result (Slice (Std.Array U8 16#usize))
opaque aes128_cbc_encrypt : Cbc 11#usize
opaque aes192_cbc_encrypt : Cbc 13#usize
opaque aes256_cbc_encrypt : Cbc 15#usize
opaque aes128_cbc_decrypt : Cbc 11#usize
opaque aes192_cbc_decrypt : Cbc 13#usize
opaque aes256_cbc_decrypt : Cbc 15#usize

end low.aarch64.aes_cbc

namespace low.aarch64.vpaes_armv8

opaque set_encrypt_key_asm : Slice U8 → Std.U32 → VpaesKey → Result (Std.I32 × VpaesKey)
opaque set_decrypt_key_asm : Slice U8 → Std.U32 → VpaesDecKey → Result (Std.I32 × VpaesDecKey)
opaque encrypt_asm : VpaesKey → Std.Array U8 16#usize → Std.Array U8 16#usize →
  Result (Std.Array U8 16#usize)
opaque decrypt_asm : VpaesDecKey → Std.Array U8 16#usize → Result (Std.Array U8 16#usize)
opaque ctr32_asm : VpaesKey → Std.Array U8 16#usize → Slice (Std.Array U8 16#usize) →
  Result (Slice (Std.Array U8 16#usize))
opaque cbc_asm {K : Type} : Slice (Std.Array U8 16#usize) → Usize → K → Std.Array U8 16#usize →
  Std.I32 → Result (Slice (Std.Array U8 16#usize) × Std.Array U8 16#usize)

end low.aarch64.vpaes_armv8

namespace low.aarch64.ghash_neon_armv8

opaque init_asm : NeonTable → Std.Array U64 2#usize → Result NeonTable
opaque ghash_asm : Std.Array U8 16#usize → NeonTable → Slice (Std.Array U8 16#usize) →
  Result (Std.Array U8 16#usize)

end low.aarch64.ghash_neon_armv8

namespace low.aarch64.ghash_pmull

opaque init_asm : Std.Array (Std.Array U64 2#usize) 12#usize → Std.Array U8 16#usize →
  Result (Std.Array (Std.Array U64 2#usize) 12#usize)
opaque ghash_asm : Std.Array U8 16#usize → Std.Array (Std.Array U64 2#usize) 12#usize →
  Slice (Std.Array U8 16#usize) → Result (Std.Array U8 16#usize)

end low.aarch64.ghash_pmull

/-- The first counter block's two words, the round keys, the hash table, the
AAD, and the message, which each returns in place after the tag. -/
abbrev low.aarch64.aes_gcm_short.Adapter (N : Usize) : Type :=
  U64 → U64 → Std.Array (Std.Array U8 16#usize) N → Std.Array (Std.Array U64 2#usize) 12#usize →
    Slice U8 → Slice U8 → Result (U128 × Slice U8)

namespace low.aarch64.aes_gcm_short

opaque aes128_seal : Adapter 11#usize
opaque aes128_open : Adapter 11#usize
opaque aes192_seal : Adapter 13#usize
opaque aes192_open : Adapter 13#usize
opaque aes256_seal : Adapter 15#usize
opaque aes256_open : Adapter 15#usize

end low.aarch64.aes_gcm_short

/-- The stitched kernels' blocks written in place, tag, and counter block. -/
abbrev low.aarch64.aes_gcm.KernelOut :=
  Slice (Std.Array U8 16#usize) × Std.Array U8 16#usize × Std.Array U8 16#usize

/-- The blocks, the tag, the counter block, the round keys, and the hash
table. -/
abbrev low.aarch64.aes_gcm.Kernel (N : Usize) : Type :=
  Slice (Std.Array U8 16#usize) → Std.Array U8 16#usize → Std.Array U8 16#usize →
    Std.Array (Std.Array U8 16#usize) N → Std.Array (Std.Array U64 2#usize) 12#usize →
    Result low.aarch64.aes_gcm.KernelOut

open low.aarch64.aes_gcm (Kernel)

opaque low.aarch64.aes128_gcm_enc.aes128_gcm_enc : Kernel 11#usize
opaque low.aarch64.aes128_gcm_dec.aes128_gcm_dec : Kernel 11#usize
opaque low.aarch64.aes128_gcm_enc_alt.aes128_gcm_enc_alt : Kernel 11#usize
opaque low.aarch64.aes128_gcm_dec_alt.aes128_gcm_dec_alt : Kernel 11#usize
opaque low.aarch64.aes256_gcm_enc.aes256_gcm_enc : Kernel 15#usize
opaque low.aarch64.aes256_gcm_dec.aes256_gcm_dec : Kernel 15#usize
opaque low.aarch64.aes256_gcm_enc_alt.aes256_gcm_enc_alt : Kernel 15#usize
opaque low.aarch64.aes256_gcm_dec_alt.aes256_gcm_dec_alt : Kernel 15#usize
opaque low.aarch64.aes_gcm.aes192_gcm_enc : Kernel 13#usize
opaque low.aarch64.aes_gcm.aes192_gcm_dec : Kernel 13#usize

/-- Whether the blocks' address plus their length in bytes is below 2^63, as
s2n-bignum's `_alt` kernels' theorems require. Lean's slices have no addresses,
so the proofs learn it only from the branch `stitched` takes on it, and cover
either result. -/
opaque low.aarch64.aes_gcm.KernelBuffersLow : Slice (Std.Array U8 16#usize) → Bool

end rind.aarch64.aes
