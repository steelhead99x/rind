module
public import Rind.Armv7.Funs
public import Rind.Armv7.Aes.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.armv7.aes

/-! The wrappers around aws-lc's AES and GHASH assembly, for the crypto
extension and for NEON, which `Rind.Armv7.Generated.Aes`'s axioms are about.
What calls them is translated: `NeonKey::new` and `NeonDecKey::new`, which
each run a vpaes key setup and its conversion for bsaes, `NeonKey::ctr32` and
`NeonDecKey::cbc_decrypt`, which split the blocks between bsaes and vpaes,
`NeonKey::cbc_encrypt`, which chains `encrypt_block`, and the GHASH tables'
`new` and `ghash`. -/

opaque low.arm.aesv8_armx.AesHwKey.Insts.CoreCloneClone.clone
  : low.arm.aesv8_armx.AesHwKey → Result low.arm.aesv8_armx.AesHwKey

opaque low.arm.aesv8_armx.AesHwKey.new
  : Slice Std.U8 → low.arm.cpu.HaveCryptoExt → Result low.arm.aesv8_armx.AesHwKey

opaque low.arm.aesv8_armx.AesHwKey.encrypt_block
  : low.arm.aesv8_armx.AesHwKey → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque low.arm.aesv8_armx.AesHwKey.ctr32
  : low.arm.aesv8_armx.AesHwKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.arm.aesv8_armx.AesHwKey.cbc_encrypt
  : low.arm.aesv8_armx.AesHwKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.arm.aesv8_armx.AesHwDecKey.new
  : Slice Std.U8 → low.arm.cpu.HaveCryptoExt → Result low.arm.aesv8_armx.AesHwDecKey

opaque low.arm.aesv8_armx.AesHwDecKey.decrypt_block
  : low.arm.aesv8_armx.AesHwDecKey → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque low.arm.aesv8_armx.AesHwDecKey.cbc_decrypt
  : low.arm.aesv8_armx.AesHwDecKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.arm.ghashv8_armx.GhashTable.Insts.CoreCloneClone.clone
  : low.arm.ghashv8_armx.GhashTable → Result low.arm.ghashv8_armx.GhashTable

opaque low.arm.ghashv8_armx.init
  : low.arm.cpu.HaveCryptoExt → low.arm.ghashv8_armx.GhashTable → Array Std.U64 2#usize →
    Result low.arm.ghashv8_armx.GhashTable

opaque low.arm.ghashv8_armx.ghash_blocks
  : low.arm.cpu.HaveCryptoExt → Array Std.U8 16#usize → low.arm.ghashv8_armx.GhashTable →
    Slice (Array Std.U8 16#usize) → Result (Array Std.U8 16#usize)

opaque low.arm.vpaes_armv7.NeonKey.Insts.CoreCloneClone.clone
  : low.arm.vpaes_armv7.NeonKey → Result low.arm.vpaes_armv7.NeonKey

opaque low.arm.vpaes_armv7.Schedule.vpaes
  : Slice Std.U8 → low.arm.cpu.HaveNeon → Result low.arm.vpaes_armv7.Schedule

opaque low.arm.vpaes_armv7.Schedule.to_bsaes
  : low.arm.vpaes_armv7.Schedule → low.arm.cpu.HaveNeon → Result low.arm.vpaes_armv7.Schedule

opaque low.arm.vpaes_armv7.NeonKey.encrypt_block
  : low.arm.vpaes_armv7.NeonKey → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque low.arm.vpaes_armv7.NeonKey.ctr32_bsaes
  : low.arm.vpaes_armv7.NeonKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.arm.vpaes_armv7.NeonKey.ctr32_vpaes
  : low.arm.vpaes_armv7.NeonKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.arm.vpaes_armv7.Schedule.vpaes_dec
  : Slice Std.U8 → low.arm.cpu.HaveNeon → Result low.arm.vpaes_armv7.Schedule

opaque low.arm.vpaes_armv7.Schedule.to_bsaes_dec
  : low.arm.vpaes_armv7.Schedule → low.arm.cpu.HaveNeon → Result low.arm.vpaes_armv7.Schedule

opaque low.arm.vpaes_armv7.NeonDecKey.decrypt_block
  : low.arm.vpaes_armv7.NeonDecKey → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque low.arm.vpaes_armv7.NeonDecKey.cbc_decrypt_bsaes
  : low.arm.vpaes_armv7.NeonDecKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Array Std.U8 16#usize × Slice (Array Std.U8 16#usize))

opaque low.arm.ghash_armv4.NeonTable.Insts.CoreCloneClone.clone
  : low.arm.ghash_armv4.NeonTable → Result low.arm.ghash_armv4.NeonTable

opaque low.arm.ghash_armv4.init
  : low.arm.cpu.HaveNeon → low.arm.ghash_armv4.NeonTable → Array Std.U64 2#usize →
    Result low.arm.ghash_armv4.NeonTable

opaque low.arm.ghash_armv4.ghash_blocks
  : low.arm.cpu.HaveNeon → Array Std.U8 16#usize → low.arm.ghash_armv4.NeonTable →
    Slice (Array Std.U8 16#usize) → Result (Array Std.U8 16#usize)

end rind.armv7.aes
