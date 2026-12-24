module
public import Rind.X86_64.Funs
public import Rind.X86_64.Aes.AssemblyExternal
public import Rind.X86_64.AesGcmModel
public import Rind.X86_64.AesOps.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64.aes

/-! Vale's AES-GCM routines, behind their Rust wrappers. -/

opaque low.x86_64.aes_gcm_avx.counter_block
  :
  Std.Array Std.U8 12#usize → Std.Array Std.U8 16#usize →
    Std.Array (Std.Array Std.U8 16#usize) 8#usize → low.x86_64.cpu.HaveAvxMovbeForAesGcm →
    Result (Std.Array Std.U8 16#usize)

opaque low.x86_64.aes_gcm_avx.aead
  (ENC : Bool) :
  low.x86_64.aes.HwKey → Std.Array (Std.Array Std.U8 16#usize) 8#usize →
    low.x86_64.aes_gcm_avx.Buffers → low.x86_64.cpu.HaveAvxMovbeForAesGcm →
    Result (Std.U64 × low.x86_64.aes_gcm_avx.Buffers)

/-- aws-lc's AES-NI CBC routine, encrypting; `Rind.X86_64.AesModesLow` restates
its HOL Light theorem. -/
opaque low.x86_64.aes_cbc.hw_encrypt
  : low.x86_64.aes.HwKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

/-- aws-lc's AES-NI CBC routine, decrypting; `Rind.X86_64.AesModesLow` restates
its HOL Light theorem. -/
opaque low.x86_64.aes_cbc.hw_decrypt
  : low.x86_64.aes.HwDecKey → Std.Array Std.U8 16#usize → Slice (Std.Array Std.U8 16#usize) →
    Result (Slice (Std.Array Std.U8 16#usize))

/-- The empty cell for VG's AES-GCM context. -/
opaque low.x86_64.aes_gcm_vg.LazyVgKey.with
  : low.x86_64.cpu.HaveAvx512ForVgAesGcm → Result low.x86_64.aes_gcm_vg.LazyVgKey

/-- A copy of the cell, holding its own copy of VG's context if one was made. -/
opaque low.x86_64.aes_gcm_vg.LazyVgKey.Insts.CoreCloneClone.clone
  : low.x86_64.aes_gcm_vg.LazyVgKey → Result low.x86_64.aes_gcm_vg.LazyVgKey

/-- Wiping and freeing VG's AES-GCM context, which no proof observes. -/
opaque low.x86_64.aes_gcm_vg.LazyVgKey.wipe
  : low.x86_64.aes_gcm_vg.LazyVgKey → Result low.x86_64.aes_gcm_vg.LazyVgKey

opaque low.x86_64.aes_gcm_vg.LazyVgKey.cached : low.x86_64.aes_gcm_vg.LazyVgKey → Option low.x86_64.aes_gcm_vg.VgKey

opaque low.x86_64.aes_gcm_vg.prepare : (BitVec 64 → BitVec 8) → Result (BitVec 64 → BitVec 8)

/-- The round keys and the encryption of zero in the quoted VgKey::new. -/
def low.x86_64.aes_gcm_vg.VgKey.make (key : low.x86_64.aes.HwKey) : Result low.x86_64.aes_gcm_vg.VgKey := do
  let keys ← readKeys key
  let h ← low.x86_64.aes_gcm.encrypt 0 keys.1 keys.2.1 keys.2.2
  let bytes := rind.vale.leSeqQuad32ToBytes (keys.1 :: keys.2.1 ++ [keys.2.2])
  let ctx ← low.x86_64.aes_gcm_vg.prepare fun a =>
    if 240 ≤ a.toNat ∧ a.toNat < 256 then rind.vale.byte h (a.toNat - 240)
    else bytes[a.toNat]!
  ok ⟨ctx, keys.2.1.length + 1⟩

/-- A miss makes a context. A racing initializer uses the same key. -/
def low.x86_64.aes_gcm_vg.LazyVgKey.get (c : low.x86_64.aes_gcm_vg.LazyVgKey) (k : low.x86_64.aes.HwKey) :
    Result low.x86_64.aes_gcm_vg.VgKey :=
  match low.x86_64.aes_gcm_vg.LazyVgKey.cached c with
  | none => low.x86_64.aes_gcm_vg.VgKey.make k
  | some vk => ok vk

opaque low.x86_64.aes_gcm_vg.VgKey.seal
  : low.x86_64.aes_gcm_vg.VgKey → Std.Array U8 12#usize → Slice U8 → Slice U8 →
    Result ((Std.Array U8 16#usize) × (Slice U8))

opaque low.x86_64.aes_gcm_vg.VgKey.open
  : low.x86_64.aes_gcm_vg.VgKey → Std.Array U8 12#usize → Slice U8 → Slice U8 →
    Std.Array U8 16#usize → Result (Bool × (Slice U8))

opaque low.x86_64.cpu.HaveAesHardware.check : Result (Option low.x86_64.cpu.HaveAesHardware)

opaque low.x86_64.cpu.HaveAvxMovbeForAesGcm.check
  : Result (Option low.x86_64.cpu.HaveAvxMovbeForAesGcm)

opaque low.x86_64.cpu.HaveAvxMovbeForAesGcm.Insts.CoreCloneClone.clone
  : low.x86_64.cpu.HaveAvxMovbeForAesGcm → Result low.x86_64.cpu.HaveAvxMovbeForAesGcm

opaque low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check
  : Result (Option low.x86_64.cpu.HaveVaesAvx2ForAesGcm)

opaque low.x86_64.cpu.HaveAvx512ForAesGcm.check
  : Result (Option low.x86_64.cpu.HaveAvx512ForAesGcm)

opaque low.x86_64.cpu.HaveAvx512ForAesGcm.is_zen5
  : low.x86_64.cpu.HaveAvx512ForAesGcm → Result Bool

opaque low.x86_64.cpu.HaveAvx512ForAesGcm.vg_anywhere
  : low.x86_64.cpu.HaveAvx512ForAesGcm → Result low.x86_64.cpu.HaveAvx512ForVgAesGcm

opaque low.x86_64.cpu.HaveAvx512ForAesGcm.Insts.CoreCloneClone.clone
  : low.x86_64.cpu.HaveAvx512ForAesGcm → Result low.x86_64.cpu.HaveAvx512ForAesGcm

opaque low.x86_64.cpu.HaveVaesAvx2ForAesGcm.avx_movbe
  : low.x86_64.cpu.HaveVaesAvx2ForAesGcm → Result low.x86_64.cpu.HaveAvxMovbeForAesGcm

end rind.x86_64.aes
