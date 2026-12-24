module
public import Rind.BytesLayout
public import Rind.Aarch64.Generated.VgLinked
public import Rind.Aarch64.Generated.AssemblyLinked
public import Rind.Aarch64.AesGcm192Binding
public import Rind.Aarch64.AesGcmShortBinding
public import Rind.Aarch64.Argon2Binding
public import Rind.Aarch64.VpaesBinding
public import Rind.Aarch64.GhashPmullBinding
public import Rind.Aarch64.Sha1Binding
@[expose] public section

open Aeneas Aeneas.Std VG
namespace rind.aarch64
open rind.aarch64.asm

/- Extern calls awaiting operand extraction. Keep each family closed and
separate: an axiom depends on every constructor of its input relation. -/

/-- Both compressors run on Arm's Sail model from their loaded words. -/
inductive Argon2Linked : {α : Type} → ArmPilot.Routine.SailCall α → Prop where
  | argon2 (sha x y out) : Argon2Linked (argon2.invocation sha x y out)

/-- Both kernels run on Arm's Sail model from their loaded words. The caller
bounds the blocks below 2^61 bytes, which leaves room for the other borrows
and the frame: `gcm8x192.linked_entry` gives every call here an entry state. -/
inductive AesGcmLinked : {α : Type} → ArmPilot.Routine.SailCall α → Prop where
  | gcm192 (enc) (blocks : Slice (Std.Array U8 16#usize)) (tag ivec keys table)
      (h0 : 0 < blocks.length) (hn : blocks.length < 2 ^ 57) :
      AesGcmLinked (gcm8x192.invocation enc blocks tag ivec keys table)

/-- Each routine runs on Arm's Sail model from its loaded words. GCM bounds
the AAD and the message below 2^61 bytes each. The 2^63 that Rust gives a
slice would not do for two: they could fill memory and leave no room for the
keys, so no state would meet `entry` and the rule would prove anything. -/
inductive AesGcmShortLinked : {α : Type} → ArmPilot.Routine.SailCall α → Prop where
  | short {N f dec} (h : gcmShort.Linked (N := N) f dec) (lo hi keys table) (aad inout : Slice U8)
      (ha : aad.length < 2 ^ 61) (hn : inout.length < 2 ^ 61) :
      AesGcmShortLinked (gcmShort.call f dec lo hi keys table aad inout)

section
open vpaes rind.aarch64.aes.low.aarch64.vpaes_armv8 Rind.AArch64.Vpaes

/-- Each routine and its helpers run on Arm's Sail model from their loaded
words, for a link that reaches the helpers without a veneer. A Rust object
spans at most `isize::MAX` bytes, so a slice of blocks spans fewer than 2^63
and leaves room for the key, tables and stack: `vpaes.linked_entry` gives
every call here an entry state. -/
inductive VpaesLinked : {α : Type} → ArmPilot.Routine.CallsCall α → Prop where
  | set_encrypt (a : vale.Algorithm) (key : Slice U8) (hk : key.length = 4 * vale.nk a) :
      VpaesLinked (keyCall (set_encrypt_key_asm key ⟨keyBits a⟩ ⟨Std.Array.repeat 60#usize 0#u32, 0#u32⟩)
        encView false a key)
  | set_decrypt (a : vale.Algorithm) (key : Slice U8) (hk : key.length = 4 * vale.nk a) :
      VpaesLinked (keyCall (set_decrypt_key_asm key ⟨keyBits a⟩ ⟨Std.Array.repeat 60#usize 0#u32, 0#u32⟩)
        decView true a key)
  | encrypt {a kw k} (h : KeyIs a kw k) (b) :
      VpaesLinked (blockCall (encrypt_asm k b (Std.Array.repeat 16#usize 0#u8)) false a kw b)
  | decrypt {a kw k} (h : DecKeyIs a kw k) (b) :
      VpaesLinked (blockCall (decrypt_asm k b) true a kw b)
  | ctr {a kw k} (h : KeyIs a kw k) (iv) (blocks : Slice Block) (hn : 16 * blocks.length < 2 ^ 63) :
      VpaesLinked (modeCall (ctr32_asm k iv blocks) id .ctr a kw iv blocks)
  | cbc {a kw K} {key : K} {m} (h : CbcSchedule a kw key m) (iv) (blocks : Slice Block)
      (bytes : Usize) (len : bytes.val = 16 * blocks.length) (hn : bytes.val < 2 ^ 63) :
      VpaesLinked (modeCall (cbc_asm blocks bytes key iv (if m = .dec then 0#i32 else 1#i32)) Prod.fst
        m a kw iv blocks)

end

/-- Both routines run on Arm's Sail model from their loaded words. The Rust
wrapper skips an empty fold, and Rust bounds the blocks as for `VpaesLinked`. -/
inductive GhashNeonLinked : {α : Type} → ArmPilot.Routine.SailCall α → Prop where
  | init (h : Std.Array U64 2#usize) : GhashNeonLinked (ghashNeon.initCall h)
  | ghash (xi t) (bs : Slice vpaes.Block) (hne : 0 < bs.length) (hn : 16 * bs.length < 2 ^ 63) :
      GhashNeonLinked (ghashNeon.ghashCall xi t bs)

/-- Both routines run on Arm's Sail model from their loaded words. Rust bounds
the blocks as for `VpaesLinked`. -/
inductive GhashPmullLinked : {α : Type} → ArmPilot.Routine.SailCall α → Prop where
  | init (h : vpaes.Block) : GhashPmullLinked (ghashPmull.initCall h)
  | ghash (xi t) (bs : Slice vpaes.Block) (hn : 16 * bs.length < 2 ^ 63) :
      GhashPmullLinked (ghashPmull.ghashCall xi t bs)

/-- The Rust dispatch passes whole blocks, at least one, and Rust bounds them
as for `VpaesLinked`. The linker resolves `CONST` at both relocations. -/
inductive Sha1Linked : {α : Type} → ArmPilot.Routine.MachineCall α → Prop where
  | hw (c state blocks) (hm : blocks.length % 64 = 0) (hn : 0 < blocks.length)
      (hs : blocks.length < 2 ^ 63) : Sha1Linked (sha1.hwCall c state blocks)
  | nohw (state blocks) (hm : blocks.length % 64 = 0) (hn : 0 < blocks.length)
      (hs : blocks.length < 2 ^ 63) : Sha1Linked (sha1.nohwCall state blocks)

/- Rust enters each linked program with its declared arguments, permissions
and stack space and observes its output locations. Execution, frame and
readback correctness remain proof obligations of each wrapper. -/
axiom aapcs64_call.chacha20poly1305 {isa α Code run} {c : abi.Invocation isa α Code run} :
    ChaCha20Poly1305Linked c → abi.Sound c
axiom aapcs64_call.compare {isa α Code run} {c : abi.Invocation isa α Code run} :
    CompareLinked c → abi.Sound c
axiom aapcs64_call.mixadd {α} {c : ArmPilot.Routine.SailBlockCall α} :
    MixAddLinked c → abi.Sound c
axiom aapcs64_call.mldsa {α} {c : ArmPilot.Routine.SailBlockCall α} :
    MlDsaLinked c → abi.Sound c
axiom aapcs64_call.rsamont {isa α Code run} {c : abi.Invocation isa α Code run} :
    RsaMontLinked c → abi.Sound c

axiom aapcs64_call.vgchacha20 {α} {c : ArmPilot.Routine.VgCall α} :
    VgChaCha20Linked c → abi.Sound c
axiom aapcs64_call.vgchacha20poly1305 {α} {c : ArmPilot.Routine.VgCall α} :
    VgChaCha20Poly1305Linked c → abi.Sound c
axiom aapcs64_call.vgrsa {α} {c : ArmPilot.Routine.VgCall α} :
    VgRsaLinked c → abi.Sound c
axiom aapcs64_call.vgsha512 {α} {c : ArmPilot.Routine.VgCall α} :
    VgSha512Linked c → abi.Sound c
axiom aapcs64_call.vgpbkdf2 {α} {c : ArmPilot.Routine.VgCall α} :
    VgPbkdf2Linked c → abi.Sound c
axiom aapcs64_call.vgp256 {α} {c : ArmPilot.Routine.VgCall α} :
    VgP256Linked c → abi.Sound c
axiom aapcs64_call.vgp384 {α} {c : ArmPilot.Routine.VgCall α} :
    VgP384Linked c → abi.Sound c

axiom aapcs64_call.aes {α} {c : ArmPilot.Routine.SailCall α} :
    AesLinked c → abi.Sound c
axiom aapcs64_call.aesgcm {α} {c : ArmPilot.Routine.SailCall α} :
    AesGcmLinked c → abi.Sound c
axiom aapcs64_call.aesgcmshort {α} {c : ArmPilot.Routine.SailCall α} :
    AesGcmShortLinked c → abi.Sound c
axiom aapcs64_call.argon2 {α} {c : ArmPilot.Routine.SailCall α} :
    Argon2Linked c → abi.Sound c
axiom aapcs64_call.ghashneon {α} {c : ArmPilot.Routine.SailCall α} :
    GhashNeonLinked c → abi.Sound c
axiom aapcs64_call.ghashpmull {α} {c : ArmPilot.Routine.SailCall α} :
    GhashPmullLinked c → abi.Sound c
axiom aapcs64_call.pointselect {α} {c : ArmPilot.Routine.SailCall α} :
    PointSelectLinked c → abi.Sound c
axiom aapcs64_call.sha1 {α} {c : ArmPilot.Routine.MachineCall α} :
    Sha1Linked c → abi.Sound c
axiom aapcs64_call.vpaes {α} {c : ArmPilot.Routine.CallsCall α} :
    VpaesLinked c → abi.Sound c

end rind.aarch64
