module
public import Rind.BytesLayout
public import Rind.X86_64.Generated.VgLinked
public import Rind.X86_64.Generated.AssemblyLinked
public import Rind.X86_64.VpaesBinding
public import Rind.X86_64.GhashSsse3Binding
public import Rind.X86_64.AesCbcVaesBinding
public import Rind.X86_64.Argon2Avx2Binding
public import Rind.X86_64.Argon2Avx512Binding
public import Rind.X86_64.Argon2Ssse3Binding
@[expose] public section

open Aeneas Aeneas.Std VG
namespace rind.x86_64
open rind.x86_64.asm

/- Extern calls awaiting operand extraction. Keep each family closed and
separate: an axiom depends on every constructor of its input relation. -/

inductive Argon2Linked : {α : Type} → abi.Call I α → Prop where
  | argon2 (x y out) : Argon2Linked (argon2avx2asm.invocation x y out)
  | argon2Ssse3 (x y out) : Argon2Linked (argon2ssse3asm.invocation x y out)
  | argon2Avx512 (x y out) : Argon2Linked (argon2avx512asm.invocation x y out)

open vpaes Rind.X86_64.Vpaes
open rind.x86_64.low.x86_64.vpaes_x86_64

inductive VpaesLinked : {α : Type} → abi.Call I α → Prop where
  | set_encrypt (a : vale.Algorithm) (key : Slice U8) (hk : key.length = 4 * vale.nk a) :
      VpaesLinked (keyCall (set_encrypt_key_asm key ⟨bits a⟩ ⟨Std.Array.repeat 60#usize 0#u32, 0#u32⟩)
        forward setEncryptKey a key)
  | set_decrypt (a : vale.Algorithm) (key : Slice U8) (hk : key.length = 4 * vale.nk a) :
      VpaesLinked (keyCall (set_decrypt_key_asm key ⟨bits a⟩ ⟨Std.Array.repeat 60#usize 0#u32, 0#u32⟩)
        inverse setDecryptKey a key)
  | encrypt {a kw k} (h : KeyIs a kw k) (b) :
      VpaesLinked (blockCall (encrypt_asm k b (Std.Array.repeat 16#usize 0#u8)) encrypt a kw false b)
  | decrypt {a kw k} (h : DecKeyIs a kw k) (b) :
      VpaesLinked (blockCall (decrypt_asm k b) decrypt a kw true b)
  | ctr {a kw k} (h : KeyIs a kw k) (iv) (blocks : Slice Block) (hn : 16 * blocks.length < 2 ^ 63) :
      VpaesLinked (modeCall (ctr32_asm k iv blocks) id ctr32EncryptBlocks a kw iv blocks none)
  | cbc {a kw K} {key : K} {dec} (h : CbcSchedule a kw key dec) (iv) (blocks : Slice Block)
      (bytes : Usize) (len : bytes.val = 16 * blocks.length) (hn : bytes.val < 2 ^ 63) :
      VpaesLinked (modeCall (cbc_asm blocks bytes key iv (if dec then 0#i32 else 1#i32)) Prod.fst
        Rind.X86_64.Vpaes.cbcEncrypt a kw iv blocks (some dec))

inductive GhashLinked : {α : Type} → abi.Call I α → Prop where
  | ghash (xi t) (bs : Slice (Std.Array U8 16#usize)) (len : BitVec 64)
      (hne : 0 < bs.length) (hlen : len.toNat = 16 * bs.length) (hobj : len.toNat < 2 ^ 63) :
      GhashLinked (ssse3.invocation xi t bs len)

inductive VaesCbcLinked : {α : Type} → abi.Call I α → Prop where
  | vaesCbc (k token iv) (blocks : CbcBlocks) (hn : 16 * blocks.length ≤ Usize.max / 2) :
      VaesCbcLinked (vaesCbcCall k token iv blocks)

/- Rust enters each linked program with its declared arguments, permissions
and stack space and observes its output locations. Execution, frame and
readback correctness remain proof obligations of each wrapper. -/
axiom sysv_x86_64_call.affine {isa α Code run} {c : abi.Invocation isa α Code run} :
    AffineLinked c → abi.Sound c
axiom sysv_x86_64_call.chacha20 {isa α Code run} {c : abi.Invocation isa α Code run} :
    ChaCha20Linked c → abi.Sound c
axiom sysv_x86_64_call.chacha20poly1305 {isa α Code run} {c : abi.Invocation isa α Code run} :
    ChaCha20Poly1305Linked c → abi.Sound c
axiom sysv_x86_64_call.rsamont {isa α Code run} {c : abi.Invocation isa α Code run} :
    RsaMontLinked c → abi.Sound c

axiom sysv_x86_64_call.vgchacha20 {α} {c : abi.Call VG.X86_64.isa α} :
    VgChaCha20Linked c → abi.Sound c
axiom sysv_x86_64_call.vgchacha20poly1305 {α} {c : abi.Call VG.X86_64.isa α} :
    VgChaCha20Poly1305Linked c → abi.Sound c
axiom sysv_x86_64_call.vgpoly1305 {α} {c : abi.Call VG.X86_64.isa α} :
    VgPoly1305Linked c → abi.Sound c
axiom sysv_x86_64_call.vghmac {α} {c : abi.Call VG.X86_64.isa α} :
    VgHmacLinked c → abi.Sound c

axiom sysv_x86_64_call.argon2 {α} {c : abi.Call I α} :
    Argon2Linked c → abi.Sound c
axiom sysv_x86_64_call.compare {α} {c : abi.Call I α} :
    CompareLinked c → abi.Sound c
axiom sysv_x86_64_call.copyrow {α} {c : abi.Call I α} :
    CopyRowLinked c → abi.Sound c
axiom sysv_x86_64_call.ghash {α} {c : abi.Call I α} :
    GhashLinked c → abi.Sound c
axiom sysv_x86_64_call.keccak {α} {c : abi.Call I α} :
    KeccakLinked c → abi.Sound c
axiom sysv_x86_64_call.mixadd {α} {c : abi.Call I α} :
    MixAddLinked c → abi.Sound c
axiom sysv_x86_64_call.mldsa {α} {c : abi.Call I α} :
    MlDsaLinked c → abi.Sound c
axiom sysv_x86_64_call.sha1 {α} {c : abi.Call I α} :
    Sha1Linked c → abi.Sound c
axiom sysv_x86_64_call.sha256x8 {α} {c : abi.Call I α} :
    Sha256x8Linked c → abi.Sound c
axiom sysv_x86_64_call.vaescbc {α} {c : abi.Call I α} :
    VaesCbcLinked c → abi.Sound c
axiom sysv_x86_64_call.vpaes {α} {c : abi.Call I α} :
    VpaesLinked c → abi.Sound c

end rind.x86_64
