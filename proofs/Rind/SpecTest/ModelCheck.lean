module
public import Rind.Sha3
public import Rind.SpecTest.XWing
public import Rind.SpecTest.Framing
public import Rind.ExecWitness
public import Rind.Mcu.WordCast
public import Rind.Argon2.Block
public import Rind.Argon2Avx2.Block
public import Rind.Argon2Avx512.Block
public import Rind.Argon2Ssse3.Block
public import RindIsa.AArch64.Argon2
public import Rind.X86_64.Aes.Funs
public import Rind.X86_64.DerLink
public import Rind.X86_64.Simd
@[expose] public section

open Aeneas Aeneas.Std rind.spec

namespace rind.spec.server

/-- Decode two full registers and return the intrinsic's result in memory order. -/
def binaryVector (n : Nat)
    (op : BitVec (8*n) → BitVec (8*n) → Std.Result (BitVec (8*n)))
    (a b : Arg) : Except String String := do
  let x := (BitVec.fromLEBytes (← bytesN n a)).setWidth (8*n)
  let y := (BitVec.fromLEBytes (← bytesN n b)).setWidth (8*n)
  modelOutput (fun z => hex z.toLEBytes) (op x y)

/-- Check the word cast, which reads the whole words of any input. -/
def polyWords (data : Slice U8) : Std.Result String := do
  let words ← rind.mcu.low.generic.poly1305_32.words.words data
  Std.Result.ok (hex (words.val.flatMap fun w => w.bv.toBEBytes))

/-- Decode the table once for all implementations of a row selection. -/
def tableWords (arg : Arg) : Except String (Slice U64) := do
  let data ← bytes arg
  if data.length % 8 ≠ 0 then throw "partial table word"
  coreModel.asSlice ((vale.chunksUpTo 8 data).map fun b => (⟨(BitVec.fromLEBytes b).setWidth 64⟩ : U64))

def tableHex (words : List U64) := hex (words.flatMap fun w => w.bv.toLEBytes)

namespace ArgonAvx2
open VG rind.x86_64.asm rind.x86_64.argon2avx2asm Rind.X86_64.Argon2Avx2
open rind.argon2.low.generic.argon2 Rind.Argon2.Avx2

def fill (m : VG.Mem) (a : Addr) (b : Argon2Block) :=
  (List.finRange 32).foldl (fun mem i => mem.writeW (ptr a i.val) (load b i)) m

/-- Separate aligned input, output, static and stack regions. -/
def compress (x y : Argon2Block) (old : Option Argon2Block) : Std.Result Argon2Block :=
  let m := fill (fill (fun _ => 0) 1024 x) 2048 y
  let m := old.elim m (fill m 3072)
  let s : S := { lo := 8192, vg := {
    gpr := fun
      | .rsi => 1024 | .rdx => 2048 | .rdi => 3072 | .rsp => 12296
      | .rcx => if old.isSome then 1 else 0
      | _ => 0
    cf := none, sf := none, zf := none, of := none
    mem := (m.writeW 4096 mask24).writeW 4128 mask16
    syms := fun n => if n = rot24Name then 4096 else if n = rot16Name then 4128 else 0
    rd := [⟨1024,2048⟩, ⟨4096,64⟩], wr := [⟨12296,8⟩, ⟨3072,1024⟩] }}
  -- Five enclosing sequences, four loop iterations and three levels in the body.
  match rind.witness.finish I 12 prog s with
  | some t => Std.Result.ok (store (blockAt t.vg.mem 3072))
  | none => Std.Result.fail .panic

end ArgonAvx2

namespace ArgonAvx512
open VG rind.x86_64.asm rind.x86_64.argon2avx512asm Rind.X86_64.Argon2Avx512
open rind.argon2.low.generic.argon2 Rind.Argon2.Avx512

def fill (m : VG.Mem) (a : Addr) (b : Argon2Block) :=
  (List.finRange 16).foldl (fun mem i => mem.writeW (ptr a i.val) (load b i)) m

/-- Separate input, output and stack regions. -/
def compress (x y : Argon2Block) (old : Option Argon2Block) : Std.Result Argon2Block :=
  let m := fill (fill (fun _ => 0) 1024 x) 2048 y
  let s : S := { lo := 8192, vg := {
    gpr := fun
      | .rsi => 1024 | .rdx => 2048 | .rdi => 3072 | .rsp => 12296
      | .rcx => if old.isSome then 1 else 0
      | _ => 0
    cf := none, sf := none, zf := none, of := none
    mem := old.elim m (fill m 3072)
    rd := [⟨1024,2048⟩], wr := [⟨12296,8⟩, ⟨3072,1024⟩] }}
  -- Five enclosing sequences, two loop iterations and three levels in the body.
  match rind.witness.finish I 10 prog s with
  | some t => Std.Result.ok (store (blockAt t.vg.mem 3072))
  | none => Std.Result.fail .panic

end ArgonAvx512

namespace ArgonSsse3
open Rind.X86_64.Argon2Avx2 (rot24Name rot16Name)
open VG rind.x86_64.asm rind.x86_64.argon2ssse3asm Rind.X86_64.Argon2Ssse3
open rind.argon2.low.generic.argon2 Rind.Argon2.Ssse3

def fill (m : VG.Mem) (a : Addr) (b : Argon2Block) :=
  (List.finRange 64).foldl (fun mem i => mem.writeW (ptr a i.val) (load b i)) m

/-- Separate aligned input, output, static and stack regions. -/
def compress (x y : Argon2Block) (old : Option Argon2Block) : Std.Result Argon2Block :=
  let m := fill (fill (fun _ => 0) 1024 x) 2048 y
  let m := old.elim m (fill m 3072)
  let s : S := { lo := 8192, vg := {
    gpr := fun
      | .rsi => 1024 | .rdx => 2048 | .rdi => 3072 | .rsp => 12296
      | .rcx => if old.isSome then 1 else 0
      | _ => 0
    cf := none, sf := none, zf := none, of := none
    mem := (m.writeW 4096 mask24).writeW 4128 mask16
    syms := fun n => if n = rot24Name then 4096 else if n = rot16Name then 4128 else 0
    rd := [⟨1024,2048⟩, ⟨4096,64⟩], wr := [⟨12296,8⟩, ⟨3072,1024⟩] }}
  -- Five enclosing sequences, eight loop iterations and three levels in the body.
  match rind.witness.finish I 16 prog s with
  | some t => Std.Result.ok (store (blockAt t.vg.mem 3072))
  | none => Std.Result.fail .panic

end ArgonSsse3

open rind.argon2.low.generic.argon2 in
/-- Run the entire AArch64 compression program with separate block and stack regions. -/
def argonArm (sha : Bool) (x y : Argon2Block) (old : Option Argon2Block) : Std.Result Argon2Block :=
  let m := ArgonSsse3.fill (ArgonSsse3.fill (fun _ => 0) 1024 x) 2048 y
  let s : Rind.AArch64.State := { x29 := 0, vg := {
    gpr := fun
      | .x0 => 3072 | .x1 => 1024 | .x2 => 2048
      | .x3 => if old.isSome then 1 else 0
      | _ => 0
    sp := 8192
    mem := old.elim m (ArgonSsse3.fill m 3072)
    rd := [⟨1024,2048⟩], wr := [⟨3072,1024⟩, ⟨8192 - 2128,2128⟩] }}
  match rind.witness.finish Rind.AArch64.isa 12 (Rind.AArch64.Argon2.prog sha) s with
  | some t => Std.Result.ok (Rind.Argon2.Ssse3.store (rind.x86_64.argon2ssse3asm.blockAt t.vg.mem 3072))
  | none => Std.Result.fail .panic

open rind.argon2.low.generic.argon2 Rind.Argon2 in
/-- Run every Argon2 compression driver with the same destination mode. -/
def argonBlock (x y : Argon2Block) (old : Option Argon2Block) : Std.Result String := do
  let results ← [Rind.Argon2.portableCompress, ArgonAvx2.compress, ArgonAvx512.compress, ArgonSsse3.compress,
    argonArm false, argonArm true].mapM fun f => f x y old
  Std.Result.ok (String.intercalate " " (results.map fun b => tableHex b.val))

def argonInput (arg : Arg) : Except String rind.argon2.low.generic.argon2.Argon2Block := do
  let words ← tableWords arg
  if h : words.val.length = 128 then return Std.Array.from words.val h
  else throw "invalid Argon2 block"

open rind.x86_64.aes.low.x86_64 rind.x86_64.low.x86_64.aes Aeneas.Std.Result in
/-- Expand the keys with translated code without fabricating a CPU feature token. -/
def hwKey (key : List U8) : Std.Result HwKey := do
  match key.length with
  | 16 =>
    let ks ← aes.aes128_expand (coreModel.array 16#usize key) (Std.Array.repeat 11#usize 0)
    ok (.Aes128 ⟨Std.Array.make _ (ks.val.map simd.storeBytes) (by simp), Std.Array.repeat 64#usize 0#u8, 9#u32⟩)
  | 24 =>
    let ks ← aes.aes192_expand (coreModel.array 24#usize key)
    ok (.Aes192 ⟨Std.Array.make _ (ks.val.map simd.storeBytes) (by simp), Std.Array.repeat 32#usize 0#u8, 11#u32⟩)
  | 32 =>
    let ks ← aes.aes256_expand (coreModel.array 32#usize key) (Std.Array.repeat 15#usize 0)
    ok (.Aes256 ⟨Std.Array.make _ (ks.val.map simd.storeBytes) (by simp), 13#u32⟩)
  | _ => fail .panic

open rind.x86_64.aes.low.x86_64 rind.vale rind.simd Aeneas.Std.Result in
/-- Both directions take independent inputs from Rust, including the short path. -/
def gcmKernels (key : Slice U8) (iv : Std.Array U8 12#usize) (aad plain cipher : Slice U8) :
    Std.Result String := do
  let hw ← hwKey key.val
  let sw ← aes_nohw.NohwKey.new key
  let h ← aes.HwKey.encrypt_block hw (Std.Array.repeat 16#usize 0#u8)
  let powers ← ghash.ClmulTable.impl.powers ⟨reverseBytesQuad32 (loadBytes h.val)⟩
  let y0 ← aes_gcm.counter_block iv
  let results ← [rind.x86_64.low.x86_64.aes.AesKey.Hw hw, .Nohw sw].mapM fun k => do
    let (tag, c) ← aes_gcm.tagged_from true k (.Clmul ⟨powers⟩) y0 aad plain
    let (check, m) ← aes_gcm.tagged_from false k (.Clmul ⟨powers⟩) y0 aad cipher
    ok (String.intercalate " " [hex (ofU8 c.val), hex (ofU8 tag.val), hex (ofU8 m.val), hex (ofU8 check.val)])
  ok (String.intercalate " " results)

/-! ## ML-KEM -/

open Spec.MLKEM in
def paramOf : String → Except String ParameterSet
  | "512" => pure .ML_KEM_512
  | "768" => pure .ML_KEM_768
  | "1024" => pure .ML_KEM_1024
  | s => throw s!"no ML-KEM-{s}"

def vec (n : Nat) (b : List Byte) : Except String (Spec.𝔹 n) :=
  if h : b.length = n then pure ⟨b.toArray, by simpa using h⟩
  else throw s!"{b.length} bytes, not {n}"


/-! ## DER -/

section
open rind.x86_64 Aeneas.Std.Result

deriving instance Repr for high.asn1.Error
deriving instance Repr for error.KeyFormatError
deriving instance Repr for error.Error

/-- A private key, and whether the container held a public key and which. -/
def pairHex (secret : Slice U8) : Option (Slice U8) → String
  | none => s!"{hexOf secret} 0 -"
  | some pub => s!"{hexOf secret} 1 {hexOf pub}"

/-- The key a container holds, before its loader checks it. -/
def derKey (container curve : String) (der : Slice U8) : Except String String := do
  let ec := match curve with
    | "p256" => high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid
    | "p384" => high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid
    | "p521" => high.curve.P521.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid
    | "ed25519" => high.asn1.oid.id_ed25519
    | "x25519" => high.asn1.oid.id_X25519
    | _ => fail .panic
  let sec1 : core.result.Result high.sec1.Decoded error.Error → String :=
    outcome fun d => pairHex d.private_key d.public_key
  modelOutput id do
    let oid ← ec
    match container, curve.startsWith "p" with
    | "spki", _ =>
      let r ← high.spki.decode der (.from [oid] (by simp; scalar_tac)) none
      ok (outcome hexOf r)
    | "sec1", _ =>
      let r ← high.sec1.decode der oid
      ok (sec1 r)
    | "pkcs8", true =>
      let r ← high.sec1.decode_pkcs8 der oid
      ok (sec1 r)
    | "pkcs8", false =>
      let r ← high.pkcs8.decode_curve der oid
      ok (outcome (fun (secret, pub) => pairHex secret pub) r)
    | _, _ => fail .panic

end

def modelAnswer (args : List Arg) (binary : Bool) : Except String String := do
  match args with
  | [.text "poly-words", data] =>
    modelOutput id (polyWords (← coreModel.asSlice (toU8 (← bytes data))))
  | [.text "argon-block", x, y, old] =>
    let dest ← if (← bytes old).isEmpty then pure none else some <$> argonInput old
    modelOutput id (argonBlock (← argonInput x) (← argonInput y) dest)
  | [.text "pshufb", a, b] => binaryVector 16 core.core_arch.x86.ssse3._mm_shuffle_epi8 a b
  | [.text "vpshufb512", a, b] => binaryVector 64 core.core_arch.x86.avx512bw._mm512_shuffle_epi8 a b
  | [.text "pclmulqdq", imm, a, b] =>
    let i ← nat imm
    unless i < 256 do throw "expected an 8-bit immediate"
    binaryVector 16 (core.core_arch.x86.pclmulqdq._mm_clmulepi64_si128 ⟨BitVec.ofNat 32 i⟩) a b
  | [.text "der-model", container, curve, der] =>
    derKey container.asText curve.asText (← slice der)
  | [.text "gcm-kernels", key, iv, aad, m, c] =>
    let slice := fun arg => do coreModel.asSlice (toU8 (← bytes arg))
    modelOutput id (gcmKernels (← slice key) (coreModel.array 12#usize (toU8 (← bytesN 12 iv)))
      (← slice aad) (← slice m) (← slice c))
  | [.text "sha3_256-symcrypt", m] => return hex (Spec.SHA3.sha3_256 (toB (← bytes m))).toList
  | [.text "shake128-symcrypt", m, n] => return hex (Spec.SHA3.shake128 (toB (← bytes m)) (← outputLength binary n)).toList
  | [.text "mlkem-keygen", set, d, z] =>
    let p ← paramOf set.asText
    let (ek, dk) := Spec.MLKEM.KeyGen_internalC p (← vec 32 (← bytes d)) (← vec 32 (← bytes z))
    return s!"{hex ek.toList} {hex dk.toList}"
  | [.text "mlkem-encaps", set, ek, m] =>
    let p ← paramOf set.asText
    let ek ← vec _ (← bytes ek)
    let m ← vec 32 (← bytes m)
    if Spec.MLKEM.Encaps.KeyCheck p ek then
      let (K, c) := Spec.MLKEM.Encaps_internalC p ek m
      return s!"{hex K.toList} {hex c.toList}"
    else return "badkey"
  | [.text "mlkem-decaps", set, dk, c] =>
    let p ← paramOf set.asText
    let dk ← vec _ (← bytes dk)
    match Spec.MLKEM.DecapsC p dk (← vec _ (← bytes c)) with
    | some K => return hex K.toList
    | none => return "badkey"
  -- X-Wing over RFC 7748's ladder, as `x25519` runs it.
  | [.text "xwing-keygen", sk] =>
    return hex (xwing.publicKeyC (rfcx25519 · 9) (← vec 32 (← bytes sk))).toList
  | [.text "xwing-encaps", pk, eseed] =>
    match xwing.encapsulateDerandC rfcx25519 (rfcx25519 · 9) (← vec 1216 (← bytes pk)) (← vec 64 (← bytes eseed)) with
    | some (ss, ct) => return s!"{hex ss.toList} {hex ct.toList}"
    | none => return "badkey"
  | [.text "xwing-decaps", sk, ct] =>
    return hex (xwing.decapsulateC rfcx25519 (rfcx25519 · 9) (← vec 1120 (← bytes ct)) (← vec 32 (← bytes sk))).toList
  | [op, a, b, x, y] =>
    rind.spec.coreModel.answer hex op.asText (toU8 (← bytes a)) (toU8 (← bytes b))
      (← nat x) (← nat y)
  | _ => throw s!"no request {args.map Arg.asText}"


end rind.spec.server

open rind.spec.server in
def main := serve "model-check" modelAnswer
