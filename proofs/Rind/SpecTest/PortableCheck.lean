module
public import Rind.SpecTest.Framing
public import Rind.Portable.HmacDispatch
public import Rind.Portable.DigestDispatch
public import Rind.Portable.AesQuicDispatch
public import Rind.Portable.Kdf.Funs
public import Rind.Portable.Compare
public import Rind.ReuseCache
public import Rind.Argon2.Block
@[expose] public section

/-!
# The portable hand models of Rust code, run

Each request runs the models as a caller of rind's API does, through the
translated code between them, and answers every result and every buffer the
call may write. Aeneas names some instances alike in every target's
translation, so no two of those link into one executable, and this one has its
own. `proofs/docs/hand-models.md` lists which request covers which model.
-/

open Aeneas Aeneas.Std Result rind.spec rind.spec.server

namespace rind.spec.portableModel

section
open rind.portable rind.portable.symmetric

deriving instance Repr for high.asn1.Error
deriving instance Repr for error.KeyFormatError
deriving instance Repr for error.Error

def digestOf : String → Except String high.digest.Algorithm
  | "md5" => pure .MD5
  | "sha1" => pure .SHA1
  | "sha256" => pure .SHA256
  | "sha384" => pure .SHA384
  | "sha512" => pure .SHA512
  | "sha512_256" => pure .SHA512_256
  | "sha3_256" => pure .SHA3_256
  | "sha3_384" => pure .SHA3_384
  | "sha3_512" => pure .SHA3_512
  | s => throw s!"no digest {s}"

def hmacOf : String → Except String high.hmac.Algorithm
  | "sha1" => pure .HMAC_SHA1
  | "sha256" => pure .HMAC_SHA256
  | "sha384" => pure .HMAC_SHA384
  | "sha512" => pure .HMAC_SHA512
  | s => throw s!"no HMAC-{s}"

def digestHex (d : high.digest.Digest) : Result String := do
  let s ← high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d
  ok (hexOf s)

/-- `head` hashed at once, `head` and `tail` streamed, then `tail` streamed in
the context the last finish reset. -/
def digest (a : high.digest.Algorithm) (head : Slice U8) (tail : List (Slice U8)) :
    Result String := do
  let once ← high.digest.digest a head
  let c ← high.digest.Context.new a
  let c ← (head :: tail).foldlM high.digest.Context.update c
  let (all, c) ← high.digest.Context.finish_reset c
  let c ← tail.foldlM high.digest.Context.update c
  let rest ← high.digest.Context.finish c
  let answers ← [once, all, rest].mapM digestHex
  ok (String.intercalate " " answers)

/-- `head` signed and `tag` verified against it at once, `head` and `tail`
streamed, then `tail` streamed on after the reset and in an earlier clone. -/
def hmac (a : high.hmac.Algorithm) (key tag head : Slice U8) (tail : List (Slice U8)) :
    Result String := do
  let key ← high.hmac.Key.new a key
  let once ← high.hmac.sign key head
  let checked ← high.hmac.verify key head tag
  let c ← high.hmac.Context.with_key key
  let c ← (head :: tail).foldlM high.hmac.Context.update c
  let copy ← high.hmac.Streaming.Insts.CoreCloneClone.clone c
  let (all, c) ← high.hmac.Context.sign_reset c
  let c ← tail.foldlM high.hmac.Context.update c
  let rest ← high.hmac.Context.sign c
  let copy ← tail.foldlM high.hmac.Context.update copy
  let on ← high.hmac.Context.sign copy
  let answers ← [once, all, rest, on].mapM digestHex
  ok s!"{verdict checked} {String.intercalate " " answers}"

/-- The header-protection statics, in the order `hand.rs` lists them. -/
def quicAlgorithms : List aead.quic.Algorithm := [aead.quic.AES_128, aead.quic.AES_256, aead.quic.CHACHA20]

/-- QUIC's header protection, whose key may be any length. -/
def quicMask (algorithm : aead.quic.Algorithm) (key : Slice U8) (sample : Std.Array U8 16#usize) :
    Result String := do
  let key ← aead.quic.HeaderProtectionKey.new algorithm key
  match key with
  | .Ok key =>
    let mask ← aead.quic.HeaderProtectionKey.mask key sample
    ok s!"1 {hexOf mask.to_slice}"
  | .Err e => ok s!"0 {errorWord e}"

end

section
open rind.portable rind.portable.kdf

deriving instance Repr for kdf.high.asn1.Error
deriving instance Repr for kdf.error.KeyFormatError
deriving instance Repr for kdf.error.Error

/-- HKDF into `out`, then into a QUIC header key, which masks `sample`. -/
def hkdf (a : high.hmac.Algorithm) (salt ikm : Slice U8) (info : Slice (Slice U8)) (out : Slice U8)
    (sample : Std.Array U8 16#usize) : Result String := do
  let salt ← high.hkdf.Salt.new a salt
  let prk ← high.hkdf.Salt.extract salt ikm
  let (r, out) ← high.hkdf.Prk.fill prk info out
  let key ← high.hkdf.Prk.expand SharedStaticAlgorithm.Insts.RindHighHkdfKeyTypeHeaderProtectionKey
    prk info symmetric.aead.quic.CHACHA20
  let mask ← symmetric.aead.quic.HeaderProtectionKey.mask key sample
  ok s!"{verdict r} {hexOf out} {hexOf mask.to_slice}"

/-- PBKDF2 into `out`, then checked against `tag`. The key skips `Secret::new`,
whose choice of verified-garbage's routine the translation leaves opaque. -/
def pbkdf2 (a : high.hmac.Algorithm) (iterations : U32) (password salt out tag : Slice U8) :
    Result String := do
  let key ← high.hmac.Key.new a password
  let key := high.pbkdf2.Keyed.Rind key
  let (r, out) ← high.pbkdf2.Secret.derive key iterations salt out
  let checked ← high.pbkdf2.Secret.verify key iterations salt tag
  ok s!"{verdict r} {hexOf out} {verdict checked}"

end

/-! ## `ReuseCache` -/

open rind.reuseCache

/-- One operation on a cache: which, and what its build returns, `none` if it
panics. -/
abbrev CacheOp := Nat × Option U8

/-- `u8`'s `Default`, 0. -/
abbrev default : core.default.Default U8 := ⟨ok 0#u8⟩

/-- A build that returns its value or panics. -/
def build : core.ops.function.FnOnce (Option U8) Unit U8 where
  call_once v _ := Result.ofOption v .panic

/-- The state `get_or_build` leaves on one thread, as `GetOrBuildLeaves` allows. -/
def afterGetOrBuild (c : ReuseCache U8) (v : Option U8) : ReuseCache U8 :=
  match c.state, v with
  | .unused, _ => { c with state := .usedOnce }
  | .usedOnce, some value => { state := .ready, value }
  | .usedOnce, none => { c with state := .building }
  | _, _ => c

/-- The state `get_or_build_now` leaves on one thread, as `GetOrBuildNowLeaves`
allows. -/
def afterGetOrBuildNow (c : ReuseCache U8) (v : Option U8) : ReuseCache U8 :=
  match c.state, v with
  | .unused, some value | .usedOnce, some value => { state := .ready, value }
  | _, _ => c

/-- The states the requests step through are ones the theorems allow. -/
theorem afterGetOrBuild_leaves (c : ReuseCache U8) (v : Option U8) :
    GetOrBuildLeaves build c v (afterGetOrBuild c v) := by
  rcases c with ⟨_ | _ | _ | _, _⟩ <;> cases v <;>
    simp [GetOrBuildLeaves, afterGetOrBuild, build, Result.ofOption]

theorem afterGetOrBuildNow_leaves (c : ReuseCache U8) (v : Option U8) :
    GetOrBuildNowLeaves build c v (afterGetOrBuildNow c v) := by
  rcases c with ⟨_ | _ | _ | _, _⟩ <;> cases v <;>
    simp [GetOrBuildNowLeaves, afterGetOrBuildNow, build, Result.ofOption]

/-- Runs `ops` on one cache. An operation answers its value, `none`, or `-` if
its build panicked. -/
def reuse (ops : List CacheOp) : Except String String := do
  let start ← modelValue (rind.reuseCache.new default)
  let (_, answers) ← ops.foldlM (fun (c, answers) (op, v) => do
    match op with
    | 0 =>
      let answer := match (get_or_build build c v).match with
        | .ok r => .ok (coreModel.optional (fun x => toString x.val) r)
        | .vis (.fail .panic) _ => .ok "-"
        | _ => .error "get_or_build neither returned nor panicked"
      return (afterGetOrBuild c v, (← answer) :: answers)
    | 1 =>
      let answer := match (get_or_build_now build c v).match with
        | .ok r => .ok (toString r.val)
        | .vis (.fail .panic) _ => .ok "-"
        | _ => .error "get_or_build_now neither returned nor panicked"
      return (afterGetOrBuildNow c v, (← answer) :: answers)
    | _ => return (← modelValue (rind.reuseCache.clone default c), answers))
    (start, [])
  return String.intercalate " " answers.reverse

/-! ## Argon2 -/

section
open rind.argon2

deriving instance Repr for high.asn1.Error
deriving instance Repr for error.KeyFormatError
deriving instance Repr for error.Error

/-- The portable backend's kernel and compares. Its wipe writes bytes. -/
instance : Backend .x86_64 where
  new := ok Rind.Argon2.portableKernel
  compare16 := rind.portable.low.portable.cpu.ct_compare_16
  compareBytes := rind.portable.low.portable.cpu.ct_compare_bytes
  width := .narrow

/-- Argon2id into `out`, then checked against `tag`. -/
def argon2 (memory passes lanes : U32) (password salt out tag : Slice U8) : Result String := do
  let params ← high.argon2.Params.new { memory_kib := memory, passes, lanes }
  match params with
  | .Err e => ok s!"0 {errorWord e}"
  | .Ok params =>
    let secret : high.argon2.Secret := some password
    let (r, out) ← high.argon2.Secret.derive secret params salt out
    let checked ← high.argon2.Secret.verify secret params salt tag
    ok s!"{verdict r} {hexOf out} {verdict checked}"

end

/-! ## The requests -/

def u32 (arg : Arg) : Except String U32 := do
  let n ← nat arg
  if n < 2 ^ 32 then return ⟨BitVec.ofNat 32 n⟩ else throw s!"{n} is not a u32"

/-- A buffer of the length `arg` names, holding what no call writes. -/
def buffer (arg : Arg) : Except String (Slice U8) := do
  let n ← nat arg
  if n > 16385 then throw s!"no {n}-byte buffer"
  coreModel.asSlice (List.replicate n 0xa5#u8)

def cacheOps : List server.Byte → Except String (List CacheOp)
  | [] => pure []
  | op :: value :: rest => do
    if op.toNat > 4 then throw s!"no cache operation {op.toNat}"
    -- 3 and 4 are 0 and 1 with a build that panics.
    let op' := if 2 < op.toNat then (op.toNat - 3, none) else (op.toNat, some ⟨value⟩)
    return op' :: (← cacheOps rest)
  | [_] => throw "a cache operation without its value"

def answer (args : List Arg) (_ : Bool) : Except String String := do
  match args with
  | .text "digest-model" :: a :: head :: tail =>
    modelOutput id (digest (← digestOf a.asText) (← slice head) (← tail.mapM slice))
  | .text "hmac-model" :: a :: key :: tag :: head :: tail =>
    modelOutput id (hmac (← hmacOf a.asText) (← slice key) (← slice tag) (← slice head)
      (← tail.mapM slice))
  | .text "hkdf-model" :: a :: salt :: ikm :: len :: sample :: info =>
    modelOutput id (hkdf (← hmacOf a.asText) (← slice salt) (← slice ikm)
      (← coreModel.asSlice (← info.mapM slice)) (← buffer len) (← arrayN 16#usize sample))
  | [.text "pbkdf2-model", a, iterations, password, salt, len, tag] =>
    modelOutput id (pbkdf2 (← hmacOf a.asText) (← u32 iterations) (← slice password)
      (← slice salt) (← buffer len) (← slice tag))
  | [.text "hp-model", algorithm, key, sample] =>
    let some algorithm := quicAlgorithms[← nat algorithm]? | throw "no such algorithm"
    modelOutput id (quicMask algorithm (← slice key) (← arrayN 16#usize sample))
  | [.text "ct-compare-bytes", a, b] =>
    modelOutput (toString ·.val)
      (rind.portable.low.portable.cpu.ct_compare_bytes (← slice a) (← slice b))
  | [.text "ct-compare-16", a, b] =>
    modelOutput (toString ·.val)
      (rind.portable.low.portable.cpu.ct_compare_16 (← arrayN 16#usize a) (← arrayN 16#usize b))
  | [.text "reuse-cache", ops] => reuse (← cacheOps (← bytes ops))
  | [.text "argon2-model", memory, passes, lanes, password, salt, len, tag] =>
    modelOutput id (argon2 (← u32 memory) (← u32 passes) (← u32 lanes) (← slice password)
      (← slice salt) (← buffer len) (← slice tag))
  | _ => throw s!"no request {args.map Arg.asText}"

end rind.spec.portableModel

open rind.spec in
def main := server.serve "portable-check" portableModel.answer
