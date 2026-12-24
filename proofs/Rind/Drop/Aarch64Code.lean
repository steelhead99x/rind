module
public import Rind.Drop.Aarch64
public import Rind.Drop.Blocks
@[expose] public section

/-!
# The AArch64 release drops proven on Arm's Sail model

`code` is the release build's own machine code, every word and relocation.
`proofs/DropCheck.lean` requires the release ELF to hold it, as
`admin/drop-glue`'s `code` mode prints it without decoding. After a Rust or
LLVM change alters it, copy the words that check prints.
`Rind.Drop.Aarch64Witness` has an image that loads it.
-/

namespace Rind.Drop.AArch64
open VG ArmPilot ArmPilot.Routine

abbrev tail (off : Nat) (sym : String) : Rind.AArch64.Reloc := ⟨off, "R_AARCH64_JUMP26", sym, 0⟩
abbrev call (off : Nat) (sym : String) : Rind.AArch64.Reloc := ⟨off, "R_AARCH64_CALL26", sym, 0⟩

/-- `stp x29, x30, [sp, #-32]!`, `str x19, [sp, #16]`, `mov x29, sp`,
`mov x19, x0`: a frame that keeps the value's address across calls. -/
def save : List Nat := [0xa9be7bfd, 0xf9000bf3, 0x910003fd, 0xaa0003f3]
/-- `mov x0, x19` -/
def self : Nat := 0xaa1303e0
/-- `ldr x19, [sp, #16]`, `ldp x29, x30, [sp], #32` -/
def restore : List Nat := [0xf9400bf3, 0xa8c27bfd]

/-- The glue of a type whose drops of itself and of a field each wipe: it
calls `outer` and tail-calls `inner`. -/
def twice (entry outer inner : String) : Fun where
  name := "drop_" ++ entry
  words := save ++ [0x94000000, self] ++ restore ++ [0x14000000]
  relocs := [call 16 outer, tail 32 inner]

/-- An SLH-DSA `f` key's glue: a wipe of the `n` bytes at `2 * n`, and one of
the `2 * n` before them. -/
def slh (set : String) (n : Nat) : Fun where
  name := "drop_slh_dsa_" ++ set
  words := save ++ [0x91000000 + 0x800 * n, 0x52800001 + 0x20 * n, 0x94000000, self, 0x52800001 + 0x40 * n] ++
    restore ++ [0x14000000]
  relocs := [call 24 zeroName, tail 44 zeroName]

/-- An AES key's glue: it calls `outer`, then drops the fallback `soft`, 16
bytes in, if the first byte says the key is one: `ldrb w8, [x19]`,
`cbz w8, 1f`, `add x0, x19, #16`. The drops before it wiped that byte to zero. -/
def aes (outer soft : String) : Fun where
  name := "drop_aes"
  words := save ++ [0x94000000, 0x39400268, 0x340000a8, 0x91004260] ++ restore ++ [0x14000000] ++ restore ++ [0xd65f03c0]
  relocs := [call 16 outer, tail 40 soft]

/-- The glue of an AES mode's key, which calls the mode's own drop first. -/
def aesMode (mode outer inner soft : String) : Fun where
  name := "drop_aes_" ++ mode
  words := save ++ [0x94000000, self, 0x94000000, 0x39400268, 0x340000a8, 0x91004260] ++ restore ++ [0x14000000] ++
    restore ++ [0xd65f03c0]
  relocs := [call 16 outer, call 24 inner, tail 48 soft]

/-- `mov w1, #n` -/
def len (n : Nat) : Nat := 0x52800001 + 0x20 * n
/-- `mov w8, #off` and `add x0, x<n>, x8`, for an offset too large for one `add`. -/
def far (off : Nat) : Nat := 0x52800008 + 0x20 * off
def past (n : Nat) : Nat := 0x8b080000 + 0x20 * n

/-- An RSA private key's glue: it calls `outer`, then the key's own drop, and
wipes its nine other numbers. -/
def rsa (entry outer : String) : Fun where
  name := "drop_rsa_" ++ entry
  words := save ++ [0x94000000, self, 0x94000000] ++
    [0x91206260, len 520, 0x94000000, 0x91288260, len 520, 0x94000000, 0x9130a260, len 1032, 0x94000000] ++
    [4144, 4664, 5184, 5704, 6224].flatMap (fun off => [far off, len 520, past 19, 0x94000000]) ++
    [far 6744, past 19, len 520] ++ restore ++ [0x14000000]
  relocs := [call 16 outer, call 24 "<rind::mid::rsa_priv::RsaPrivateKey as core::ops::drop::Drop>::drop"] ++
    [36, 48, 60, 76, 92, 108, 124, 140].map (call · zeroName) ++ [tail 164 zeroName]

/-- An RSA key type's own drop, which wipes its public key. -/
def rsaDrop (ty : String) : Fun where
  name := "<" ++ ty ++ " as core::ops::drop::Drop>::drop"
  words := [far 7296, len 3176, past 0, 0x14000000]
  relocs := [tail 12 zeroName]

/-! ## Drops that free -/

/-- A word, or a branch to a symbol. -/
inductive Item where
  | word (w : Nat)
  | call (sym : String)
  | tail (sym : String)

instance : Coe Nat Item := ⟨.word⟩
instance (n : Nat) : OfNat Item n := ⟨.word n⟩
instance : Coe (List Nat) (List Item) := ⟨List.map .word⟩

def join (pieces : List (List Item)) : List Item := pieces.flatten

def Fun.of (name : String) (pieces : List (List Item)) : Fun where
  name := name
  words := (join pieces).map fun | .word w => w | .call _ => 0x94000000 | .tail _ => 0x14000000
  relocs := (join pieces).zipIdx.filterMap fun
    | (.word _, _) => none
    | (.call s, i) => some (call (4 * i) s)
    | (.tail s, i) => some (tail (4 * i) s)

/-- `mov x<d>, x<m>`, `ldr x<t>, [x<n>, #off]`, `str xzr, [x<n>, #off]`, the
same of `wzr`, and `cbz x<t>`, `n` words on. -/
def mov (d m : Nat) : Nat := 0xaa0003e0 + 0x10000 * m + d
def ldr (t n off : Nat) : Nat := 0xf9400000 + 0x400 * (off / 8) + 0x20 * n + t
def strz (n off : Nat) : Nat := 0xf900001f + 0x400 * (off / 8) + 0x20 * n
def strzw (n off : Nat) : Nat := 0xb900001f + 0x400 * (off / 4) + 0x20 * n
def cbz (t n : Nat) : Nat := 0xb4000000 + 0x20 * n + t
/-- `mov w2, #n` -/
def align (n : Nat) : Nat := 0x52800002 + 0x20 * n
def ret : Nat := 0xd65f03c0

/-- `x0` as `off` past `x<n>`, as LLVM adds it. -/
def at' (n off : Nat) : List Nat :=
  if off = 0 then [mov 0 n] else if off < 4096 then [0x91000000 + 0x400 * off + 0x20 * n]
  else if off % 4096 = 0 then [0x91400000 + 0x400 * (off / 4096) + 0x20 * n] else [far off, past n]

def wipeAt (n off size : Nat) : List Item := join [at' n off, [len size, .call zeroName]]

/-- `stp x29, x30, [sp, #-32]!`, `stp x20, x19, [sp, #16]`, `mov x29, sp`, and its end. -/
def save2 : List Nat := [0xa9be7bfd, 0xa9014ff4, 0x910003fd]
def restore2 : List Nat := [0xa9414ff4, 0xa8c27bfd]
/-- `stp x29, x30, [sp, #-48]!`, `str x21, [sp, #16]`, `stp x20, x19, [sp, #32]`, `mov x29, sp`, and its end. -/
def save3 : List Nat := [0xa9bd7bfd, 0xf9000bf5, 0xa9024ff4, 0x910003fd]
def restore3 : List Nat := [0xa9424ff4, 0xf9400bf5, 0xa8c37bfd]

/-- Frees the `size` bytes at `x0`, at `al`. -/
def dealloc (size al : Nat) : List Item := [len size, align al, .call deallocName]

/-- The drop of an Argon2 secret or a PKCS#8 document: what its own drop left,
which is nothing, is freed again. -/
def boxedBytes (entry ty : String) : Fun := .of ("drop_" ++ entry)
  [save, [.call ("<" ++ ty ++ " as core::ops::drop::Drop>::drop"), ldr 0 19 0, cbz 0 7, ldr 1 19 8, cbz 1 5, align 1],
   restore, [.tail deallocName], restore, [ret]]

/-- The drop of a type of `size` bytes that starts with an AEAD key. It frees
the key's table of powers if the key is AES-GCM (`tbnz w8, #0` of the first
byte) and has one (`cmp w8, #2`, `b.eq` of byte 480). -/
def cipher (ty : String) (size : Nat) : Fun := .of ("<" ++ ty ++ " as core::ops::drop::Drop>::drop")
  [[0x39400008, 0x370002a8, 0x39478008, 0x7100091f, 0x54000240], save2, [ldr 19 0 488, strz 0 488, cbz 19 10, mov 20 0],
   wipeAt 19 0 448, [self], dealloc 448 64, [mov 0 20], restore2, [len size, .tail zeroName]]

/-- An HPKE context's glue: its own drop, its key's and its exporter's two. -/
def hpke (entry ty : String) : Fun := .of ("drop_hpke_" ++ entry)
  [save, [.call ("<rind::high::hpke::" ++ ty ++ " as core::ops::drop::Drop>::drop"), self,
    .call "<rind::aead::Inner as core::ops::drop::Drop>::drop"], at' 19 544,
   [.call "<rind::high::hpke::Exporter as core::ops::drop::Drop>::drop"], at' 19 544, restore,
   [.tail "<rind::high::hmac::Keyed as core::ops::drop::Drop>::drop"]]

/-- An ML-DSA key pair's polynomials at `off`, if any: `lsl x1, x8, #10`. -/
def matrix (n off skip : Nat) : List Nat := [ldr 0 n off, cbz 0 (skip + 2), ldr 8 19 (off + 8), cbz 8 skip, 0xd376d501, align 32]

def expansion (set : String) : String := "<rind::mid::mldsa::PublicKey<rind::mid::mldsa::MlDsa" ++ set ++ ">>::free_expansion"

/-- `free_expansion`, which also resets the pointer and, with `str wzr`, the flag after it. -/
def freeExpansion (set : String) (off : Nat) : Fun := .of (expansion set)
  [save, matrix 0 off 4, [.call deallocName, strz 19 off, strzw 19 (off + 16)], restore, [ret]]

/-- An ML-DSA key pair's drop of itself, `pub` and `priv` bytes, up to the public matrix. -/
def mlDsaDrop (set : String) (pub priv : Nat) : List Item :=
  join [[.call (expansion set)], wipeAt 19 0 pub, at' 19 (pub + priv - 56), [.call "<rind::mid::mldsa::Polys>::free"], wipeAt 19 pub priv]

def mlDsaPair (set : String) (pub priv : Nat) : Fun := .of ("drop_ml_dsa_key_pair_" ++ set)
  [save, mlDsaDrop set pub priv, matrix 19 (pub - 24) 6, restore, [.tail deallocName], restore, [ret]]

/-- The same of one in a block, which it frees. -/
def mlDsaBoxed (set : String) (pub priv : Nat) : Fun := .of ("drop_boxed_ml_dsa_" ++ set)
  [save.take 3, [ldr 19 0 0, self], mlDsaDrop set pub priv, matrix 19 (pub - 24) 4, [.call deallocName, self, len (pub + priv), align 8],
   restore, [.tail deallocName]]

/-- The decoded polynomials of an ML-KEM key: the parts wiped, in order, and the block's size. -/
structure Kem where
  parts : List (Nat × Nat)
  size : Nat

def kem512 : Kem := ⟨[(2048, 1024), (0, 2048)], 3072⟩
def kem768 : Kem := ⟨[(0, 1536), (1536, 4608)], 6144⟩
def kem1024 : Kem := ⟨[(8192, 2048), (0, 8192)], 10240⟩

/-- Wipes and frees the block at `x<n>`. -/
def Kem.clear (k : Kem) (n : Nat) : List Item :=
  join [k.parts.flatMap (fun (off, size) => wipeAt n off size), [mov 0 n], dealloc k.size 32]

/-- The same of the block at `off` past `x<n>`, if there is one. -/
def Kem.lose (k : Kem) (n off : Nat) : List Item := join [[ldr 20 n off, strz n off, cbz 20 11], k.clear 20]

/-- Frees what `lose` left there, which is nothing. -/
def Kem.again (k : Kem) (off : Nat) : List Item := join [[ldr 0 19 off, cbz 0 4], dealloc k.size 32]
def Kem.last (k : Kem) (off : Nat) : List Item :=
  join [[ldr 0 19 off, cbz 0 6, len k.size, align 32], restore2, [.tail deallocName], restore2, [ret]]

/-- An ML-KEM decapsulation key's glue: its seed, its own polynomials and
bytes, and its encapsulation key's, `ek` bytes at `off`. -/
def Kem.decaps (k : Kem) (name : String) (off ek : Nat) : Fun := .of name
  [save2, [len 72, mov 19 0, .call zeroName], k.lose 19 (off - 16), wipeAt 19 72 (off - 72), k.again (off - 16),
   k.lose 19 (off + ek - 16), wipeAt 19 off ek, k.last (off + ek - 16)]

def Kem.encaps (k : Kem) (name : String) (ek : Nat) : Fun := .of name
  [save2, [ldr 20 0 (ek - 16), mov 19 0, strz 0 (ek - 16), cbz 20 11], k.clear 20, wipeAt 19 0 ek, k.last (ek - 16)]

/-- A key table's `free` of a box of an encapsulation key. -/
def Kem.boxEncaps (k : Kem) (set : String) (ek : Nat) : Fun := .of ("box_encapsulation_key_" ++ set)
  [save2, [ldr 19 0 0, strz 0 0, cbz 19 28], k.lose 19 (ek - 16), wipeAt 19 0 ek, k.again (ek - 16), [self, len ek, align 8],
   restore2, [.tail deallocName], restore2, [ret]]

/-- And of a decapsulation key, which calls the key's own glue. -/
def boxDecaps (set ty : String) (size : Nat) : Fun := .of ("box_decapsulation_key_" ++ set)
  [save.take 3, [ldr 19 0 0, strz 0 0, cbz 19 9, self, .call ("core::ptr::drop_glue::<rind::high::kem::DecapsulationKey<" ++ ty ++ ">>"),
    self, len size, align 8], restore, [.tail deallocName], restore, [ret]]

/-- The accessor of a `rind::KeyPair` variant, the address of the payload at
`off` where the first byte is `k`, or null: `ldrb w8, [x0], #off`,
`cmp w8, #k`, `csel x0, x0, xzr, eq`, `ret`. -/
def accessor (variant : String) (k off : Nat) : Fun where
  name := "variant_key_pair_" ++ variant
  words := [0x38400408 + 0x1000 * off, 0x7100011f + 0x400 * k, 0x9a9f0000, 0xd65f03c0]

/-- A certificate, the symbol it is of, and the bytes of stack its code uses. -/
structure Entry where
  glue : String
  symbol : String
  room : Nat

/-- Entries that tail-call their type's `Drop::drop`, or that LLVM inlined it
into, and that tail-calls the wipe. -/
def leaves : List String :=
  ["aead_randomized_nonce_key", "aead_sealer", "aes_kek", "agreement_scalar", "chacha20",
   "ecdsa_key_pair", "ecdsa_scalar", "ed25519_seed", "hkdf_prk", "hkdf_salt", "hmac",
   "hmac_context", "hpke_private_key_bytes", "kem_decapsulation_key_bytes_512",
   "kem_decapsulation_key_bytes_768", "kem_decapsulation_key_bytes_1024", "kem_message",
   "kem_seed_512", "kem_seed_768", "kem_seed_1024", "kem_seed_xwing", "kem_shared_secret_512",
   "kem_shared_secret_768", "kem_shared_secret_1024", "kem_shared_secret_xwing", "ml_dsa_seed",
   "private", "sec1", "secret"]

/-- Entries that keep a frame to wipe more than once. -/
def framed : List String :=
  ["aes", "aes_cbc_decrypting_key", "aes_cbc_encrypting_key", "aes_ctr", "ed25519", "hpke_exporter",
   "pbkdf2_secret", "quic_header_protection_key",
   "slh_dsa_sha2_128f", "slh_dsa_sha2_192f", "slh_dsa_sha2_256f",
   "slh_dsa_shake128f", "slh_dsa_shake192f", "slh_dsa_shake256f"]

/-- Entries that keep a frame and call a function that keeps its own. -/
def nested : List String := ["rsa_decrypting_key", "rsa_key_pair"]

/-- Entries that free heap blocks, and the stack each uses. -/
def freeing : List (String × Nat) :=
  [("aead_key", 32), ("gcm_key", 32), ("hpke_recipient", 64), ("hpke_sender", 64),
   ("argon2_secret", 80), ("pkcs8", 80),
   ("ml_dsa_key_pair_44", 80), ("ml_dsa_key_pair_65", 80), ("ml_dsa_key_pair_87", 80),
   ("boxed_ml_dsa_44", 80), ("boxed_ml_dsa_65", 80), ("boxed_ml_dsa_87", 80), ("boxed_rsa_key_pair", 64),
   ("kem_encapsulation_key_512", 32), ("kem_encapsulation_key_768", 32), ("kem_encapsulation_key_1024", 32),
   ("kem_encapsulation_key_xwing", 64),
   ("kem_decapsulation_key_512", 32), ("kem_decapsulation_key_768", 32), ("kem_decapsulation_key_1024", 32),
   ("kem_decapsulation_key_xwing", 64)]

/-- The `free`s that HPKE's key tables point to, of an 8-byte box of a key. -/
def boxes : List (String × Nat) :=
  [("box_encapsulation_key_ml_kem512", 32), ("box_encapsulation_key_ml_kem768", 32),
   ("box_encapsulation_key_ml_kem1024", 32), ("box_encapsulation_key_xwing", 32),
   ("box_decapsulation_key_ml_kem512", 64), ("box_decapsulation_key_ml_kem768", 64),
   ("box_decapsulation_key_ml_kem1024", 64), ("box_decapsulation_key_xwing", 64)]

/-- The exported entries of `admin/drop-glue.rs` proven here, and the boxes. -/
def entries : List Entry :=
  (leaves.map (·, 0) ++ framed.map (·, 32) ++ nested.map (·, 64) ++ freeing).map (fun (e, room) => ⟨e, "drop_" ++ e, room⟩) ++
    boxes.map fun (e, room) => ⟨e, e, room⟩

/-- What the value of an entry is. An AES-GCM key has its table where its
first byte's low bit is clear and byte 480 is not 2. -/
def shape (e : String) (size : Nat) : Shape :=
  ⟨size, blocks [{ base := [488], size := .const 448, align := 64
                   tags := [{ off := 0, k := 0, is := true, mask := 1 }, { off := 480, k := 2, is := false }] }] 10472 e⟩

/-- `drop_glue::<Box<rsa::KeyPair>>`, and X-Wing's `free_decoded`. -/
def boxedRsa : String :=
  "_RINvNtC4core3ptr9drop_glueINtNtC5alloc5boxed3BoxNtNtNtNtC4rind4high9signature3rsa7KeyPairEEC9drop_glue"
def freeDecoded : String := "<rind::high::kem::XWing as rind::high::kem::Algorithm>::free_decoded"

/-- Those entries, every function they name but the wipe and `__rust_dealloc`,
and the enums' accessors. -/
def code : List Fun :=
  [aes "<rind::low::aarch64::aes::AesKey as core::ops::drop::Drop>::drop"
     "<rind::low::aarch64::vpaes_armv8::VpaesKey as core::ops::drop::Drop>::drop",
   aesMode "cbc_decrypting_key" "<rind::mid::aes_cbc::AesCbcDecryptingKey as core::ops::drop::Drop>::drop"
     "<rind::low::aarch64::aes::AesDecKey as core::ops::drop::Drop>::drop"
     "<rind::low::aarch64::vpaes_armv8::VpaesDecKey as core::ops::drop::Drop>::drop",
   aesMode "cbc_encrypting_key" "<rind::mid::aes_cbc::AesCbcEncryptingKey as core::ops::drop::Drop>::drop"
     "<rind::low::aarch64::aes::AesKey as core::ops::drop::Drop>::drop"
     "<rind::low::aarch64::vpaes_armv8::VpaesKey as core::ops::drop::Drop>::drop",
   aesMode "ctr" "<rind::mid::aes::AesCtr as core::ops::drop::Drop>::drop"
     "<rind::low::aarch64::aes::AesKey as core::ops::drop::Drop>::drop"
     "<rind::low::aarch64::vpaes_armv8::VpaesKey as core::ops::drop::Drop>::drop",
   twice "ed25519" "<rind::high::signature::ed25519::KeyPair as core::ops::drop::Drop>::drop"
     "<rind::mid::ed25519::SigningKey as core::ops::drop::Drop>::drop",
   twice "hpke_exporter" "<rind::high::hpke::Exporter as core::ops::drop::Drop>::drop"
     "<rind::high::hmac::Keyed as core::ops::drop::Drop>::drop",
   -- `tbz w8, #0` on the wiped tag, past a `ret` and to the inner key's drop.
   { name := "drop_pbkdf2_secret",
     words := save ++ [0x94000000, 0x39400268, 0x36000088] ++ restore ++ [0xd65f03c0, 0x91002260] ++ restore ++ [0x14000000],
     relocs := [call 16 "<rind::high::pbkdf2::Secret as core::ops::drop::Drop>::drop",
       tail 52 "<rind::high::hmac::Keyed as core::ops::drop::Drop>::drop"] },
   { name := "drop_quic_header_protection_key",
     words := save ++ [0x94000000, 0x39400268, 0x360000a8, 0x91002260] ++ restore ++ [0x14000000, 0x91004260, 0x94000000,
       0x39404268, 0x340000a8, 0x91008260] ++ restore ++ [0x14000000] ++ restore ++ [0xd65f03c0],
     relocs := [call 16 "<rind::aead::quic::Key as core::ops::drop::Drop>::drop",
       tail 40 "<rind::mid::chacha20::ChaCha20 as core::ops::drop::Drop>::drop",
       call 48 "<rind::low::aarch64::aes::AesKey as core::ops::drop::Drop>::drop",
       tail 72 "<rind::low::aarch64::vpaes_armv8::VpaesKey as core::ops::drop::Drop>::drop"] },
   rsa "decrypting_key" "<rind::high::oaep::DecryptingKey as core::ops::drop::Drop>::drop",
   rsa "key_pair" "<rind::high::signature::rsa::KeyPair as core::ops::drop::Drop>::drop",
   slh "sha2_128f" 32,
   slh "sha2_192f" 48,
   slh "sha2_256f" 64,
   slh "shake128f" 32,
   slh "shake192f" 48,
   slh "shake256f" 64,
   { name := "drop_aead_randomized_nonce_key",
     words := [0x14000000], relocs := [tail 0 "<rind::mid::xchacha20poly1305::XChaCha20Poly1305 as core::ops::drop::Drop>::drop"] },
   { name := "drop_aead_sealer",
     words := [0x14000000], relocs := [tail 0 "<rind::aead::Sealer as core::ops::drop::Drop>::drop"] },
   { name := "drop_aes_kek",
     words := [0x14000000], relocs := [tail 0 "<rind::mid::aes_kw::AesKek as core::ops::drop::Drop>::drop"] },
   { name := "drop_agreement_scalar",
     words := [0x14000000], relocs := [tail 0 "<rind::high::agreement::Scalar as core::ops::drop::Drop>::drop"] },
   { name := "drop_chacha20",
     words := [0x14000000], relocs := [tail 0 "<rind::mid::chacha20::ChaCha20 as core::ops::drop::Drop>::drop"] },
   { name := "drop_ecdsa_key_pair",
     words := [0x14000000], relocs := [tail 0 "<rind::high::signature::ecdsa::KeyPair as core::ops::drop::Drop>::drop"] },
   { name := "drop_ecdsa_scalar",
     words := [0x14000000], relocs := [tail 0 "<rind::high::signature::ecdsa::Scalar as core::ops::drop::Drop>::drop"] },
   { name := "drop_ed25519_seed",
     words := [0x14000000], relocs := [tail 0 "<rind::high::signature::ed25519::Seed as core::ops::drop::Drop>::drop"] },
   { name := "drop_hkdf_prk",
     words := [0x14000000], relocs := [tail 0 "<rind::high::hmac::Keyed as core::ops::drop::Drop>::drop"] },
   { name := "drop_hkdf_salt",
     words := [0x14000000], relocs := [tail 0 "<rind::high::hmac::Keyed as core::ops::drop::Drop>::drop"] },
   { name := "drop_hmac",
     words := [0x14000000], relocs := [tail 0 "<rind::high::hmac::Keyed as core::ops::drop::Drop>::drop"] },
   { name := "drop_hmac_context",
     words := [0x14000000], relocs := [tail 0 "<rind::high::hmac::Context as core::ops::drop::Drop>::drop"] },
   { name := "drop_hpke_private_key_bytes",
     words := [0x14000000], relocs := [tail 0 "<rind::high::hpke::PrivateKeyBytes as core::ops::drop::Drop>::drop"] },
   { name := "drop_kem_decapsulation_key_bytes_512",
     words := [0x5280cc01, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "drop_kem_decapsulation_key_bytes_768",
     words := [0x52812c01, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "drop_kem_decapsulation_key_bytes_1024",
     words := [0x52818c01, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "drop_kem_message",
     words := [0x14000000], relocs := [tail 0 "<rind::high::kem::Message as core::ops::drop::Drop>::drop"] },
   { name := "drop_kem_seed_1024",
     words := [0x52800801, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "drop_kem_seed_512",
     words := [0x52800801, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "drop_kem_seed_768",
     words := [0x52800801, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "drop_kem_seed_xwing",
     words := [0x52800401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "drop_kem_shared_secret_1024",
     words := [0x14000000], relocs := [tail 0 "<rind::mid::mlkem::SharedSecret as core::ops::drop::Drop>::drop"] },
   { name := "drop_kem_shared_secret_512",
     words := [0x14000000], relocs := [tail 0 "<rind::mid::mlkem::SharedSecret as core::ops::drop::Drop>::drop"] },
   { name := "drop_kem_shared_secret_768",
     words := [0x14000000], relocs := [tail 0 "<rind::mid::mlkem::SharedSecret as core::ops::drop::Drop>::drop"] },
   { name := "drop_kem_shared_secret_xwing",
     words := [0x14000000], relocs := [tail 0 "<rind::mid::xwing::SharedSecret as core::ops::drop::Drop>::drop"] },
   { name := "drop_ml_dsa_seed",
     words := [0x14000000], relocs := [tail 0 "<rind::high::signature::ml_dsa::Seed as core::ops::drop::Drop>::drop"] },
   { name := "drop_private",
     words := [0x14000000], relocs := [tail 0 "<rind::high::agreement::PrivateKey as core::ops::drop::Drop>::drop"] },
   { name := "drop_sec1",
     words := [0x14000000], relocs := [tail 0 "<rind::high::signature::Sec1 as core::ops::drop::Drop>::drop"] },
   { name := "drop_secret",
     words := [0x14000000], relocs := [tail 0 "<rind::high::agreement::SharedSecret as core::ops::drop::Drop>::drop"] },
   { name := "<rind::aead::Sealer as core::ops::drop::Drop>::drop",
     words := [0x52801801, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::agreement::PrivateKey as core::ops::drop::Drop>::drop",
     words := [0x52801e01, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::agreement::Scalar as core::ops::drop::Drop>::drop",
     words := [0x52800a01, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::agreement::SharedSecret as core::ops::drop::Drop>::drop",
     words := [0x52800861, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::hmac::Context as core::ops::drop::Drop>::drop",
     words := [0x52803001, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::hmac::Keyed as core::ops::drop::Drop>::drop",
     words := [0x52801401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::hpke::PrivateKeyBytes as core::ops::drop::Drop>::drop",
     words := [0x52800a01, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::kem::Message as core::ops::drop::Drop>::drop",
     words := [0x52800401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::signature::Sec1 as core::ops::drop::Drop>::drop",
     words := [0x52802a01, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::signature::ecdsa::KeyPair as core::ops::drop::Drop>::drop",
     words := [0x52816601, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::signature::ecdsa::Scalar as core::ops::drop::Drop>::drop",
     words := [0x52800a01, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::signature::ed25519::Seed as core::ops::drop::Drop>::drop",
     words := [0x52800401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::signature::ml_dsa::Seed as core::ops::drop::Drop>::drop",
     words := [0x52800401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::aes_kw::AesKek as core::ops::drop::Drop>::drop",
     words := [0x52800501, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::chacha20::ChaCha20 as core::ops::drop::Drop>::drop",
     words := [0x52800401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::mlkem::SharedSecret as core::ops::drop::Drop>::drop",
     words := [0x52800401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::xchacha20poly1305::XChaCha20Poly1305 as core::ops::drop::Drop>::drop",
     words := [0x52800401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::xwing::SharedSecret as core::ops::drop::Drop>::drop",
     words := [0x52800401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::hpke::Exporter as core::ops::drop::Drop>::drop",
     words := [0x52801601, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::signature::ed25519::KeyPair as core::ops::drop::Drop>::drop",
     words := [0x91032000, 0x52800d01, 0x14000000], relocs := [tail 8 zeroName] },
   { name := "<rind::low::aarch64::aes::AesDecKey as core::ops::drop::Drop>::drop",
     words := [0x52802201, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::low::aarch64::aes::AesKey as core::ops::drop::Drop>::drop",
     words := [0x52802201, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::low::aarch64::vpaes_armv8::VpaesDecKey as core::ops::drop::Drop>::drop",
     words := [0x52802001, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::low::aarch64::vpaes_armv8::VpaesKey as core::ops::drop::Drop>::drop",
     words := [0x52802001, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::aes::AesCtr as core::ops::drop::Drop>::drop",
     words := [0x52802401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::aes_cbc::AesCbcDecryptingKey as core::ops::drop::Drop>::drop",
     words := [0x52802401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::aes_cbc::AesCbcEncryptingKey as core::ops::drop::Drop>::drop",
     words := [0x52802401, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::mid::ed25519::SigningKey as core::ops::drop::Drop>::drop",
     words := [0x52801901, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::high::pbkdf2::Secret as core::ops::drop::Drop>::drop",
     words := [len 168, 0x14000000], relocs := [tail 4 zeroName] },
   { name := "<rind::aead::quic::Key as core::ops::drop::Drop>::drop",
     words := [len 304, 0x14000000], relocs := [tail 4 zeroName] },
   rsaDrop "rind::high::oaep::DecryptingKey",
   rsaDrop "rind::high::signature::rsa::KeyPair",
   -- `p0`, `q0` and the primes' bit lengths, then its own copy of the public key.
   { name := "<rind::mid::rsa_priv::RsaPrivateKey as core::ops::drop::Drop>::drop",
     words := save.take 3 ++ [far 7264, 0xaa0003f3, len 8, past 0, 0x94000000] ++
       [7272, 7280, 7288].flatMap (fun off => [far off, len 8, past 19, 0x94000000]) ++ [self, len 2072] ++ restore ++ [0x14000000],
     relocs := [28, 44, 60, 76].map (call · zeroName) ++ [tail 96 zeroName] },
   { name := "drop_aead_key",
     words := [0x14000000], relocs := [tail 0 "<rind::aead::Inner as core::ops::drop::Drop>::drop"] },
   { name := "drop_gcm_key",
     words := [0x14000000], relocs := [tail 0 "<rind::aead::gcm::Key as core::ops::drop::Drop>::drop"] },
   hpke "recipient" "Recipient",
   hpke "sender" "Sender",
   cipher "rind::aead::Inner" 512,
   cipher "rind::aead::gcm::Key" 528,
   cipher "rind::high::hpke::Recipient" 720,
   cipher "rind::high::hpke::Sender" 720,
   boxedBytes "argon2_secret" "rind::high::argon2::Secret",
   boxedBytes "pkcs8" "rind::high::signature::Pkcs8",
   -- `ldp x20, x19, [x0]`, and past the tail call a landing pad no path here reaches.
   .of "<rind::high::argon2::Secret as core::ops::drop::Drop>::drop"
     [save3, [0xa9404c14, mov 21 0, strz 0 0, cbz 20 9, mov 0 20, mov 1 19, .call zeroName,
       cbz 19 5, mov 0 20, mov 1 19, align 1, .call deallocName, mov 0 21, len 16], restore3, [.tail zeroName,
       mov 21 0, cbz 19 5, mov 0 20, mov 1 19, align 1, .call deallocName, mov 0 21, .call "_Unwind_Resume"]],
   .of "<rind::high::signature::Pkcs8 as core::ops::drop::Drop>::drop"
     [save3, [0xa9405414, mov 19 0, strz 0 0, cbz 20 9, mov 0 20, mov 1 21, .call zeroName,
       cbz 21 5, mov 0 20, mov 1 21, align 1, .call deallocName, self, len 16], restore3, [.tail zeroName]],
   freeExpansion "44" 1376,
   freeExpansion "65" 2016,
   freeExpansion "87" 2656,
   -- `ldp x19, x21, [x0]`, `lsl x20, x21, #10`, and a landing pad.
   .of "<rind::mid::mldsa::Polys>::free"
     [save3, [0xa9405413, strz 0 0, cbz 19 13, 0xd376d6b4, self, mov 1 20, .call zeroName,
       cbz 21 8, self, mov 1 20, align 32], restore3, [.tail deallocName], restore3, [ret,
       mov 8 21, mov 21 0, cbz 8 5, self, mov 1 20, align 32, .call deallocName, mov 0 21, .call "_Unwind_Resume"]],
   mlDsaPair "44" 1400 2616,
   mlDsaPair "65" 2040 4088,
   mlDsaPair "87" 2680 4952,
   mlDsaBoxed "44" 1400 2616,
   mlDsaBoxed "65" 2040 4088,
   mlDsaBoxed "87" 2680 4952,
   .of "drop_boxed_rsa_key_pair" [[ldr 0 0 0, .tail boxedRsa]],
   .of boxedRsa
     [save, [.call "<rind::high::signature::rsa::KeyPair as core::ops::drop::Drop>::drop", self,
       .call "<rind::mid::rsa_priv::RsaPrivateKey as core::ops::drop::Drop>::drop"],
      wipeAt 19 2072 520, wipeAt 19 2592 520, wipeAt 19 3112 1032,
      [4144, 4664, 5184, 5704, 6224, 6744].flatMap fun off => [far off, len 520, past 19, .call zeroName],
      [self, len 10472, align 8], restore, [.tail deallocName]],
   kem512.encaps "drop_kem_encapsulation_key_512" 848,
   kem768.encaps "drop_kem_encapsulation_key_768" 1232,
   kem1024.encaps "drop_kem_encapsulation_key_1024" 1616,
   .of "drop_kem_encapsulation_key_xwing"
     [save, [.call freeDecoded], wipeAt 19 0 2480, [ldr 0 19 2464, cbz 0 6, len 6144, align 32], restore, [.tail deallocName],
      restore, [ret]],
   kem512.decaps "drop_kem_decapsulation_key_512" 1720 848,
   kem768.decaps "drop_kem_decapsulation_key_768" 2488 1232,
   kem1024.decaps "drop_kem_decapsulation_key_1024" 3256 1616,
   .of "drop_kem_decapsulation_key_xwing"
     [save2, [len 40, mov 19 0, .call zeroName], at' 19 40, [.call "<rind::mid::xwing::DecapKey as core::ops::drop::Drop>::drop"],
      kem768.lose 19 2504, wipeAt 19 104 2416, kem768.again 2504, at' 19 2520, [.call freeDecoded], wipeAt 19 2520 2480,
      kem768.last 4984],
   .of "<rind::mid::xwing::DecapKey as core::ops::drop::Drop>::drop"
     [save2, [ldr 19 0 2464, strz 0 2464, cbz 19 13, mov 20 0], kem768.clear 19, [mov 0 20, len 2480], restore2, [.tail zeroName]],
   -- And a landing pad.
   .of freeDecoded
     [save2, [ldr 19 0 2464, strz 0 2464, cbz 19 13], wipeAt 19 0 1536, wipeAt 19 1536 4608, [self, len 6144, align 32], restore2,
      [.tail deallocName], restore2, [ret, mov 20 0, self], dealloc 6144 32, [mov 0 20, .call "_Unwind_Resume"]],
   kem512.boxEncaps "ml_kem512" 848,
   kem768.boxEncaps "ml_kem768" 1232,
   kem1024.boxEncaps "ml_kem1024" 1616,
   kem768.boxEncaps "xwing" 2480,
   boxDecaps "ml_kem512" "rind::mid::mlkem::MlKem512" 2568,
   boxDecaps "ml_kem768" "rind::mid::mlkem::MlKem768" 3720,
   boxDecaps "ml_kem1024" "rind::mid::mlkem::MlKem1024" 4872,
   boxDecaps "xwing" "rind::high::kem::XWing" 5000,
   kem512.decaps "core::ptr::drop_glue::<rind::high::kem::DecapsulationKey<rind::mid::mlkem::MlKem512>>" 1720 848,
   kem768.decaps "core::ptr::drop_glue::<rind::high::kem::DecapsulationKey<rind::mid::mlkem::MlKem768>>" 2488 1232,
   kem1024.decaps "core::ptr::drop_glue::<rind::high::kem::DecapsulationKey<rind::mid::mlkem::MlKem1024>>" 3256 1616,
   .of "core::ptr::drop_glue::<rind::high::kem::DecapsulationKey<rind::high::kem::XWing>>"
     [save2, [len 40, mov 19 0, .call zeroName], kem768.lose 19 2504, wipeAt 19 40 2480, kem768.lose 19 2504, wipeAt 19 104 2416,
      kem768.again 2504, kem768.lose 19 4984, wipeAt 19 2520 2480, kem768.last 4984],
   accessor "ecdsa_p256" 0 8,
   accessor "ecdsa_p384" 1 8,
   accessor "ecdsa_p521" 2 8,
   accessor "ed25519" 3 8,
   accessor "rsa" 4 8,
   accessor "ml_dsa_44" 5 8,
   accessor "ml_dsa_65" 6 8,
   accessor "ml_dsa_87" 7 8,
   accessor "slh_dsa_sha2_128s" 8 1,
   accessor "slh_dsa_sha2_128f" 9 1,
   accessor "slh_dsa_sha2_192s" 10 1,
   accessor "slh_dsa_sha2_192f" 11 1,
   accessor "slh_dsa_sha2_256s" 12 1,
   accessor "slh_dsa_sha2_256f" 13 1,
   accessor "slh_dsa_shake128s" 14 1,
   accessor "slh_dsa_shake128f" 15 1,
   accessor "slh_dsa_shake192s" 16 1,
   accessor "slh_dsa_shake192f" 17 1,
   accessor "slh_dsa_shake256s" 18 1,
   accessor "slh_dsa_shake256f" 19 1]

/-- An entry's function and its certificate in `RindIsa/Drop.lean`. -/
def certified (e : Entry) : Option (Fun × Glue) := do
  return (← code.find? (·.name == e.symbol), ← Rind.Drop.aarch64.find? (·.name == e.glue))

/-- The paths found over Sail's decoder are exactly the ones admin/drop-glue
lifts from the same bytes, which `admin/prove` compares with the certificate,
and each frees every block the value has. -/
theorem agrees : entries.all (fun e => (certified e).any fun (f, g) => g.boxed && e.room < 2 ^ 32 &&
    (explore (step code (shape e.glue g.size) e.room) 1000 { fn := f }).any g.found) = true := by
  decide +kernel

/-- Every variant of every enum certified has an accessor whose paths find it,
in the bytes that `admin/drop-glue` reads the variant's tag and payload from. -/
theorem variants_agree : aarch64Enums.all (fun e => e.size < 2 ^ 64 && e.variants.all fun v =>
    (code.find? (·.name == e.accessor v)).any fun f =>
      (explore (step code ⟨e.size, []⟩ 0) 8 { fn := f }).any (v.found e)) = true := by decide +kernel

/-- Called at its symbol in any image that loads `code` and whose
`__rust_dealloc` keeps its contract, each entry returns to its caller with
every byte its certificate names zero, every block of the value freed, wiped
first unless public, and all other memory but its stack unchanged. -/
theorem drops {im : Image} {env : Env} (load : Loaded im code) (frees : Frees im env) (under : env.room < 2 ^ 32)
    {e : Entry} (he : e ∈ entries) : ∃ g ∈ Rind.Drop.aarch64, g.name = e.glue ∧ ∀ a rest,
      Ready a (shape e.glue g.size) env rest e.room → a.pc = im.symbols e.symbol →
      ∃ pcs z, im.Runs a pcs z ∧ Dropped a (shape e.glue g.size) env rest e.room g z := by
  have ok := List.all_eq_true.mp agrees e he
  obtain ⟨⟨f, g⟩, h, ok⟩ := Option.any_eq_true _ _ |>.mp ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  simp only [certified, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq, Option.pure_def] at h
  obtain ⟨f', hf, g', hg, rfl, rfl⟩ := h
  have name := List.find?_some hf
  have entry := List.find?_some hg
  simp only [beq_iff_eq] at name entry
  refine ⟨g', List.mem_of_find?_eq_some hg, entry, fun a rest ready pc => ?_⟩
  exact wipes load frees (List.mem_of_find?_eq_some hf)
    (List.all_eq_true.mp aarch64_ok g' (List.mem_of_find?_eq_some hg)) ok.1.1 rfl ok.2 (by omega) ready (name ▸ pc)

/-- Called at its symbol in any image that loads `code`, the accessor of a
variant returns the address of the variant's payload if the value is of that
variant, or null if not, and all memory unchanged. -/
theorem finds {im : Image} (load : Loaded im code) {e : Enum} (he : e ∈ aarch64Enums) {v : Variant}
    (hv : v ∈ e.variants) {a : Machine} (pc : a.pc = im.symbols (e.accessor v)) :
    ∃ pcs z, im.Runs a pcs z ∧ Returned a z ∧ z.mem = a.mem ∧ z.x 0 = v.payload e a.mem (a.x 0) := by
  have ok := List.all_eq_true.mp variants_agree e he
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨f, hf, found⟩ := Option.any_eq_true _ _ |>.mp (List.all_eq_true.mp ok.2 v hv)
  have name := List.find?_some hf
  simp only [beq_iff_eq] at name
  exact finds_at load (List.mem_of_find?_eq_some hf) ok.1 found (name ▸ pc)

end Rind.Drop.AArch64
