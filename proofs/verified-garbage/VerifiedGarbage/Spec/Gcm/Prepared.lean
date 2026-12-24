module

public import VerifiedGarbage.Spec.Gcm.Precomputed

/-!
# AES-GCM with prepared GHASH powers

**Trusted.** A separate key-context format for implementations that
consume powers directly in a carry-less multiplication representation.
The first 256 bytes are the existing `KeyRepr`; after them, room for the
target's number of powers (`Layout`: 48 on x86-64, `wide`, 1032 bytes in all;
8 on AArch64, `narrow`, 392 bytes), in pairs, with the even power first and
the odd power second, each encoded by `preparedPower` and stored
little-endian; the 64-bit word after that room counts the powers present
(`PreparedRepr`): 48 (24 pairs), 16 (the first 8 pairs, bytes 256 through
511), 8 (the first 4 pairs, bytes 256 through 383) or 0, at most the room,
so that a `prepare` computes only the powers its CPU's functions read. A
target's functions all use its layout, so a context holds no room its
functions do not read. This is a storage convention, not a
change to GCM's field arithmetic (NIST SP 800-38D §6.3).

These APIs have the existing GCM postconditions, memory bounds, disjointness
and secrecy guarantees. Their prepared-power precondition differs from
`PowersRepr`, so they have distinct names: a prepared context must never be
passed to a `*_precomputed` API, or vice versa. The APIs that read only the
first 256 bytes (stream initialization, AAD, finish and verify) remain usable.
The functions on a prepared context may leak how many of its powers are
present (`flagLeak`), which says only which code ran, nothing of the key.
Existing specifications and contracts are unchanged.
-/

@[expose] public section

namespace VG.Spec.Gcm

/-- A storage encoding of a GHASH power. Shift the 128-bit block left by one
bit, discarding overflow, and XOR `0xc2000000000000000000000000000001` if
its most significant bit was set. The numeric value uses GCM's `Block`
convention; `PreparedPowersRepr` specifies its little-endian storage.
The operation is specified explicitly so implementations must prove their
conversion and multiplication steps against the unchanged GCM postconditions. -/
def preparedPower (v : Block) : Block :=
  (v <<< 1) ^^^ (if v.getMsbD 0 then 0xc2000000000000000000000000000001 else 0)

/-- The layout of a target's prepared key contexts: room for `room` powers
after the key context, bytes 256 through `255 + 16 * room`, and the count in
the 64-bit word after them, which is `fixed` if the layout fixes it. -/
structure Layout where
  room : Nat
  /-- The count of every prepared key context of this layout, if it has one:
  on a target whose `prepare` computes the same powers on every CPU, so that
  its functions need no code for a context with others. -/
  fixed : Option Nat := none

/-- Room for all 48 powers: 1032 bytes, the count at byte 1024 (x86-64), with
any number of them present (none on a CPU without PCLMULQDQ). -/
def Layout.wide : Layout := { room := 48 }

/-- Room for the first 8 powers: 392 bytes, the count at byte 384 (AArch64),
where all 8 are always present, since every AArch64 CPU computes them (with
Advanced SIMD, its baseline). -/
def Layout.narrow : Layout := { room := 8, fixed := some 8 }

/-- The byte of the count. -/
def Layout.countAt (L : Layout) : Nat := 256 + 16 * L.room

/-- The size of a prepared key context, in 64-bit words, the count included. -/
def Layout.words (L : Layout) : Nat := 33 + 2 * L.room

/-- The counts a prepared key context may have, most first: its layout's
fixed count, or else those of 48, 16, 8 and 0 that are at most its room. -/
def Layout.counts (L : Layout) : List Nat :=
  match L.fixed with
  | some n => [n]
  | none => [48, 16, 8, 0].filter (· ≤ L.room)

/-- Pair `k` contains the encoded `H^(2k+2)` then `H^(2k+1)`, each as a
little-endian 128-bit word. The 24 pairs occupy bytes 256 through 1023. -/
def PreparedPowersRepr (m : Mem) (p : Addr) : Prop :=
  ∀ k < 24,
    m.readW (p + BitVec.ofNat 64 (256 + 32 * k)) 128 =
      preparedPower (hpow (ctxH m p) (2 * k + 2)) ∧
    m.readW (p + BitVec.ofNat 64 (272 + 32 * k)) 128 =
      preparedPower (hpow (ctxH m p) (2 * k + 1))

/-- The first 8 pairs of `PreparedPowersRepr`, bytes 256 through 511: the
first 16 powers. -/
def PreparedPowers16Repr (m : Mem) (p : Addr) : Prop :=
  ∀ k < 8,
    m.readW (p + BitVec.ofNat 64 (256 + 32 * k)) 128 =
      preparedPower (hpow (ctxH m p) (2 * k + 2)) ∧
    m.readW (p + BitVec.ofNat 64 (272 + 32 * k)) 128 =
      preparedPower (hpow (ctxH m p) (2 * k + 1))

/-- The first 4 pairs of `PreparedPowersRepr`, bytes 256 through 383: the
first 8 powers. -/
def PreparedPowers8Repr (m : Mem) (p : Addr) : Prop :=
  ∀ k < 4,
    m.readW (p + BitVec.ofNat 64 (256 + 32 * k)) 128 =
      preparedPower (hpow (ctxH m p) (2 * k + 2)) ∧
    m.readW (p + BitVec.ofNat 64 (272 + 32 * k)) 128 =
      preparedPower (hpow (ctxH m p) (2 * k + 1))

/-- The count of powers of the prepared key context at `p`: the 64-bit word
at byte `L.countAt` (1024 on x86-64). -/
def powerCount (m : Mem) (p : Addr) (L : Layout := .wide) : Nat :=
  (m.readW (p + BitVec.ofNat 64 L.countAt) 64).toNat

/-- A prepared key context: if its count is at least 8, the first 8 powers
are present (`PreparedPowers8Repr`), if it is at least 16, the first 16
(`PreparedPowers16Repr`), and if it is at least 48, all 48
(`PreparedPowersRepr`); and the count is its layout's fixed count, if the
layout has one (8, on AArch64's). -/
def PreparedRepr (m : Mem) (p : Addr) (L : Layout := .wide) : Prop :=
  (8 ≤ powerCount m p L → PreparedPowers8Repr m p) ∧
    (16 ≤ powerCount m p L → PreparedPowers16Repr m p) ∧
    (48 ≤ powerCount m p L → PreparedPowersRepr m p) ∧
    ∀ n, L.fixed = some n → powerCount m p L = n

/-- What a function on the prepared key context at `p` may leak of it: which
of the counts that tell its functions apart it has (at least 48, at least 16,
at least 8, or fewer). -/
def flagLeak (m : Mem) (p : Addr) (L : Layout := .wide) : Nat :=
  if 48 ≤ powerCount m p L then 3 else if 16 ≤ powerCount m p L then 2
  else if 8 ≤ powerCount m p L then 1 else 0

/-- How many bytes of the prepared key context at `p` hold secrets: the key
context and the powers its count says are present, 48 (1024 bytes in all),
16 (512), 8 (384) or none (256), but no more than the context has before its
count, whatever the count. -/
def wipePreparedLen (m : Mem) (p : Addr) (L : Layout := .wide) : Nat :=
  min L.countAt
    (if 48 ≤ powerCount m p L then 1024 else if 16 ≤ powerCount m p L then 512
    else if 8 ≤ powerCount m p L then 384 else 256)

/-- A prepared key context's size in bytes, as the documentation says it. -/
def Layout.bytesDoc (L : Layout) : String := toString (8 * L.words) ++ "-byte"

/-- The counts of `L.counts`, as the documentation says them: "48, 16, 8 or 0". -/
def Layout.countsDoc (L : Layout) : String :=
  match L.counts.reverse with
  | [] => ""
  | [c] => toString c
  | c :: cs => ", ".intercalate (cs.reverse.map toString) ++ " or " ++ toString c

/-- How much `vg_aes_gcm_wipe_prepared` zeroes, as the documentation says it:
"its first 1024 bytes if the count is at least 48, 512 if it is at least 16,
384 if it is at least 8, and 256 otherwise". -/
def Layout.wipeDoc (L : Layout) : String :=
  match ([48, 16, 8].filter (· ≤ L.room)).map fun c => (toString (256 + 16 * c), toString c) with
  | [] => "its first 256 bytes"
  | (b, c) :: rest =>
    s!"its first {b} bytes if the count is at least {c}, " ++
      String.join (rest.map fun (b, c) => s!"{b} if it is at least {c}, ") ++ "and 256 otherwise"

/-- A prepared key context, whose first 256 bytes are a key context. -/
def prepareSig (L : Layout := .wide) : Sig where
  params := [("ctx", .array true .u64 L.words)]

/-- Keeps the first 256 bytes, and makes the context a prepared key context of
the hash subkey in its bytes 240–255 (`ctxH`): writes 48, 16, 8 or none of its
prepared powers, and their count. With those bytes a key context
(`KeyRepr`, as `vg_aes_gcm_init` writes it), the result is the prepared key
context of the same key (`KeyRepr` and `PreparedRepr`).

The count is one of those, whatever the word held (the caller need not
initialize any of the context but its first 256 bytes), and what
`vg_aes_gcm_wipe_prepared` will not zero, after the powers the count says are
present (`wipePreparedLen`), is as it was: so that wipe leaves nothing this
function wrote but the count. -/
def preparePost (pb : Nat) (L : Layout := .wide) : (prepareSig L).Post pb := fun ctx m m' _ =>
  Aes.bytesAt m' ctx 256 = Aes.bytesAt m ctx 256 ∧ PreparedRepr m' ctx L ∧
    (powerCount m' ctx L = 0 ∨ powerCount m' ctx L = 8 ∨ powerCount m' ctx L = 16 ∨
      powerCount m' ctx L = 48) ∧ powerCount m' ctx L ≤ L.room ∧
    Aes.bytesAt m' (ctx + BitVec.ofNat 64 (wipePreparedLen m' ctx L))
        (L.countAt - wipePreparedLen m' ctx L) =
      Aes.bytesAt m (ctx + BitVec.ofNat 64 (wipePreparedLen m' ctx L))
        (L.countAt - wipePreparedLen m' ctx L)

/-- No precondition: the powers are those of whatever hash subkey the
context holds. -/
def prepareContract {M : ISA} (A : Abi M) (stack : Nat := 0) (L : Layout := .wide) :
    Contract M :=
  (prepareSig L).contract A (post := preparePost A.ptrBits L) (writeArgs := true) (stack := stack)

/-- Prepares a key context in place on any target, without the key. -/
def prepareApi (L : Layout := .wide) : Api where
  module := "gcm"
  name := "vg_aes_gcm_prepare"
  sig := prepareSig L
  writeArgs := true
  contracts := some fun A stack => prepareContract A stack L
  summary := "Makes the " ++ L.bytesDoc ++ " `*ctx`, whose first 256 bytes are a key context of \
    `vg_aes_gcm_init`, the prepared key context of the same key, in place: keeps its first \
    256 bytes, at byte `256 + 32*k`, for `k` from 0 to `n/2 - 1`, stores \
    `preparedPower(H^(2*k+2))` and then `preparedPower(H^(2*k+1))`, as two little-endian \
    128-bit words, `H` being the hash subkey in its bytes 240–255, and stores `n` in the \
    64-bit word at byte " ++ toString L.countAt ++ ", `n` being " ++ L.countsDoc ++
    ", as the implementation's other \
    functions read; it writes nothing else. Use only the \
    `*_prepared` APIs, or APIs that read the first 256 bytes, with this format. \
    Contract: `VG.Spec.Gcm.prepareContract`: the first 256 bytes are kept, the context \
    satisfies `PreparedRepr`, and the bytes between its powers and their count are unchanged. \
    Constant time: only the pointer may affect timing, not \
    the hash subkey."
  safety := []

/-- `vg_aes_gcm_wipe_prepared(ctx: *mut [u64; L.words])`. -/
def wipePreparedSig (L : Layout := .wide) : Sig where
  params := [("ctx", .array true .u64 L.words)]

/-- Zeroes the first `wipePreparedLen` bytes, as the count was on entry, and
writes none after them. -/
def wipePreparedPost (pb : Nat) (L : Layout := .wide) : (wipePreparedSig L).Post pb :=
  fun ctx m m' _ =>
    Aes.bytesAt m' ctx (wipePreparedLen m ctx L) = List.replicate (wipePreparedLen m ctx L) 0 ∧
      Aes.bytesAt m' (ctx + BitVec.ofNat 64 (wipePreparedLen m ctx L))
          (8 * L.words - wipePreparedLen m ctx L) =
        Aes.bytesAt m (ctx + BitVec.ofNat 64 (wipePreparedLen m ctx L))
          (8 * L.words - wipePreparedLen m ctx L)

/-- What `wipe` may leak: `flagLeak`. -/
def wipePreparedLeak (pb : Nat) (L : Layout := .wide) :
    Curry ((wipePreparedSig L).words pb) (Mem → List Nat) :=
  fun ctx m => [flagLeak m ctx L]

/-- No precondition: the count says how much to zero, whatever it is. -/
def wipePreparedContract {M : ISA} (A : Abi M) (stack : Nat := 0) (L : Layout := .wide) :
    Contract M :=
  (wipePreparedSig L).contract A (post := wipePreparedPost A.ptrBits L) (writeArgs := true)
    (stack := stack) (leak := some (wipePreparedLeak A.ptrBits L))

/-- Wipes a prepared key context on any target. -/
def wipePreparedApi (L : Layout := .wide) : Api where
  module := "gcm"
  name := "vg_aes_gcm_wipe_prepared"
  sig := wipePreparedSig L
  writeArgs := true
  contracts := some fun A stack => wipePreparedContract A stack L
  summary := "Wipes the " ++ L.bytesDoc ++ " `*ctx`, a prepared key context of `vg_aes_gcm_prepare`: \
    sets to zero the key context and the powers its count (the 64-bit word at byte " ++
    toString L.countAt ++ ") \
    says are present: " ++ L.wipeDoc ++ " (`vg_aes_gcm_prepare` did not write the bytes after them, \
    but the count), and leaves the others unchanged. \
    Contract: `VG.Spec.Gcm.wipePreparedContract`. Constant time: only the pointer and \
    which of those the count is may affect timing, not the bytes wiped."
  safety := []

/-- Prepared-context validity, in addition to each API's existing safety requirements. -/
def preparedSafety : String :=
  "`*ctx` must have the prepared format written by `vg_aes_gcm_prepare` (not the format of `vg_aes_gcm_init_precomputed`)."

/-- Common documentation for the prepared APIs. -/
def preparedSummary (name contract : String) (L : Layout := .wide) : String :=
  "`" ++ name ++ "` with a " ++ L.bytesDoc ++ " context from `vg_aes_gcm_prepare`. " ++
  "Computes the same result, using the AES key schedule and hash subkey in its first " ++
  "256 bytes, and may read the prepared powers its count says are present. The powers remain " ++
  "secret; how many are present may affect timing; all other memory, aliasing and " ++
  "constant-time requirements are unchanged. Contract: `VG.Spec.Gcm." ++ contract ++ "`."

/-- The existing signature with a prepared key context. -/
def sealPreparedSig (L : Layout := .wide) : Sig where
  params := [("ctx", .array false .u64 L.words), ("rounds", .int .usize true),
    ("nonce", .slice false .u8 "nonce_len"), ("aad", .slice false .u8 "aad_len"),
    ("data", .slice true .u8 "len"), ("tag", .array true .u8 16)]

/-- The existing round-count and length requirements, on a prepared key context. -/
def sealPreparedPre (pb : Nat) (L : Layout := .wide) : Curry ((sealPreparedSig L).words pb) (Mem → Prop) :=
  fun ctx rounds _nonce _nonceLen _aad _aadLen _data _len _tag m =>
    (rounds.toNat = 10 ∨ rounds.toNat = 12 ∨ rounds.toNat = 14) ∧
      PreparedRepr m ctx L

/-- The existing signature with a prepared key context. -/
def openPreparedSig (L : Layout := .wide) : Sig where
  params := [("ctx", .array false .u64 L.words), ("rounds", .int .usize true),
    ("nonce", .slice false .u8 "nonce_len"), ("aad", .slice false .u8 "aad_len"),
    ("data", .slice true .u8 "len"), ("tag", .slice false .u8 "tag_len")]
  ret := some .u32

/-- The existing round-count and length requirements, on a prepared key context. -/
def openPreparedPre (pb : Nat) (L : Layout := .wide) : Curry ((openPreparedSig L).words pb) (Mem → Prop) :=
  fun ctx rounds _nonce _nonceLen _aad _aadLen _data _len _tag _tagLen m =>
    (rounds.toNat = 10 ∨ rounds.toNat = 12 ∨ rounds.toNat = 14) ∧
      PreparedRepr m ctx L

/-- The existing signature with a prepared key context. -/
def streamCryptPreparedSig (L : Layout := .wide) : Sig where
  params := [("ctx", .array false .u64 L.words), ("rounds", .int .usize true),
    ("state", .array true .u64 10), ("aad_len", .int .u64 true), ("text_len", .int .u64 true),
    ("data", .slice true .u8 "len")]

/-- The existing round-count and length requirements, on a prepared key context. -/
def streamCryptPreparedPre (pb : Nat) (L : Layout := .wide) : Curry ((streamCryptPreparedSig L).words pb) (Mem → Prop) :=
  fun ctx rounds _state _aadLen _textLen _data _len m =>
    (rounds.toNat = 10 ∨ rounds.toNat = 12 ∨ rounds.toNat = 14) ∧
      PreparedRepr m ctx L

/-- The existing signature with a prepared key context. -/
def sealGatherPreparedSig (L : Layout := .wide) : Sig where
  params := [("ctx", .array false .u64 L.words), ("rounds", .int .usize true),
    ("nonce", .slice false .u8 "nonce_len"), ("aad", .slice false .u8 "aad_len"),
    ("src", .slices .u8 "src_count"), ("dst", .slice true .u8 "len"),
    ("tag", .array true .u8 16)]

/-- The existing signature with a prepared key context. -/
def openToPreparedSig (L : Layout := .wide) : Sig where
  params := [("ctx", .array false .u64 L.words), ("rounds", .int .usize true),
    ("nonce", .slice false .u8 "nonce_len"), ("aad", .slice false .u8 "aad_len"),
    ("src", .slice false .u8 "len"), ("dst", .slice true .u8 "dst_len"),
    ("tag", .slice false .u8 "tag_len")]
  ret := some .u32

/-- The existing round-count and length requirements, on a prepared key context. -/
def openToPreparedPre (pb : Nat) (L : Layout := .wide) : Curry ((openToPreparedSig L).words pb) (Mem → Prop) :=
  fun ctx rounds _nonce _nonceLen _aad _aadLen _src len _dst dstLen _tag _tagLen m =>
    (rounds.toNat = 10 ∨ rounds.toNat = 12 ∨ rounds.toNat = 14) ∧
      dstLen.toNat = len.toNat ∧ PreparedRepr m ctx L

/-- What `seal` may leak: how many powers are present. -/
def sealPreparedLeak (pb : Nat) (L : Layout := .wide) : Curry ((sealPreparedSig L).words pb) (Mem → List Nat) :=
  fun ctx _rounds _nonce _nonceLen _aad _aadLen _data _len _tag m => [flagLeak m ctx L]

/-- What `open` may leak: how many powers are present, and `openLeak`. -/
def openPreparedLeak (pb : Nat) (L : Layout := .wide) : Curry ((openPreparedSig L).words pb) (Mem → List Nat) :=
  fun ctx rounds nonce nonceLen aad aadLen data len tag tagLen m =>
    flagLeak m ctx L :: openLeak pb ctx rounds nonce nonceLen aad aadLen data len tag tagLen m

/-- What the streams may leak: how many powers are present. -/
def streamCryptPreparedLeak (pb : Nat) (L : Layout := .wide) : Curry ((streamCryptPreparedSig L).words pb) (Mem → List Nat) :=
  fun ctx _rounds _state _aadLen _textLen _data _len m => [flagLeak m ctx L]

/-- What `seal_gather` may leak: how many powers are present. -/
def sealGatherPreparedLeak (pb : Nat) (L : Layout := .wide) : Curry ((sealGatherPreparedSig L).words pb) (Mem → List Nat) :=
  fun ctx _rounds _nonce _nonceLen _aad _aadLen _src _srcCount _dst _len _tag m => [flagLeak m ctx L]

/-- The unchanged `openContract` postcondition on a prepared key context. -/
def openPreparedContract {M : ISA} (A : Abi M) (stack : Nat := 0) (L : Layout := .wide) :
    Contract M :=
  (openPreparedSig L).contract A (pre := openPreparedPre A.ptrBits L)
    (post := openPost A.ptrBits)
    (writeArgs := true) (stack := stack) (leak := some (openPreparedLeak A.ptrBits L))

/-- `vg_aes_gcm_open_prepared` on every target. -/
def openPreparedApi (L : Layout := .wide) : Api where
  module := "gcm"
  name := "vg_aes_gcm_open_prepared"
  sig := openPreparedSig L
  writeArgs := true
  contracts := some fun A stack => openPreparedContract A stack L
  summary := preparedSummary "vg_aes_gcm_open" "openPreparedContract" L
  safety := openApi.safety ++ [preparedSafety]

/-- The unchanged `streamEncryptContract` postcondition on a prepared key context. -/
def streamEncryptPreparedContract {M : ISA} (A : Abi M) (stack : Nat := 0) (L : Layout := .wide) :
    Contract M :=
  (streamCryptPreparedSig L).contract A (pre := streamCryptPreparedPre A.ptrBits L)
    (post := streamEncryptPost A.ptrBits)
    (writeArgs := true) (stack := stack) (leak := some (streamCryptPreparedLeak A.ptrBits L))

/-- `vg_aes_gcm_stream_encrypt_prepared` on every target. -/
def streamEncryptPreparedApi (L : Layout := .wide) : Api where
  module := "gcm"
  name := "vg_aes_gcm_stream_encrypt_prepared"
  sig := streamCryptPreparedSig L
  writeArgs := true
  contracts := some fun A stack => streamEncryptPreparedContract A stack L
  summary := preparedSummary "vg_aes_gcm_stream_encrypt" "streamEncryptPreparedContract" L
  safety := streamEncryptApi.safety ++ [preparedSafety]

/-- The unchanged `streamDecryptContract` postcondition on a prepared key context. -/
def streamDecryptPreparedContract {M : ISA} (A : Abi M) (stack : Nat := 0) (L : Layout := .wide) :
    Contract M :=
  (streamCryptPreparedSig L).contract A (pre := streamCryptPreparedPre A.ptrBits L)
    (post := streamDecryptPost A.ptrBits)
    (writeArgs := true) (stack := stack) (leak := some (streamCryptPreparedLeak A.ptrBits L))

/-- `vg_aes_gcm_stream_decrypt_prepared` on every target. -/
def streamDecryptPreparedApi (L : Layout := .wide) : Api where
  module := "gcm"
  name := "vg_aes_gcm_stream_decrypt_prepared"
  sig := streamCryptPreparedSig L
  writeArgs := true
  contracts := some fun A stack => streamDecryptPreparedContract A stack L
  summary := preparedSummary "vg_aes_gcm_stream_decrypt" "streamDecryptPreparedContract" L
  safety := streamDecryptApi.safety ++ [preparedSafety]

end VG.Spec.Gcm
