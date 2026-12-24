# ChaCha20 and ChaCha20-Poly1305

ChaCha20 QUIC header protection on x86_64, aarch64, armv7, and the portable
backend, from `HeaderProtectionKey` to HACL*'s rounds, in
`Rind/X86_64/ChaChaQuic.lean` and `Rind/X86_64/ChaCha20.lean`, which `admin/prove` also writes for the others:

- `chacha20_new`: a key that is not 32 bytes is refused, and otherwise the
  key holds its bytes;
- `chacha20_mask`: the mask is RFC 9001's, the first five bytes of RFC 8439's
  keystream block for the key, with the sample's first four bytes as the
  little-endian block counter and the rest as the nonce.

HACL*'s rounds are Rust, so they are translated and proven with the rest, and
no axiom stands in for HACL*'s proof of them. `chacha20_mask` assumes only
`RunsChaCha20`, that the entry guard admits it, which each target's `Runs`
implies.

ChaCha20-Poly1305 and XChaCha20-Poly1305, from the AEAD API's `Key` and
`RandomizedNonceKey` down to the target's dispatch,
`low::<arch>::chacha20poly1305`'s `seal` and `open`, in
`Rind/X86_64/ChaCha20Poly1305Api.lean` and `Rind/X86_64/ChaCha20Poly1305Core.lean`, which `admin/prove` copies to
aarch64:

- `chacha20_poly1305_new`: a key that is not 32 bytes is refused, and
  otherwise the key holds its bytes;
- `chacha20_poly1305_seal`, `chacha20_poly1305_seal_append_tag`, and
  `chacha20_poly1305_seal_append_tag_vec`: a message past 2^38 - 64 bytes, as
  many as the 32-bit block counter covers from block 1, is refused and left as
  it is, and otherwise the ciphertext and the tag are RFC 8439 section 2.8's;
- `chacha20_poly1305_open_separate_tag` and `chacha20_poly1305_open`: past
  2^38 - 64 bytes the same refusal, and otherwise the call succeeds exactly
  when RFC 8439's tag is the one given, leaving the plaintext in place, and
  otherwise fails, leaving zeros;
- `randomized_nonce_key_new`, `randomized_nonce_key_seal_append_tag_vec`,
  and `randomized_nonce_key_open`: the same for draft-irtf-cfrg-xchacha-03's
  XChaCha20-Poly1305, under the nonce the system's random source fills, whose
  failure the seal returns as `RngFailed`.

HChaCha20, which derives XChaCha20's subkey, runs HACL*'s rounds, which
`hchacha20_spec` proves. The [32-bit portable proof](mcu.md#32-bit-microcontrollers)
covers the rolled loop and its separate output loop. The x86_64 and
aarch64 theorems assume an AAD shorter than 2^63 bytes, as every Rust slice
is, and `Seals` or `Opens` of the message's length: that the target's `seal` or
`open` dispatch computes RFC 8439's AEAD for such an AAD and a message that
long. Each target's `ChaCha20Poly1305.lean` proves those
where a proof covers the one pass, and
`Rind/X86_64/ChaCha20Poly1305Separate.lean` proves them where x86_64 runs the
separate ChaCha20 and Poly1305 passes.

For incremental sealing, `chacha20_poly1305_sealer` in x86_64's
`ChaCha20Audit.lean` (from `chacha20_poly1305_sealer_of_runs` in
`Rind/X86_64/ChaChaSealer.lean`) proves the public API
from key expansion through any list of updates and finish against RFC 8439.
A piece that would exceed 2^38 − 64 bytes leaves the state and input unchanged.
Later pieces can still succeed. `ChaChaCursor` proves how the unused suffix of
a keystream block joins the next piece. Aeneas translates the sealer's
`State::{new,update,finish}`, which take the key by argument. `cipher_last_spec`
proves over that translation that a piece's last whole blocks and partial block,
padded with zeros and encrypted in one call, give the same ciphertext and unused
suffix as encrypting them block by block, and `cipher_spec_of` proves the counter
advance between calls. `AeadDispatch` quotes only the key borrow around `State`.
The proof takes `RunsCipher`, as ChaCha20's on each target below does. Reachable
ChaCha20 routines depend on unaudited VG models and proofs, so the ledger
marks the composition assumed.

`poly_simd.Unbounded.mac_spec` in `Rind/X86_64/Poly1305Unbounded.lean`
covers x86_64's arbitrary splits and short final block. Aeneas translates the
scalar code and its length-dispatched VG streaming updates. `Poly1305Blocks`
relates the scalar accumulator to VG's AVX2 and IFMA wrappers. The proof does
not lift the binary or establish constant time. BINSEC checks a concrete
Poly1305-sized call with symbolic secrets on x86_64. The AArch64 sealer uses
generic 64-bit Poly1305, whose arbitrary-split proof reuses `Poly1305Scalar`.

On x86_64, `Rind/X86_64/ChaCha20Poly1305Audit.lean`'s `seals` and `opens`
prove them for every AAD, assuming `RunsSeal` or `RunsOpen` for the message's
length.
`check_seal` and `check_open` select VG's IFMA routines by CPU features and
[message length](../../ALGORITHMS.md#symmetric-cryptography). When the IFMA check
declines VG and the SSE4.1 check passes, `one_pass` proves `OnePass` from
`seal_sse_correct`, `open_sse_correct`, `seal_avx2_correct` and
`open_avx2_correct`. The theorem `one_pass_abi` applies the shared
`sysv_x86_64_call.chacha20poly1305` rule to the selected program. The four generated
`AssemblyLinked` calls use `OnePassBinding.lean`. The generator checks Rust's
dispatch and argument block. Lean checks the in-place pointers, key, zero
counter, nonce, AAD, returned slice and little-endian tag against the execution layout.
The AAD must fit a Rust object and the message must fit the counter.
When the IFMA check selects VG for the message length,
`Rind/X86_64/VgChaCha20Poly1305.lean` derives the IFMA results from
the two execution premises. `Rind/X86_64/ChaCha20Poly1305Audit.lean`
discharges them in `seal_ifma_spec` and `open_ifma_spec`. Both proofs
retain the unaudited mark. VG's open leaves zeros where the
tag is wrong and aws-lc's the plaintext; the `mid` glue zeroes it either way.
CPUs that fail the check and lack SSE4.1 run the separate ChaCha20 and
Poly1305 passes. `Rind/X86_64/ChaCha20Poly1305Separate.lean` proves that glue:
the 32-byte Poly1305 key through `cipher_short_spec` (the counter
`cipher_all_spec` drops), the message through `cipher_all_spec`, and the
Poly1305 calls through `mac_spec`. `Rind/X86_64/Poly1305Scalar.lean` proves
Graviola's scalar Poly1305 against RFC 8439: `add` and `mul` (its debug
checks included) keep three 64-bit limbs below `5 · 2^128` as a step of
`padBlocks` modulo `p`, the buffered `add_bytes` hashes whole blocks at any
split of the input, and `finish`, with the whole blocks the glue always
feeds, reduces and adds `s`, its carries and borrows from the top bits as
`Rind/Poly1305Limbs.lean` proves without `bv_decide`.
`seals_separate` and `opens_separate` (closed in
`Rind/X86_64/ChaCha20Audit.lean` from their `_of_runs` forms) prove `Seals` and
`Opens` from `RunsCipher` and `SealsSeparately` or `OpensSeparately`, that the
checks pick neither one pass for that length, and the AEAD
API, XChaCha included, follows, so those CPUs earn their mark, the ones with SSSE3
on `x86_64-unknown-linux-gnu` only, whose SSSE3 ChaCha20 object the Lean
proof covers. `AeadDispatch` models
`RandomizedNonceKey`, which reaches the system's random source, and
`Rind/ChaCha20Poly1305Test.lean` checks `Rind/Spec.lean`'s transliterations
against RFC 8439's and draft-irtf-cfrg-xchacha-03's test vectors.

ChaCha20-Poly1305's one pass on aarch64, from
`low::aarch64::chacha20poly1305`'s `seal` and `open` down to
pyca/verified-garbage's SVE2 routines, on CPUs with SVE2, and its NEON
routines, on CPUs without it at the lengths `seal_runs_vg` and
`open_runs_vg` name (`SealsNeon`: 577 to 768 bytes and from 897;
`OpensNeon`: 129 to 256, 449 to 576, 641 to 831, and from 961), in
`Rind/Aarch64/ChaCha20Poly1305Audit.lean`:

- `chacha20_poly1305_seal_sve2_spec` and `chacha20_poly1305_seal_neon_spec`:
  the data becomes RFC 8439 section 2.8's ciphertext, and the tag is its tag
  over the AAD and it;
- `chacha20_poly1305_open_sve2_spec` and `chacha20_poly1305_open_neon_spec`:
  the result is whether RFC 8439's tag over the AAD and the ciphertext is the
  one given, leaving the plaintext in place if it is and zeros if not.

They rest on the theorems `vg_chacha20_poly1305_seal_sve2_spec`,
`vg_chacha20_poly1305_open_sve2_spec`, `vg_chacha20_poly1305_seal_neon_spec`,
and `vg_chacha20_poly1305_open_neon_spec`, which project VG's checked contracts, and
assume the CPU-feature check finds SVE2, or finds none, as the routine needs.
The caller proves the AAD fits a Rust object and the message fits the
32-bit block counter. Together those bounds leave room for a disjoint
layout of the buffers and stack.
`Rind/Aarch64/ChaCha20Poly1305.lean` carries them to the AEAD API. CPUs
without SVE2 run rind's structured copy of aws-lc's `chacha20_poly1305_armv8`
at the other lengths, which `Rind/Aarch64/ChaCha20Poly1305Seal.lean` and
`ChaCha20Poly1305Open.lean` prove computes the AEAD, and
`Rind/Aarch64/ChaCha20Poly1305Asm.lean` constant-time. The generated wrapper proofs
use `ChaCha20Poly1305Binding` and `aapcs64_call.chacha20poly1305` to transfer
those executions to Rust. The open compares the tag in constant time.
`seals` and `opens` establish `Seals` and `Opens` for every AAD and message
length, assuming `RunsChaCha20Poly1305`.
The entry guard admits the call and the SVE2 check returns. The programs
are the ones `admin/prove lean` checks in the Linux build, which `admin/apple-bytes`
checks Apple's build holds in any layout: each `.apple.s` body starts a Mach-O
section of its own, whose alignment keeps its entry 64-byte aligned as on
Linux.

ChaCha20 on x86_64, at every length, from `cipher::ChaCha20` down to
pyca/verified-garbage's AVX2 and AVX-512 VL routines, aws-lc's SSSE3 routine,
and HACL*'s rounds, in `Rind/X86_64/ChaCha20Cipher.lean`, closed in
`Rind/X86_64/ChaCha20Audit.lean`:

- `chacha20_apply_keystream`, on any CPU (where `new` picks no VG routine and
  finds SSSE3 it assumes `LinuxBuild`, rind's `x86_64-unknown-linux-gnu` build;
  an x86_64 Mac's SSSE3 routine is Apple's copy, which no proof covers): a
  buffer that needs more blocks than remain before the 32-bit block counter
  wraps is refused with `WrongLength` and left as it is, and otherwise it
  becomes RFC 8439's encryption of it under the key, the block counter, and
  the nonce.

It rests on `vg_chacha20_init_spec`, `vg_chacha20_apply_avx2_spec`,
`vg_chacha20_apply_avx512vl_spec`, and `chacha20_ctr32_ssse3_4x_spec`, which
carry the checked executions (`StreamRuns`) through `sysv_x86_64_call.vgchacha20` and
the SSSE3 binding through `sysv_x86_64_call.chacha20`, and composes them as `cipher` does.
`chacha20_apply_keystream` assumes `RunsCipher`: the entry guard admits the
call, the CPU-feature checks return, and, where `new` picks no VG routine and
finds SSSE3, rind's build assembles the `x86_64-unknown-linux-gnu` object the
Lean proof covers (`LinuxBuild`, which no axiom states). Three theorems prove it
from what the machine returns: `RunsCipher.linux` on that build,
`RunsCipher.avx2` where `HaveAvx2`'s check returns a token, and
`RunsCipher.no_ssse3` where `HaveSsse3`'s returns none. None covers an x86_64
Mac with SSSE3 but not AVX2, so its rows keep the assumption open.

ChaCha20 on aarch64, at every length, from `cipher::ChaCha20` down to
pyca/verified-garbage's NEON and SVE2 routines and cifra's scalar loop,
closed in `Rind/Aarch64/ChaCha20Audit.lean`:

- `chacha20_apply_keystream`, on any CPU: a buffer that needs more blocks
  than remain before the 32-bit block counter wraps is refused with
  `WrongLength` and left as it is, and otherwise it becomes RFC 8439's
  encryption of it under the key, the block counter, and the nonce.

It rests on the theorems `vg_chacha20_init_spec`,
`vg_chacha20_apply_neon_spec`, and `vg_chacha20_apply_sve2_spec` in
`Rind/Aarch64/VgChaCha20.lean`, which carry VG's contracts on Arm's Sail model (`StreamRuns`)
through `aapcs64_call.vgchacha20`. VG runs the whole request from 192 bytes with SVE2
or 256 bytes with NEON alone. For shorter requests,
`Rind/Aarch64/ChaCha20Scalar.lean` proves through Aeneas that cifra's
one-block `core` computes the RFC 8439 keystream and `cipher_scalar` XORs
it into the buffer, including the final partial block.
`chacha20_apply_keystream` assumes `RunsCipher`: the entry guard admits the
call and the SVE2 check returns.
