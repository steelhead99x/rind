# [L] Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement

## Goal

Every AArch64 instruction form executed by Rind's VG and `RindIsa` assembly routines is proven in `ArmPilot` to refine Arm's official ASL specification (`sail-arm`), and each routine's top-level correctness and leakage theorems compose with the Sail refinement theorem so VG's AArch64 ISA model drops out of Rind's proof foundation completely.

## Plan

**Done**

Every form in the AArch64 inventory refines Arm's Sail model, and every
registered routine lifts from its loaded words to the machine's own
word-by-word runs through RET, or for an inline block to its end. Git history holds the slices.
[`proofs/README.md`](/proofs/README.md) describes the lifts:

- `LoadedCode.paired` covers placed, call-free RindIsa functions. `SailRun` is
  the run relation an ABI rule reads in place of RindIsa's `Exec`, and
  `SailBlock` the one for an inline block, which ends at the word after it.
- `Rind/AssemblyAxiom.lean` requires those relations, and their leakage claims,
  of every AArch64 routine it binds.
- The `Direct` theorems and `block_direct` cover the VPAES callers, and
  `VgRoutines`' `OnSail` theorems every VG registration.
- `Bignum.Contract` covers the eight inline bignum blocks, whose arithmetic
  stays in HOL Light.
- `admin/linked-words` checks the image assumptions against rind's own link.

`aapcs64_call.rsamont`, `aesgcm`, `aesgcmshort`, `argon2`, `ghashneon`,
`ghashpmull`, `pointselect`, `compare`, `mixadd`, `mldsa`, `chacha20poly1305`
and `vpaes` read Sail runs, and the generated `ct_compare_bytes` and SHA-256
axioms come from them. RindIsa's instruction semantics are no longer trusted for
RSA's Montgomery products, the eight-way AES-192-GCM kernels, short AES-GCM
messages, aws-lc's VPAES key setup, single blocks, CTR and CBC, Argon2's
compressors, either GHASH's key setup and block hashing (`gcm_init_*` and
`gcm_ghash_*`), P-521's comb row select (`bignum_aff_point_select_p521_neon`),
the P-256 and P-384 mixed additions, ML-DSA's three inner products, the
comparisons behind `ct_equal`, aws-lc's NEON ChaCha20-Poly1305, or any SHA-256
block function (`_hw`, `_nohw` and `_x4`), which TLS 1.3, HMAC, HKDF and
SLH-DSA's SHA2 sets rest on. No axiom under AES-GCM's proofs reads `Exec` any
more. The three VG axioms behind AES-192 without SHA3 name no run: they restate
contracts VG proves over its own `Exec`.

`gcm8x192.linked_entry` and `linked_output` in `AesGcm8x192Witness.lean` prove
that every call `aesgcm` admits has an entry state, a loaded machine in that
state, which `SailRun` is vacuous without, and a readback. `Sha256Witness.lean`
proves the same of every call the generated SHA-256 axioms admit. That needed
bounds on the slices, below 2^63 bytes, or 2^61 for each of the four lanes: no
memory holds the 2^64 - 64 bytes the axioms used to allow beside the scalar
routine's 144-byte frame or the four lanes' state.
`SailLink.lean` links objects into one image, resolving the BL, ADRP and ADD
relocations rind's encoder emits, and gives a machine at each. `linked_alone` serves a call-free function or an
inline block. `MixWitness.lean` uses it to prove the same of every call `mixadd`
admits, whose operands have fixed sizes, so it needed no bound. `mldsa` takes
its calls from `CallDesc.sailBlock` in `Aapcs64.lean`, whose `sailBlock_possible`
proves it of every description. `plain_placed` places a long straight-line block
in one pass, where `placedInline` is quadratic in its length.

`vpaes` calls helpers, and key setup's leave a return address below the stack
pointer, so no one exit state fits every image as `SailRun` needs. `CallsRun` in
`SailMachineLayout.lean` holds the image and machine in its states instead, and
`LoadedCalls` requires every function in `Code.calls` at its symbol with direct
BLs. `callsCall` builds such a call from a RindIsa entry, frame and output.
`VpaesWitness.lean` proves its entry states and readbacks in the image
`SailLink.lean` links of its callers and helpers.

- Advisor: Require checked direct BL targets and word-by-word Sail execution
  for foundation discharge and future arbitrary-run claims. Reject veneers
  there until their instructions, PCs and data accesses are proven. This avoids
  trusting silent linker steps or proving every veneer template up front.

The seven `vg*` rules, ChaCha20, ChaCha20-Poly1305, PBKDF2, SHA-512, RSA's
precomputation, P-256 and P-384, take their calls from `vgCall` in
`VgCallLayout.lean`, which reads `CallDesc`'s description of the Rust call off the
machine. VG's state, contracts and `Exec` left the trusted rules and appear only
in the proofs (`VgCallSail.lean`). `VgWitness.lean` proves an entry state, in the
image `SailLink.lean` links of the program, its callees and its tables, and a
readback for every call the rules admit. The rules' bounds did not change: slices
below 2^63 bytes already leave room for the stack and the tables beside them.

**Remains**

No aarch64 ABI rule reads `Exec` any more. Update the compiled foundation classifier in
`admin/lean_dependencies.py` (earning `✓` also requires spec grounding from
[vg-spec-equivalence](/quest/m1/foundations/vg-spec-equivalence.md) and
hash-pinned `HUMAN_REVIEWED_FOUNDATIONS` sign-off from
[signed foundations](/CONTRIBUTING.md#signed-foundations);
Sail leakage claims feed the separate constant-time badge/column in
[replay-freshness-and-ct-badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md)).
Keep the existing marks until then.

## Related

- [Eliminate VG specifications from top-level Rind theorems](/quest/m1/foundations/vg-spec-equivalence.md) - discharges the spec half so AArch64 VG routines earn `✓` end-to-end
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - replaces bespoke `*Binding.lean` files with generic `Aapcs64` `CallDesc` over `SailRun`/`SailBlock`/`CallsRun`
- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - ensures every `aapcs64_call` constructor carries entry and output satisfiability witnesses
- [Enforce replay freshness on the site and add a separate constant-time badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md) - consumes Sail leakage proofs for the separate constant-time column
