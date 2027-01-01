# [L] Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement

## Goal

Prove that every AArch64 instruction form Rind's VG and `RindIsa` routines use
refines Arm's ASL specification through Sail. Meet the
[three conditions](/proofs/docs/aarch64-sail.md#the-aarch64-sail-pilot) before
relying on that refinement. Compose it with each routine's correctness and
leakage theorems so they no longer depend on VG's AArch64 ISA model.

## Plan

**Done**

Every form in the AArch64 inventory refines `ArmPilot`, and every
registered routine lifts from its loaded words to the machine's own
word-by-word runs through RET, or for an inline block to its end. Git history holds the slices.
[`proofs/README.md`](/proofs/README.md) describes the lifts:

- `LoadedCode.paired` covers placed, call-free RindIsa functions. `SailRun` is
  the run relation an ABI rule reads in place of RindIsa's `Exec`, and
  `SailBlock` the one for an inline block, which ends at the word after it.
- The `Direct` theorems and `block_direct` cover the VPAES callers, and
  `VgRoutines`' `OnSail` theorems every VG registration.
- `Bignum.Contract` covers the eight inline bignum blocks, whose arithmetic
  stays in HOL Light.
- `admin/linked-words` checks the image assumptions against rind's own link.

`aapcs64_call.rsamont`, `aes`, `aesgcmshort`, `ghashneon`,
`ghashpmull`, `pointselect`, `compare`, `mixadd`, `mldsa`, `chacha20poly1305`,
`sha1`, `sha256` and `vpaes` read Sail runs. RindIsa's instruction semantics are no longer trusted for
RSA's Montgomery products, short AES-GCM messages, aws-lc's VPAES key setup, single blocks, CTR and CBC, either GHASH's key setup and block hashing (`gcm_init_*` and
`gcm_ghash_*`), P-521's comb row select (`bignum_aff_point_select_p521_neon`),
the P-256 and P-384 mixed additions, ML-DSA's three inner products, the
comparisons behind `ct_equal`, aws-lc's NEON ChaCha20-Poly1305, or any SHA-256
block function (`_hw` and `_nohw`), which TLS 1.3, HMAC and
HKDF rest on. No axiom under AES-GCM's proofs reads `Exec` any
more.

The AES, `aesgcmshort`, `chacha20poly1305`, `compare`, `ghashneon`, `ghashpmull`, `mixadd`, `mldsa`, `pointselect`, `rsamont`, `sha1`, `sha256` and
`vpaes` rules read no RindIsa program, encoder or VG state either: a call names the Rust computation, its `CallDesc`,
the release build's words and `ArmPilot` running them (the design below).

`CallDesc.possible` in `Aapcs64Possible.lean` proves that every call over release
words has an entry state, a loaded machine in that state, which `SailRun` is
vacuous without, and a readback. That needed a bound on the slices, below 2^63 bytes in total: no memory holds the
2^64 - 64 bytes the axioms used to allow beside the scalar SHA-256 routine's
144-byte frame.
`plain_placed` places a long straight-line block in one pass, where
`placedInline` is quadratic in its length, and `plain_words` compares one with
the release words.

VPAES helpers may leave a return address below the stack pointer, so the exit
state depends on the loaded image. `Aapcs64CallsProof.lean` checks the caller
and every helper against the release words. The generated calls share one
aligned copy of the constant table.

- Advisor: Require checked direct BL targets and word-by-word Sail execution
  for foundation discharge and future arbitrary-run claims. Reject veneers
  there until their instructions, PCs and data accesses are proven. This avoids
  trusting silent linker steps or proving every veneer template up front.

The six `vg*` rules, ChaCha20, ChaCha20-Poly1305, ML-KEM-768, SHA-512, RSA's
precomputation, and P-384, read release words too, so every AArch64 calling
rule does. VG's programs, state, contracts and `Exec` appear only in the proofs
(`VgRelease.lean` and `VgCallSail.lean`), `VgReleased.lean` has the kernel check
that the words are each program's, and `VgRoutines.lean` carries VG's constant time
to them. `VgWitness.lean` proves an entry state and a readback for every call the
rules admit.

The AES, AES-GCM and HPKE statements identify VPAES keys by the translated
Rust constructors in `VpaesKeyIs.lean`. The rule checks the stored round count. `VpaesFfi.lean` proves that every key of a valid length has
such a schedule and that the constructor supplies it.

**Remains**

No aarch64 ABI rule reads `Exec` any more. Before the compiled foundation
classifier in `admin/lean_dependencies.py` can count Arm ASL via Sail, meet
[all three conditions](/proofs/docs/aarch64-sail.md#the-aarch64-sail-pilot).

1. Write Rind's own library for Sail's Lean output in place of lean-sail and
   have the maintainer read and sign it.
2. Prove `ArmPilot`, including `ArmPilot.EL0` and `Generated.{Decode,Execute}`,
   equivalent to Sail's output on that library for every form in the inventory
   ([trial](https://github.com/kixel-ai/rind/issues/2689#issuecomment-8042110151)).
3. Account for the changes `prepare` in `admin/import-sail` makes to Sail's inputs.

Its proofs carry footnote ¹ until then. Dropping footnote ⁴ also requires spec
grounding from
[vg-spec-equivalence](/quest/m1/foundations/vg-spec-equivalence.md). Sail leakage claims feed the separate constant-time
badge/column.

### Design: a rule over release words

A call's trusted statement names the Rust computation, its `CallDesc`, the
release build's words as data, and `ArmPilot`. RindIsa programs, the
encoder, `RindRelated`, `SailRun` and VG's contracts stay in the proofs.

- `ArmPilot/Step.lean` holds `step`. It is part of the ISA model, so it stays
  under a prefix nobody can sign.
- `Rind/Aarch64/Machine.lean`, trusted, imports only the Sail slice. It holds
  `Image` (words and symbol addresses), `Code`, `Code.Loaded` and `Code.Runs`.
  `Code` is a list of pieces: `words`, an ADRP/ADD `address` pair and a BL
  `call`, the last two of which the linker fills in. It also lists its callees
  and says whether it is an inline block, so one relation covers a function, a
  block and a function that calls others. `Loaded` keeps the link assumptions:
  relocated or relaxed address pairs, and direct calls with no veneer.
- `Rind/Aarch64/Aapcs64.lean`, trusted, keeps `CallDesc` but numbers registers as
  the machine does, and states entry, frame and result on the machine. The frame
  keeps every register up to x30 that the call does not list as changed, x18 and
  x29 included, where RindIsa's `Frame` could not say x18.
- `Rind.abi.Invocation` takes a state and a trace type instead of a `VG.ISA`. The
  x86_64 rule passes the same types as before, so what it states does not change.
- `Rind/Aarch64/Release/*.lean` holds each family's words and address pairs, and
  the generated call names the statics. `admin/aarch64-words` writes them from
  the release listing that `admin/prove` extracts, which fails if a file differs.

New trusted modules go in `ABI_MODULES` in `admin/lean_foundations.py`, so a ✓
over one carries footnote ³.

Kernel-checked:

- `Sound.sail`, `Sound.sailBlock`, `Sound.sailBlockUsize` and `Sound.words` in
  `Aapcs64Proof.lean` turn the rule for release words into the contract a
  routine's proof already meets. `release_words` has the kernel compare the
  proof's program with the words, so a bridge proof changes by one term.
- `CallDesc.possible` and `CallDesc.possible_usize` in `Aapcs64Possible.lean`
  prove every described call `Possible`. The `constant_time` theorem carries
  leakage to the words, which `#check_spec_boundary` requires of each call.

## Waiting

- kixel-ai/rind: https://github.com/kixel-ai/rind/pull/2779 lands on `main`, implementing conditions 1–3 in `proofs/sail-trial/` (`Sail.lean`, `Armv9/`, `Trial/Relation.lean`, `TRUST.md`). Check with `gh pr view 2779 --repo kixel-ai/rind --json state`.

## Related

- [Eliminate VG specifications from top-level Rind theorems](/quest/m1/foundations/vg-spec-equivalence.md) - discharges the spec half so AArch64 VG routines earn `✓` end-to-end
