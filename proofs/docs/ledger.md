## TCB & Axiom Ledger

A Lean theorem here is as good as everything it trusts. Beyond Lean's kernel
and the lemmas Mathlib and Aeneas prove:

| Trusted | For | What checks it |
|---|---|---|
| Elaborators and tactics, Lean's, Mathlib's, Aeneas's, and `proofs/`'s own, which run arbitrary code | each declaration they add passed the kernel, since `#print axioms` and `Axioms.lean` read the environment they built | `admin/prove lean` replays the declarations of `Rind` and of the vendored dalek and VG modules it imports through a fresh kernel (`admin/kernel-replay.lean`), after checking the replay rejects `KernelReplayFixture.lean`'s theorem that skipped the kernel. It follows compiled types and bodies into imported modules and always rejects `sorryAx`. Beyond Lean's own axioms and the [reviewed allowlist](../allowed-axioms.jsonl), the audit and [`#bv_axioms`](../Rind/BvAxioms.lean) require both a name containing `._native.bv_decide.ax_` exactly once and the statement `@Eq Bool (Std.Tactic.BVDecide.Reflect.verifyBVExpr exprDef certDef) true` with two constant arguments. That checks the claim's shape; [the certificate check](#bv_decide-certificates) then checks each certificate with cake_lpr. The kernel checks each safe definition and theorem, and only the type of each axiom, which the `Axioms.lean` pins bound, `bv_decide`'s included; like `leanchecker`, it skips `unsafe` and `partial` definitions, which the kernel lets no safe declaration use. Mathlib's, Aeneas's, and other upstream modules are their CI's |
| Charon and Aeneas, with Aeneas's models of `core` and rind's in `Rind/Core.lean` | the Lean translation computes what the Rust does. It omits drops. [68 drop entries and `rind::KeyPair`](release-rust.md#release-drop-glue) have separate ELF proofs | upstream's tests and [differential tests against checked Rust](../../admin/spec-tests) for rind's executable models |
| [Drop-glue lifter](release-rust.md#release-drop-glue), ELF tools, linker and ABI | its semantics of the instruction subset it interprets, its path exploration, the stack, feature cache and heap blocks are disjoint from the value, CPU detection preserves the value and selects supported instructions, and `__rust_dealloc` and `memset` keep the ABI | review of the interpreter, comparison with the Lean certificate on both targets, [proofs on Sail and Kraken](release-rust.md#drops-proven-on-audited-isas) that the effects of 66 entries and the 8 `box_*` frees are the ones it lifts and that `rind::KeyPair`'s 20 accessors find the payloads it reads, given `__rust_dealloc`'s contract and [a hand-read table of each value's blocks](../Rind/Drop/Blocks.lean), cosimulation of every entry on the CPU and under SDE or qemu-aarch64, `admin/drop-manifest`, and the whole-value and heap wipe tests |
| Hand models of Rust Aeneas cannot translate, below | each computes what the Rust it quotes does | `admin/prove` fails when a quote no longer matches the source; [the hand-model quest](/quest/m4/aeneas-fn-pointers.md) retires them |
| Rind assembly leakage contracts in `Rind/Leakage.lean` and `Rind/GcmLeakage.lean` | the input domain and public observations capture the intended policy | unaudited. `VgLeakage` and `VgGcmLeakage` check agreement with VG registrations |
| Transliterated upstream specs: s2n-bignum's, mlkem-native's, Vale's, cryptol-specs' SHA-512 and AES-256 key wrap, SymCrypt's and HACL*'s RSASSA-PSS, AES/CTR, BLAKE2b, Ed25519, agile HMAC/HKDF and agile HPKE | each is the spec it names | review against the pinned upstream file. For AES/CTR, check the FIPS 197 and SP 800-38A vectors in `Rind/HaclAes.lean`, for AES-256 key wrap the vectors cryptol-specs states, in `Rind/CryptolAesKw.lean`, and for BLAKE2b the digests `Rind/Argon2/HaclBlake2Test.lean` checks. For the others, use [`admin/spec-tests`](spec-tests.md#the-spec-tests), which runs each on published vectors and random inputs, HACL*'s RSASSA-PSS through `Rind/RsaPssHacl.lean`'s proof that it equals `Rind/Rsa.lean`'s, its Ed25519 through `Rind/HaclEd25519.lean`'s proof that it equals `Rind.Ed25519`'s, and its HMAC and HKDF through `Rind/HaclHmacHkdf.lean`'s, and its HPKE key schedule through `Rind/HaclHpke.lean`'s |
| Rind-authored specs: its transcriptions of FIPS 180-4, 186-5, 197's inverse cipher, 204 and 205, SP 800-38A, 38D's truncated tags and 38F, X.690's DER, and RFCs | each is the standard it names | unaudited, so a theorem stated in one earns at most a ? (maintainer, 2026-12-20). The specifications listed in [`admin/lean_foundations.py`](../../admin/lean_foundations.py) additionally await external grounding. `Rind/MlDsaSpec.lean`'s FIPS 204 transcription is not in that list and blocks as an unreviewed module until its proof source is reviewed. [`admin/spec-tests`](spec-tests.md#the-spec-tests) runs each on published vectors and random inputs. For RFC 9180, `Rind/HpkeSpecTest.lean` checks Appendix A.1.1 with Lean `#guard`s. For Argon2id and its BLAKE2b, `Rind/Argon2/SpecTest.lean` checks RFC 9106 §5.3 and one five-lane OpenSSL tag with `#guard`s |
| Contracts of routines rind adds to VG's, `verified-garbage/RindIsa/Spec/` | each states what a caller of the routine relies on, as VG's `Spec/` does | review; `RindIsa/Spec/Cbc.lean`'s decryption contract is VG's `aesDecryptContract` but for the key schedule it reads, which its `#guard`s check against the schedules rind's AES-NI decryption keys hold |
| Intrinsic models, `Rind/X86_64/Simd.lean` | each computes what its instruction does | `admin/simd-vectors.rs` and `admin/avx512-vectors.rs` run it on hardware |
| Imported theorems restated as axioms, below | an upstream proof is about the Rust wrapper's arguments and result | each docstring cites the theorem at the pinned revision, [the composition rule](/quest/m2/verified/README.md#composition-rule) bounds what it says, `admin/prove quotes` checks the fiat-crypto, Vale, SAW and NSym docstring excerpts and wrapper bindings, and `admin/prove lean` generates VG's bindings from the checked contracts; those under `Generated/` that `admin/hol-axioms` writes, [its rules](generated-axioms.md#generated-axioms) generate from the theorem's statement, and `admin/prove bytes` fails on any difference |
| HOL Light X25519 definition equivalence | `Rind/HolX25519.lean` transliterates HOL Light's `rfcx25519`, which the x86_64 and aarch64 s2n-bignum contracts and the armv7 `X25519_NEON_SUBROUTINE_CORRECT` contract state. `rind.spec.rfcx25519`, the X25519 spec on every target, runs its ladder, and `rind.spec.hol.rfcx25519_eq` proves the two equal for all numbers | review against the pinned HOL Light files, as the [trust base](trust-base.md#trust-base) lists them, and [the spec tests](spec-tests.md#the-spec-tests) |
| Assembly's object code | rind's build emits the instructions a proof is about, assembler and linker included | `admin/prove bytes`, `admin/prove lean`, and `admin/vg-bytes` compare the bytes |
| Instruction models: HOL Light's kernel, s2n-bignum's x86 and Arm models, VG's Lean models, rind's extensions | each instruction does what the CPU does | `admin/prove cosim` checks HOL Light and `admin/prove vg` checks Lean against the CPU, Intel SDE or qemu. Lean's x86_64 checks include directed inputs alongside random ones. The [AArch64 inventory](../verified-garbage/Cosim/aarch64-inventory.txt) checks the forms in use and their operand restrictions. [Lean theorems](aarch64-sail.md#the-aarch64-sail-pilot) establish EL0 Sail refinement for rows marked `sail` under the stated memory, linker and ABI assumptions. Unmarked rows rely on cosimulation. For the listed x86_64 register-only GPR forms, `admin/prove cosim` also cross-checks flags and registers between Lean (VG and rind) and upstream HOL Light's model. See [x86_64 flag definedness](vg.md#x86_64-flag-definedness). |
| Lean's compiler, where the constructs below appear | compiled code agrees with the kernel's | none |
| The CPU | it implements its architecture manual | none |

Lean's compiler, trusted beyond the kernel wherever one of these appears:

| Construct | Trusts |
|---|---|
| `bv_decide`, `bv_check` | each call adds an axiom that Lean's compiled LRAT checker accepted a SAT solver's certificate. cake_lpr rechecks every certificate against the regenerated CNF ([below](#bv_decide-certificates)), so what stays trusted is the compiled evaluation of the expression, the bit-blaster and the CNF generator, and the axiom's literal claim about Lean's checker |
| `native_decide`, `decide +native` | each would add an axiom that Lean's compiled code evaluated a proposition as the kernel would; `admin/ledger` fails on any |
| `@[implemented_by]`, `@[extern]` | the compiler runs another definition than the one proofs use, as for the AES S-boxes' tables, which `sboxFast_eq` and `invSboxFast_eq` prove equal |

Which axioms each top-level theorem rests on, through every definition it
uses, `Rind/<Arch>/Axioms.lean` pins, so growing it fails the build. `admin/ledger`
groups them by source, by file, and names by declaration the fiat-crypto,
Vale, SAW and NSym axioms whose upstream quotes `admin/prove quotes` checks. It fails CI
on a `sorry`, a `native_decide`, or an axiom its groups do not cover. It holds no counts, which would
go stale whenever another pull request lands first. [The trust base](trust-base.md#trust-base)
says what each trusted item is.

[allowed-axioms.jsonl](../allowed-axioms.jsonl) lists the exact assumptions
reviewed against the ledger below. Both strict replay and weekly nanoda
read this file directly. Source comments, open namespaces and theorem
pins cannot grant permission. Lean's `propext`, `Classical.choice` and
`Quot.sound` are built in. The audit checks `bv_decide` certificates
separately by name and type. None of these belong in the file.

### HACL* Agile HMAC and HKDF

[`Rind/HaclHmacHkdf.lean`](../Rind/HaclHmacHkdf.lean) transliterates HACL*'s `Spec.Agile.HMAC` and `Spec.Agile.HKDF` at commit [`f557259007db9933442dde10aa995c1b00bd3446`](https://github.com/hacl-star/hacl-star/tree/f557259007db9933442dde10aa995c1b00bd3446), which `admin/import-hacl` also pins, with the `Lib.Sequence.generate_blocks` and `Lib.LoopCombinators.repeat_gen` loops HKDF-Expand runs. `rind.hacl.correspondence` proves `Rind.HashSpec`'s `hmac`, `hkdfExtract` and `hkdfExpand` equal to them for every hash `H`, assuming for HKDF-Expand only that `H` returns `hashLen` bytes, as HACL*'s result type of `hmac` states.

### `bv_decide` certificates

Each `bv_decide` axiom states `verifyBVExpr exprDef certDef = true`: that
Lean's compiled LRAT checker accepted the certificate `certDef` for the CNF
Lean bit-blasts the expression `exprDef` into. Lean's kernel proves, through
its verified bit-blaster and Tseitin encoding, that the expression is then
unsatisfiable if that CNF is. `admin/prove lean` checks that last fact for
every such axiom of the modules the kernel replay checks, and the
[ArmPilot](aarch64-sail.md#the-aarch64-sail-pilot) replay (in `lean ArmPilot`, full `lean`,
and AArch64 `vg`) for the pilot's closure, with cake_lpr, the LRAT checker
CakeML's verified compiler built from a checker proved sound in HOL4, which
`flake.nix` pins. `admin/check-bv-lrat.lean` fails on any axiom that names
`bv_decide` or its checker in another shape, regenerates each CNF as
`verifyBVExpr` does (a `rfl` theorem fails its build if Lean derives it
another way), and writes the certificate as textual LRAT; `admin/check-bv-lrat`
runs cake_lpr on each pair in parallel, caching passes by the hash of the CNF,
the certificate and the checker. Before each check it confirms cake_lpr
rejects an emptied certificate, a certificate against another CNF, and a
forged axiom pairing one fixture's expression with another's certificate.

That leaves trusted the compiled evaluation of `exprDef`, `certDef`, the
bit-blaster and CNF generator, which must compute what the kernel's
definitions do, and the DIMACS printer; cake_lpr's HOL4 proof, CakeML's
compiler proof, and the C shim, compiler and linker that build it from the
x86_64 or ARMv8 assembly CakeML emitted. The axiom's literal claim
that Lean's compiled checker returned `true` stays an assumption about Lean's
compiler too, which only a proof using the axiom otherwise than through
`unsat_of_verifyBVExpr_eq_true` would rest on. Outside Linux, where
`flake.nix` builds no cake_lpr, `admin/prove lean` names the check as not run
and fails at its end.

When changing an assumption, review its statement and provenance, update
the ledger and theorem pins, and edit the allowlist in the same PR. Put
one fully qualified name per line in compact JSON, sorted by line, with
a string for each text component and an integer for each numeric one.
For example, `["RustAx","subtle"]` names `RustAx.subtle`.
`admin/ledger check` checks the format. `admin/prove lean --changed` rejects
unlisted axioms under the modules an edit affects, and the full run, main's
nightly, any other and entries unused across all replay groups.
The weekly check covers a subset, so it allows unused entries.

In the architecture, NIST, RSA, hash and Argon2 pin files,
`#check_witness` checks one simultaneous assignment to the arguments of each
theorem pinned with `#print axioms`, including implicit arguments, proofs and
binders inside named contracts. `#bv_axioms` always requires a checked witness, including
in the x86_64, ARMv7 and MCU pin files, the SymCrypt bridge (`Rust.lean`)
and the external-kernel fixture.
The shared bitvector checker rejects both unlisted ordinary axioms
and named axioms the theorem no longer uses. For `VG.ConstantTime`,
`Rind/ExecWitness.lean` derives two runs from one concrete non-faulting
execution with matching public inputs.

Every `#check_witness` checks the statement boundary. The witness module's
`#print axioms` handler also checks theorem pins without witnesses, including
ARMv7 P-521. Standalone assembly pins use `#check_spec_boundary` in
each architecture's `AssemblyBoundary.lean`. The check follows
structure fields, types and definitions visible in Lean's environment and
rejects dependencies on `VerifiedGarbage.Spec` modules. Theorem bodies can
use VG for checked equivalences. The separate axiom pins still include
per-routine FFI assumptions whose types reference VG.

A calling rule, `Linked c → Sound c`, proves `False` if it covers a call with no
entry state or an exit no Rust result matches. `#check_spec_boundary rule using
theorem` (`Rind/CallBoundary.lean`) therefore requires a theorem that every call
it covers is `rind.abi.Possible`, resting only on Lean's axioms and
`bv_decide`'s. Each target lists the run relations it knows and the entry states
they describe, on Arm's Sail model those a machine at the loaded code represents.
The families still without a theorem are the `exemptions` there, each with its
reason and number of calls. A line goes when its family names a theorem, and
`admin/prove lean --changed` refuses a line or call the base lacks.

`Rind/Leakage.lean` describes the assembly inputs and public observations
without the functional postconditions. `Rind/VgLeakage.lean` and
`Rind/VgGcmLeakage.lean` relate the hashes, authentication results and
prepared GCM context to the registered constant-time proofs.
`Rind/Program.lean` specializes generators that read constants from VG
specifications. Lean checks that the resulting instruction trees are
definitionally equal to the ones in the registrations.

The guard records the witness and the opaque calls it assumes return. For x86_64 SHA-1
it pins the opaque routines to a concrete compression model. Argon2 pins the allocator outcome for
each success or failure path that assumes one. Direct axiom pins record the
assumptions themselves. A witness that uses axioms beyond those of the pinned
theorem and Lean's logic lists its exact additional dependencies with `with [axiom, …]`.
`#bv_witness` checks the same but accepts `bv_decide` certificates without
naming them, as `#bv_axioms` does: a witness that runs a routine of VG's on Arm's
Sail model rests on the model's 263. For example,
`getrandom::fill` and the indexed P-256, P-384 and P-521 draws receive a borrowed
slice. Their modeled results carry that slice's length for every status,
leaving the bytes and the system error arbitrary.

The rows `admin/ledger` generates are in [`proofs/ledger/`](../README.md#axiom-ledger).
