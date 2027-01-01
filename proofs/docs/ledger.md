## TCB & Axiom Ledger

A Lean theorem here is as good as everything it trusts. Beyond Lean's kernel
and the lemmas Mathlib and Aeneas prove:

| Trusted | For | What checks it |
|---|---|---|
| Elaborators and tactics, Lean's, Mathlib's, Aeneas's, and `proofs/`'s own, which run arbitrary code | each declaration they add passed the kernel | `admin/prove lean` replays the declarations of `Rind` and of the vendored VG modules it imports through a fresh kernel (`admin/kernel-replay.lean`), after checking the replay rejects `KernelReplayFixture.lean`'s theorem that skipped the kernel. It follows compiled types and bodies into imported modules and always rejects `sorryAx`. Beyond Lean's own axioms and the [reviewed allowlist](../allowed-axioms.jsonl), the audit and [`#bv_axioms`](../Rind/BvAxioms.lean) require both a name containing `._native.bv_decide.ax_` exactly once and the statement `@Eq Bool (Std.Tactic.BVDecide.Reflect.verifyBVExpr exprDef certDef) true` with two constant arguments. That checks the claim's shape; [the certificate check](#bv_decide-certificates) then checks each certificate with cake_lpr. The kernel checks each safe definition and theorem, and only the type of each axiom. The replay enforces the allowlist and checks the shape of `bv_decide` axioms. Like `leanchecker`, it skips `unsafe` and `partial` definitions, which the kernel lets no safe declaration use. Mathlib's, Aeneas's, and other upstream modules are their CI's |
| Charon and Aeneas, with Aeneas's models of `core` and rind's in `Rind/Core/` | the Lean translation computes what the Rust does. It omits drops. [Drop glue](release-rust.md#release-drop-glue) has separate ELF proofs | upstream's tests and [differential tests against checked Rust](../../admin/spec-tests) for rind's executable models |
| [Drop glue](release-rust.md#release-drop-glue)'s ELF reader, LLVM's x86_64 disassembler, the linker, loader and ABI, `detect_once`, `__rust_dealloc`, and [hand-read](../Rind/Drop/Blocks.lean) [tables](../Rind/Drop/Tagged.lean) of each value's blocks and valid tags | the release rlib and its entries hold the bytes, relocations, sizes and tables printed, and a program links and loads them as such. `detect_once` finds AVX2 only where the CPU has it, and it and `__rust_dealloc` keep the ABI and write only what is theirs. A value holds the blocks its table lists, apart from each other, the value and the stack, and only the one marked public is not secret | [proofs on ArmPilot and Kraken](release-rust.md#drops-proven-from-machine-code) of every entry, the `box_*` frees and `rind::KeyPair`'s accessors under these premises, which `{Aarch64,X86_64}Witness.lean` meet. `DropCheck.lean` compares the proven code with what the reader prints. [Cosimulation](release-rust.md#cosimulation) checks every entry's certificate on the CPU and under SDE or qemu-aarch64. `admin/drop-glue-test`, `admin/drop-manifest`, and the whole-value and heap wipe tests |
| Hand models of Rust Aeneas cannot translate, below | each computes what the Rust it quotes does | `admin/prove` fails when a quote no longer matches the source; [the hand-model quest](/quest/m4/aeneas-fn-pointers.md) retires them |
| Rind assembly leakage contracts in `Rind/Leakage.lean` and `Rind/ChaChaLeakage.lean` | the input domain and public observations capture the intended policy | unaudited. `VgLeakage` checks agreement with VG registrations |
| Transliterated upstream specs: s2n-bignum's, mlkem-native's, Vale's, cryptol-specs' SHA-512 and AES-256 key wrap, SymCrypt's and HACL*'s RSASSA-PSS, AES/CTR, Ed25519, X25519, P-256, agile HMAC/HKDF and agile HPKE, and the Archive of Formal Proofs' SEC 1 | each is the spec it names | review against the pinned upstream file. For AES/CTR, check the FIPS 197 and SP 800-38A vectors in `Rind/HaclAes.lean`, and for AES-256 key wrap the vectors cryptol-specs states, in `Rind/CryptolAesKw.lean`. For the others, use [`admin/spec-tests`](spec-tests.md#the-spec-tests), which runs each on published vectors and random inputs, HACL*'s RSASSA-PSS through `Rind/RsaPssHacl.lean`'s proof that it equals `Rind/Rsa.lean`'s, its Ed25519 through `Rind/HaclEd25519.lean`'s proof that it equals `Rind.Ed25519`'s, and its HMAC and HKDF through `Rind/HaclHmacHkdf.lean`'s, its HPKE key schedule through `Rind/HaclHpke.lean`'s, and its X25519 through `Rind/HaclCurve25519.lean`'s proof that it equals HOL Light's. For the NIST curves it runs only the curve arithmetic and ECDSA of `Rind/Nist.lean`, not HACL*'s or the Archive of Formal Proofs' point encodings, ECDH and digest conversions |
| Rind-authored specs: its transcriptions of FIPS 180-4, 186-5, 197's inverse cipher and 204, SP 800-38A, 38D's truncated tags and 38F, X.690's DER, and RFCs | each is the standard it names | disclosed via footnote `⁴` (`SPECS_AWAITING_GROUNDING` in [`admin/lean_foundations.py`](../../admin/lean_foundations.py)) until proven equal to an audited upstream specification. [`admin/spec-tests`](spec-tests.md#the-spec-tests) runs each on published vectors (Wycheproof, ACVP/CAVP, RFC) and random differential inputs. For RFC 9180, `Rind/HpkeSpecTest.lean` checks Appendix A.1.1 with Lean `#guard`s. |
| Contracts of routines rind adds to VG's, `verified-garbage/RindIsa/Spec/` | each states what a caller of the routine relies on, as VG's `Spec/` does | review; `RindIsa/Spec/Cbc.lean`'s decryption contract is VG's `aesDecryptContract` but for the key schedule it reads, which its `#guard`s check against the schedules rind's AES-NI decryption keys hold |
| Intrinsic models, `Rind/X86_64/Simd.lean` | each computes what its instruction does | `admin/simd-vectors.rs` and `admin/avx512-vectors.rs` run it on hardware |
| Imported theorems restated as axioms, below | an upstream proof is about the Rust wrapper's arguments and result | each docstring cites the theorem at the pinned revision, [the composition rule](/quest/m2/verified/README.md#composition-rule) bounds what it says, `admin/prove quotes` checks the fiat-crypto, Vale, SAW and NSym docstring excerpts and wrapper bindings, and `admin/prove lean` generates VG's bindings from the checked contracts; those under `Generated/` that `admin/hol-axioms` writes, [its rules](hol-light.md#axioms-generated-from-hol-light) generate from the theorem's statement, and `admin/prove bytes` fails on any difference |
| HOL Light X25519 definition equivalence | `Rind/HolX25519.lean` transliterates HOL Light's `rfcx25519`, which the x86_64 and aarch64 s2n-bignum contracts state. `rind.spec.rfcx25519`, the X25519 spec on every target, runs its ladder, and `rind.spec.hol.rfcx25519_eq` proves the two equal for all numbers | review against the pinned HOL Light files, as the [trust base](trust-base.md#trust-base) lists them, and [the spec tests](spec-tests.md#the-spec-tests) |
| Assembly's object code | rind's build emits the instructions a proof is about, assembler and linker included | `admin/prove bytes`, `admin/prove lean`, and `admin/vg-bytes` compare the bytes. For each routine under [`Rind/X86_64/Release`](../Rind/X86_64/Release/), [`admin/kraken-objects`](../Foundations/Isa/README.md#calls-from-rust) also has GNU objdump read them |
| Instruction models: HOL Light's kernel, s2n-bignum's x86 and Arm models, VG's Lean models, rind's extensions | each instruction does what the CPU does | `admin/prove cosim` checks HOL Light and `admin/prove vg` checks Lean against the CPU, Intel SDE or qemu. Lean's x86_64 checks include directed inputs alongside random ones. The [AArch64 inventory](../verified-garbage/Cosim/aarch64-inventory.txt) checks the forms in use and their operand restrictions. [Lean theorems](aarch64-sail.md#the-aarch64-sail-pilot) prove that rows marked `sail` refine `ArmPilot`, Rind's own unaudited model, under the stated memory, linker and ABI assumptions. Unmarked rows rely on cosimulation. For the listed x86_64 register-only GPR forms, `admin/prove cosim` also cross-checks flags and registers between Lean (VG and rind) and upstream HOL Light's model. See [x86_64 flag definedness](vg.md#x86_64-flag-definedness). |
| Lean's compiler, where the constructs below appear | compiled code agrees with the kernel's | none |
| The CPU | it implements its architecture manual | none |

Lean's compiler, trusted beyond the kernel wherever one of these appears:

| Construct | Trusts |
|---|---|
| `bv_decide`, `bv_check` | each call adds an axiom that Lean's compiled LRAT checker accepted a SAT solver's certificate. cake_lpr rechecks every certificate against the regenerated CNF ([below](#bv_decide-certificates)), so what stays trusted is Lean's own compiled bit-blaster and CNF generator, and the axiom's literal claim about Lean's checker |
| `native_decide`, `decide +native` | each would add an axiom that Lean's compiled code evaluated a proposition as the kernel would; `admin/ledger` fails on any |
| `@[implemented_by]`, `@[extern]` | the compiler runs another definition than the one proofs use, as for the AES S-boxes' tables, which `sboxFast_eq` and `invSboxFast_eq` prove equal |

Kernel replay audits every reached axiom against [allowed-axioms.jsonl](../allowed-axioms.jsonl).
For each benchmark theorem, `admin/lean_dependencies.py` also records the
generated HOL Light axioms it reaches in `benchmarks/lean-proofs/`. `admin/ledger`
groups them by source, by file, and names by declaration the fiat-crypto,
Vale, SAW and NSym axioms whose upstream quotes `admin/prove quotes` checks. It fails CI
on a `sorry`, a `native_decide`, or an axiom its groups do not cover. It holds no counts, which would
go stale whenever another pull request lands first. [The trust base](trust-base.md#trust-base)
says what each trusted item is.

[allowed-axioms.jsonl](../allowed-axioms.jsonl) lists the exact assumptions
reviewed against the ledger below. The strict replay and compiled axiom audit
read this file directly. Source comments, open namespaces and theorem pins cannot
grant permission. Lean's `propext`, `Classical.choice` and
`Quot.sound` are built in. The audit checks `bv_decide` certificates
separately by name and type. None of these belong in the file.

### HACL* Agile HMAC and HKDF

[`Rind/HaclHmacHkdf.lean`](../Rind/HaclHmacHkdf.lean) transliterates HACL*'s `Spec.Agile.HMAC` and `Spec.Agile.HKDF` at commit [`f557259007db9933442dde10aa995c1b00bd3446`](https://github.com/hacl-star/hacl-star/tree/f557259007db9933442dde10aa995c1b00bd3446), which `admin/import-hacl` also pins, with the `Lib.Sequence.generate_blocks` and `Lib.LoopCombinators.repeat_gen` loops HKDF-Expand runs, which [`Rind/Hacl/RsaPss.lean`](../Rind/Hacl/RsaPss.lean) transliterates. `rind.hacl.correspondence` proves `Rind.HashSpec`'s `hmac`, `hkdfExtract` and `hkdfExpand` equal to them for every hash `H`, assuming for HKDF-Expand only that `H` returns `hashLen` bytes, as HACL*'s result type of `hmac` states.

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

The check runs no code of the module's, which need not match its definitions: a
metaprogram can attach another definition's code without any attribute, and a
certificate for that other formula once passed as this one's. It reads the
certificate off its string literal and compiles the formula's kernel term again
over Lean's own library alone, which refuses a formula that names anything else.
The kernel must then find `exprDef` equal to the value that gave, which refuses
one that depends on the host, as through `System.Platform.numBits`. A fixture of
each must fail.

So a formula that passes is plain data of Lean's own library, whoever wrote its
module, and `admin/lean_dependencies.py` does not count it as an assumption of
the theorems whose proofs use the axiom: the kernel checked what each concludes
from it, so a wrong formula fails the proof instead of weakening the theorem. It
does not test that itself: a full run's check covers every module its kernel
replay does, the replay refuses a certificate axiom from any other, such as a
fetched package's, and `admin/prove lean` gives no verdict where this check
cannot run. `--changed` checks only the certificates of the modules the diff
affects, even when it computes verdicts for the whole graph. Main's nightly
run checks the rest. A theorem whose statement names the formula still rests on it.

That leaves trusted Lean's own compiled bit-blaster and CNF generator, which
must compute what the kernel's definitions do, its quoting of a value as a term,
and the DIMACS printer; cake_lpr's HOL4 proof, CakeML's compiler proof, and
the C shim, compiler and linker that build it from the x86_64 or ARMv8
assembly CakeML emitted. The axiom's literal claim is that Lean's checker
returns `true`. Its compiled code runs here again and must, but that code is
trusted to match the kernel's, which only a proof using the axiom otherwise
than through `unsat_of_verifyBVExpr_eq_true` would rest on. Outside Linux,
where `flake.nix` builds no cake_lpr, `admin/prove lean` names the check as
not run and fails at its end.

When changing an assumption, review its statement and provenance, update
the ledger and theorem pins, and edit the allowlist in the same PR. Put
one fully qualified name per line in compact JSON, sorted by line, with
a string for each text component and an integer for each numeric one.
For example, `["rind","x86_64","word_recip_spec_generated"]` names
`rind.x86_64.word_recip_spec_generated`.
`admin/ledger check` checks the format. `admin/prove lean --changed` rejects
unlisted axioms under the modules an edit affects, and the full run, main's
nightly, any other and entries unused across all replay groups.
The weekly check covers a subset, so it allows unused entries.

Each `Rind/<Arch>/Checks/<Family>Witnesses.lean` uses `#check_witness` to
check one simultaneous assignment to a theorem's arguments, including
implicit arguments, proofs and binders inside named contracts.
A witness lists any axioms it adds beyond the theorem's dependencies and
Lean's logic with `with [axiom, …]`. For additional `bv_decide` certificates,
`#bv_witness` checks each certificate's shape without requiring its name.
For `VG.ConstantTime`,
`Rind/ExecWitness.lean` derives two runs from one concrete non-faulting
execution with matching public inputs.

`admin/lean-modules` requires these checks for every theorem in
`benchmarks/verified/` and every additional contract in
[required-witnesses.txt](../required-witnesses.txt). `admin/olean-audit.lean`
checks each compiled family against the names in its source. Lean records
a name only after both the witness and the statement boundary pass.
There are no unwitnessed benchmark exceptions.
Standalone assembly pins use `#check_spec_boundary` in
each architecture's `Boundary/<Family>.lean`, which also names a constant-time
theorem for every described call a rule covers. The check follows
structure fields, types and definitions visible in Lean's environment and
rejects dependencies on `VerifiedGarbage.Spec` modules, in the rule and in
the constant-time theorems it names, with no exception. Theorem bodies can
use VG for checked equivalences. The replay allowlist also covers calling rules whose types reference VG.

A calling rule, `Linked c → Sound c`, proves `False` if it covers a call with no
entry state or an exit no Rust result matches. `#check_spec_boundary rule using
theorem` (`Rind/CallBoundary.lean`) therefore requires a theorem that every call
it covers is `rind.abi.Possible`, or for a call or `asm!` block on Kraken
`rind.x86_64.kraken.Possible`, `Block.Possible` or `MemoryBlock.Possible`, which also
ask for a program that holds the code, resting only on Lean's axioms and
`bv_decide`'s. Each target lists the run relations it knows and the entry states
they describe, on the `ArmPilot` model those a machine at the loaded code represents.
The families still without a theorem are the `exemptions` there, each with its
reason and number of calls. A line goes when its family names a theorem, and
`admin/prove lean --changed` refuses a line or call the base lacks.

`Rind/Leakage.lean` describes the assembly inputs and public observations
without the functional postconditions. `Rind/VgLeakage.lean` relates the
hashes and authentication results to the registered constant-time proofs.
`Rind/Program.lean` specializes generators that read constants from VG
specifications. Lean checks that the resulting instruction trees are
definitionally equal to the ones in the registrations.

The witness checker unfolds each assumption about what an opaque call returns.
It requires a marked external call or a routine tied to its declared model,
such as the x86_64 SHA-1 compression model.
`getrandom::fill` and the indexed P-256, P-384 and P-521 draws receive a borrowed
slice. Their modeled results carry that slice's length for every status,
leaving the bytes and the system error arbitrary.

The site runs `admin/ledger render --site` and `admin/bench-report render --site` to publish the
[TCB & Axiom Ledger](https://rind.kixel.me/rigor/ledger) and
[Foundations & Axioms](https://rind.kixel.me/foundations).
`admin/ledger check` constructs those pages offline and checks their sources,
the quoted statements and the pinned trust-base table.
