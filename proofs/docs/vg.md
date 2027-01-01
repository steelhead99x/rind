# verified-garbage's models

[pyca/verified-garbage](https://github.com/pyca/verified-garbage) (VG)
proves its routines in Lean against its own models of x86_64 and aarch64,
and prints each routine from the same Lean code twice: as assembly text, and
as a Rust naked function of machine code from its own encoder. Those models
are VG's trusted base, and VG's CI checks its encoder only against golden
tests, so before a routine rind takes from VG counts as proven, rind checks
both against hardware.

rind maintains one registration per public assembly root in
[`VgOwned/Artifacts/`](../verified-garbage/VgOwned/Artifacts/). Each registration supplies
the selected routine's `VerifiedScrubbed` proof and its instances directly.
The two RSA precomputations share the proof that their postconditions read
only output words from final memory. Their cleanup proofs need no FFDH proofs.

`admin/import-vg-models` follows these imports and the internal proofs back
to the models, specs and implementations at the commit `admin/import-vg`
pins for the assembly. It applies the [BTR flag correction](#x86_64-flag-definedness)
and its taint proof, and uses ML-KEM's existing vector load lemma in place of
RC4's. It also leaves out the modules and declarations no kept proof uses,
which `admin/vg-unused.toml` lists. Import and check apply the same edits. The importer also generates
a pin under `Rind/VgAudit/` for each architecture and symbol, where Lean
checks the registered name. The internal RSA variants and SHA-512 compression
have their own proofs. Each `rind.vg.Source` includes a kernel-checked
equality between its code and the lookup by symbol in the list that
`vg-print` consumes. This checks even distinctions the printer loses,
such as grouping instructions into blocks. `Rind/VgAvxIfma.lean` supplies
the checked X25519 exchange to the re-encoding proof and binds the AVX-IFMA
routine to the VEX list. The `Vg*Ct.lean` theorems project the constant-time
proofs at the stated contracts, and `Rind/X86_64/VgMlKem768Scrub.lean` the
scratch and register guarantees of ML-KEM-768’s `VerifiedScrubbed` proofs. Each constant-time theorem's
hypothesis witness pairs a run from the registration's non-vacuity proof with
itself and proves public agreement. Each `#print axioms` admits only
`propext`, `Classical.choice` and `Quot.sound`.

The default `Rind` target imports these modules, so `admin/prove lean`
includes them in Lean's kernel replay and compiled axiom audit.
A standalone driver, `admin/vg-contracts.lean`, reads each checked
`Source` in the parent Lean environment. It projects the signature, precondition
and postcondition from `VG.Sig.contract`, reducing ABI widths and HMAC
instances to definitionally equal spec terms. Internal SHA-512 and RSA
contracts instead use explicit register and stack bindings. The driver
checks the expected raw contract, including the CRT stack gap.

`admin/vg-bridges` checks Rust declarations against `VG.Sig.rust` and
renders `Rind/<Arch>/Generated/Vg*.lean`. ChaCha20-Poly1305, the ChaCha20 stream, on
AArch64, SHA-512 and the two P-384 curve calls and, on x86_64, AES-CTR, Poly1305, the
HMAC-SHA-384 and HMAC-SHA-512 key setups, the P-256 and P-384 calls and
ML-KEM-768, and x86_64's Curve25519 and RSA, each use a family ABI rule on their respective targets. `Generated/Vg<Family>Linked.lean` fixes the register and stack
locations, checked against `VG.Abi.args` and each `VG.Sig` in the generated bridge.
The generated interface binds the opaque Rust call
to the program, register and stack arguments, Rind memory layout, frame
and result reads. On AArch64 it names the release build's words instead of the
program, and `VgReleased.lean` has the kernel check that they are the program's. Each conditional theorem needs an execution of that
program satisfying the checked contract. The family rules remain
unaudited. `#check_spec_boundary` checks their types and that their calls are
possible, which `VgWitness.lean` proves on AArch64 and
`Rind/X86_64/Boundary/VgRoutines.lean` on x86_64. There each table describes its
calls with `CallDesc.vg` or, when Rust pushes pointers past the sixth argument,
`CallDesc.vgPushed`, both over VG's own model. `Rind/X86_64/VgCall.lean` turns VG's contract into what
those rules ask. A routine may change only its buffers and stack in memory, and
nothing of MXCSR. The closed tables
import programs, layouts and contract definitions (`*Layout.lean`), never
execution proofs. `just ci` checks that from the import lines
(`admin/vg-bridges --imports`), and the full proof run from Lake's graph.

x86_64's P-256, P-384, ML-KEM-768 and RSA tables have a constructor per dispatch arm,
which holds the arm's CPU token or the checks that found none, and for RSA's CRT the
choice that `IfmaCrt::takes_512` made. The curves'
and Curve25519's descriptions also pass VG's constant tables as statics aligned to 64 bytes.
`VgAesCtrAudit.lean`, `VgP256Audit.lean`, `VgP384Audit.lean`, `VgMlKemAudit.lean`, `VgCurve25519Audit.lean`
and `VgRsaAudit.lean` prove each `VgRuns`
premise from the program's registration.

The ordinary proofs take this execution evidence as `AeadRuns` only as far
as `Seals` and `Opens`, and as `StreamRuns` only as far as each target's
`chacha20_apply_keystream`, streaming sealer, associated data in parts and,
on x86_64, separate passes. Each target's generated `VgAeadAudit.lean` and `VgStreamAudit.lean`
match the programs to the registrations' `printed` proofs and apply their
`functional` proofs. `ChaCha20Poly1305Audit.lean` and `ChaCha20Audit.lean`
supply that evidence to the wrapper and dispatch theorems.
`Checks/ChaChaWitnesses.lean` checks their witnesses.
The generated interfaces import only translations and specifications,
plus the shared ABI and layout definitions and the target and program
definitions of their families: ChaCha20-Poly1305 and ChaCha20 on both targets,
and on AArch64 SHA-512 and the P-384 programs and tables in
`Generated/VgCurvePrograms.lean`. AArch64's bridges also import the checks in
`Rind/Aarch64/VgReleased.lean` and `RsaPrecompute.lean`, through them `VgRelease.lean` with the
proofs about the calling rule that it reads (`RULE_PROOFS` in `admin/vg-bridges`), and VG's
memory lemmas (`VerifiedGarbage.Proof.Framework`), which
the ABI modules and their tables may not. x86_64's import `Rind/X86_64/VgCall.lean`
and through it `SysVProof.lean`, under the same limit. `admin/prove lean` checks the latter
interfaces' and ABI modules' transitive imports so the registrations stay out of
ordinary kernel replay. It compares the generated files in both directions,
including obsolete bridges. `just ci` also keeps the registrations out of ordinary `Boundary` modules. `Boundary/VgReleased.lean` on AArch64 and `Boundary/VgRoutines.lean` on x86_64 isolate the VG calling rules, all registered with timing theorems, so the other modules, `Boundary/Rsa.lean` among them, remain in the independent replay. `admin/ledger` rejects hand-written VG axioms.

Rust quotes pin dispatch, cache behavior and conversions. Dispatch
variants share a bridge only when their contracts agree. Wrapper proofs
also discharge the cached ML-KEM hash premise and RSA length and
precomputation premises.
Run `admin/upstream verified-garbage` and then
`admin/import-vg-models --check .tmp/upstream/verified-garbage` to compare
both the sources and the pins. Omit `--check` to refresh them.

The cosimulation is a Lake package of its own. Its models import only Lean
core. For this CPU's target, `sh/subshell.sh vg -- admin/prove vg` checks

- that every instruction of VG's compiled naked functions, and of each `vg_*`
  routine rind vendors, is the instruction its assembly text gives, which
  `admin/vg-bytes` assembles with nixpkgs' LLVM; a branch or call need only
  reach the same instruction or function, since the assembler lays those
  out, and an encoding that differs but disassembles the same is reported;
  each static a vendored routine reaches, through its relocations and those of
  the statics it reaches, has VG's size, bytes, and relocations;
- that `vg-print` prints every assembly root, and that each program and its
  callees print as VG's assembly. `admin/vg-bytes --progs` compares the text
  from `Cosim/ProgsAArch64.lean` and `Cosim/ProgsX86_64Roots.lean` with that
  assembly. The two Poly1305 programs that `admin/import-vg-models` cuts the
  MXCSR entry from, `vg_poly1305_blocks_{avx2,ifma}`, are compared with VG's
  assembly after the same cut. The vendored printer remains trusted to translate code faithfully;
- that each distinct instruction of VG's code ends, from random states, in
  the state VG's model gives. `Cosim/` parses each instruction's text back to
  every instruction of the model that prints as exactly that text, runs the
  model on random states, weighted toward edge values, with each memory
  operand in a window of the runner's data, and `admin/vg-cosim-runner.rs`
  runs VG's machine code for it on the CPU, or under Intel SDE or
  qemu-aarch64 for an instruction that needs a feature the CPU lacks, and
  compares every register, flag the model defines, and byte of the data.
  A conditional branch is checked for whether it is taken, and a call or
  indirect call with the `ret` that returns from it. A table load is checked
  with random table words at the address it reads.

On x86_64, `admin/prove vg` compares the
[instruction inventory](../verified-garbage/Cosim/x86_64-inventory.txt)
with the forms used by the routines `admin/import-vg` selects, their
callees, the AVX-IFMA re-encodings and rind's own programs. Cosimulation
also tests the rest of VG. Each row records where the form passed when
the inventory was updated. To refresh it, run
`sh/subshell.sh vg -- admin/prove vg --update-inventory` on an x86_64 CPU
with AVX512-IFMA and VAES. The update refuses to replace a CPU result
with an Intel SDE result. Review the diff.

On AArch64, `admin/prove vg` also compares the
[instruction inventory](../verified-garbage/Cosim/aarch64-inventory.txt)
with the constructor families actually in use. The first column names the
source. The `rind` rows come from the functions and inline blocks in
`RindIsa/Proven/AArch64/` and the programs in `RindIsa/Rust.lean`. The `vg` rows come
from the AArch64 roots of `admin/import-vg` and the routines they reach.
The cosimulation also exercises VG routines outside that set.

`admin/vg-bytes` writes every occurrence in the imported routines to
`.tmp/prove/vg/imported.tsv` before redirecting branches or deduplicating
CPU cases. `vg-cosim aarch64 --inventory` checks the compiled word against
every matching model encoder, including both interpretations of a load
that can also read a static table. It re-encodes conditional and
unconditional branches and BL at their original signed offsets, checks the
return word and checks each ADRP or ADD relocation placeholder separately
before linking. Applying the symbol theorem requires adjacent sites using the
same register and symbol. The bytes check independently compares relocation
targets. For RindIsa the inventory checks layout and
word bounds and walks the original programs. Before grouping operands
by constructor, the inventory rejects any instance of a covered form
outside its theorem's domain. When a form appears or disappears, inspect
the diff against `.tmp/prove/vg/inventory.txt` and update the list.

Rows marked `sail` have an encoded-word refinement. CPU cosimulation checks
every row and is the only check of instruction semantics for unmarked forms.
Every row is currently marked.
The inventory covers the instructions in
the programs above, including their layout sequences. Some rows require
additional assumptions even when their bytes match a proved word.

- `adrSym`, `adrOffset`, `layout.sym` and `layout.adr` need the linker's page
  and low-offset relocations, or lld's NOP and ADR in their place, to resolve
  the intended symbol plus its addend. The CPU comparison runs each RindIsa
  address load as both pairs, against a random target in each pair's
  reach. `ldrTbl` and `ldrqTbl` need
  immutable table contents there. Their leakage addresses are byte offsets
  from a public table base, while the CPU accesses base plus offset.
- `align` depends on function placement and the assembler's NOP padding.
  The CPU comparison uses a representative NOP.
- Calls, indirect branches, veneers and returns rely on target resolution,
  the calling convention, preserved registers and the return address.
  Barrier ordering, completion and speculation guarantees lie outside
  this sequential state model.

[ArmPilot's layout proofs](../verified-garbage/ArmPilot/Layout.lean) relate
the branch words to their targets given the subprogram encodings and
branch ranges. They cover the shared round entry, the odd and even
paths into a pair loop, all three key sizes' exits to a common transform,
CBC's two returns and `bignum_eq`'s branch into its loop's test. A
branch skipping alignment skips only NOPs.
RindIsa reserves these program shapes for the corresponding shared
layouts. If duplicated code or tests disagree, encoding fails. A generic
layout would put the labels and relocations at different offsets.
[Call and return proofs](../verified-garbage/ArmPilot/Link.lean) carry x29
through the modeled BL, veneer and RET. The callee proof accounts for
any changes to x29 inside the call.

Keep the hardware checks for every form, including any newly added instructions awaiting proofs.

For each x86_64 straight-line instruction, including rind's extensions,
`Cosim/X86_64.lean` also tries 1,456 fixed start images. Every pair of
general-purpose registers sees every pair from 0, 1, 2, the two signed
64-bit limits, −2 and −1 with all 16 combinations of CF, ZF, SF and OF.
The images rotate zero, all ones and distinct lanes through the vector
registers, and zero, single bits and all ones through the opmasks.
Operand setup replaces address registers as needed to put accesses at
the window edges and at unaligned addresses. RIP-relative operands keep
the address in the encoding. A model fault skips that image and counts
toward the reported total. If the model accepts a misaligned access and
the CPU faults, the check fails. Every block still requires its random
cases to run. This tests the encodings in use, including their masking modes.

Not cosimulated: the `jmp`/`b` and the address of a static (`lea`, or
`adrp` and `add`), which the assembler and linker resolve and the bytes
check covers, and `ret` alone, which each call's case runs. The `prove`
workflow runs it on x86_64 and aarch64, each Sunday with a new seed.

A gap in what the models allow across instructions is beyond what
cosimulating one instruction at a time can catch. Reviewers found one: a
freed frame's bytes kept their values in the models, so a proof could read
back a value a signal handler may have overwritten on hardware
([pyca/verified-garbage#5321](https://github.com/pyca/verified-garbage/issues/5321)).
VG fixed it in both models before the commit `admin/import-vg` pins.

## x86_64 flag definedness

`Cosim/HolFlags.lean` builds register-only GPR cases from VG and rind
`Instr` values using their encoders. The matrix uses zero and nonzero inputs,
multiply with and without overflow, and shift counts zero, one and two where
the Lean model accepts them. Faulting Lean inputs are omitted. Neither Lean
model has scalar bit scans. The pinned mnemonics, widths and case counts in
[`x86_flag_coverage.tsv`](../hol-light/x86_flag_coverage.tsv) record the shared
forms using upstream's model names where they distinguish forms. The list
uses `MUL2` for MUL, `MULX4` for MULX and `IMUL3` for three-operand IMUL.
The cross-check covers only flags and registers on those listed forms.
It does not establish general equivalence between the Lean and HOL Light models.

On x86_64, `admin/prove vg` regenerates
[`x86_flag_cases.tsv`](../hol-light/x86_flag_cases.tsv) and rejects drift. Its
columns are the shared form name, GPR width (zero for operandless instructions),
decimal code bytes, input GPRs, input flags, output GPRs, defined-flag mask
and output flags. GPR order is RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI and
R8 through R15. The flag bits from low to high are CF, ZF, SF and OF.
`admin/prove cosim` replays the committed rows against the pinned
`admin/upstream s2n-bignum` checkout in four shards, before the CPU
campaigns start, each capped at ten minutes of CPU time (about 90 seconds per
shard on an idle 24-CPU machine). The replay requires a single
upstream decode, one completed step, matching RIP and GPRs, and a residue of
`T` for the equality of every Lean-defined flag. Any mismatch fails; none is
allowlisted. The fixture, coverage list, driver, and inlined upstream model
enter the cosim result key.

For 64-bit BT and BTR, Intel preserves ZF and AMD leaves it undefined.
Like upstream `x86/proofs/x86.ml`, rind's `bt` and vendored `execBtr` define
only CF, the previous value of the selected bit. The defined-flag mask is 1.

## Proofs using VG's specs and models

`verified-garbage/RindIsa/` extends VG's x86_64 and AArch64 models with the
instructions aws-lc's, BoringSSL's and s2n-bignum's code needs, and is trusted
as VG's models are. `RindIsa/Proven/<Arch>/<Family>.lean` registers each
routine and inline block. A family's call descriptions import its list, and
`Rind.X86_64.Registry` selects the unique program at the requested Rust path.
The per-architecture inventories concatenate those lists for `rind-asm`.
`admin/ledger check` checks the lists and the paths. `admin/prove lean` and `admin/prove bytes`
also check the inventory printed by `rind-asm` before comparing its bytes
with the Linux builds. The two binding generators discover the family
descriptors under `admin/wrapper-abi/families/<Arch>/`.

For cosimulation, `admin/prove vg` runs each instruction on the CPU. Constant-time
theorems, many in `Rind/<Arch>/*Ct.lean`, prove that a program's branches and
addresses do not depend on its secrets. Limits of the proofs on these models:

- They cover a block or routine, not the compiled Rust that calls it.
- The traces of ML-KEM's compression and of x86_64's ChaCha20-Poly1305 end before
  the return reads the stack.
- ML-KEM's compression theorems exclude runs where a doubling multiply
  saturates, since the model faults there. Rind's 5-bit table never causes one.
  `admin/prove bytes` does not check which table a wrapper passes.
- `Rind/X86_64/Poly1305Unbounded.lean`, for incremental ChaCha20-Poly1305, gives
  the result only. It does not lift the binary or prove constant time.
  BINSEC checks one call of a fixed size.

`Rind/VgChaCha20.lean` proves the keystream of VG's RFC 8439 spec,
`VerifiedGarbage.Spec.ChaCha20`, is `Rind/Exec/Rfc8439.lean`'s, and that the spec's
view of the streaming state reads only its 768 bytes.
`Rind/X86_64/VgChaCha20.lean` uses the generated bridges to VG's theorems
about the x86_64 ChaCha20 routines rind runs, `Stream.init_verified` and
`Stream.apply_verified` for AVX2 and AVX-512 VL, through the shared
`sysv_x86_64_call.vgchacha20` rule at each wrapper in `low::x86_64::chacha20` given
`VgStreamAudit`'s checked executions, and proves `cipher::ChaCha20` from them, with rind's
proof of HACL*'s loop.
`Rind/Aarch64/VgChaCha20.lean` does the same for aarch64's,
`Stream.init_scrubbed` and `Stream.apply_verified` at its NEON and
SVE2 variants, about the wrappers in `low::aarch64::chacha20`, with rind's
proof of cifra's scalar loop, `Rind/Aarch64/ChaCha20Scalar.lean`. Both take what
they share about the key's and counter and nonce's words from
`Rind/VgChaCha20Glue.lean`.

`Rind/X86_64/VgCurve25519.lean` uses the generated bridges to VG's theorems about its x86_64
AVX-512 IFMA X25519 and Ed25519 routines, whose calls in
`low::x86_64::curve25519_ifma` share one rule, over its specs as `Rind/VgCurve25519.lean`
reads them. `Rind/X86_64/X25519.lean` and `Rind/X86_64/Ed25519Ifma.lean`
prove rind's X25519 and Ed25519 from them.

`verified-garbage/` also holds the `Spec` modules whose definitions the
generated FFI bridges use, such as
`VerifiedGarbage.Spec.Rsa.PrivatePrecompute`, which `Rind/X86_64/VgRsa.lean`
imports, with `VerifiedGarbage.Spec.Rsa` through it, VG's FIPS 203 spec,
`VerifiedGarbage.Spec.MlKem`, which `Rind/VgOutcome.lean` imports, and `VerifiedGarbage.Spec.ChaCha20`,
which `Rind/VgChaCha20.lean` imports, with its contracts, which
`Rind/X86_64/VgChaCha20.lean`'s proofs use, VG's RFC 7748 and
RFC 8032 specs, `VerifiedGarbage.Spec.X25519` and
`VerifiedGarbage.Spec.Ed25519` with the SHA-512 spec it states, with the
contracts `Rind/X86_64/VgCurve25519.lean`'s proofs use, and
`VerifiedGarbage.Spec.Hmac.Generic` with the hash specs it imports,
which `Rind/VgPbkdf2.lean` proves rind's. Rind's ML-DSA theorems and [spec tests](spec-tests.md#the-spec-tests) use
`Rind/MlDsaSpec.lean`, adapted from the vendored FIPS 204 transcription
with Rind's SHAKE functions. `Rind/VgMlDsa.lean` proves agreement for
framing, key generation, signing and verification at every loop bound,
using the SHAKE equivalences in `Rind/VgSha3.lean`. For signing it first merges
Rind's two failures, every attempt rejecting and a sampler overrunning its
bound, since VG returns `none` for both.

A pin that changes the
ChaCha20 or HMAC/hash specs, or VG's SHAKE128 or SHAKE256, needs no review
of them: what rests on ChaCha20's is stated over `Rind/Exec/Rfc8439.lean`, and
`Rind/VgPbkdf2.lean` and `Rind/VgSha3.lean` prove VG's SHA-1, SHA-2, HMAC, and
SHAKE specs equal to rind's, so a
change their proofs cannot absorb fails the Lean build. A
pin that changes the others, VG's SHA3-256 and SHA3-512 among them, which its
FIPS 203 spec hashes with, shows the change in its diff, against which that
re-pin must review the adaptation, for a change to the spec, and the axioms,
for one to the contracts. A re-pin regenerates the bridges and rechecks the proofs
that project the results of the wrappers. `admin/vg-binding` reads the
generated Source names and checks them against VG's assembly.
Every root in `admin/import-vg` needs its own binding or an explicit `UNCOVERED`
entry. Routines called only by other VG routines can be covered through the
calls in VG's text. The checker also scans VG's Lean source for `sorry` and
`axiom`.

For every imported root, the family's module under `Checks/` checks the witness
of its `_ct` theorem and kernel replay checks the axioms. `admin/ct-binsec` lists the
corresponding BINSEC regions, and `admin/check-vg-traces` enforces the
constant-time traces. On a re-pin, compare each public observation in
the registered contract with the Rust call and the stub in `admin/ct-binsec`.
The harness checks the set of imports and that each region calls its routines,
but cannot detect a changed observation in an unchanged signature.

`Rind/X86_64/VgP256.lean` uses the generated bridges to VG's contracts for the P-256 public key
and ECDSA verification routines rind runs on x86_64, one per wrapper in
`low::x86_64::p256_vg`, over `VerifiedGarbage.Spec.EcKey` and `Spec.Ecdsa`, whose contracts
`admin/import-vg-models` vendors too. Each bridge is a theorem from
`sysv_x86_64_call.vgp256` and the closed `VgP256Linked` constructors, given the
runs that `VgP256Audit.lean` proves. For x86_64 P-256 agreement,
`Rind/X86_64/P256Agree.lean` proves the call to s2n-bignum's `p256_scalarmul`
or its `_alt` form. On aarch64 P-256 runs `s2n-bignum` directly, while P-384's bridges are theorems
from its curve's ABI rule (`aapcs64_call.vgp384`) and a
closed `VgP384Linked` constructor, given the routine's
contract over [the ArmPilot model](aarch64-sail.md) (`vg_p384_*_exec`), whose program and comb table
`Generated/VgCurvePrograms.lean` specializes from VG's source and whose
Rind-owned leakage inputs `Rind/VgLeakage.lean` proves are VG's. The
P-384 theorems take the resulting wrapper specs as hypotheses
(`RunsP384Vg`), so they import no VG proof, and
`Rind/Aarch64/VgCurveAudit.lean` proves them from VG's proofs, carried to the `ArmPilot` model,
as `Rind/Aarch64/VgSha512Audit.lean` does for SHA-512.
`Rind/VgNist.lean` proves those specs are rind's for any VG curve that
`Matches` one of rind's NIST curves: VG's points add and multiply as
`nist.add` and `nist.pow`, through Mathlib's group of points
(`Rind/NistGroup.lean`), its key validation is `nist.OnCurve`, its octet
strings `beNat`'s, and its ECDSA verification `nist.ecdsaVerifies`.
`Rind/VgP256.lean` proves VG's P-256 public-key and ECDSA operations match rind's.
`Rind/<Arch>/VgP384.lean` uses the generated bridges to VG's contracts
for the P-384 public key and ECDSA verification routines, over
`VerifiedGarbage.Spec.EcKey.P384` and `Spec.Ecdsa.Verify.P384`, and
`Rind/VgP384.lean` proves VG's P-384 matches rind's. Rind's x86_64 P-256 and P-384
theorems rest on them.
The theorems in `Rind/X86_64/VgP256Ct.lean` and `Rind/<Arch>/VgP384Ct.lean`
prove `VG.ConstantTime` of VG's P-256 (x86_64) and P-384 routines, over its `Prog` of
each (the routine and the scrub VG appends, from the vendored `Impl/` closure,
whose two tables of points `admin/import-vg-models --tables` writes and checks
are VG's), which `vg-print` and `admin/vg-bytes --progs` bind to VG's assembly
text. BINSEC checks both architectures' Rust calls in `ct_binsec_vg_ec`,
the IFMA verification calls in `ct_binsec_p256_ifma_verify`
and baseline P-384 multiplication in `ct_binsec_p384_base`.
Since `Rind.X86_64.Checks.NistWitnesses` reaches the ignored tables, a direct Lake build or an editor session needs
`admin/import-vg-models --tables` run first, as `admin/prove` does.

`Rind/VgPbkdf2.lean` proves VG's SHA-1, SHA-256, SHA-384, SHA-512, and HMAC
specs, which `VerifiedGarbage.Spec.Hmac.Generic` imports, are
`Rind/HashSpec.lean`'s and `Rind/Sha2.lean`'s. `Rind/Aarch64/VgSha512.lean` proves the wrapper for VG's SHA-512 block function
from `aapcs64_call.vgsha512`. `Rind/Aarch64/VgSha512Audit.lean` supplies the runs on the `ArmPilot` model
of the SHA-512 instructions, an internal routine
whose contract, `compressAArch64`, is in VG's proofs, via the generated binding for
`low::aarch64::sha512::compress_hw`, from which it proves the wrapper
computes `Rind/Sha2.lean`'s `compress`.

`Rind/X86_64/VgHmac.lean` uses the generated bridge to VG's contract for
HMAC-SHA-384's and HMAC-SHA-512's key setup with AVX-512 FP16,
`initAnyKeyContract` of `sha384I` and `sha512I`, for the two raw calls in
`low::x86_64::hmac_vg`, through the closed `sysv_x86_64_call.vghmac` rule.
Aeneas translates the rest of that module. The rule's programs start from
`Rind/Exec/Sha2.lean`'s initial values, and its calls from keys shorter than
`2^63` bytes. It reads each 192-byte streaming state as the three rows of eight
words Rust declares. The two arrays a wrapper returns hold the hash values of
`K₀ ⊕ ipad` and `K₀ ⊕ opad` after one block, which `RunsHmacVg` states over
rind's own spec. From it and the translated Rust that builds HMAC's states, the
file proves that `HmacKey::with_key` keys HMAC as `HmacKey::new` does.
`Rind/X86_64/VgHmacAudit.lean` matches both printed programs and contracts
against their registrations and proves `RunsHmacVg` as `hmacVg`, so the HMAC
theorems import neither routine's VG proof. `Rind/X86_64/Sha2Audit.lean` applies
it to the HMAC and HKDF API theorems over SHA-2, and
`Rind/X86_64/P384SignatureAudit.lean` to P-384 signing. `Rind/X86_64/Checks/HashWitnesses.lean`
checks the witnesses for it, `key_sha384_closed`, `key_sha512_closed`, and the
HMAC API theorems. aarch64, portable, and mcu get no joint pad states from
`low::generic::hmac_vg`, so there `RunsHmac512` is `RunsSha512`. `admin/prove`
writes their `VgHmac.lean` and `HmacDispatch.lean`.

`Rind/VgOutcome.lean` and `Rind/X86_64/VgMlKem.lean` restate VG's contracts
for the ML-KEM-768 routines rind runs through the closed
`sysv_x86_64_call.vgmlkem` rule and `VgMlKemLinked` constructors in
`low::x86_64::mlkem768_vg`. `Rind/X86_64/VgMlKemAudit.lean` supplies the
registered execution evidence. On AArch64, `Rind/Aarch64/VgMlKemAudit.lean` proves
the wrappers in `low::aarch64::mlkem768_vg` from the release build's words
through one rule, `aapcs64_call.vgmlkem`. Each states only what the wrapper
returns, not VG's wipe of its scratch or what the routine may leak. The contracts
they use, VG's `Spec/MlKem/Contract.lean` and `Spec/MlKem/EncapsH.lean`,
are vendored by `admin/import-vg-models` with the modules of VG's `Impl/` the
x86_64 leakage proofs below need, so a re-pin that changes them fails
`admin/import-vg-models --check`. `MlKemKem.encaps_mitigated_fips` and
`parse_mitigated_fips`, `MlKemDecapKey.keygen_mitigated_fips`,
`decaps_undecoded_fips`, and `decaps_parsed_fips`, and the `MlKemApi`
theorems over them, rest on them, with rind's glue in `mid/mlkem.rs` and its
fallback to rind's arithmetic proven around them. The nine theorems in
`Rind/X86_64/VgMlKem768Ct.lean` state `VG.ConstantTime` of x86_64's key
generation, decapsulation and encapsulation given `H(ek)` with AVX-512, of
encapsulation without it at each of its four widths, and of both checks of an
encapsulation key, whose every input is public, over VG's own
`Prog` terms (each function as VG emits it with its cleanup, `Fn.keyGen` and
the others), which `vg-print` and
`admin/vg-bytes --progs` bind to VG's assembly text; no theorem about rind's
wrappers uses them. BINSEC checks the wrappers in
`ct_binsec_mlkem768_vg`, `ct_binsec_mlkem768_vg_fallback` and
`ct_binsec_mlkem768_widths`, including both key checks.
The seven in `Rind/X86_64/VgMlKem768Scrub.lean` state `VG.VerifiedScrubbed` of
the same programs with the same entry conditions and public observations.
They project the scratch clause of each registered postcondition. On return
each byte of the 32 KiB scratch buffer is zero or unchanged. The register,
flag and stack guarantees are those of `VG.X86_64.NoResidue`.

On aarch64, `Rind/Aarch64/VgMlKem768Ct.lean` checks the encapsulation key
check and both encapsulation programs in `Cosim.ProgsAArch64` against the registered proofs, including
their constant tables and Keccak callees. The only input bytes the traces of encapsulation
may reveal are the public matrix seed ρ at the end of the encapsulation key.
`low::aarch64::mlkem768_vg::ct_binsec_mlkem768_vg_aarch64` checks the Rust
key check and encapsulation, with and without the cached hash.

`Rind/Aarch64/VgChaCha20Poly1305.lean` uses the generated bridges to VG's theorems about the
aarch64 SVE2 and NEON ChaCha20-Poly1305 routines rind runs, on the `ArmPilot` model, `Fn.sealWhole` and
`Fn.openZero` at each variant (`seal_framed` and `open_framed` with the
clearing of their stack and registers), through generated theorems and
`aapcs64_call.vgchacha20poly1305` for `low::aarch64::chacha20poly1305`, over VG's AEAD spec,
`VerifiedGarbage.Spec.ChaCha20Poly1305` with its ChaCha20 and Poly1305
specs, which `Rind/VgChaCha20Poly1305.lean` imports and proves is
`Rind/Exec/Rfc8439.lean`'s, so a re-pin that changes the spec fails there. Each wrapper theorem states its returned result.
Stack wiping and leakage are separate properties. The contracts they use, VG's
`Spec/ChaCha20Poly1305/Contract.lean`, are vendored by `admin/import-vg-models`
with the modules of VG's `Impl/` they need, so a re-pin that changes them
fails `admin/import-vg-models --check`. The four leakage theorems in
`Rind/Aarch64/VgChaCha20Poly1305Ct.lean` state `VG.ConstantTime` of the SVE2
and NEON seal and open, and the two in
`Rind/X86_64/VgChaCha20Poly1305Ct.lean` of the IFMA ones, over VG's own `Prog` terms, and `vg-print` with
`admin/vg-bytes --progs` binds those terms to VG's assembly text.
`Rind/X86_64/VgChaCha20Poly1305.lean` uses the generated bridges to VG's theorems about the x86_64 AVX-512 IFMA routines the same way, VG's
theorems `ScrubFn.seal_scrubbed` and `ScrubFn.open_scrubbed` at the `ifma`
variant, which add the clearing of the routines' stack and registers to
`Shared.seal_verified` and `Shared.open_verified`, through generated theorems and
`sysv_x86_64_call.vgchacha20poly1305` for `low::x86_64::chacha20poly1305`.

## The AVX-IFMA re-encoding

On CPUs with AVX-IFMA and no AVX-512, rind runs VG's AVX-512 IFMA X25519
exchange as `admin/avx-ifma` re-encodes it with VEX,
in `low::x86_64::avx_ifma`. `verified-garbage/AvxIfma/` proves that the exchange
meets VG's `exchangeContract`, both its result and its constant time, from VG's
theorem about its own code.

- VEX cannot name three of the ladder's registers. The re-encoded loop moves
  them, and a 96-byte frame saves what they displace. Nothing wipes that frame.
- A checker run by Lean's kernel compares the two programs, and `Sim.lean` proves
  that code it accepts simulates VG's. The runs end alike but for the vector
  registers and the frame's bytes, which the contract does not read.
- The exchange needs 120 bytes of stack where VG's needs 24.
- `admin/vg-bytes --vex-progs` checks that the assembly is what `vg-print` prints
  of the proven program. The model of `vpmadd52luq` and `vpmadd52huq` is
  trusted, and the cosimulation checks their VEX forms on the CPU.

`Rind/X86_64/AvxIfmaCurve25519.lean` restates the theorem for the wrapper. The
result rests on VG's unaudited models, so its ✓ carries footnote `²`.
