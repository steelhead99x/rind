### The AArch64 Sail pilot

[ArmPilot](../verified-garbage/ArmPilot/) checks single instructions in the
EL0 projection of the pinned Arm model. The [scope](../verified-garbage/ArmPilot/Scope.lean)
defines the same forms and operand restrictions the inventory checks.
For each ordinary legal instance, the encoder emits a natural number equal to the
unsigned value of one 32-bit word. Given related states and a successful
model step, dispatch and execution of **that word** succeed. The result
relates registers, NZCV, DIT, memory, next PC and ordered data addresses.
Straight-line instructions advance PC by four. The witnesses in
[Witness.lean](../verified-garbage/ArmPilot/Witness.lean) exhibit successful
states for every legal instance of `pilot`, `rindPilot` and `framePilot`.
For the separate two-word `adrOffset` theorem, `adrOffsetSucceeds` places
ADRP on the target page to satisfy the signed displacement bound.

- `pilot` covers VG and its RindIsa embedding. It includes both scalar
  widths of register and immediate ADD/SUB, flag-setting register forms,
  ADC/SBC with and without flags, ADD from SP, conditional selects
  and negation, CCMP, register logic and rotates, TST, EXTR, MOVK, MOVZ, MOVN,
  REV, LSL, LSR, MUL, MADD and UMULH. Memory forms include unsigned scaled
  LDR/STR, SP-relative LDR/STR, bytes, Q registers, 64-bit LDP/STP
  and STP Q with offsets from 0 to 1008 in steps of 16. Both store sources
  may name the same register.
  AdvSIMD includes MOVI, DUP, INS, bitwise logic and selects, ADD/SUB,
  comparisons, UMIN, ADDV, UADDLV, shifts and shift inserts, REV, ZIP,
  UZP, TRN, TBL/TBX, EXT and UMOV. It covers 16- and 32-bit lane
  MUL/MLA/MLS and SQDMULH, 16-bit SQRDMULH and UMLAL, indexed
  halfword products, both halves of byte and 64-bit polynomial
  multiplication, AESE, AESMC, the SHA-1, SHA-256 and
  SHA-512 round and schedule instructions, and SHA3 (BCAX, EOR3, RAX1
  and XAR). SVE2 XAR covers 32-bit elements.
- `rindPilot` covers RindIsa's frame pointer move and restore, CMP,
  flag-setting immediate ADD/SUB, 32- and 64-bit NEG, ADD with LSR or LSL, ADDS with LSL,
  ADC with XZR on either side, ADCS, SBC, SBCS and CSEL with XZR,
  CSET CS/CC/EQ, CSETM CS/CC,
  flag-only SBCS, ADDS and SUBS with zero operands, MOV, MOVN, MVN,
  LSRV, AND, ORR and EOR immediate, single-bit TST,
  word BIC and EOR with LSR, low-mask AND W, single-bit UBFX W, vector MOVI, signed
  widening SMULL/SMLAL/SMLSL and 32-bit SQRDMULH. It covers byte
  loads with a register offset, SP offset or pre-decrement, byte stores
  with post-increment, SP-relative S loads, D loads, post-indexed
  Q transfers, scaled register-offset LDR X and STR Q, scaled and
  unscaled register-offset STR X, scaled register-offset STR XZR,
  unscaled register-offset LDR X from a register or SP base,
  LD1 into any S lane,
  SUBHN and SUBHN2 from words to halfwords, UMOV of a byte and 8-byte vector EOR and EXT. It also
  covers word loads with writeback, word and doubleword pairs, single
  and paired transfers through SP or x29, SP adjustments, paired saves
  and restores with writeback, the 16- and 128-byte frame
  operations, D and Q pairs, and the inventoried LD1, ST1, LD2 and LD4R forms.
  Loads reject duplicate destinations and writeback to a destination.
  VG preserves x29. RindIsa relates it to the model's frame pointer,
  which can change. Both preserve x18.
- `framePilot` checks VG push, pop, allocation and release. VG assumes
  16-byte SP alignment for SP accesses and frames. Each frame step
  preserves alignment and tracks the model's region stack and unknowns.
  RindIsa checks alignment on its own SP accesses. After release, a
  separate environment step may replace individual inactive bytes as VG's
  `lose` specifies. It appends no CPU access. Reusing 16 bytes with a push
  writes only the low eight. The upper eight retain the previous values
  or the replacements selected by the unknowns.

[Block.lean](../verified-garbage/ArmPilot/Block.lean) composes single-word
refinements for straight-line RindIsa blocks (including embedded VG words)
whose addresses need no expansion and whose instructions need no extra
alignment premise or relocation. `vgBlock` embeds a VG execution while preserving x29.
`directFunction` checks the emitted words
through RET. `armCopy` applies it to the compiler's `ct_copy::<32>` image.
Given a successful model execution, Sail reaches a related final state
and appends exactly the model’s data addresses to its incoming trace.
`armCopy_leakage` lifts a model constant-time proof and two successful
runs to identical Sail address suffixes for that same image.
[ArmSail.lean](../Rind/Rust/ArmSail.lean) discharges the run, constant-time
and return-link obligations using the copy contract.

[Inputs.lean](../verified-garbage/ArmPilot/Inputs.lean) composes finite
prefixes of VG environment choices for any remaining input stream.
Each call consumes four words. Releasing a frame consumes one mask and
one value per eight bytes. Total correctness supplies a run for each
stream, and constant time fixes the trace length across streams.
[Sail.lean](../Rind/Aarch64/Sail.lean) uses this bound for loop induction
and constructs the stream while following linked RindIsa code.
[SailTrace.lean](../Rind/Aarch64/SailTrace.lean) recovers fetched PCs
and expanded address traces from model observations.
[VpaesSail.lean](../Rind/Aarch64/VpaesSail.lean) applies these proofs to
one-block VPAES encryption and decryption, including both calls and
the shared loop entry. The image hypotheses specify fetched words,
relocations and veneer destinations. Veneers are silent in the PC trace.
[RindWords.lean](../Rind/Aarch64/RindWords.lean) proves once, for every
RindIsa instruction, that execution preserves unused inputs and symbols,
and decides per word whether its encoding is refined (`supportedCode`).
[SailImage.lean](../Rind/Aarch64/SailImage.lean) composes RindIsa block
certificates, including shared entries and exits, for supported programs.
A call-free program reads no environment inputs, so
[RindSail.lean](../Rind/Aarch64/RindSail.lean) lifts each of its model runs,
and any model constant-time theorem, to Sail through an optional final RET,
with the x30-preservation precondition carried through the boundary.
[RindRoutines.lean](../Rind/Aarch64/RindRoutines.lean) checks instruction support
for registered blocks and call-free functions. Its registry guards pin
the unsupported functions and VPAES callers. A function lift through RET
also requires a checked model x30-preservation theorem under its precondition.

[RindPlacement.lean](../Rind/Aarch64/RindPlacement.lean) separates plain word
and static address loading (`LoadedCode` in
[SailLayout.lean](../Rind/Aarch64/SailLayout.lean)) from call resolution. Its
`placed` check follows a call-free program through the emitted function in
the generic layout: blocks with their address loads and alignment NOPs,
loops tested at their tail, rounds sharing their entry, branches skipping
one arm and two-armed branches, whose branch skips any NOPs aligning the
taken arm. `LoadedCode.function` turns a passing check into the layout and
final RET. Every call-free registered function passes, and
`proven_loaded` lifts them from their loaded words. `Placed.align` takes
any run of NOP words, so placement assumes no alignment of the function
entry: the NOPs are a silent step wherever they end.
[Sha256ScalarSail.lean](../Rind/Aarch64/Sha256ScalarSail.lean) places scalar
SHA-256 this way, including its K256 relocation pair, both loop branches
and the final RET. It derives x30 preservation from `Post.abi`
and execution determinism. Public-equivalent calls have the same fetch
and data traces in the machines' own word-by-word runs, each returning
its own digest with the model's memory and ABI guarantees.
[AesCtr8Sail.lean](../Rind/Aarch64/AesCtr8Sail.lean) lifts the three AES-CTR
loop kernels the same way, through `proven_loaded`: calls that agree on the
pointers and chunk count fetch the same PCs and append the same data
addresses, each XORing its own keystream into its own chunks.
[AesCbcSail.lean](../Rind/Aarch64/AesCbcSail.lean) lifts CBC encryption for
all three key sizes through RET with the same guarantees for calls that
agree on the pointers and block count. [AesBlockSail.lean](../Rind/Aarch64/AesBlockSail.lean)
lifts the single-block and forward and inverse schedule kernels, and
[AesCbcDecSail.lean](../Rind/Aarch64/AesCbcDecSail.lean) lifts CBC decryption.

Key setup and the schedule core have a common model trace across all
helper-call input streams. `vpaesScheduleCoreInputs` keeps the caller's
original setup fixed. [VpaesPlacement.lean](../Rind/Aarch64/VpaesPlacement.lean)
checks the emitted words and relocations for both key setup callers, the
schedule core and its six helpers. All three schedule sizes use the same
CBZ for entry and repetition. Zero exits to the shared final round and
fall-through reaches an unconditional jump back to the head.
`Loaded` assumes the image contains the unrelocated words, loads each
address pair's static and resolves CALL26 relocations. Under those assumptions, `vpaesScheduleCoreSail` and `vpaesSetKeySail`
construct matching fetch and data traces through RET for public-equivalent
calls, each with its own schedule and return address. The traces omit
veneer PCs.

`vpaesModeInputs` supplies a fixed-trace run for every stream with the
original job's output, IV and memory guarantees. `vpaesEmptyInputs` preserves
the ABI, frame pointer and memory outside the empty call's save area.
`vpaesModeSail` and `vpaesEmptySail` lift paired calls through RET under
the same loading and relocation assumptions. The certificates check CTR,
both CBC directions and their preheat, single-block and pair helpers.
CBC's even branch skips an alignment NOP that odd fall-through executes. `ThroughRet.branch` lets decryption use
a different RET from encryption and the empty path. Empty CBC accesses
no data, while empty CTR saves and restores its 80-byte stack frame.

[VgImage.lean](../Rind/Aarch64/VgImage.lean) follows VG programs directly,
including scoped frames, BLR dispatch and fetched alignment NOPs.
[VgLinked.lean](../Rind/Aarch64/VgLinked.lean) requires an aligned stack
and tables that remain readable and unchanged under writes to the
caller's writable regions and the maximum stack footprint. The execution
witness chooses zero release masks. [VgDispatch.lean](../Rind/Aarch64/VgDispatch.lean)
uses the observed target to select a callee. [VgWords.lean](../Rind/Aarch64/VgWords.lean)
relocates table offsets when constructing the data trace.

[VgRoutines.lean](../Rind/Aarch64/VgRoutines.lean) applies
[VgContracts.lean](../Rind/Aarch64/VgContracts.lean) to the registered VG
contracts, including SHA-512. Each registration takes a `Lifts` proof for
the printed program from its entry symbol to a fetched RET. This proof
supplies matching Sail executions and a unique translation of model traces
to fetched PCs and data accesses.

[VgPlacement.lean](../Rind/Aarch64/VgPlacement.lean) derives `Placed` and the
fetched RET from `Emission.Loaded`. The registry guard compares each root
and callee with `printer.function`, including labels and cold branches.
The image must supply the words, alignment NOPs, relocated or relaxed
address pairs, direct CALL26 targets and tables. Dispatch alternatives
share one BLR. Each of the 26 `_emitted` theorems uses `Placed.liftsDirect`
and `Registered.direct` to give the caller's postcondition and equal fetch
and data traces for public-equivalent inputs over `Image.Runs`.

VPAES and VG calls that resolve through silent veneers give conditional
matching executions only. Stronger claims about arbitrary linked runs or
foundation discharge require word-by-word Sail execution and a checked BL
target equal to the symbol address. A link that uses a veneer is excluded
until the veneer instructions and their fetch and data traces are proven.
`VgImage.lean` binds each placed direct-call target to its symbol and rejects
linker veneers, while `VgDispatch.lean` retains the conditional veneer
witness for general images.

[SailRun.lean](../Rind/Aarch64/SailRun.lean) reads the image without veneers
(`Image.direct`), so a loading contract over it requires each BL's encoded
target to be the callee's symbol. `SailExec.run` shows that every Sail
execution there is the machine's own run (`Image.run` in `SailLayout.lean`): each step executes
the word fetched at the current PC, and the run is a function of its start
and the loaded words. `Paired im.Runs` states a paired lift for those runs.
`sha256ScalarSail` concludes it from `LoadedCode` alone, since a call-free
function needs no call resolution. The VPAES schedule
core, key setup, both modes, empty calls and one-block wrappers conclude it
from direct loading (`vpaesScheduleCoreDirect`, `vpaesSetKeyDirect`,
`vpaesModeDirect`, `vpaesEmptyDirect` and `block_direct`). The run fetches
the image's words, which the routine's stores must leave unchanged.

`admin/prove lean RindIsa.Rust` runs the release check alone. It links
rind's AArch64 release objects with lld's defaults, rooting the RindIsa
functions, the Rust functions containing the eight inline bignum blocks
and all 26 VG registrations. `admin/linked-words` compares each block at
the offset of its `asm!` in the release object, stopping at its continuation.

[`vg-words`](../verified-garbage/Cosim/WordsMain.lean) emits Lean's
[word layout](../verified-garbage/Cosim/VgLayout.lean) for each registration
and attached callee. The standalone tool computes branch displacements,
cold arm offsets and alignment without an assembler. In the Sail build,
`Emission.checked` checks that listing at each placement offset alongside
the printer equality. The release sections must match every word and
every relocation by offset, type, target and addend. The
fourteen read-only tables must contain the Lean constants. PBKDF2 and
ML-KEM build their BLR dispatch tables on the stack and in registers.
For each registration, the function addresses loaded must cover exactly
its indirect alternatives. The word comparison checks the load, store
and BLR instructions, including which address goes into each slot.

In the linked ELF, every plain word must still match, every BL must reach
its callee directly, and each address pair must load the named symbol plus
its addend. `AddressWords` allows ADRP and ADD or the NOP and ADR to which
lld relaxes a near pair. The check mutates individual linked words to
exercise rejection. This tests one link. The loaded image and runtime
memory permissions remain hypotheses for consumers.

[Branch.lean](../verified-garbage/ArmPilot/Branch.lean) checks CBZ, CBNZ,
B.cond and B for every in-range signed displacement from the branch PC.
Only the PC changes. [Layout.lean](../verified-garbage/ArmPilot/Layout.lean)
checks RindIsa's loops, conditional skips, two-arm branches, shared
loop header and loop entered at its test. The shared header branches on
EQ for the initial test and inverts the model's subsequent NE
observations, with a fixed jump back to CMP. For the loop entered at its test,
`entry_layout` proves where the branches land. The first B.NE outcome
is opposite to the model's EQ test by the meaning of NE and EQ.
VG's printer emits label references. The proofs check their direction
and placement for loops, conditionals and cold paths after the return.
They assume the assembler resolves each reference to that label's word
position. The remaining printer translation from programs to text, the
binding to compiled routines and label resolution still rely on the
printer and independent comparisons in `admin/vg-bytes`.

[Link.lean](../verified-garbage/ArmPilot/Link.lean) checks each prefix of
the alignment padding, including zero words. It assumes a 64-byte-aligned
function start and NOP fill. Sail decodes NOP through HINT with CRm and
op2 zero, ahead of the later exact alias. BL and BLR copy PC + 4 to x30.
BLR reads its target first, including when the target register is x30.
RET through x30 reaches the saved link on a successful VG return.
Call entry instantiates VG's unknown link, x16, x17 and NZCV with the
observed values. A linker veneer must reach the intended callee,
preserve the link and other registers, and add no data accesses.
The projection assumes `AArch64_BranchAddr` leaves every target unchanged,
as when instruction address top-byte ignore is disabled. It excludes
guarded pages, GCS and pointer authentication.
`callMismatch` in [Witness.lean](../verified-garbage/ArmPilot/Witness.lean)
shows why an arbitrary successful VG execution cannot be lifted through
calls. With all unknowns zero, an empty callee returns with x30 zero in VG.
Executing BL at address zero and then RET in Sail leaves x30 equal to four.
A caller proof must account for the choice of unknowns at each call.

[Symbol.lean](../verified-garbage/ArmPilot/Symbol.lean) checks the ADRP
and ADD placeholders of `ArmPilot/Address.lean` in a single-instruction block at any starting offset.
The object check verifies relocation sites in complete routines. The
execution proofs check the register and PC after each linked word.
The linker must resolve the same symbol plus addend at both sites. It may
leave ADRP and ADD, with the signed page delta from the ADRP PC fitting
21 bits, or relax the pair to NOP and ADR, with the signed byte offset
from the ADR PC fitting 21 bits (`AddressWords`). Sail decodes ADR
through its own clause, which shares ADRP's decoder and executor with the
page bit clear. For `adrOffset` the inventory checks that
the nonnegative addend fits ELF64's signed field. The execution proof
works for any natural addend, adding it modulo 2⁶⁴ before extracting the
page and low bits, so it may cross a page boundary.
[Tables.lean](../verified-garbage/ArmPilot/Tables.lean)
assumes that reading each immutable 64-bit word at that symbol yields
the emitted value. It derives both 32-bit halves, the 64-bit load and
the ordered 128-bit load from this assumption. The base is public.
Adding it to VG's reported offset gives the exact machine address.

The trace logs logical data addresses in transfer order.
[Pair.lean](../verified-garbage/ArmPilot/Pair.lean) checks both addresses
of a pair. For general-register pairs the slice projects a combined LSE2
access to its two little-endian halves. It makes no atomicity claim.
[Trace.lean](../verified-garbage/ArmPilot/Trace.lean) expands each reported
16-byte block of LD1, ST1 or LD2 into consecutive element starts, including
both blocks of a 32-byte LD2. [Group.lean](../verified-garbage/ArmPilot/Group.lean)
checks the resulting order together with register wraparound, lane placement,
memory and writeback. LD4R reads four words and replicates each into one
register. The eight-byte ST1 records eight byte addresses.

The slice assumes A64 at EL0, an aligned PC, SCTLR_EL1.A=0, SA0=1, E0E=0
and PSTATE.SM=0. FP, AdvSIMD, AES, PMULL, SHA1, SHA256, SHA512, SHA3 and SVE2
are enabled. Instruction fetch succeeds and data memory is ordinary,
accessible, flat and little-endian. There are no interrupts within a step,
tag faults, debug events or profiling. DIT preservation makes no timing
guarantee. VG sees the low 128 bits of each Z register. Higher inputs are arbitrary. This
release allows lengths of 128, 256, 512, 1024 and 2048 bits. Region
permissions restrict successful VG loads and stores. A model rejection
for overlap, alignment, permissions or saturation implies nothing about
hardware faults. The proofs do not establish address translation,
whole-program execution or instructions outside the checked scope.

Arm's 2023-03 ASL snapshot (including glue unavailable in the public XML)
is the source of [sail-arm's Armv9.4-A](https://github.com/rems-project/sail-arm/tree/329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8/arm-v9.4-a).
Reproduction starts at that published translation. On AArch64 Linux with
GMP, download the [Sail 0.20.3 archive](https://github.com/rems-project/sail/releases/download/0.20.3-binary/sail-Linux-aarch64.tar.gz)
and run `admin/upstream sail-arm` then
`admin/sail-snapshot /path/to/sail-Linux-aarch64.tar.gz`. This checks the
archive digest and compiler revision and runs the upstream Lean target
with the bundled Z3. It prunes unrelated instruction declarations, keeps
the arithmetic and replaces system operations with external hooks. It
[works around exporter bugs](../../UPSTREAM.md#sail-lean-output-and-tuple-assignments)
before capturing the complete selected Lean declarations.
For each retained clause Python checks that its mask implies the top-level
group and misses every higher-priority group and clause. SEE starts at −1.
MOVI uses cmode 1110. The immediate shifts require nonzero immh, which
excludes the earlier modified-immediate class. The retained paths never
retry decode. The slicer checks the same masks,
field order, SEE updates and dispatch priority in the Lean output.
Clauses in one group may share a decoder or executor when the complete
bodies agree. The slicer maps Sail primitives and state operations to
Lean core, rejects unsupported paths, collapses
NZCV writes in bit order and packs loops that write disjoint lanes.
It specializes DecodeBitMasks to full-width elements, flattens integer ADDV
using associativity modulo the element width, and rejects any saturated
doubling multiply. [Saturation.lean](../verified-garbage/ArmPilot/Saturation.lean)
proves that exactly the product of two minimum signed values would
saturate, with or without rounding. No successful model step sets FPSR.QC.
[Mix.lean](../verified-garbage/ArmPilot/Mix.lean) checks the MixColumns
coefficients on all 256 bytes. The slicer unrolls the four SHA-1 and
SHA-256 rounds, retaining the rotation of
the concatenated state. [Sha.lean](../verified-garbage/ArmPilot/Sha.lean)
proves each round equivalent to VG's lane operations. The
EL0 hooks project register reads and writes, flag updates, memory and the
next PC. Vector writes choose Sail's permitted zeroing of bits
above VL. AdvSIMD clears the bits above 128. SVE2 XAR computes all
active lanes. Only their low 128 bits enter the refinement.

The AArch64 inventory has 324 instruction-form rows. Of these, 321 are
marked `sail`. The Argon2 compressions use three unmarked forms, scalar and
vector UMULL and vector UMLAL. AESD and AESIMC are Sail-refined in the
single-block, schedule and CBC decryptor proofs. VPAES key setup, the
schedule core, CTR/CBC and both one-block wrappers have linked Sail runs under
the loading assumptions above, including zero-count calls. `blockLayout`
checks each wrapper's emitted calls, helper bodies and return.

`admin/regenerate` checks the source and snapshot digests and compares the
exact generated file set using Python. To update the snapshot after a pin
change, inspect the output of `admin/sail-snapshot` with `--write`, including
the decoder and EL0 assumptions. `admin/import-sail --write` regenerates the
slice alone. Sail, OCaml and the lean-sail runtime are absent from both
the regeneration shell and proof builds. Trust includes ASL-to-Sail, the
Sail Lean backend, the Python importer and the EL0 interface. The importer
checks source patterns and emits hand-written Lean replacements for
operations including register extension, bit masks, byte reversal within
scalar containers, SP alignment for unscaled scalar transfers, polynomial products,
MixColumns, table lookup, doubling multiplies, SHA rounds, single-lane LD1 and ST1,
SUBHN and its partial vector write (`Vpart_set`). The proofs
compare VG and RindIsa with the emitted slice. The correspondence of these
replacements to the captured Sail definitions remains trusted. The
[BSD 3-Clause Clear notice](../../admin/sail/LICENSE) covers the snapshot and
generated files and grants no patent rights.

[`contract`](../Rind/Aarch64/Sha1NohwRoutine.lean) proves aws-lc's scalar
`sha1_block_data_order_nohw` on ArmPilot for any positive block count, chaining
value and input separate from the digest and the 96-byte frame: from entry
through RET it stores the [`sha1.compress`](../Rind/HashSpec.lean) fold, writes
only the digest and the frame, restores x18–x30 and SP, and fetches and
accesses exactly the public addresses of [`Contract`](../Rind/Aarch64/Sha1NohwContract.lean).
[`Sha1NohwCode.lean`](../Rind/Aarch64/Sha1NohwCode.lean) lists the 1,018 words
and the kernel checks their Sail decoding; `Sha1NohwBlock.lean` proves one
block against [`HolSha1.block`](../Rind/HolSha1.lean) for an arbitrary chaining
value, which `block_words` equates with `sha1.compress`.
`sh/subshell.sh prove -- admin/prove lean Rind.Aarch64.Sha1NohwRoutine`
extracts the symbol from the AArch64 release library and runs
[Sha1NohwCheck.lean](../Sha1NohwCheck.lean) on it, as does the full Lean run. It
checks the bytes hold the proven words (`released`, from which
`placed_release` gives the contract's code hypothesis), then executes one to
three blocks from unaligned input with two chaining values and compares the
result, ABI, memory and traces with the contract as a differential test.

[`contract`](../Rind/Aarch64/Sha1HwRoutine.lean) proves the crypto-extension
`sha1_block_data_order_hw` the same way, for any table holding FIPS 180-4's
constants and any digest, input and table separate from the 16-byte frame:
it stores the same fold, writes only the digest and the frame, preserves
x18–x30, SP, v8–v15 and v23–v31, and fetches and accesses exactly the public
addresses of [`Contract`](../Rind/Aarch64/Sha1HwContract.lean). Sail's SHA1C,
SHA1P, SHA1M, SHA1H, SHA1SU0 and SHA1SU1 run four rounds or schedule words per
instruction; `Sha1HwBlock.lean` relates each group of four to
[`HolSha1`](../Rind/HolSha1.lean)'s steps and schedule, partly by `bv_decide`.
The code's only relocations are the table's ADRP and ADD, which
`ArmPilot.Symbol`'s `adrp_page` and `add_low` resolve as the linker does.
[Sha1HwCheck.lean](../Sha1HwCheck.lean) checks that the release bytes hold the
proven words with both immediates zero, that the relocations are exactly
those two with no addend, and that their target holds the constants, from
which `placed_release` gives the code hypothesis for the symbol linked at
address 0 with the table anywhere ADRP reaches. At another address `Placed`
is `ArmPilot.Symbol`'s model of the linker resolving the same checked words.
The check then runs the linked symbol on the release table, off its page,
like the scalar check. The Rust dispatcher `sha1_compress_blocks` stays opaque to the
translation, so no wrapper axiom or mark rests on either contract yet.

`sh/subshell.sh vg -- admin/prove lean ArmPilot` builds the standalone
library and replays the pilot and all local imports through a fresh Lean
kernel. Full `admin/prove lean` and AArch64 `admin/prove vg` run it too.
The standalone replay uses an empty allowlist, admitting only Lean’s three axioms and checked certificate shapes.
The axiom check pins the exact dependencies. For each native LRAT check
in `bv_decide`, Lean 4.36's `Lean.Meta.nativeEqTrue` adds a separate
`_native.bv_decide.ax_…` axiom stating that the certificate checker
returns true, whose certificate cake_lpr then checks over the same closure,
as [`bv_decide` certificates](ledger.md#bv_decide-certificates) describes. The axiom ledger alone cannot
establish instruction coverage.
