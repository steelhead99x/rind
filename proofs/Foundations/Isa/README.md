# x86_64 ISA audit boundary

Run `admin/prove lean Rind.X86_64.Kraken` in the prove shell. On Linux
x86_64, [the encoding check](X86_64.lean) walks the straight-line
instructions in the VG and AVX-IFMA program lists used by `vg-print` and the
RindIsa programs used by `vg-cosim`. Counts include repeated instructions
and callees. Branches, call sites and layout are outside this count. The
check then links [the bound routines](#linked-routines).

[translate](../../Rind/X86_64/Kraken/Translate.lean) handles position-independent
instructions and [translateLoad](../../Rind/X86_64/Kraken/Symbol.lean) handles RIP-relative
LEA, MOV, MOVDQA, VMOVDQA, PADDD, PADDW, PXOR, POR, PAND, PANDN, PSHUFB,
VPADDD, VPADDW, VPXOR, VPOR, VPAND, VPANDN and VPSHUFB symbol operands.
[translateTable](../../Rind/X86_64/Kraken/Table.lean) and
[translateStatic](../../Rind/X86_64/Kraken/Static.lean) handle reads from
named tables and RIP-relative statics under a separate memory premise,
[translateStack](../../Rind/X86_64/Kraken/Stack.lean) PUSH, POP and the moves
of RSP, and [translateUpdate](../../Rind/X86_64/Kraken/Update.lean) NOT and OR
of memory, which read and then write one operand. Each returns a Kraken
AST and a Lean witness for that AST. The check compares
each distinct encoding with GNU objdump and Kraken's AT&T parser. This is a
differential test of the encoder. The existing object and assembly checks
in `admin/prove vg`, `admin/prove lean` and `admin/apple-bytes` still apply.

## Functional refinement

[Matches](../../Rind/X86_64/Kraken/Memory.lean) relates registers, defined
flags and mapped bytes. Every permitted access must be mapped and must
fit before the address space wraps. Given a successful model step, every
Kraken outcome must match the result. Undefined flags can vary independently.
[Path](../../Rind/X86_64/Kraken/Path.lean) uses Kraken's instruction spans,
labels and step relation. [Stack](../../Rind/X86_64/Kraken/Stack.lean)
instantiates the model's unknowns with the public return address and with
zero masks for bytes the machine leaves alone on release.

[Linkage](../../Rind/X86_64/Kraken/Linkage.lean) is one contract on a
routine's entry state: the address of each symbol it names, the words of each
static it reads (as VG's own `Abi.withConsts` states them), and, if it moves
RSP, a mapping of the stack it may claim. [Keeps](../../Rind/X86_64/Kraken/Keeps.lean)
proves that every step, call and return changes no symbol or readable region
and writes only the writable regions and that stack, so `Linkage.Holds` at
entry holds at every later state.

VG draws a call's return address and the bytes a release of stack loses from
one stream of unknown words. A proof holds for every stream, and the machine
has its own words: the address after the call, and what is already there.
[Unknowns](../../Rind/X86_64/Kraken/Unknowns.lean) shows that a routine which
runs whatever the stream has a run on the machine's (`Places.follows`), however
its calls nest. A routine that calls needs its stack `Clear`: the lowest
address it may claim is at least 8 and no higher than the stack it holds, so
no push wraps. The drop proofs use `Places.follow` instead, for code that makes no call and a stream
that is zero wherever it releases stack (`Calm`).

## Linked routines

A `Text` in [Link](../../Rind/X86_64/Kraken/Link.lean) is a routine's machine
code as pieces: its instructions, and the branches, fixed jumps and padding
its layout adds. `Text.link` is its Kraken directives at one address, with the
displacements a linker writes. A `Site` is any Kraken program and layout that
holds the routine's text and, wherever the linker put them, the text and return
of each function it calls at the address its name links to. Every RIP-relative
operand must be within a 32-bit displacement and every aligned static aligned.
The rest of the program can be anything.

`Text.runs` follows the source through the text, and through a callee's own
text at each call, which must run the body the source gives that call. The
kernel evaluates it once, which gives the source its
[Places](../../Rind/X86_64/Kraken/Places.lean) at every site, and
`Text.correct` then carries the source's proof to the program there. Nothing rests on
[Emit](../../Rind/X86_64/Kraken/Emit.lean), which writes the texts.

[Routines](../../Rind/X86_64/Kraken/Routines.lean) lists the bound routines.
[Grounded](../../Rind/X86_64/Kraken/Grounded.lean) is the functional claim about
each: from any machine in an entry state the routine's proof covers
(`Enters`), every Kraken run reaches the end of the text in a state its
postcondition describes. `blind` says the contract mentions no unknown, since
the machine picks them. `possible` exhibits a site, with its callees, a state
and a machine that meet those premises.
[Oblivious](../../Rind/X86_64/Kraken/Oblivious.lean) is the leakage claim, that
two runs which agree on the public inputs give the same observations. It alone
rests on the unaudited observer. `routines_grounded` proves both for every
routine on the list.

[Returns](../../Rind/X86_64/Kraken/Returns.lean) takes a routine on through its
own return, by the condition a callee's meets: the text runs to its end, and the
program holds a `ret` there (`Whole`). From a machine whose stack holds the
caller's address where the routine may not write (`Called`), every Kraken run
reaches that address with `rsp` above it. `Returns` extends `Grounded` with this,
and `ObliviousCall` is the leakage claim for the whole call. The integer SHA-1
blocks have both.

`Text.link` is rind's own model of an assembler and a linker, so the encoding
check tests it. It takes the bytes `admin/prove bytes` compares with rind's
objects, links them with GNU `ld`, which places the statics and routines and
writes the displacements, and compares each address, size, branch and call
target and operand objdump and Kraken's parser read with `Text.link` at the
addresses `ld` chose. It does so for each routine and for every callee's text
its `Site` asks for, up to and including the return.

Kraken has every form of 24 of the 99 x86_64 functions and blocks rind proves
over RindIsa. All 24 are bound, 6,015 instructions: both constant-time
comparisons, both zeroing loops, the scalar Montgomery product, RSAZ's two
radix conversions, the four-way Keccak permutation, the transposes that read
four and eight SHA3 digests, the integer SHA-1 blocks, the scalar SHA-256 and
SHA-512 blocks, the eight-way SHA-256 block and ten vpaes routines. Those are
the table preheat, the schedule's transform and mangle, the three round cores,
and the one-block, CTR and CBC entries, which call the others. Every proof but
SHA-1's ends where the routine's return starts. That return, `Enters` at each
caller, the wrapper and the specification each contract states are separate
obligations. The vpaes specifications also rest on the `bv_decide` certificates
`admin/check-bv-lrat` rechecks
([ledger](../../docs/ledger.md#bv_decide-certificates)), and the other
fourteen routines on none.
[Sample](../../Rind/X86_64/Kraken/Sample.lean) binds one block through every
part of the contract and shows broken texts and calls the checker refuses.

## Instruction families

Kraken applies VEX.256 and EVEX.512 operations to the whole register, and
VG applies them to each 128-bit lane. [Wide](../../Rind/X86_64/Kraken/Wide.lean)
splits Kraken's packed, lane-map, byte-shuffle, unpack and ternary-logic
results at lane boundaries. [Packed](../../Rind/X86_64/Kraken/Packed.lean)
equates each 128-bit result with VG's SSE operation. With them the unmasked
register forms of these instructions have witnesses:

- legacy SSE and VEX.128/VEX.256 PADDD, PADDQ, PADDW, PXOR, POR, PAND,
  PANDN, PSHUFB and PUNPCK{L,H}{WD,DQ,QDQ} on registers 0–15;
- EVEX.128/EVEX.256 VPRORQ and VPTERNLOGD on registers 0–15;
- EVEX.512 VPADD{D,Q,W}, VPSHUFB, VPUNPCK{L,H}{DQ,QDQ}, VPTERNLOGD and
  VMOVDQU32 loads and stores on `zmm0`–`zmm15` (`ZOp`), and the register
  forms on `zmm0`–`zmm31` (`ZVOp`, one `ZBin` proof for both), with VPADDD
  also taking its second source from `zmm16`–`zmm31` (`zbinH`);
- VPADDQ and VPSHUFB on `ymm0`–`ymm31` (`EOp`, VEX when every operand is
  below 16) and `zmm0`–`zmm31` (`E5Op`).

VPERM2I128 between registers has a witness for every immediate:
`permute2_join` proves that Kraken's nibble decoding selects the same lane
or zero as VG's.

[Scalar](../../Rind/X86_64/Kraken/Scalar.lean) covers INC and DEC (which keep
CF), DEC of a 32-bit register, SAR, ROL and SHLD by an immediate, SHRD of a
32-bit register with itself, 32-bit IMUL, 32-bit LEA and VEX VMOVQ to a
general-purpose register. It also covers SHL, SHR and SAR by CL, whose count
may be zero, and an immediate shift by zero, which changes nothing. OF after a shift by more than one is undefined in both models, so
the proofs hold for each value Kraken may choose. MUL and IMUL of a memory
quadword have access witnesses for every choice of their undefined flags.

Kraken witnesses also cover unmasked VMOVDQA64 register copies and VMOVDQU64
loads and stores on `ymm0`–`ymm31` (EVEX.256) and `zmm0`–`zmm31` (EVEX.512).
[Evex](../../Rind/X86_64/Kraken/Evex.lean) joins VG's four 128-bit lanes in
register order, with lane 0 in the low bits. The 512-bit copy proof covers
both VG's full register set (`E5Op`) and its low sixteen registers (`ZOp`).

The encoder swaps the sources of a commutative VEX instruction when that
shortens the prefix. The witnesses for VPADDD, VPADDQ, VPADDW, VPXOR, VPOR
and VPAND emit Kraken's AST in that encoded order and prove the swapped
form computes the same.

Legacy and VEX PSLL/PSRL{W,D,Q} by an immediate and EVEX VPSLLQ/VPSRLQ
shift each lane independently, and the full immediate is the count, so
counts from the lane width through 255 give zero. VPRORQ rotates each
quadword by the count modulo 64. The [proofs](../../Rind/X86_64/Kraken/Vex.lean)
split Kraken's lane map at 128 bits. The observer records no event for
these register shifts and rotates.

Legacy MOVUPS loads and stores use Kraken's `movups` instruction. Its
unaligned 128-bit memory effects and preservation of the upper register bits
agree with MOVDQU. The observer records the address of each access. This
does not cover XORPS, AESENC or AESENCLAST, so the CBC loop as a whole has
no witness.

VMOVQ from a general-purpose register or an XMM register copies the low
64 bits and clears bits 64–511, even when the source and destination are
the same XMM register. VG's `EOp` writes a zero-extended YMM value and
Kraken writes an XMM value. `Related.setQ` proves both writes agree on
the full register. The encoder uses VEX when all vector operands are in
registers 0–15 and EVEX otherwise.

For unmasked EVEX.512 VINSERTI64X4, `quad_insert` proves that immediate
bit 0 selects the two 128-bit lanes replaced by the YMM source or the
32-byte memory read. The other half comes from the first ZMM source.
Both proofs cover all 32 registers, including aliased operands. The
observer records only the read address for the memory form and nothing
for the register form.

[Moves](../../Rind/X86_64/Kraken/Moves.lean) covers aligned legacy MOVDQA
and VEX.128/VEX.256 VMOVDQA loads and stores, plus VEX.128 VMOVD stores.
Both legacy load constructors
(`.movdqaLoad` and `.xload .movdqa`) preserve the upper lanes. VEX loads clear
them. Misaligned accesses fail in the source model, so the successful-step
proof excludes Kraken's alignment fault.

[PackedRead](../../Rind/X86_64/Kraken/Read.lean) covers legacy SSE memory-source
PADDD, PADDW, PXOR, POR, PAND, PANDN and PSHUFB, plus VEX.128 and VEX.256
memory-source VPADDD, VPADDQ, VPADDW, VPXOR, VPOR, VPAND, VPANDN and VPSHUFB.
Legacy SSE requires 16-byte alignment and preserves
the upper lanes. VEX allows unaligned
reads and clears bits above the result. For 256-bit operands, each half
of the memory operand contributes only to its own 128-bit lane. The
observer sees one read at the effective address.

For RIP-relative `.sym` loads, the path and observer use the same memory
transfer proof as for base registers. Each binding must show that the end
of the instruction plus the sign-extended disp32 reaches the symbol plus
its addend. The encoder test uses the zero placeholder before relocation.

VG's scalar ALU, MOVDQU, VMOVDQU and VMOVDQU32 table reads take their
values from embedded words. Each binding establishes `TableAt` for its
mapped static, and a successful source step derives the concrete
`tableImage`, so the ordinary 8-, 16-, 32- or 64-byte load is permitted and
returns those words in order. `Matches` connects that load to Kraken's mapped
bytes. `TableRead.constantTime` shows that equal source offsets
and a shared public symbol address give equal observations for every
Kraken choice. The path records the full address. Binding these steps
into a text takes the table's contents from `Linkage.Holds`, and
`Linkage.expose` maps the source's offset to the address.

The corpus run covers 893,188 of 985,910 instructions through 24,589 distinct
encodings, leaving 92,722 unproved. Of the covered instructions, 1,063 have a
RIP-relative operand that requires a linked displacement, 386 of them symbol
LEAs the assembler encodes, and 5,342 are table-image reads. Including the
operand matrix and RIP-relative forms, objdump and Kraken's AT&T parser check
175,075 rows.
The matrix exercises base, displacement and indexed addressing for aligned
moves, MOVUPS loads and stores, VMOVD stores, VMOVDQU64 at both widths,
32-bit LEA, the MUL and IMUL reads and the twenty-three non-symbol packed
reads. It includes the seventeen RIP-relative packed reads and all 16
destinations for each RIP-relative MOVDQA and VMOVDQA form. For VINSERTI64X4 it checks
all 256 immediates, each destination aliasing either source, and base,
displacement and indexed memory operands. It checks every register pair for
both VG forms of the 512-bit VMOVDQA64 copy and both VMOVQ register sources.
SAR, ROL, SHLD and the 32-bit SHRD are checked on every register and count, and
VPERM2I128 on every immediate.
Every VEX, legacy and EVEX operation above is checked on every register pair
(a legacy shift on every register), with commutative VEX operations on both
sides of the source swap and VPSHUFB with its destination as the second
source, and each immediate shift and rotate form on all 256 immediates.
Indexed table reads exercise all four scales and all nine scalar ALU operations.

[Static](../../Rind/X86_64/Kraken/Static.lean) refines RindIsa's RIP-relative
MOVDQA, VEX VMOVDQU and EVEX VMOVDQA64 loads from a static. The proofs cover
all XMM and VReg destinations and both VEX widths. RindIsa reads the static
as a constant. Kraken reads the linked bytes, faults when an aligned MOVDQA or
VMOVDQA64 address is misaligned, and otherwise performs the corresponding load.
`Linkage.Holds` supplies the static's bytes. The VEX packed operations that
read a static share the proofs of their symbol forms. The encoding check
covers every destination and width with a zero displacement.

VG prints its symbol LEA as text for the assembler, and its encoder returns no
bytes. The check assembles that text with GNU `as` and compares the result
with the witness. It says nothing about the assembler that builds the crate.

## Leakage and remaining assumptions

[Observer](Observer.lean) is unaudited. It reads the translated AST before
execution for conditional branches, prefetch addresses, POPCNT sources and
the masked count of a shift by CL, then follows Kraken's effects for memory accesses and undefined choices.
[Leakage](../../Rind/X86_64/Kraken/Leakage.lean) transports equal source
traces along a linked text with public code, entry and exit, including a
branch the text takes on the complement of the source's condition. Leakage
claims stay at `?`, and no functional proof imports them.
A RET reveals its stack read address and the target it pops.
`ret_targets_observed` checks that two returns reading the same slot but
popping different targets are distinguished. The place of a routine in its
text determines its machine trace, return targets included, from the source
trace (`Places.agree`). VG records nothing for a shift by CL, so bound code runs
over `observed`, RindIsa with that count added to its trace
([Observed](../../Rind/X86_64/Kraken/Observed.lean)). A secret count has no
constant-time proof there, and `ConstantTime.observed` carries an existing
proof over only for code with no such shift. `Places.call` returns to the
call site's successor, so equal source traces give equal targets without a
premise in any binding.
A functional claim still needs the complete routine, specification, emitted
bytes and wrapper obligations grounded independently.

An instruction without a witness stays ungrounded. Kraken's parser takes an
address-size prefix only on string operations, so VG's encodings padded with
one have none, and VG's own frames (`push`, `pop`, `alloc`, `free`) do not run
in RindIsa. This includes unproved
scalar and SIMD forms and extensions such as opmasks, VPCOMPRESSW, IFMA,
VAES and vector carry-less multiply. The pinned Kraken and its `main` (as of
2026-12-20) have no opmask registers, no masked or mask-writing syntax
(AeneasVerif/kraken#323) and no VPBROADCASTQ, so `vpcmpq` into an
opmask, `vpblendmq` under one and `vpbroadcastq` from a general register
have no witness. Nor do they have XORPS, AESENC, AESENCLAST, legacy MOVQ,
PSUB*, PMULUDQ, VPERMQ, VPBLENDD, VSHUFI32X4, VPTERNLOGQ, VPSRAQ or the
EVEX-only VPXORD/VPXORQ, VPANDQ and VPORQ. The translator rejects these forms.
Their executable models remain in the VG and RindIsa source trees.
`admin/prove vg` exercises emitted forms on hardware or Intel SDE with
random inputs and [directed cases](../../verified-garbage/Cosim/X86_64.lean)
spanning integer boundaries, flag combinations, vector lane patterns and
zero, single-bit and full masks. These tests do not change any proof mark.
