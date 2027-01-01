# [L] Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken

## Goal

Adopt [`AeneasVerif/kraken`](https://github.com/AeneasVerif/kraken) (the MIT-licensed Lean 4 x64 and AArch64 assembly semantics framework maintained by the Lean FRO, Google, and INRIA, validated against Intel SDE and Intel's machine-readable SDM) as Rind's audited x86_64 Lean ISA foundation, prove in Lean that VG and `RindIsa`'s x86_64 instructions refine Kraken's semantics (using upstream `s2n-bignum`'s `x86.ml` only for concrete-byte encoding checks or instructions Kraken lacks), and quarantine any remaining ungrounded AVX-512, IFMA, and VAES extensions with layered validation.

## Plan

Decided 2026-12-16 (maintainer, `/quest-plan`): ✅ adopt `AeneasVerif/kraken` as Rind's x86_64 Lean ISA foundation (instead of rolling our own x86_64 ISA repo or manually transliterating all of `s2n-bignum`'s `x86.ml`), gate x86_64 `hol-light-to-lean` porting on grounding against it, keep AArch64-on-Sail (`ArmPilot`) moving, and run the Level 2 HOL-Light-to-Lean kernel replay spike in parallel (rejected: building a standalone Rind x86_64 ISA repo; porting x86_64 HOL Light proofs onto ungrounded VG models; dropping x86_64 HOL Light porting indefinitely).

Decided 2026-12-16 ([maintainer](https://github.com/kixel-ai/rind/pull/2171#issuecomment-7787736907)) — ✅ prove functional correctness independently and quarantine a separate leakage observer (rejected waiting for an external model before implementing it).

- Use the translated Kraken AST and execution effects. Observe branches, data accesses and timing-sensitive operands, including the prefetch address and the pre-execution POPCNT source. Reject unsupported forms, including masks and VPCOMPRESSW until their operands can be observed.
- Prove equal public inputs and existing traces imply equal observations for every Kraken choice. Keep leakage at `?` until the observer has an audited foundation. Functional coverage can advance independently only with the complete routine, specification, emitted bytes and wrapper grounded. Keep the Kraken pin, hardware and SDE checks and HOL Light migration gate.

Decided 2026-12-16 ([maintainer](https://github.com/kixel-ai/rind/pull/2171#issuecomment-7791764983)) — ✅ rewrite x86_64 `from_message_bits` so it calls no external `memset` (rejected: keeping the GOT call under an explicit callee-contract premise). The fill is now inline stores, within the 3% budget.

Decided 2026-12-16 ([maintainer](https://github.com/kixel-ai/rind/pull/2171#issuecomment-7791872001)) — ✅ the observer reveals each RET's popped target, and the proof layer discharges return-target agreement generically from a balanced call stack and `Kraken.WellFormedLayout` (rejected: a per-binding return-PC premise).

Decided 2026-12-16 ([maintainer](https://github.com/kixel-ai/rind/pull/2171#issuecomment-7791764983)) — ✅ land the independently checked [first slice](https://github.com/kixel-ai/rind/pull/2171) and keep this quest open (rejected: holding the branch until every remaining obligation is met). No proof mark or HOL Light migration gate changes until the remaining obligations are met.

**Landed in the first slice**

- The Kraken pin matches Aeneas on Lean 4.36. `Rind.X86_64.Ground.translate` returns a Kraken AST and successful-step witness for supported register, immediate and memory forms. On Linux x86_64, `admin/prove lean Rind.X86_64.Kraken` compares their encodings with that AST.
- The [audit boundary](/proofs/Foundations/Isa/README.md) covers mapped memory, defined flags, stack operations, control transfers, RIP-relative symbols and the two inline comparisons. The separate observer transports equal source traces along bound paths and stays unaudited.

**Landed in the [second slice](https://github.com/kixel-ai/rind/pull/2193)**

- `Rind.X86_64.Ground` splits Kraken's whole-register packed, byte-shuffle and ternary-logic results at 128-bit lane boundaries. With it, the translator also covers VEX.256 VPADDD and VPSHUFB, VEX VMOVQ from a GPR, EVEX VPTERNLOGD at all three widths, and unmasked EVEX.512 VPADDD, VPSHUFB and VMOVDQU32 loads and stores. Kraken now covers 791,984 of the 968,618 corpus instructions, up from 779,914.

**Landed in the [third slice](https://github.com/kixel-ai/rind/pull/2231)**

- `Rind.X86_64.Ground` relates all 32 EVEX vector registers to Kraken's `ymm` registers, including the high sixteen registers and their zeroed upper halves. It proves unmasked EVEX.256 `VMOVDQA64` register copies against Kraken's aligned `vmovdqa` semantics. That slice left memory-source and masked forms ungrounded.
- The encoding corpus now adds all 32 × 32 source/destination pairs, including the `xmm16`–`xmm31` EVEX forms, and checks their emitted bytes and parsed Kraken ASTs. The check covers about 50,921 encodings after removing duplicate pairs.

**Landed in the [fourth slice](https://github.com/kixel-ai/rind/pull/2244)**

- `Rind.X86_64.Ground` now refines unmasked EVEX.256 `VMOVDQU64` loads and stores for the low sixteen vector registers. The proofs reuse the VEX.256 memory transfer witnesses. At that stage the translator rejected high-register EVEX memory forms.
- The corpus now covers 794,024 program instructions across 16,962 distinct encodings, with 174,759 instructions still unproved. The encoding check validates 52,077 rows against objdump and Kraken's parser.

**Landed in the [fifth slice](https://github.com/kixel-ai/rind/pull/2247)**

- `EvMove` now refines unmasked EVEX.256 `VMOVDQU64` loads and stores for all 32 vector registers directly through `Related.readVy` and `Related.setVy`, with no new axioms. The encoding corpus moves these forms out of the old low-register loop, covers all 32 registers across the base, displacement and scale addressing matrix, and checks 65,240 rows against objdump and Kraken's parser.
- The measured corpus covers 795,874 program instructions across 17,261 distinct encodings, with 172,909 instructions still unproved.

**Slice 6**

- `EvMove` now refines unmasked EVEX.512 `VMOVDQU64` loads and stores for all 32 vector registers. `Related.readVz`, `Related.setVz` and `Related.setVzWhole` relate Kraken's complete 512-bit register to VG's four lanes without adding axioms.
- The encoding matrix includes EVEX.512 loads and stores for every vector register across base, displacement and indexed addressing. Kraken's AT&T parser agrees with the witnesses on all 78,409 rows, including `vmovdqu64` on `%zmm0`–`%zmm31`. After [retiring the RSAZ gathers](https://github.com/kixel-ai/rind/pull/2266), the corpus covers 795,767 program instructions across 17,182 distinct encodings, with 172,851 instructions unproved.

**Slice 7**

- `AlignedExtension` now refines operand-addressed aligned legacy `MOVDQA` and VEX.128/VEX.256 `VMOVDQA` memory loads and stores against Kraken's aligned access effects. `Witness.step` and the leakage observer cover the new witness without adding axioms. The encoding matrix checks these six forms across base, displacement and indexed addressing.
- An unaligned access makes the VG step fail, so the refinement covers only aligned executions, and Kraken's alignment-fault path is never related.
- Slice 7 covered 798,131 of 968,727 instructions through 18,010 distinct encodings, left 170,596 unproved and checked 80,485 x86_64 rows.

**Slice 8**

- Legacy `.xload .movdqa` now shares the `.movdqaLoad` proof for base, displacement and indexed operands. For RIP-relative `.sym` loads, `translateLoad` proves legacy MOVDQA and VEX.128/VEX.256 VMOVDQA path steps and their observed reads under the `Linked` premise. No axioms were added.
- The corpus covers 798,543 of 969,440 instructions through 18,156 distinct encodings, leaving 170,897 unproved. The covered count includes 165 symbol loads whose linked disp32 each routine must establish. The encoding check compares 80,887 rows with objdump and Kraken's parser, including all 48 symbol-load forms with the encoder's zero displacement.

**Slice 9**

- Unmasked EVEX.512 VINSERTI64X4 now has Kraken step proofs for both YMM and memory sources on all 32 registers. `quad_insert` relates the selected 256-bit half to VG's two 128-bit lanes for every immediate. The observer tracks the 32-byte read's address. No axioms were added.
- The corpus gains 239 instructions across 41 distinct encodings, covering 798,782 of 969,440 instructions through 18,197 encodings and leaving 170,658 unproved. The encoding check covers 81,456 rows, including 528 new cases for all immediate bytes, destinations aliasing either source and base, displacement and indexed memory operands.

**Slice 10**

- Kraken now covers VMOVQ from a general-purpose or XMM register to any XMM register. Both proofs show that bits 64–511 are cleared, including on a self-copy. The unmasked EVEX.512 VMOVDQA64 proof covers all 32 registers and specializes to VG's low-register `ZOp` form. These register moves produce no observer events. No axioms were added.
- Coverage grew by 1,460 instructions and 70 distinct encodings to 800,242 of 969,440 instructions through 18,267 encodings, leaving 169,198 unproved. The encoding check covers 84,342 rows, including 2,816 new operand cases for every register pair across the four VG forms.

**Slice 11**

- `Rind.X86_64.Ground` now refines RindIsa's VEX.128 `VMOVD` stores for all sixteen XMM source registers against Kraken's `vmovOut` memory write. The functional and leakage witnesses add no axioms, and the observer recognizes the non-observing store form.
- The encoding matrix covers base, displacement and indexed operands for every XMM source. Coverage grew by 40 instructions and 40 distinct encodings to 800,282 of 969,440 instructions through 18,307 encodings, leaving 169,158 unproved. The encoding check covers 87,710 rows.

**Slice 12**

- `translateTable` gives Kraken path steps for VG's scalar ALU, MOVDQU, VMOVDQU and VMOVDQU32 table reads when the selected words are readable in the memory image. Equal offsets and a shared public table base give equal observed addresses. VEX.128 and VEX.256 VPSRLD now have register witnesses for every immediate. No axioms were added.
- Coverage grew by 5,740 instructions to 806,022 of 969,440 through 18,770 distinct encodings, leaving 163,418 unproved. This includes 5,342 reads conditional on the table image. The encoding check covers 89,965 rows.

**Slice 13**

- `PackedRead` refines memory-source PADDD and PSHUFB and their VEX.128 and VEX.256 forms for base/displacement/indexed operands and the `.sym`/`vbinSym` RIP-relative forms. Static `.rip` forms remain ungrounded. The observer records one read. Only the legacy forms require 16-byte alignment. No axioms were added.
- Coverage grew by 560 instructions and 79 distinct encodings to 806,582 of 969,440 through 18,849 encodings. The 472 linked loads and 5,342 table reads still require their respective displacement and image premises. The encoding check covers 91,298 rows.

**Slice 14**

- `TableAt` is now a reusable routine-binding contract for scalar ALU, MOVDQU, VMOVDQU and VMOVDQU32 table reads. It requires the concrete image only at aligned offsets whose selected words fit, and each successful VG step derives its `tableImage` premise from the corresponding range check. `TableRead` carries the table words and contract through the leakage proof without adding axioms.
- Static RIP-relative legacy MOVDQA, VEX.128 and VEX.256 VMOVDQU, and EVEX.256 VMOVDQA64 loads now have Kraken refinements for every corpus destination. The encoding check covers the zero-displacement AST and parser forms.
- The corpus covers 806,586 of 969,440 instructions through 18,850 encodings, leaving 162,854 unproved. The encoding check validates 91,347 objdump and Kraken parser rows, with 476 covered loads in the linked-premise tally. No axioms were added.

**Slice 15**

- Kraken is pinned to `2d43729d743c5c28a1f66ccb71de275c95ddcc2e`. The legacy SSE packed refinement now includes PXOR, PAND, PANDN, POR, PADDW, PADDQ and the W16/W32/W64 PUNPCK low/high forms, with bit-indexed Lean proofs for the packed arithmetic and unpack semantics. The translator exposes these register forms and the encoding matrix adds 3,072 rows for the new legacy register cases.
- The completed post-merge encoding run covers 817,609 of 970,112 program instructions through 19,242 distinct encodings, leaving 152,503 unproved. It validates 94,811 objdump/parser rows, including the new legacy forms. No new axioms were introduced.

**Slice 16**

- The encoding matrix now includes the existing VG `.vmovqLoad` memory witness across all sixteen base registers and nine displacement forms. Before this slice it covered 817,609 of 970,112 program instructions through 19,242 distinct encodings and checked 94,811 parser rows. The VMOVQ matrix grew the check to 94,955 parser rows. After adding the RindIsa `.vload .vmovq` witness, it covers 817,826 instructions through 19,263 encodings and checks 94,976 rows, leaving 152,286 unproved.
- `SHRD` and `NEG` now have Kraken refinements, including their flag-correspondence lemmas, with no new axioms. The `.vload .vmovq` proof clears the upper vector lanes and records its memory access through the leakage observer.
- Static `.rip` VEX packed sources were inspected against pinned Kraken. Their semantics are available in RindIsa, but this slice does not add a linked static-image witness to the translator. They remain explicitly outside translation rather than being admitted without a layout/image contract.

**Slice 18**

- One `Packed` witness family replaces Slice 15's per-instruction legacy proofs. `Rind.X86_64.Ground` now refines the unmasked register forms of legacy SSE and VEX.128/VEX.256 PADDD, PADDQ, PADDW, PXOR, POR, PAND, PANDN, PSHUFB, PUNPCK{L,H}{WD,DQ,QDQ} and PSLL/PSRL{W,D,Q} by an immediate. It also covers EVEX VPRORQ at all three widths, EVEX.512 VPADD{D,Q,W}, VPSHUFB, VPUNPCK{L,H}{DQ,QDQ} and VPSLLQ/VPSRLQ on `zmm0`–`zmm15`, and VPADDQ, VPSHUFB, VPSLLQ, VPSRLQ and VPRORQ on all 32 registers at 256 and 512 bits. Commutative VEX witnesses follow the encoder's source swap. Every translator family (`XOp`, `VOp`, `ZOp`, `EOp`, `E5Op`) has an exhaustive coverage characterization. No axioms were added.
- The corpus covers 874,505 of 971,071 instructions through 22,411 encodings, leaving 96,566 unproved. The encoding check validates 133,036 objdump and Kraken parser rows. That includes every register pair (or register, for a legacy shift) for each new form, both sides of each VEX swap, and all 256 immediates for each shift and rotate.

**Slice 19**

- `PackedRead` now refines VEX.128 and VEX.256 VPADDQ memory-source forms for base, displacement, indexed and RIP-relative operands. The 128-bit proof reuses the packed qword correspondence, while the 256-bit proof splits Kraken's packed result into VG's two lanes. No axioms or unsupported forms were added.
- The exhaustive operand matrix adds both VPADDQ widths for the non-symbol memory forms. Against a clean `origin/main` baseline of 883,974 covered and 97,643 unproved instructions (981,617 total) through 23,022 encodings, Slice 19 covers 885,081 and leaves 96,536 unproved through 23,102 encodings. The encoding check grows from 133,647 to 134,143 objdump and Kraken parser rows. Both runs report 479 covered loads requiring linked displacements and 5,342 table-image reads.

**Slice 20**

- `PackedRead` now refines VEX.128 and VEX.256 memory-source `VPADDW` and `VPXOR` forms for base, displacement, indexed and RIP-relative operands. The proofs reuse Kraken's packed lane semantics and record one memory read without adding axioms.
- The exhaustive operand matrix adds both widths for both operations. Against Slice 19's 885,081 covered and 96,536 unproved instructions through 23,102 encodings, Slice 20 covers 885,888 and leaves 95,729 unproved through 23,295 encodings. The encoding check grows from 134,143 to 135,168 objdump and Kraken parser rows. The linked displacement and table-image tallies remain 479 and 5,342.

**Slice 21**

- `PackedRead` now refines legacy SSE memory-source `PADDW`, `PXOR`, `POR` and `PAND`, and VEX.128/VEX.256 memory-source `VPOR`, `VPAND` and `VPANDN`. Base, displacement, indexed and RIP-relative `.sym`/`vbinSym` forms share the existing read transfer and observer proofs. No axioms, `sorry`, or `native_decide` were added. `VPERM2I128` is parser-supported by the pinned Kraken revision, but remains outside this slice because its general immediate proof needs a separate lane-permutation lemma.
- Against the clean `origin/main` baseline measured for this slice, 887,648 instructions were covered through 23,307 encodings with 135,180 checked rows. This baseline includes corpus changes merged after Slice 20's recorded 885,888-instruction run. Slice 21 covers 888,931 instructions through 23,615 encodings and checks 137,578 rows. The linked-load tally is 553, with 5,342 table-image reads. The remaining work below is unchanged.

**Slice 22**

- `translate` now covers `VPERM2I128` between registers for every immediate (`permute2_join`), INC, DEC, ROL, SAR, SHLD, SHRD of a 32-bit register with itself, 32-bit LEA, VEX VMOVQ to a general-purpose register, MUL and IMUL of a memory quadword and legacy PANDN from memory. `translateLoad` covers RIP-relative LEA and MOV, whose step also needs the linked displacement. One `ZBin` proof family replaces the separate `zmm0`–`zmm15` and `zmm0`–`zmm31` families, and also covers RindIsa's `ZVOp` register forms, VPTERNLOGD among them, and VPADDD's `zbinH` form. No axioms were added.
- Coverage grew by 1,700 instructions to 890,635 of 983,847 through 23,917 encodings, leaving 93,212 unproved. Of the covered instructions, 668 have a RIP-relative operand that needs a linked displacement, up from 553. The encoding check grows from 137,578 to 163,480 objdump and Kraken parser rows.

**Slice 23**

- `Linkage` is one contract on a routine's entry state for its symbols, its tables and static reads (as VG's `Abi.withConsts` states them) and the stack it may claim. `Exec.keeps` carries it over every step, call and return, so `Block` takes any translated instruction and a symbol or static operand needs only its displacement in the linked text. `Linkage.expose` maps a table's offset to its address in `Shape`. No axioms were added.
- The step proofs now also cover shifts by CL, PUSH, POP and RSP moves, 32-bit IMUL, NOT and OR of memory, byte CMP and SUB, immediate stores, VMOVQ stores, forced-disp32 MULX and VMOVDQU, shifts by zero, VEX packed reads of a static, and VG's symbol LEA. VG emits that LEA as text, so the encoding check assembles the text with GNU `as`.
- The observer reveals the count of a shift by CL, which VG's trace omits. `Bound.constantTime` therefore asks for a proof over `observed`, RindIsa with that count in its trace. `ConstantTime.observed` gives it for code with no such shift.
- Coverage grew by 784 instructions to 891,432 of 983,864 through 24,002 encodings, leaving 92,432 unproved. Of the covered instructions, 386 are symbol LEAs the assembler encodes and 1,063 have a RIP-relative operand that needs a linked displacement, up from 668. The encoding check grows from 170,142 to 174,023 objdump and Kraken parser rows.

**Slice 24**

- Eleven whole routines of 4,379 instructions are bound to their linked text: `ct_compare_16`, `ct_compare_bytes`, `zero_bytes_sse2`, `zero_bytes_avx2`, `bn_mul_mont_nohw`, `rsaz_1024_norm2red_avx2`, `rsaz_1024_red2norm_avx2`, `sha256_block_data_order_nohw`, `sha512_block_data_order_nohw`, the eight-way SHA-256 block and the four-way Keccak permutation. Before, a proof of its own bound each of the two comparisons (11 instructions) at one layout, and `Rind.Drop` bound the two wipes (47 instructions), returns included. `Rind/Drop/X86_64Zero.lean` now places the wipes with `Places` too. No axioms were added.
- `Text.runs` checks a whole text against its source in one kernel evaluation, with the branches, fixed jumps, padding and shared loop headers the layout adds, and holds at every address a linker may choose. So a new routine is one line in `routines` and two short theorems from the ones it has. `Grounded` is functional correctness over Kraken, with a machine that meets the premises, which establishes `Linkage.Holds` and `Calm` (`Settled` for a whole routine) at entry. `Oblivious` is constant time, and it alone rests on the unaudited observer.
- The encoding check now links the bytes `admin/prove bytes` compares with rind's objects with GNU `ld` and requires each address, size, branch target and operand Kraken reads back to be the one the proof runs.
- Coverage by form is unchanged at 891,432 of 983,864 instructions through 24,002 encodings, and so are the check's 174,023 parser rows. Kraken has every form of 22 of the 92 x86_64 functions and blocks in `proven` and `provenBlocks`.

**Slice 25**

- Twelve more whole routines are bound to their linked text, so all 23 whose every form Kraken has are, 4,819 instructions: ten VPAES routines (`vpaes_preheat`, `vpaes_schedule_transform`, `vpaes_schedule_mangle`, `vpaes_encrypt_core`, `vpaes_encrypt_core_2x`, `vpaes_decrypt_core`, `vpaes_encrypt`, `vpaes_decrypt`, `vpaes_ctr32_encrypt_blocks`, `vpaes_cbc_encrypt`) and the four- and eight-way SHA3 digest transposes. Each has a `Grounded` and an `Oblivious` proof. No axioms were added. The VPAES specifications already rested on seven `bv_decide` certificates, which their bindings inherit.
- `Text.runs` now follows calls. A `Site` is any well-formed Kraken program that holds the routine's text and, at the address its name links to, each callee's text and return, so a callee is run where the linker put it rather than inlined. `Places.follows` replaces the `Calm` premise of a bound routine: it finds the one stream of VG's unknowns that serves a caller and its callees, given a proof for every stream and a contract that mentions none (`Blind`).
- The constant-time theorems of the four VPAES entries assumed the schedule's round count misses the stack slot and the buffers (`ReadOnly`), which nothing derived. It now follows from the functional precondition of an entry whose caller lends it no stack.
- The encoding check links the calls too, with the callees at their own symbols, and compares every callee's text and return at the address `ld` gave it. It fails when a call's addend is off by one, when a call goes to another core, when a callee is unbound, has a changed byte or lacks its return, and when a table operand is off by a row.
- Coverage by form is unchanged at 891,992 of 984,713 instructions through 24,341 encodings, and so are the check's 174,362 parser rows.

**Slice 26**

- aws-lc's integer SHA-1 blocks (`sha1_block_data_order_nohw`) are bound, for which RindIsa gained a 32-bit ROL and its step proof. So are all 24 routines whose every form Kraken has, 6,015 instructions of the 99 functions and blocks in `proven` and `provenBlocks`. No axioms were added to the binding.
- `Kraken/Returns.lean` takes a bound routine through its own `ret`, by the condition a callee's meets (`Whole`). `Called` is an entry state whose stack holds the caller's address where the routine may not write, and from it every Kraken run reaches that address with `rsp` above it. `Returns` extends `Grounded` with that and `ObliviousCall` is its constant time. Both cover a routine that makes calls. SHA-1 is the first to use them.
- The encoding check requires each return's exact bytes, a routine's own and a callee's. It fails when either is missing, far, or a byte late.
- Coverage by form is 893,188 of 985,910 instructions through 24,589 encodings, and the check compares 175,075 parser rows.

**Slice 27**

- All 18 bound routines that are functions now go from their entry through their own `ret` to the caller's next instruction, with `Returns` for functional correctness and `ObliviousCall` for constant time. `returns` gives a routine its `Returns` from the proofs it already had. 14 needed nothing more for `rsp`, because `Exec.balanced` shows that calls and returns leave it alone in code whose other instructions do not move it. The other four give it back by contract. No axioms were added.
- The other six bound routines are `asm!` blocks in a Rust function: both comparisons, the four-way Keccak permutation, both transposes and the eight-way SHA-256 block. They have no return, and the compiler's code goes on after them, so their proofs rightly end with the block. `routines_registered` checks that split against the lists the object checks read.
- Two contracts, `bn_mul_mont_nohw`'s and the one aws-lc's scalar, SSSE3 and AVX SHA-2 blocks share, held only where the routine may write its caller's return address, which `Called` rules out. Each now holds however much of the stack from there up the caller lends, including none. Their `*Binding.lean` files assume less of the wrapper to match, and every generated wrapper statement is unchanged.
- `ObliviousCall` extends `Oblivious` as `Returns` does `Grounded`. It says two calls that agree on the public inputs give the same trace, but for the stack address each return reads, so no public relation has to name `rsp`.
- Coverage by form is unchanged at 893,188 of 985,910 instructions through 24,589 encodings, and so are the check's 175,075 parser rows.

**Design: a call names only Rust, the release's bytes and Kraken**

Each `sysv_x86_64_call` axiom over `Rind.X86_64.SysV` runs a RindIsa program on VG's `Exec`, so the routines bound behind one help no published theorem. The new rule replaces that, for scalar SHA-512 first.

- **Trusted statement** (`Rind.X86_64.Kraken.Call`, unsigned, so a named blocker, with the axiom in `Rind.X86_64.Abi.Sha512` as for every family). `Linked c → Sound c`, where a call `c` is the Rust computation, the release's lines of code and a `CallDesc`. `Sound` gives Rust any postcondition that Kraken's `Eventually (step1 _)` reaches at the return address, with the frame kept, for every program, layout and entry state that holds the code as described. It quantifies over all runs, since Kraken leaves undefined flags open. `Rind.Abi.Sound`'s `∃ run` would not.
- **The release's code as data.** Each line is an instruction's bytes beside the Kraken instruction they are, as AT&T text that Kraken's own parser reads while Lean elaborates it. Each `static` is its bytes. Jumps, calls and statics go through labels, as in any Kraken program. The layout gives each instruction the size of its bytes. No RindIsa term appears.
- **What stays outside the kernel.** Kraken starts at the assembly AST and has no decoder, so that these bytes are those instructions is GNU objdump's word. `admin/kraken-objects` writes the file from rind's release build and names what its relocations reach, and `admin/prove lean` on Linux x86_64 writes it again and fails on any difference. Trusted besides: that script, Kraken's parser and semantics, and the `CallDesc` generator.
- **Entry.** `CallDesc` names Kraken's registers and, for a `static`, its label, so `Operands.Passed` states the constants as it does shared buffers. The rest: all memory lent to the call is mapped and ends below `2^64`, which Rust promises of every allocation, the return address is on top of the stack apart from what the call may write, and `df` is clear.
- **Exit.** `pc` at the return address, `rsp` 8 above, every register outside the clobbers and all mapped memory outside the call's own unchanged, `df` clear. Kraken has neither MXCSR nor opmask registers, so the rule takes only instructions on a list of integer ones, and any other, a later Kraken's included, is refused.
- **Kernel-checked side.** One theorem turns `Returns`, a kernel-evaluated match of the lines with the routine's linked text, and two short steps of the wrapper (entry implies `Pre`, `Post` implies the result) into the rule's premise. One more shows every call possible, with a program that holds its code, and `#check_spec_boundary` requires it.
- **Slices.** A call no memory can hold would let the rule prove `False`, so a slice in a `CallDesc` is under `2^63` bytes, but Aeneas's slices reach `usize::MAX`. Each theorem that passes one takes that bound, which Rust keeps of every slice (rejected: a loop in the Rust that splits longer slices, whose second pass could never run or be tested).

**Slice 28**

- aws-lc's scalar SHA-512 blocks (`sha512_block_data_order_nohw`) are the first call stated this way, end to end. `sysv_x86_64_call.sha512` replaces the generated axiom over RindIsa. `Sha512Bridge.lean` proves the wrapper's contract from the routine's existing `Returns` in about 130 lines, half of them on the round constants and big-endian words.
- The seven theorems it blocked, x86_64's five Ed25519 ones and `sha512_family_{context,digest}`, and eight P-384 and P-521 ones no longer reach `RindIsa.X86_64.Sha2`, `Rind.X86_64.Sha2{Block,Group,Scalar}` or the generated statement. Of rind's own, the seven now rest on `Kraken.Call`, `Release.Sha512Nohw`, one call in `Generated.Sha512Linked`, the axiom in `Rind.X86_64.Abi.Sha512`, and `Rind.CallDesc` and `Rind.MemoryBytes` with VG's `Mem`, `Region` and `Addr`, which block them until signed or, for VG's, replaced. s2n-bignum's generated AVX2 statement still does too.
- The axiom's closure is over the 150 lines that `minimal-abi-axiom` allows, nearly all of it the release's code, so [the maintainer kept the release data as a named blocker](https://github.com/kixel-ai/rind/pull/2682#issuecomment-8112282639). Signing policy is a separate decision.
- Kraken's own modules count as audited at the pinned commit and no other ([maintainer](https://github.com/kixel-ai/rind/pull/2682#issuecomment-8035697876)): `PINNED_UPSTREAM` in `admin/lean_foundations.py` refuses any other in `proofs/lake-manifest.json`, so moving the pin needs a new approval.
- The linked texts name labels, not computed displacements, so each is one closed program at every address, which `binds` matches with the release's code.
- Each message or chunk those theorems hash on x86_64 is under 2^63 bytes. Every theorem over `maxInput` already said so.

**Scalar SHA-256**

- aws-lc's scalar SHA-256 blocks (`sha256_block_data_order_nohw`) moved the same way, with the x86_64 constant tables. `allowed` needed no new instruction. `Sha256NohwBridge.lean` proves the contract, and the block-level lemmas for SHA-256 now take the slice's `2^63` bound.
- The RSAZ converters stay on `Rind.X86_64.SysV`: both use AVX2, which `allowed` does not list, and Kraken has no MXCSR for the frame to keep.

**Scalar SHA-1 and Montgomery product**

- aws-lc's scalar SHA-1 blocks (`sha1_block_data_order_nohw`) and Montgomery product (`bn_mul_mont_nohw`) moved the same way, with the bridges `Sha1Bridge.lean` and `MontNohwBridge.lean`. `sysv_x86_64_call.sha1` changed machine. The product left `MontLinked`, whose other six routines stay on RindIsa, for its own family, `sysv_x86_64_call.montnohw`, since a closed relation has one call type.
- `allowed` gained `rol` for SHA-1 and `adc`, `sbb`, `neg`, `dec`, `mul`, the two- and three-operand `imul` and `or` for the product. Each writes only general registers, flags and memory, and Kraken already had a step proof for each.
- `montNohw.Pre` no longer keeps the inputs off the return address, only off the routine's frame. The trusted `Entry` separates that address from what the call may write, not from shared inputs, and the routine only reads those. The output still has to miss it.

**Slice 29**

- The 16-byte comparison (`ct_compare_16`), the only bound `asm!` block, now reaches Rust through Kraken. `Rind.X86_64.Kraken.Call` gains `Block` and `Block.Sound` for a block that takes and gives registers alone. Its entry fixes only the argument registers. Its frame ends at the address after the last line and keeps every register the block does not list, `rsp` and the vectors included, and all mapped memory. The code may write nothing, and cannot read either, because the entry state may map no memory (rejected: a `CallDesc` with an optional return address, which would leave every call's trusted statement with cases for a block).
- `sysv_x86_64_call.compare` changed machine, so the count of axioms is unchanged. `Block.sound` proves the rule's premise from the block's existing `Grounded`, and `Block.possible` that the block can run. `CallDesc.usize` had no other user and is gone from the trusted `Rind.X86_64.SysV`.
- Coverage is the same before and after, since the slice adds no step proof: 735,606 of 807,434 program instructions (23,040 encodings, 71,828 unproved), 173,525 encodings checked against Kraken's parser, 204 symbol addresses, 877 RIP-relative operands and 4,594 table-image reads. The link check still finds 19 bound routines of 4,754 instructions with the 10 functions their sites hold: 42 branches, 10 calls, 28 returns and 54 RIP-relative operands. The release's listings grow from 4 routines to 5, by three instructions.
- `RindIsa.X86_64.Compare` blocked 18 x86_64 theorems and blocks none now. `Rind.X86_64.Release.Compare` takes its place in all 18, and `Rind.X86_64.Kraken.Call` is new to 16, since RSA and SHA-2 verification already rested on it. No mark changes.

**Slice 30**

- ENDBR64 has a step proof (`endbr64`), against Kraken's four-byte NOP, since Kraken has no ENDBR64. Upstream `s2n-bignum`'s `decode.ml` reads `F3 0F 1E FA` as ENDBR64, and its `x86.ml` leaves the state as it was, as for a NOP. The encoding check pins those bytes and gives Kraken's parser `nop 4` only where objdump prints `endbr64`. The link check refuses a padding NOP in its place and ENDBR64 in the place of padding. No axioms were added.
- s2n-bignum's four P-256 and P-384 mixed additions (`p256_montjmixadd`, `p384_montjmixadd` and their `_alt`s, 10,545 instructions) are bound, each with a `Grounded` and an `Oblivious` proof. They are `asm!` blocks, so both end with the block. The contracts are the ones Rind already had: safety, the frame, and that the output's z is what the core computes from those inputs.
- `sha3_keccak_f1600` (429 instructions) now has a step proof for every form but is not bound. `Grounded` needs a functional proof over RindIsa, and Lean has only its constant time (`sha3_keccak_f1600_ct`). The functional one is upstream's, in HOL Light.
- Against the same `main`, coverage grew by 23 instructions and one encoding, from 711,279 to 711,302 of 781,636 through 22,749 encodings, leaving 70,334 unproved. The encoding check grew from 173,233 to 173,234 parser rows. The 204 symbol addresses, 877 RIP-relative operands and 4,594 table-image reads are unchanged. The link check grew from 19 bound routines of 4,754 instructions to 23 of 15,299, with the same 10 functions, 42 branches, 10 calls, 28 returns and 54 RIP-relative operands.

**Slice 31**

- s2n-bignum's four P-256 and P-384 mixed additions, 10,545 of the 15,299 bound instructions, now reach Rust through Kraken. `Rind.X86_64.Kraken.Call` gains `MemoryBlock` and `MemoryBlock.Sound` for an `asm!` block that takes buffers and uses the stack: a `Call`'s arguments, buffers and stack, with a `Block`'s registers and exit. Its code may write only the mutable buffers and the listed bytes below `rsp`. `allowed` gains CMOVcc, POP, ADCX, ADOX, MULX and NOT (rejected: a `Block` with optional memory, whose `usize` result and "reads nothing" rule would then carry cases for the other kind).
- `sysv_x86_64_call.mixadd` changed machine, so the count of axioms is unchanged. `MemoryBlock.sound` proves the rule's premise from each block's existing `Grounded`, and `MemoryBlock.possible` that every such block can run. `#check_spec_boundary` holds the new rule to a witness and a timing theorem for each call, as it does the others.
- The release's listings grow from 5 routines to 9. `admin/kraken-objects` writes ENDBR64 as the NOP of its length, on slice 30's grounds.
- The 17 published theorems that listed `RindIsa.X86_64.MixAdd`, `MixAddP256` and `MixAddP384` as blockers (16 P-256 and P-384 ones and `HpkeHacl.sender_x25519`) no longer do. They list the four `Rind.X86_64.Release` listings instead, and seven P-384 ones also gain `Rind.X86_64.Kraken.Call`. No mark changes, since each still has other blockers.
- Coverage is the same before and after, since the slice adds no step proof: 711,981 of 782,586 program instructions through 22,853 encodings, leaving 70,605 unproved, with 173,338 parser rows, 204 symbol addresses, 877 RIP-relative operands and 4,594 table-image reads. The link check still binds 23 routines of 15,299 instructions, with the same 10 functions, 42 branches, 10 calls, 28 returns and 54 RIP-relative operands. `just prove lean --changed` runs neither check for a change to the calling rule alone, so `just prove lean Rind.X86_64.Kraken` measured both.

**Remains**

- Kraken has every form of 24 of the 90 routines `proven` and `provenBlocks` held at `7f9e4dd7d`, and all but `sha3_keccak_f1600` are bound. #2946 has since added 15 AES-NI blocks, and Kraken has no AES instruction. The Keccak permutation needs a functional proof in Lean, whose contract also has to give the constant-time proof's `KeccakStack`. Of the rest, one missing instruction each blocks `vpaes_schedule_192_smear` (MOVHLPS) and `rsaz_1024_scatter5_avx2` (VPERMD). PSLLDQ blocks `vpaes_schedule_low_round` and `vpaes_schedule_round`, and the legacy MOVQ `bn_post4x_internal`, `bn_mul4x_mont`, `bn_sqr8x_internal` and `bn_sqrx8x_internal`. Kraken's `main` has none of these as of 2026-12-23, so ground them against upstream `s2n-bignum`'s `x86.ml` where it has them, or move the pin once Kraken does. Each new routine with a shift by CL needs a constant-time proof over `observed`. Of VG's own 44 routines Kraken covers `vg_chacha20_init` and `vg_mlkem768_check_ek`, whose proofs run over VG's model and first need carrying to RindIsa.
- Move the other bound routines' callers to `Rind.X86_64.Kraken.Call`, as slice 28 did SHA-512's. Each adds a `Release` module, a row in `admin/kraken-objects`, a bridge from its `Returns` and, where new, its instructions to `allowed`. The two RSAZ converters are scalar code despite their names and need only SHRD in `allowed`, but `sysv_x86_64_call.rsamont` covers them with four routines that stay on RindIsa. So they need a relation of their own, and no published theorem lists them as a blocker. VPAES makes calls and loads aligned statics, which `kraken.possible` does not cover. Every bound `asm!` block has moved, and one that changes vector registers would need `MemoryBlock` to allow that.
- Of the forms Kraken models, only VG's encodings padded with an address-size prefix (11 instructions) lack a step proof: Kraken's parser takes that prefix only on string operations, so they need parser support upstream or a check that strips it. Legacy MOVD, VMOVHPD, BT, STC and CMC are missing from Kraken. VG's own frames (`push`, `pop`, `alloc` and `free`, 312 instructions) do not run in RindIsa, so they need steps against VG's model.
- Most of the unproved corpus instructions use instructions Kraken lacks even on `main`. These include XORPS, legacy MOVQ, PSUB*, PMULUDQ, VPERMQ, VPBLENDD, VSHUFI32X4, VPTERNLOGQ, VPSRAQ, the EVEX-only VPXORD/VPXORQ, VPANDQ and VPORQ, and the IFMA, VAES and VPCLMULQDQ forms. Ground them against upstream `s2n-bignum`'s `x86.ml` or track support in Kraken. The pin, AeneasVerif/kraken@2d43729d7, is the last `main` revision before Kraken's Lean 4.37 toolchain, so taking later Kraken support also needs the Aeneas pin on 4.37. Quarantine the remaining AVX-512, IFMA, VAES, VPCLMULQDQ and opmask delta under `proofs/Foundations/Isa/` with directed hardware and Intel SDE cosimulation. Keep unsupported forms out of the translator.
