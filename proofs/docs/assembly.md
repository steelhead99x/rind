### rind's own proofs on VG's models

New proofs of the assembly rind runs are Lean theorems on VG's models, as
VG's own are, about the bytes rind's build emits. VG's aarch64 model lacks
some of what aws-lc's code uses, so `verified-garbage/RindIsa/AArch64.lean`
extends it, trusted as VG's is: its state is VG's with the frame pointer
`x29`, and its instructions are VG's, with VG's semantics, and LD1 and ST1 of
one to four registers, aws-lc's frame of `x29` and `x30`, and the rest of
what aws-lc's NEON ChaCha20-Poly1305 uses (LD4R, CMP, SUBS, and ADDS of an
immediate, AND of a bit mask, ADC of the zero register, NEG, MOV between
registers, post-index LDP, byte loads and stores, UMOV of a byte, and STP
and LDP of `d` registers through `sp`), and what aws-lc's eight-way
AES-192-GCM kernels use (LDP and STP of `q` registers, LDR of a `d` register,
post-indexed LDR of a `q` register, CMP of two registers, MOVI of zero to
eight or sixteen bytes, EOR of eight bytes, LSRV, ADD with LSR, and MVN,
STP through `sp` and CSEL with `xzr`). For mlkem-native it also models
LD2, 8-byte ST1, MOVI of a byte and SQRDMULH of 32-bit lanes, and accepts
negative offsets for LDP of `q` registers. Its branches are VG's CBZ and CBNZ
and B.cond on the flags, and it lays an `ite` out as a branch to the `then`
code placed after the `else` code and a jump over it, or, with no `then`
code, a branch past the `else` code, and a `loop` as its body and a branch
back. The byte comparison shares the entry and loop-tail zero tests.
Its `cmp; b.eq exit; body; b header` layout requires the same register in
both tests. After the initial test, the emitted exit branch inverts the
modeled continuation decision and the unconditional jump is fixed.
Most routines use a `Code` program like the one in `RindIsa/AArch64/Sha256Hw.lean`.
`RindIsa/Proven.lean` lists each with the Rust path of the naked function
and the statics it reads. [BnMulMont](../verified-garbage/RindIsa/AArch64/BnMulMont.lean)
uses a labeled graph for its three returns and jumps between paths.
`Run` and the encoder use the same blocks and exits. `Proven.lean` exposes
the blocks and branch tests as `Code` pieces for cosimulation.
`admin/prove lean` builds `rind-asm`, which prints
each program's machine code from the model's encoder, its `adrp` and `add`
relocations, and each static's leading bytes, and fails unless rind's Linux
release build emits the same: the function's `.text`, its relocations against
the static's `.rodata`, and the static's bytes. `admin/prove vg` cosimulates
each distinct instruction and branch condition of those programs, including
the unconditional `B` added by layout (`Cosim/Rind.lean`, `--rind`) as it does VG's, comparing `x29` too, but for
the final `ret`, as VG's is not. It runs each address load as the ADRP and
ADD the linker fills and as the NOP and ADR lld may relax them to.
On both targets, `rind-asm` also prints the bytes of each `provenBlocks` entry.
The release check matches the whole relocation-free inline block, excluding
the compiler's prologue, epilogue and return. The cosimulation includes the
block's instructions and branch conditions. On x86_64, `provenParts` lists
proven parts of functions that do not yet lay out whole, by byte offset. The
release check compares each with that range of the function, which must have
no relocations.

`verified-garbage/RindIsa/X86_64.lean` extends VG's x86_64 model the same
way: its state is VG's with `lo`, the lowest address the stack may reach, and
it adds the push, `lea`, `neg`, `dec`, `shrd`, aligned 128-bit load and
store, and `ja` aws-lc's code uses, and the rest of what aws-lc's AVX2
ChaCha20-Poly1305 seal uses (pop, `add` and `sub` of `rsp`, `inc`, `cmov` on
its own conditions, the signed branches and `jbe`, SSE4.1's byte insert and
extract and `pextrq`, legacy SSE instructions with an aligned memory
source, aligned `vmovdqa`, and operands RIP-relative to a static, which
address memory as any other), a stack pointer move that claims the region it
passes over as writable and forgets what a release leaves below it, and the
padding (`.align` and the `jmp` over it), which runs as no instructions. It
lays out `ite` and `loop` as the AArch64 model does. For BoringSSL's AVX2
AES-GCM code it adds `vpshufd` from memory and RIP-relative operands
(`rip`) that read the start of a static, as the words the program names,
leaking offset 0 as VG's table instructions do, among them a `vmovdqu` of
one, and `prefetcht0`, which changes no state and leaks its address; and
for its AVX-512 key
setup `vpternlogd` and `vbroadcasti32x4` of a static, the EVEX forms
`vpxord` of `ymm` registers, `vshufi64x2`, and `vmovdqu8` to memory, and a
32-bit `dec`; for its AVX-512 update kernels EVEX.512 forms of all 32 vector
registers, of a static, and from memory, `vmovdqu8` loads and the opmask
registers `k1`–`k7` its masked `vmovdqu8` loads, stores, and moves read and
`kmovq` writes, a masked access leaking its mask with its address,
`bzhi`, and `vpxord` of `xmm` registers. For mlkem-native it adds `vmovd`,
`vpextrw`, `vpackuswb`, `vpmaddubsw` and `vpblendvb`. For s2n-bignum's ML-KEM
and Keccak it adds `endbr64`, `mov` and `and` into `rsp`, `not`, `xchg`, `rol`,
`vmovsldup`, register `vmovdqu`, loads with `vmovq`, `vpinsrq`, `vpbroadcastq`,
`vpermd` and `vpermq`, and stores with `vmovq` and `vmovhpd`. P-256 mixed
addition uses `bt`, a memory multiplier and RIP-relative loads from `POLY`.
For its local calls, `function` appends the helpers in the registered order,
aligns each entry to 32 bytes and resolves the relative displacements.
It takes each helper from the calls themselves and rejects calls that give
the same label different bodies. Cosimulation follows those calls too.

`admin/prove lean` compares each naked x86_64 function's bytes and
relocations with the Linux build the same
way, `rind-asm x86_64` printing them: the function must be the whole of its
own section, and each RIP-relative operand's `R_X86_64_PC32` relocation must
reach the static it names, with the program's addend, whose bytes must begin
with the program's words. `admin/prove vg` cosimulates its instructions and
branches (`Cosim/RindX86_64.lean`), a `rip` operand reading words placed
after its instruction and any other RIP-relative operand's displacement
pointed at the data the case compares, but for the padding, whose bytes that
comparison checks; its cases compare the opmask registers too, which the
runner loads and stores where the CPU has AVX-512, and VG's, whose model has
none, do not.
