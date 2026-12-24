# [L] Move drop-glue instruction semantics from Python onto audited Sail and Kraken ISAs

## Goal

Replace the ~2,000 lines of ungrounded x86_64 and AArch64 Python instruction semantics and symbolic execution in `admin/drop-glue` with a Lean program emitter whose emitted release ELF functions are checked byte-for-byte (with relocations and static/jump tables) against the compiled release ELF objects (`admin/drop-glue.rs` and release rlib callees), and derive every drop-glue path's memory effects in Lean directly over audited ISA foundations—Arm ASL (`sail-arm` / `ArmPilot`) on AArch64 and `AeneasVerif/kraken` on x86_64 (without expanding unaudited `RindIsa`)—covering all 68 `glue!` entries, `box_*` key-table frees, and `rind::KeyPair` (including its 20 `variant!` accessors) on both architectures, closing the path-coverage gap from [#2439](https://github.com/kixel-ai/rind/pull/2439) (120 of 198 x86_64 paths reached by concrete cosimulation), and removing the Python instruction interpreter from the drop-zeroing TCB.

## Plan

Decided 2026-12-21 (maintainer, `/quest-import`, [#2456](https://github.com/kixel-ai/rind/issues/2456)): ✅ replace `admin/drop-glue`'s ~2,000-line Python x86_64/AArch64 instruction interpreter with Lean derivation over release ELF bytes so Python instruction semantics leave the TCB and [#2439](https://github.com/kixel-ai/rind/pull/2439)'s cosimulation path-coverage gap closes (rejected: keeping Python instruction semantics in the TCB).

Amended 2026-12-22 (maintainer, `/quest-plan` verification-first backlog audit): ✅ retarget directly onto audited `sail-arm` (AArch64) and `AeneasVerif/kraken` (x86_64) semantics instead of adding dozens of general-purpose LLVM-emitted instructions into unaudited `RindIsa`, and move from `m2/tcb/` to `m4/` behind `m1`–`m3` formal verification (rejected: expanding unaudited `RindIsa`; dropping outright).

- **Audited ISA coverage (no `RindIsa` expansion)**:
  - Inventory every x86_64 and AArch64 instruction form executed across all release `drop_*` entries, `box_*` frees, `variant_*` accessors, and reachable rlib callees (currently decoded in `admin/drop-glue`'s `x86_decode` and `arm_decode`).
  - Target `sail-arm` (`ArmPilot`) on AArch64 and `AeneasVerif/kraken` on x86_64 directly rather than growing unaudited `proofs/verified-garbage/RindIsa/`. Explicitly reject unsupported opcodes, prefixes, and constrained-unpredictable writeback forms.
- **CFG representation & exact ELF byte/relocation round-trip (removing Python decoding from the TCB)**:
  - Represent lifted drop-glue functions, `variant!` accessors, and deduplicated rlib callees in Lean as offset-indexed instruction-stream CFGs over the audited ISA decoder/AST with explicit control-flow terminators (direct/conditional branches with exact PC offsets, direct/tail calls, GOT/static-table indirect calls, jump-table switches referencing `.rodata` entries, and `ret`).
  - Verify every lifted function's machine bytes, relocation records (`R_X86_64_PLT32`/`PC32`/GOT, `R_AARCH64_CALL26`/`JUMP26`/`ADR_PREL_PG_HI21`/`ADD_ABS_LO12_NC`/`LD64_GOT_LO12_NC`/`LDST64_ABS_LO12_NC`), and referenced `.rodata` jump-table/static-table bytes byte-for-byte against `drop-glue.o` and the release rlib sections so Python's disassembler/emitter is untrusted.
- **Sound Lean symbolic executor over audited Sail/Kraken semantics**:
  - Implement a total, fuel-bounded symbolic evaluator in Lean over the lifted CFGs that tracks abstract constants, symbolic pointers (`base + off`), entry-field values `(base, off, width, shift)`, zeroed vector registers, symbolic flags, stack slots, and path constraints (enum tag ranges, null checks, bit tests, `FEATURES` masks), deriving both the `List Effect` paths for every drop/`box_*` entry and the tag offset/width, variant tag ranges, and payload offsets from the lifted `variant!` accessors.
  - Prove soundness of the symbolic step and path-splitting rules in Lean directly against `sail-arm` and `Kraken` step semantics, composing with `Rind.Zero.Clears` for proven wipe routines and feeding the derived effect lists and enum metadata into `Rind.Drop.Glue.ok` / `Enum.ok`. Keep external contracts explicit only for `__rust_dealloc`, `memset`, `FEATURES`/`detect_once`, `PUBLIC_FREES` (`free_expansion`), and HPKE `KeyOps::free` (`box_*`).
  - Deduplicate shared rlib callees and keep the evaluator kernel-friendly so `lake build` and `admin/prove lean --replay` stay within compile and replay budgets on `azure-x64` / `azure-arm`.
- **Staged cutover, shrinking `admin/drop-glue`, and independent controls**:
  - Land end-to-end lifting, byte+relocation round-trip verification, and Lean symbolic derivation on one small drop entry per architecture first, checking exact agreement with the existing Python checker on the same release bytes before scaling to all 68 `glue!` entries, `box_*` frees, and `rind::KeyPair` (20 `variant!` accessors).
  - Once coverage is complete, delete the ~2,000 lines of Python x86_64/AArch64 instruction semantics and symbolic execution from `admin/drop-glue`, retaining `admin/drop-cosim` as an independent concrete cross-check and adding negative controls in `admin/drop-glue-test`.
  - Update `proofs/README.md` and `docs/audit/overview.md` to document the narrowed trust base.
- **Progress**: the staged cutover's first five slices have landed ([Rind.Drop](/proofs/Rind/Drop/), [what it proves](/proofs/docs/release-rust.md#drops-proven-on-audited-isas)).
  - Inventory, on the paths the certificates take: aarch64 runs 1,667 instructions of 42 forms and 274 encodings, x86_64 2,573 of 39 forms and 356 encodings.
    - aarch64: `movz`, `mov` of registers and sp, `add` (immediate, register, shifted), `lsl`; `ldr`, `str`, `ldrb`, `ldp` and `stp`, on sp or a pointer, with offsets and writeback; `b`, `bl`, `br`, `ret`, `cbz`, `tbz`, `tbnz`, `b.eq`, `b.gt`, `b.le`, `b.hi`; `cmp`, `csel`; and one each of the compact jump table's `adr`, its indexed `ldrb`, and an `adrp` and `add` pair.
    - x86_64: `mov` between registers, of immediates, and to and from `d(R64)`, `d(%rip)` and the GOT, `movzbl`, `movslq`; `lea`, `add`, `shl`, `xor`, `not`, `test`, `cmpb`, `cmpq`, `cmove`; `push`, `pop`, `call`, `ret`, `jmp`, `je`, `jne`, `ja`, `jbe`; and `call` and `jmp` through a register, the GOT or memory.
  - Proven on both architectures, end to end from the release bytes: 66 of the 68 entries and the 8 `box_*` frees. 29 wipe their value once and return. 16 keep a stack frame across a call: `ed25519`, `hpke_exporter`, the six `slh_dsa_*f`, `rsa_key_pair` and `rsa_decrypting_key`, and `aes`, `aes_ctr`, the two `aes_cbc_*`, `pbkdf2_secret` and `quic_header_protection_key`, which branch on an enum's tag that a wipe has already zeroed. The other 21 and the boxes free heap blocks. Their paths equal the certificate's, which the Python lifter's must equal too.
    - `__rust_dealloc` is the one new contract, `Frees`: a live block's own layout, and zero bytes unless it is public. `free_expansion` and the boxes are proven rather than assumed, and no function an entry, box or accessor reaches calls `memset`, so the drops assume nothing of it and `step` refuses the call.
    - [Blocks.lean](/proofs/Rind/Drop/Blocks.lean) lists by hand the blocks each value may own, and is part of what `drops` says.
  - Proven the same way: the 20 `variant_key_pair_*` accessors. Each returns its variant's payload for exactly the tags the certificate's `Enum` gives the variant, and null for every other value of the tag.
  - On x86_64 RSA's glue tests `FEATURES` before each of 16 wipes, so `explore` follows paths that reach the same state at such a test as one: 682 steps in place of 4¹⁶ paths.
  - `admin/import-sail` takes the post-indexed `ldrb`, `tbz` and `tbnz` from sail-arm too. A new form costs a fresh `admin/sail-snapshot` on Linux AArch64, and `just prove lean --changed` then rebuilds all of `ArmPilot`.
  - Next, by what each needs:
    - `hpke_private_key`: a call, by `br` on aarch64, through a static table's pointer to one of the 8 boxes proven here, a tag that no wipe reached, and jump tables on x86_64.
    - `drop_key_pair`: a jump table, `br` and `adr` on aarch64, a table of blocks for each variant, and payload wipes that compose with the accessors.
    - `admin/import-sail` does not take `br` yet.
    - Then the Python interpreter can go from `admin/drop-glue`.
- **Non-goals**:
  - Covering inlined downstream caller copies, unwinding landing pads, or LTO binaries (keeps `admin/drop-glue.rs`'s `-O -C panic=abort` non-LTO boundary).

## Hosts

- linux - `admin/prove lean` and `admin/prove vg` (hardware, Intel SDE, `qemu-aarch64`) run on Linux

## Closes

- [#2456](https://github.com/kixel-ai/rind/issues/2456)

## Related

- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - establishes the `sail-arm` AArch64 ISA infrastructure
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - establishes the `Kraken` x86_64 ISA infrastructure
