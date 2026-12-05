# armv7 is proven

## Goal

Every operation rind exports earns the ✓ on 32-bit Arm, with and without NEON and the crypto extension, so `benchmarks/verified.toml` and the benchmark report carry armv7 cells.

## Plan

Finish scalar SHA-512's loop and subroutine proof first to unblock Ed25519 without NEON. Prove the remaining assembly families on the AArch32 model and the Rust paths through Aeneas, then compose their contracts through to each public API. Add an armv7 cell only once the proof covers every CPU tier the cell represents.

### AArch32 assembly proofs

- Prove functional correctness and secret-independent control flow and memory access on the AArch32 model in `thirdparty/s2n-bignum/aarch32/`. Reuse the HOL Light and Lean specs shared with x86_64 and aarch64. Restate subroutine contracts in Lean, check their axioms, and compose them with the Rust wrappers and CPU dispatch.
- Anchor each theorem to the bytes `admin/prove` extracts from rind's `armv7-unknown-linux-gnueabihf` release build. Use the versionless symbol or a range from a referenced table through the routine's end, as in `K256..sha256_block_data_order_hw`. Read literal words from that extracted code. Add any missing instruction semantics with cosimulation cases, following [the AArch32 model notes](/thirdparty/s2n-bignum/RIND.md#rinds-aarch32-model).
- Use `aarch32_bx_target` for A32 and T32 return addresses. The stack return tactic takes `aligned 4` for SP, counts any `vstmdb sp!, {d8-d15}` in the frame, and names Q4–Q7 among the saved registers. State `aarch32_nowrap` for the frame and any buffer reached by an access wider than a word or a multi-byte access whose address lacks four-byte alignment. For a conditional load or store, include a readable or writable range, respectively, in `memaccess_inbounds`. A skipped access has length zero in the trace, so the trace distinguishes it from a taken access.
- A routine that aligns its frame down, such as `x25519_NEON`, has no fixed offset from SP for the stack return tactic. Write its wrapper by hand, as `proofs/hol-light/armv7/x25519_neon.ml` does. State the frame's region facts over `word_add sp (word (2^32 - n))` as well as `word_sub sp (word n)`: the step's region match proves its equations with `WORD_RULE`, which cannot equate the two.
- `x25519_NEON` has a functional correctness proof; [x25519-neon-ct](/quest/m5/verified-armv7/x25519-neon-ct.md) ([kixel-ai/rind#1304](https://github.com/kixel-ai/rind/issues/1304)) tracks the proof of its secret-independent control flow and memory access, which the ctgrind test `neon_matches_dalek` checks empirically until then.
- Upstream: offering this work to awslabs/s2n-bignum belongs to [upstream-reports](/quest/m5/upstream-reports.md); this quest offers nothing upstream, and reports a bug it finds as [CONTRIBUTING.md](/CONTRIBUTING.md#upstream) says (maintainer, 2026-12-04, [kixel-ai/rind#1516](https://github.com/kixel-ai/rind/pull/1516)).
