# [L] Prove x86_64 AES-CBC and CTR in Lean

## Goal

Port `aes_hw_cbc_encrypt.ml` and `aes_hw_ctr32_encrypt_blocks.ml` with their shared `aes_hw_lib.ml` and `aes_hw_spec.ml` to Lean, retiring the `hw_encrypt_generated`, `hw_decrypt_generated` and `aes_hw_ctr32_encrypt_blocks_generated` axioms' HOL Light theorems.

## Plan

Use one AES round specification for both directions of CBC and CTR. Keep the key schedules, IV and counter conventions, permitted aliasing, frame and leakage contract of each route. Ground the instructions against `AeneasVerif/kraken`'s audited x86_64 ISA so the port stays on an audited foundation, bind wrappers via `SysV` `CallDesc` ([generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)) with `#check_spec_boundary` satisfiability witnesses rather than bespoke `*Binding.lean` files, and keep empirical CT harnesses running while `X86_OBSERVER` remains unaudited.

- `layout` lays out only bottom-tested loops, forward `ite`s and one final `ret`, so neither aws-lc routine lays out whole without changing bytes: CBC's `enc_tail` is entered before the loop and jumps back to its head, CBC decrypt calls helpers placed after the `ret` and enters loops mid-body, and CTR's tail calls into the middle of `_aesni_encrypt8`'s round loop. Two pieces lay out byte-identically: CBC encryption's serial loop and CTR's 8-block loop.
- Done: CBC encryption's serial loop (`.Laesni_cbc_enc_loop`, bytes `0x30`–`0x70`, HOL Light's `ENC_LOOP`) is `RindIsa/X86_64/AesHwCbc.lean`'s `encLoop`. `provenParts` registers it, so `admin/prove lean` compares its bytes with the release function's and `admin/prove vg` cosimulates its instructions. `proofs/Rind/X86_64/AesHwCbcEnc.lean` proves `ENC_LOOP`'s contract against `AesModesSpec.aesHwEncrypt` (`encLoop_run`) and a first leakage contract (`encLoop_constant_time`: pointers, length and round count public). The model gained MOVUPS and XORPS (`ps`). The HOL Light proof and its axiom stay.
- Decided 2026-12-22 ([maintainer](https://github.com/kixel-ai/rind/pull/1952#issuecomment-7960897279)) — ✅ land the loop beside the HOL Light proof, and retire no HOL Light theorem until Kraken covers the rest of the CBC and CTR loops: XORPS, AESENC, AESENCLAST and `dec32` (rejected: hold the loop until then; drop it). This is a precondition for retiring `hw_encrypt_generated`:
  - No Kraken witness: XORPS, AESENC and AESENCLAST. Neither the pin (`2d43729d7`) nor Kraken's `main` on 2026-12-22 models them, so `Rind.X86_64.Ground.translate` rejects them and they run on VG's ungrounded semantics.
  - Witnessed: `dec32`, since [the Kraken quest's Slice 22](https://github.com/kixel-ai/rind/pull/2491), and MOVUPS loads and stores.
- Decided 2026-12-22 (maintainer, `/quest-run`): ✅ Rind-owned copy — prove CBC encryption's whole wrapper on a rind-owned `aes_cbc_encrypt_aesni.s` holding only the whole-block in-place path rind calls (zero-length test, key and IV load, the proven loop, IV store, `ret`; no `enc` flag or `enc_tail`), registered in `Proven.lean`, as `Sqr8x` and ChaCha20-Poly1305 already do. `hw_encrypt` calls it and `hw_encrypt_generated` becomes the Lean theorem. Benchmark it against aws-lc and note it in `ALGORITHMS.md` (rejected: Keep aws-lc's bytes; Switch to VG's routine).
- Next, once Kraken covers those forms: retire `hw_encrypt_generated` with the rind-owned copy above, then CTR's `.Laesni_ctr32_loop8` (213 instructions, 112 of them AES rounds; nested empty-then `ite`s for the round-count exits, `jmpAlign 16`, and one- and two-byte NOPs the model lacks; its precondition carries the aligned 128-byte frame the prologue builds), then CBC decrypt, reusing `AesCbcVaesRounds`' `aesdec` lemmas rather than a new round specification. CBC decrypt needs AESDEC and AESDECLAST from Kraken too.
- Add a leakage contract (the HOL Light proofs state none); keep the frame, the in-place aliasing (`in == out`), the IV and counter conventions, and the `AES_KEY` layout (round count at byte 240, `r ∈ {9, 11, 13}`, `r + 2` round keys). State results against `AesModesSpec.lean`'s existing `aesHwEncrypt`, `aesHwDecrypt` and `aesCtr32Block`, not a re-port of `aes_hw_spec.ml`.

## Required

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - keeps x86_64 proofs on an audited ISA foundation instead of moving onto ungrounded VG models
