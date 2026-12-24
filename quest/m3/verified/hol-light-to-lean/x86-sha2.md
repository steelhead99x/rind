# [L] Prove x86_64 SHA-2 in Lean

## Goal

Port the SHA extensions' `sha256_shaext_rounds.ml`, `sha256_compress_blocks_shaext.ml` and `sha256_finish_shaext.ml`, and both `sha{256,512}_block_data_order_avx2.ml` proofs to Lean.

## Plan

Check the tables, padding paths, relocations and block counts against the build. Reuse the shared round proof in the compression and finish routes, and prove the branch and address traces for each entry point. Ground the instructions against `AeneasVerif/kraken`'s audited x86_64 ISA so the port stays on an audited foundation, bind wrappers via `SysV` `CallDesc` ([generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)) with `#check_spec_boundary` satisfiability witnesses rather than bespoke `*Binding.lean` files, and keep empirical CT harnesses running while `X86_OBSERVER` remains unaudited.

## Required

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - keeps x86_64 proofs on an audited ISA foundation instead of moving onto ungrounded VG models
