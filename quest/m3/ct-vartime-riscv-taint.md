# [S] Replace ct-vartime's RISC-V bit-op heuristic with load-based taint analysis

## Goal

`admin/ct-vartime`'s RISC-V secret-branch proof (`riscv32imac-unknown-none-elf+branch` and `+soft` rows from [kixel-ai/rind#1572](https://github.com/kixel-ai/rind/pull/1572)) uses load-based taint analysis that catches branches on arithmetic derived from a secret bit (such as `andi; addi -1; bnez` and `add; bltz`), verified with regression fixtures before any RISC-V target enables `rind_poly1305_32`.

Non-goals: switching any RISC-V target to `rind_poly1305_32` without measurements.

## Plan

Filed from the review of [kixel-ai/rind#1572](https://github.com/kixel-ai/rind/pull/1572), where the reviewer accepted deferring this soundness improvement on condition it is tracked before any RISC-V target runs `rind_poly1305_32`.

- In [kixel-ai/rind#1572](https://github.com/kixel-ai/rind/pull/1572), `admin/ct-vartime`'s RISC-V check taints only bit-op outputs (`andi`, shifts, `slt`) and clears taint across `add` and nonzero `addi` to avoid false positives on public length shifts, so it misses `andi a2, a1, 1; addi a2, a2, -1; bnez a2, ...` and select-to-branch lowerings like `add a0, ...; bltz a0, ...`.
- Once [portable-poly1305-26bit](/quest/m3/portable-poly1305-26bit.md) lands on `main`, replace the bit-op heuristic with load-based taint analysis modeled on `admin/esp32s3-poly1305`'s `secret_branches`: taint loads other than stack reloads, propagate taint through all arithmetic ops, and track stack slots by byte.
- Add positive and negative fixtures in `admin/ct-vartime-test` covering both missed secret-branch patterns above plus public loop/pointer arithmetic (`slli; add; bnez` on a public length).

## Required

- [Poly1305 in 26-bit limbs on the ESP32-S3](/quest/m3/portable-poly1305-26bit.md) - lands the RISC-V `admin/ct-vartime` rows and `admin/esp32s3-poly1305` taint model on `main`

## Closes

- [#1591](https://github.com/kixel-ai/rind/issues/1591)

## Related

- [Document and lint riscv32i, the no-compare-and-swap target without a multiplier](/quest/m3/no-cas-embedded-targets.md) - adds `riscv32i-unknown-none-elf` to the bare-metal lint and PLATFORMS.md; `admin/ct-vartime` already scans it
