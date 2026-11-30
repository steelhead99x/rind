# [M] x86_64 VAES AES-CTR and AES-CBC decrypt via pyca/verified-garbage

## Goal

`aes{128,192,256}-ctr` and `aes{128,192,256}-cbc-decrypt` close their 1.80-2.04x gap at 16 KB (and 1.03-1.29x at 1200-1350 B) on x86_64 CPUs with VAES by running `pyca/verified-garbage`'s VAES kernels under rind's pre-expanded round-key schedule, and earn the `✓` on VAES tiers by composing VG's Lean proofs into `AesModesApi.lean`.

## Plan

- `rind/src/low/x86_64/aes_ctr.rs` and `aes_cbc.rs` currently run 128-bit SSE AES-NI (`aws-lc`) even on VAES CPUs. `/quest/m2/verified-garbage/README.md` noted VG's public API lost at 32 B only because VG's API expands the key per call; calling VG's low-level block routines directly with rind's pre-expanded round keys avoids key-expansion overhead at short sizes while capturing the ~2x VAES throughput from 256 B up.
- `vg_aes_ctr32_vaes` is already vendored in `rind/src/low/x86_64/vg/vg_aes_ctr32_vaes.rs`. Vendor VG's AVX2+VAES and AVX-512+VAES AES-CTR and AES-CBC decrypt routines via `admin/import-vg`, gate 512-bit VAES on the existing AVX-512+VAES CPU feature check with no Intel model-specific exclusion (as PLATFORMS.md says, rind runs its 512-bit kernels unmeasured on Intel's downclocking cores), and dispatch by length so short messages stay on the fastest kernel.
- Cosimulate any new instructions via `admin/prove vg`, restate VG's functional and `ConstantTime` theorems as axioms in `proofs/Rind/X86_64/AesModesLow.lean` under the composition rule, compose into `AesModesApi.lean`, pin in `proofs/Rind/X86_64/Axioms.lean`, and document the proof in `proofs/README.md` (since `admin/bench-report` currently has no `aes*-ctr` or `aes*-cbc` `OPERATIONS` rows, add `benchmarks/verified.toml` entries only if those rows are registered in `OPERATIONS` first).
- Check constant time with `ctgrind` / `admin/ct-binsec` wrapper regions and benchmark across 32 B to 16 KB on Zen 3 (`nixos`), Arrow Lake (`desktop`), and Zen 5 (`fedora`).

## Related

- [AES-CTR and AES-CBC are proven on x86_64 with AES-NI](/quest/m4/verified/aes-modes.md) - proves the non-VAES AES-NI fallback path
