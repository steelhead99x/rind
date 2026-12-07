# [S] x86_64 IFMA ChaCha20-Poly1305 dispatches short messages to AVX2 where it beats VG

## Goal

On x86_64 CPUs with AVX-512 IFMA (Granite Rapids, Emerald Rapids, Zen 5, and Zen 4), `chacha20poly1305` dispatches short seal and open lengths to rind's `seal_avx2`/`open_avx2` wherever it beats VG's IFMA routine, with `proofs/Rind/X86_64/ChaCha20Poly1305.lean`, `ALGORITHMS.md`, and `benchmarks/verified.toml` updated to match.

Non-goals: mobile double-pumped Zen 5 512-bit dispatch (tracked separately in [kixel-ai/rind#1611](https://github.com/kixel-ai/rind/pull/1611)).

## Plan

- `rind/src/low/x86_64/cpu.rs:459-493` (`runs_vg`) currently routes only `FAMILY_19H` (Zen 4) `< 800` B seal / `< 512` B open to `seal_avx2`/`open_avx2` and runs VG at every length on Zen 5, Granite Rapids, and Emerald Rapids. Measurements in [kixel-ai/rind#1526](https://github.com/kixel-ai/rind/issues/1526) (`run 47254933597`, `run 47258399082`) show `seal_avx2`/`open_avx2` beating VG by up to 1.42x on Granite Rapids (0-704 B seal, 0-512 B open), 1.62x on Emerald Rapids (0-736 B seal, 0-448 B open), 1.14x on Zen 5 (0-320 B), and 1.15x on Zen 4 past the current cutoffs.
- Prefer landing after [kixel-ai/rind#1616](https://github.com/kixel-ai/rind/pull/1616) (proving aws-lc's `seal_avx2`/`open_avx2` on x86_64) so switching 32 B on IFMA CPUs to `seal_avx2`/`open_avx2` preserves `✓` in `benchmarks/verified.toml:495-512` instead of temporarily withdrawing it.
- Update `runs_vg` in `rind/src/low/x86_64/cpu.rs` using clean, simple cutoffs backed by the measured crossover points (avoiding over-fitted ragged per-model tables), update the stale comments in `cpu.rs:488-490`, `chacha20poly1305.rs:5-6`, and `ALGORITHMS.md:1369-1374`, and update `RunsSeal`/`RunsOpen` in `proofs/Rind/X86_64/ChaCha20Poly1305.lean`.
- Verify with `admin/prove lean` and a paired benchmark check on `fedora` (Zen 5) and weekly hosted runners.

## Closes

- [#1526](https://github.com/kixel-ai/rind/issues/1526)

## Related

- [aws-lc's ChaCha20-Poly1305 seal and open are proven on x86_64](/quest/m4/verified/chacha20-poly1305-x86/aead.md) - [kixel-ai/rind#1616](https://github.com/kixel-ai/rind/pull/1616) proves `seal_avx2`/`open_avx2`, keeping 32 B `✓` after this dispatch change
- [Recheck VG 7768cb5e dispatch choices](/quest/m2/speed/vg-7768cb5e-dispatch.md) - sibling VG re-pin dispatch follow-up
