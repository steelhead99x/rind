# [L] Reused NIST ECDSA keys verify with a 4-slice Straus table and precomputed G

## Goal

Reused P-256, P-384, and P-521 `VerifyingKey`s lazily cache a 16-point 4-slice Straus table (matching today's 16-point cache size) on their second verification and pair it with variable-time lookups into the existing generator tables (`CURVE_GENERATOR_PRECOMP` for P-256, `CURVE_GENERATOR_PRECOMP_COMB` for P-384 and P-521) to cut doublings 4x, beating `pyca/verified-garbage` and `aws-lc-rs` on reused-key verification (`p{256,384,521}-ecdsa-verify-parsed`), proven end to end in Lean for P-256 and P-384 with zero new assembly while keeping one-shot verification on its current fast path.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ lazily build the 16-point 4-slice table on the second verification, keeping `pyca/verified-garbage`'s uncached verification on a key's first call and reusing the exact 16-point cache footprint (rejected: eager build on the first verification, which slows one-shot TLS leaf checks by ~1.5x; larger 30-point 8-slice cache, which doubles memory and build cost for ~10% extra speed; dropping).

- **Baseline and VG dispatch:** Today, wherever `pyca/verified-garbage` runs on P-256 (`rind/src/mid/p256.rs:88-89`) and on x86_64 P-384 (`rind/src/mid/p384.rs:87-96`), every verification calls VG's uncached routine and never touches the 16-point `odd_multiples` + `more_odd_multiples` cache. Switching reused keys (from the 2nd verify onward) from VG onto rind's 4-slice path must therefore beat **VG's** timing on `p256-ecdsa-verify-parsed` and `p384-ecdsa-verify-parsed` on every host (keep VG on any tier where the 4-slice path does not win). One-shot keys stay on VG while `ReuseCache` is unpopulated (matching P-384 aarch64's existing `get_or_build(...).is_none()` pattern), so one-shot verification pays zero table-build overhead.
- **Table layout (16 affine points per reused key):** Replace `odd_multiples` (`1P..15P`) + `more_odd_multiples` (`17P..31P`) in `rind/src/mid/p256.rs`, `rind/src/mid/p384.rs`, and `rind/src/mid/p521.rs` with four slices `{1, 3, 5, 7} * 2^(k*j) * Q` for `j = 0..4` (`k = 64` for P-256, `k = 96` for P-384, `k = 131` for P-521), built with one Montgomery batch inversion via `ReuseCache::get_or_build`.
- **Generator term `u1 * G`:** Add a variable-time direct-index path over the already-committed generator tables (`CURVE_GENERATOR_PRECOMP` on P-256: 0 doublings and ~36 mixed additions; `CURVE_GENERATOR_PRECOMP_COMB` on P-384 and P-521: 4 doublings and ~76 or ~104 mixed additions), skipping constant-time table scans for public `u1`. Combine `u1 * G` and `u2 * Q` (64 / 96 / 131 doublings, width-4 NAF over the four slices of `Q`) using the existing proven add-then-check `public_add_affine` / `montjmixadd` routines with zero new assembly.
- **Proofs:** Prove the 4-slice table construction, variable-time generator lookup, and combined verification in Lean under `proofs/Rind/X86_64/` and `proofs/Rind/Aarch64/` for P-256 and P-384 over `Rind/NistGroup.lean` and the quote-checked `ReuseCache` model, keeping every `p256-ecdsa-verify*` and `p384-ecdsa-verify*` `✓` in `benchmarks/verified.toml` green (no new `Cached` hypothesis). Keep `mid/p521.rs` Aeneas-translatable so `/quest/m4/verified/p521.md` proves it cleanly.
- **Benchmarks and checks:** Measure paired before/after timings with `swole` on `nixos`, `desktop` (P-cores and E-cores), and `mini`: use the existing **`p256-ecdsa-verify-parsed`**, **`p384-ecdsa-verify-parsed`**, and **`p521-ecdsa-verify-parsed`** rows to measure reused-key speedup against VG and `aws-lc-rs`, and use the unsuffixed **`p{256,384,521}-ecdsa-verify`** (and `-der`) rows (which parse a fresh key every iteration) plus TLS handshakes as one-shot controls confirming zero one-shot regression. Keep `ctgrind`, `ct-binsec`, Wycheproof, and differential tests green.

## Required

- [ReuseCache has a quote-checked hand model](/quest/m1/tls-pq-proofs/reuse-cache-model.md) - ensures the new reused-key cache enters Lean on the quote-checked model without adding a `Cached` assumption

## Related

- [P-521 ECDH and ECDSA are proven on x86_64 and aarch64](/quest/m4/verified/p521.md) - proves P-521's 4-slice verification alongside P-521's other operations
