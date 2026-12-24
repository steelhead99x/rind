# [M] x86_64 P-521 replaces microcoded shrd via Kraken-grounded or upstream HOL Light proofs

## Goal

All 13 x86_64 P-521 assembly routines in `rind/src/low/x86_64/` (`bignum_inv_p521`, `bignum_mul_p521`, `bignum_sqr_p521`, `p521_jadd`, `p521_jdouble`, `p521_jmixadd`, `p521_jscalarmul`, and their `_alt` forms, covering all 88 `shrd` sites) run one unified `shrd`-free rewrite grounded on an audited foundation—either proven semantically equivalent to `s2n-bignum`'s HOL Light bytes via `AeneasVerif/kraken` or taken from upstream `awslabs/s2n-bignum#527`—closing the `p521-*` `desktop E-cores` gap in `benchmarks/gaps.toml` without regressing P-cores and without keeping x86_64 P-521 held at `?` by unaudited `RindIsa` peephole proofs.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ ship one unified `shrd`-free P-521 rewrite across all x86_64 CPUs proven equivalent to s2n-bignum's HOL Light bytes (rejected: runtime-dispatching `shrd`-free only on Skymont/hybrid Intel cores, which duplicates 13 large P-521 assembly files for a 0-2% P-core difference; dropping).

Amended 2026-12-22 (maintainer, `/quest-plan` verification-first backlog audit): ✅ require an audited foundation (`AeneasVerif/kraken`-grounded bisimulation or upstream HOL Light `awslabs/s2n-bignum#527`) before replacing the remaining 12 upstream x86_64 P-521 routines—and reground (on Kraken / upstream `#527`) or revert the already-shipped `bignum_mul_p521` `RindIsa` peephole rewrite (`Rind.X86_64.MulP521`, which currently holds both x86_64 P-521 rows at `status = "assumed"` / `?` in `benchmarks/verified.toml` and is excluded from `audited_axioms()` under PR #2560's structural `peephole` guard). Do not expand unaudited `RindIsa` for `bt`/`not`/`cmovs`/`call rel32` or ship unproven `shrd`-free copies behind `not(feature = "proof")` (`fast-unproven-splits.md` dropped 2026-12-22) (rejected: expanding unaudited `RindIsa`; keeping `!proof` fast-path splits).

- **Background:** [kixel-ai/rind#1507](https://github.com/kixel-ai/rind/pull/1507) measured replacing all 88 `shrd r64, r64, imm8` sites in P-521's fold with `shr`, `shl`, and `or` at 0.73x to 0.75x time on `desktop` Skymont E-cores and 1.00x to 1.02x on P-cores, eliminating the 1.21x to 1.41x gap recorded in `benchmarks/gaps.toml`.
- **Calibration:** [The multiplier proof](https://github.com/kixel-ai/rind/pull/1812) uses kernel `decide` over a parametric SHRD rule to avoid adding `Lean.ofReduceBool` to P-521. On the shared x86_64 host the routine checked in 0.92 s, Lean kernel replay took 10.03 s, and independent rechecks `kixel-ai/nanoda` took 1.99 s and `con-leche` checked the bisimulation and conditional transfer in 11.81 s.
- **Audited route (choose whichever clears first):**
  1. **Upstream HOL Light (`awslabs/s2n-bignum#527`):** if merged upstream, bump `thirdparty/s2n-bignum`, regenerate via `admin/parse-asm`, and replay locally via [replayed upstream proofs](/proofs/docs/hol-light.md#replayed-upstream-proofs).
  2. **Kraken-grounded bisimulation:** once [x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md) covers the required x86_64 forms (`bt`, `not`, `cmovs`, local `call rel32`), prove the 13-routine bisimulation directly over Kraken's audited semantics (never adding ungrounded `RindIsa` semantics to a `✓` path), and track leakage preservation under the separate constant-time badge/column ([replay-freshness-and-ct-badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md)).
- **Verification and gap closure:** Verify every rewritten routine passes `admin/prove bytes`, `admin/prove lean --changed`, `admin/prove hol-light` (for upstream HOL Light proofs), `ctgrind`, `ct-binsec`, `ct-vartime`, and Wycheproof/differential P-521 tests. Compose the audited proofs into P-521's end-to-end proofs (`proofs/Rind/X86_64/P521.lean`, `P521Keygen.lean`, `P521Signature.lean`, and `EcdsaPublicKey.lean`), re-benchmark `p521-ecdh`, `p521-ecdsa-sign`, `p521-ecdsa-verify`, and `p521-ecdsa-verify-der` on `desktop` (both E-cores and P-cores) and `nixos`, update `ALGORITHMS.md`, and remove the `p521-*` entry from `benchmarks/gaps.toml`.

## Related

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - supplies audited x86_64 ISA semantics if taking the Lean bisimulation route instead of upstream `s2n-bignum#527`
