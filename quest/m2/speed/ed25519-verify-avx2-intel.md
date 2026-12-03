# [S] Ed25519 verification on Intel CPUs with ADX but without IFMA runs curve25519-dalek's AVX2 backend where it measures faster

## Goal

Ed25519 verification's four-point multiplication on Intel x86_64 CPUs with ADX but without AVX-512 IFMA runs the port of curve25519-dalek's AVX2 backend wherever it measures faster than s2n-bignum's point routines, as Zen 3's does, with the edwards25519 constant-time multiplication keeping its own gate if the two now differ.

## Plan

- Measured while landing the Zen 3 switch: forcing `adx_mux::edwards25519_msm` onto `edwards25519_msm_avx2` on `desktop` (Arrow Lake, under a load of 5 to 11) took `ed25519_verify` from 15.44 to 15.32 µs twice (-0.69%, 95% interval -0.85% to -0.53%; then -0.59%, -0.75% to -0.48%), paired by `swole bench` on a P-core. The constant-time multiplication measured 5 to 9% slower there with ADX, so `HaveAvx2::check_edwards25519` would split into one gate per operation.
- Measure the forced path on an Arrow Lake E-core, a Skylake-class core (the i7-8700 or the bench workflow's Intel tier), and an Ice Lake or later server core without IFMA if one is reachable, before widening the gate. Zen 5 and other CPUs with IFMA verify on verified-garbage's routine and never reach the multiplication.
- The trade, as on Zen 3: those CPUs then verify on unproven code until [the Ed25519 AVX2 proof](/quest/m4/verified/ed25519-avx2-verify.md) lands.
- Decided 2026-11-29 (maintainer, /quest-run): widen the gate on each Intel CPU where every measured core runs the AVX2 path faster, however small the gain, since AGENTS.md puts speed first.

## Related

- [Ed25519 verification on AVX2 without ADX and on Zen 3 is proven](/quest/m4/verified/ed25519-avx2-verify.md) - would cover these CPUs too
