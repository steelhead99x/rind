# [S] Ed25519 verification on Zen 3 runs curve25519-dalek's AVX2 backend

## Goal

On Zen 3 (AMD's family 19h without AVX-512), Ed25519 verification's four-point multiplication runs the port of curve25519-dalek's AVX2 backend that CPUs without ADX already run, where it measured faster than s2n-bignum's ADX point routines.

## Plan

- Measured on `nixos` (Ryzen 9 5900XT) while landing [kixel-ai/rind#943](https://github.com/kixel-ai/rind/pull/943): with ADX present, forcing `adx_mux::edwards25519_msm` onto `edwards25519_msm_avx2` took `ed25519_verify` from 20.62 to 19.16 µs (-7.0%, 95% interval -7.11% to -6.99%), paired against that PR's head by `swole bench`.
- Gate it with `HaveAvx2::check_edwards25519_mul`, which #943 added for the constant-time multiplication (without ADX, or family 19h without AVX-512), renamed to cover both if the gates still match. Re-measure on Zen 5 (`fedora`) and Arrow Lake (`desktop`) with the AVX2 path forced, to confirm they keep s2n-bignum's, as the constant-time multiplication's did.
- The trade: Zen 3 then verifies on unproven code until [the Ed25519 AVX2 proof](/quest/m4/verified/ed25519-avx2-verify.md) lands, losing s2n-bignum's ✓ there. `AGENTS.md` puts speed first, so take it (decided 2026-11-29 at #943's merge pick, on the maintainer's standing "take your recommendation"; rejected: keep s2n-bignum's proven path on Zen 3); update ALGORITHMS.md's Ed25519 notes and that proof quest's Goal to name Zen 3.

## Related

- [Ed25519 verification on AVX2 without ADX is proven](/quest/m4/verified/ed25519-avx2-verify.md) - would then cover Zen 3 too
