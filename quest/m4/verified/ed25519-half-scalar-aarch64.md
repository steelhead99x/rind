# [M] Ed25519 verification on aarch64 is proven again

## Goal

aarch64's `ed25519-verify` earns the ✓ again: rind's Lean proof covers the half-size check aarch64 runs, `mid::half_size::split` and `low::generic::edwards25519_msm` over s2n-bignum's `_alt` point routines, so `ed25519_key_pair_verify` and `ed25519_public_key_new` hold on aarch64 as they do on x86_64.

## Plan

- What runs, since [kixel-ai/rind#824](https://github.com/kixel-ai/rind/pull/824): the same Rust as x86_64 without ADX, `half_size::split` and `edwards25519_msm`'s four-point Straus loop, calling aarch64's `edwards25519_epadd_alt`, `edwards25519_epdouble_alt`, `edwards25519_pdouble_alt`, and `bignum_mul_p25519_alt`. #824 took it for speed and dropped `proofs/Rind/Aarch64/Ed25519Verify.lean`, whose theorems rested on `edwards25519_scalarmuldouble_alt`, and declared the MSM and the field product opaque in `Rind/Aarch64/FunsExternal.lean`; the old proof is `git show 7a19dc9b:proofs/Rind/Aarch64/Ed25519Verify.lean`.
- Translate `low::generic::edwards25519_msm` and `low::generic::naf` for aarch64 as `admin/prove` does for x86_64, in place of the opaque MSM, and state the `_alt` point routines' and `bignum_mul_p25519_alt`'s HOL Light contracts as axioms in `Rind/Aarch64/S2nBignum.lean`, with links to s2n-bignum's `arm/proofs` theorems at the pinned commit.
- Reuse `Rind/X86_64/Ed25519Msm.lean`, `HalfSize.lean`, and `Ed25519Verify.lean` through `admin/prove`'s aarch64 copy loop rather than writing aarch64 versions; whatever differs per target (the dispatch hypothesis: aarch64 has no `MsmS2n` to assume, as one path runs on every CPU) is what the copy rewrites or a per-target file states.
- Move `mid_verify_spec` and the three theorems above it from `Rind/X86_64/Ed25519Verify.lean` into the shared `Rind/X86_64/Ed25519.lean` if that lets both targets share them without a copy of their own.
- `ed25519_key_pair_verify` takes the base point's multiples to be group points from `Rind/Ed25519Group.lean`'s `edOnCurve_pow`, as x86_64's does, so it assumes no group fact.
- Restore `ed25519-verify` to the aarch64 entry of `benchmarks/verified.toml`, the `#print axioms` checks in `Rind/Aarch64/Axioms.lean`, and `proofs/README.md`'s Ed25519 section, and regenerate the report.

## Related

- [Ed25519 verification on AVX2 without ADX is proven](/quest/m4/verified/ed25519-avx2-verify.md) - the other unproven verification path, x86_64's AVX2 port of the same loop
