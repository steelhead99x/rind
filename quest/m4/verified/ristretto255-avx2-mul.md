# [L] Constant-time edwards25519 multiplication on AVX2 is proven

## Goal

`edwards25519_mul` in `low/x86_64/edwards25519_msm_avx2.rs`, which ristretto255's and edwards25519's constant-time `[s]P` (OPRF, VOPRF, ECVRF, FROST) run on x86_64 CPUs with AVX2 but without ADX and on Zen 3 (`HaveAvx2::check_edwards25519`), is proven to compute `[s]P` for every reduced scalar and point, and to leak nothing about either through its branches or memory addresses, so those protocols earn their ✓ where they run it.

## Plan

- Runs: dalek's field arithmetic over four lanes of 25.5-bit limbs and its extended-coordinate formulas, as [the Ed25519 AVX2 proof](/quest/m4/verified/ed25519-avx2-verify.md) models them, then the table of `P ..= 8P`, `select`'s read of every entry through `vpcmpeqd`/`vpblendvb` masks with a masked negation, and sixteen times the sum so far plus the digit's entry, from the top digit down, ending in `Fe4::split`'s reduction. `Scalar::signed_radix_16` supplies the digits.
- Functional correctness: Aeneas to Lean, reusing that quest's field and point lemmas and the `Rind/X86_64/Simd.lean` intrinsic models. The new lemmas are the table's `(i + 1)P` entries, `select` returning `[digit]P` for `-8 <= digit <= 8`, the loop's invariant that the accumulator is `[the digits so far]P`, each formula's limb bounds through the 252 doublings and 64 additions, and `split`'s canonical output.
- Constant time: a VG-style leakage contract, as [the epic](/quest/m4/verified/README.md) requires of each proof, over the object code rind's build emits for `edwards25519_mul`, on VG's x86_64 models: its trace of instructions and addresses depends only on the point and output pointers, never on the digits or coordinates. `admin/prove` checks the proven bytes against the build, so a compiler change that moves them fails loudly. Once it lands, retire `ct_sde_mul`; ctgrind (`mid::edwards25519::tests::mul_paths_agree`, `mid::ristretto255_tests::constant_time`) and `admin/ct-vartime` keep checking the Rust around it and the final binary.

## Required

- [Ed25519 verification on AVX2 without ADX and on Zen 3 is proven](/quest/m4/verified/ed25519-avx2-verify.md) - the field and point lemmas and intrinsic models this reuses
