# [XL] armv7's RSA Montgomery multiplication is proven

## Goal

Both ARMv7 Montgomery engines meet the contracts used by the RSA proofs, including their constant-time obligations on private operations.

## Plan

- Prove `bn_mul8x_mont_neon` at the supported multiples of eight 32-bit limbs and `bn_mul_mont_nohw` at the scalar widths `low/arm/mont.rs` passes. Reuse the shared Montgomery product spec and prove the accumulated product, carry bounds and final reduction, and subroutine frame and public trace. The modulus width is public. Cover private prime values in the constant-time proof.
- Restate both subroutine contracts in Lean. Compose `mont_mul`'s dispatch, including the scalar call with one fewer 32-bit limb when the top half of the modulus is zero and its `reduce_limb` adjustment. Use that contract for `mont_sqr` and check the Rust to assembly limb representation.
- Connect the result to the RSA exponentiation and API proofs, check the bytes and axioms, and record coverage after the proofs also cover the hash and padding each RSA path calls.

## Related

- [The portable backend's 32-bit-limb RSA verification](/quest/m5/verified/rsa-portable-limb32.md) shares the Montgomery contract and limb representation.
