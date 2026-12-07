# [M] ML-KEM's portable arithmetic is proven

## Goal

ML-KEM-768 key generation and decapsulation, and encapsulation's fallback where VG's sampler reaches its bound, earn the ✓ on x86_64 CPUs without AVX2: rind's Rust port of mlkem-native's portable C polynomial arithmetic, which runs there and on armv7, is proven against FIPS 203.

## Plan

- Runs: `low/generic/mlkem_poly.rs` (the NTT, inverse NTT, base multiplication, Barrett and Montgomery reductions, byte encoding, and rejection sampling), under the same construction, over s2n-bignum's proven single-state Keccak-f on x86_64. mlkem-native's CBMC proofs cover only memory safety and coefficient bounds of its C, not this port.
- The x86_64 fallback's Barrett and Montgomery reductions, scaled field multiplication, and polynomial reduction and Montgomery conversion have routine contracts in `proofs/Rind/X86_64/MlKemPortable.lean`.
- Remaining: prove the NTT, inverse NTT, mulcache, base multiplication for ranks 2, 3, and 4 (the shared construction proof is generic over the parameter set since [kixel-ai/rind#1569](https://github.com/kixel-ai/rind/pull/1569), so a target's `MlKemLayout` supplies every rank's and the 5- and 11-bit compression contracts), 12-bit packing, and rejection sampler, then connect the routines and scalar Keccak to the portable x86_64 key generation and decapsulation proof. Reuse the existing field and transform equations, generic compression, and the existing 12-bit decode contract.
- Extraction spike with the pinned Aeneas nightly (2026-11-29): the mutable zipped butterflies fail with a duplicate loan mapping. The mulcache, 12-bit packing, and rejection sampler fail to match loop contexts. Base multiplication translates but uses nested `Iterator::zip`, absent from the pinned Lean iterator model. An indexed forward NTT loop translated in a scratch crate. Before adopting any Rust loop rewrite, check equivalence and measure it on the affected tier, or prove a quote-checked model of the existing Rust loops.
- Route: Aeneas to Lean against the same FIPS 203 spec as the construction, stating each function's contract as s2n-bignum's routines state theirs, so the construction's proof takes either.
- armv7 also needs its Keccak-f, OpenSSL's `keccak1600-armv4` assembly, which [armv7's Keccak-f proof](/quest/m5/verified-armv7/keccak.md) covers.
- ML-KEM-768's encapsulation runs pyca/verified-garbage's code there instead. `proofs/Rind/X86_64/MlKemVgEncaps.lean` proves it with AVX2 only (`Simd` is `HasAvx2`); without AVX2, its fallback to this arithmetic, and keys that hold a decoded form, wait on this quest. VG's key generation was faster too (0.74), but its decapsulation slower (1.25), and a key pair is decapsulated by the code that generated it, so both stay rind's ([the m2 VG epic](/quest/m2/verified-garbage/README.md)).
