# [M] ML-KEM's portable arithmetic is proven

## Goal

ML-KEM-768 key generation and decapsulation, and encapsulation's fallback where VG's sampler reaches its bound, earn the ✓ on x86_64 CPUs without AVX2: rind's Rust port of mlkem-native's portable C polynomial arithmetic, which runs there and on armv7, is proven against FIPS 203.

## Plan

- Runs: `low/generic/mlkem_poly.rs` (the NTT, inverse NTT, base multiplication, Barrett and Montgomery reductions, byte encoding, and rejection sampling), under the same construction, over s2n-bignum's proven single-state Keccak-f on x86_64. mlkem-native's CBMC proofs cover only memory safety and coefficient bounds of its C, not this port.
- Route: Aeneas to Lean against the same FIPS 203 spec as the construction, stating each function's contract as s2n-bignum's routines state theirs, so the construction's proof takes either.
- armv7 also needs its Keccak-f, OpenSSL's `keccak1600-armv4` assembly, which [armv7's Keccak-f proof](/quest/m5/verified-armv7/keccak.md) covers.
- ML-KEM-768's encapsulation runs pyca/verified-garbage's code there instead. `proofs/Rind/X86_64/MlKemVgEncaps.lean` proves it with AVX2 only (`Simd` is `HasAvx2`); without AVX2, its fallback to this arithmetic, and keys that hold a decoded form, wait on this quest. VG's key generation was faster too (0.74), but its decapsulation slower (1.25), and a key pair is decapsulated by the code that generated it, so both stay rind's ([the m2 VG epic](/quest/m2/verified-garbage/README.md)).
