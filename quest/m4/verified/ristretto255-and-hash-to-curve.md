# [L] ristretto255 and hash-to-curve are proven

## Goal

`mid/ristretto255.rs` (RFC 9496) and `mid/hash_to_curve.rs` (RFC 9380 for P-256, P-384, P-521, Edwards25519, and ristretto255) are formally proven in Lean via Aeneas over s2n-bignum's proven field and point arithmetic on x86_64 and aarch64, providing the verified foundation for ECVRF, OPRF/VOPRF, FROST, SPAKE2+, and OPAQUE.

## Plan

Decided 2026-11-28 (maintainer, `/quest-plan`): ✅ split protocol and group proofs into four quests starting with `ristretto255 + hash-to-curve` as the shared foundation (rejected: one quest per individual protocol; one combined umbrella quest).

- Translate `rind/src/mid/ristretto255.rs` and `rind/src/mid/hash_to_curve.rs` through Aeneas to Lean over the already-proven s2n-bignum field/point axioms (`Edwards25519`, `P256`, `P384`, and `P521` once `/quest/m4/verified/p521.md` lands).
- Prove:
  - RFC 9496 `ristretto255`: canonical decoding (including exact refusal of non-canonical encodings and invalid square roots), encoding, equality (`X1*Y2 == Y1*X2` or `Y1*Y2 == X1*X2`), Elligator2 map (`from_uniform_bytes`), and scalar multiplication (on x86_64 without ADX and on Zen 3, curve25519-dalek's AVX2 formulas, which [the AVX2 multiplication proof](/quest/m4/verified/ristretto255-avx2-mul.md) proves);
  - RFC 9380 `hash-to-curve`: `expand_message_xmd` (over proven SHA-256/SHA-384/SHA-512), `hash_to_field`, simplified SWU (`map_to_curve_simple_swu`), Elligator2, cofactor clearing, and `hash_to_curve` / `encode_to_curve` for every supported suite.
- Pin the exported group and hash-to-curve theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`.

## Related

- [The AVX2 multiplication proof](/quest/m4/verified/ristretto255-avx2-mul.md) - proves ristretto255's scalar multiplication where x86_64 runs it on AVX2
- [P-521 is proven](/quest/m4/verified/p521.md) - discharges the P-521 curve axioms used by P-521 hash-to-curve
