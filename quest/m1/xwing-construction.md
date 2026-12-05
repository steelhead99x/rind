# [M] X-Wing's KEM composition is proven

## Goal

For the seed and encapsulation coins actually drawn, the X-Wing construction in `mid::xwing` computes the pinned draft's key, ciphertext, and shared-secret bytes, given contracts for the primitives the selected CPU runs. This quest delivers the composition theorem independently of the remaining ML-KEM backend proofs.

## Plan

- Write the deterministic draft algorithms over FIPS 203, RFC 7748 and FIPS 202 in Lean. Check the spec against the draft vectors pinned by `thirdparty/vectors/xwing/REVISION` and the KEM intermediates from `thirdparty/vectors/hpke-pq` that rind's tests already read. [Pinned X-Wing source](https://github.com/dconnolly/draft-connolly-cfrg-xwing-kem/tree/984c2f7a93b8f8d8f8073ebb53f9f4ce50b5babd)
- Prove `mid::xwing` through its X-Wing-specific `Algorithm` methods. Aeneas stops when `MlKem768: Params` or `XWing: Algorithm` instantiates built-in auto traits. Translate independent helpers such as `combiner` and use Lean definitions quote-checked by `admin/prove` for concrete wrappers that hit this limit. Supply the ML-KEM operations as theorem parameters. The generic `high::kem` public wrappers belong to the ML-KEM construction quest and are composed in the aarch64 quest. [Aeneas auto-trait limit](/UPSTREAM.md#aeneas-cannot-translate-an-auto-traits-built-in-impl)
- Relate the expanded key and its public key to the 32-byte seed. Prove that 96 SHAKE256 bytes split into ML-KEM's `d || z` and the X25519 secret, and that the two halves of the 64-byte encapsulation draw supply the ML-KEM message and the ephemeral scalar. Cover the seed returned by generation, public-key serialization and propagation of random-source errors.
- Prove `diffie_hellman_unchecked` from the ladder and the little-endian byte conversion already used in the X25519 proof. X-Wing feeds even a zero DH result into SHA3-256. Prove the digest input is exactly `ss_M || ss_X || ct_X || pk_X || XWingLabel`, with the draft's six label bytes. Keep the original transmitted `ct_X` and `pk_X` bytes in that equality even when distinct encodings give the same ladder result.
- Prove public-key parsing checks the 1,216-byte length and ML-KEM modulus check, accepts every 32-byte X25519 suffix, and that ciphertext parsing checks the 1,120-byte length. For every such ciphertext, including an implicitly rejected ML-KEM half, derive the draft's decapsulation result. Cross-check against the existing libcrux differential cases in `high/kem.rs`.
- State each still-open primitive contract as a theorem parameter. Carry the existing ML-KEM sampling and CPU hypotheses through the callers that need them. Pin the resulting theorems in the target axiom ledgers and document their hypotheses in `proofs/README.md`. [Composition rule](/quest/m4/verified/README.md#composition-rule)

## Related

- [ML-KEM-768's construction](/quest/m4/verified/mlkem-construction.md) - supplies concrete FIPS 203 proofs for the later instantiations
