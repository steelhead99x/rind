# [L] Public hostile-input parsers and verification/decapsulation entry points are proven panic-free in Lean

## Goal

Every public hostile-input parser (`asn1`, `pkcs8`, `pkcs1`, `sec1`, `spki`, key and point decoders) and verification/decapsulation entry point (`ecdsa`, `ed25519`, `rsa`, `ml_kem`, `ml_dsa`, `slh_dsa`, `hpke`, `oprf`, `vrf`, `frost`, `opaque`, `aead`, `key_wrap`) in `rind` has a Lean theorem over Aeneas's translation proving `∀ s : Slice U8, ∀ e, f s ≠ Result.fail e` (never triggering any Aeneas failure constructor: `.panic`, `.arrayOutOfBounds`, `.integerOverflow`, `.divisionByZero`, or `.undef`, for any arbitrary byte slice of any length), pinned in `Rind/<Arch>/Axioms.lean`. Non-goal: adapter crates outside `rind` or allocator OOM freedom.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ prove total hostile-input panic-freedom in Lean over Aeneas's translation across `rind`'s public parsers and verification/decapsulation entry points as the first step of the panic-freedom epic, followed by the automated clippy-expect guard and site burn-down (rejected: continuing to rely solely on fuzzing and manual review of clippy `reason = "..."` strings; dropping).

- **Exact `PanicFree` predicate:** Aeneas translates out-of-bounds indexing as `.fail .arrayOutOfBounds`, integer overflow as `.fail .integerOverflow`, division by zero as `.fail .divisionByZero`, and explicit `panic!`/`unwrap` as `.fail .panic`. Define `PanicFree` over all Aeneas `Error` constructors (`∀ s : Slice U8, ∀ e, f s ≠ .fail e`, generalized over each entry point's exact translated slice/integer argument types), allowing `.ok` (both Rust `Ok` and `Err` return values) and `.div`, and ruling out every runtime panic/UB failure mode.
- **Audit and close parser and entry-point gaps:** Many existing total-correctness proofs in `proofs/Rind/` already imply panic-freedom on valid inputs or specific DER containers (such as `Rind/Der/` and PR #1557's RSA loading), but leave malformed lengths, trailing bytes, out-of-range coordinates/scalars, or truncated ciphertexts unquantified. Prove `PanicFree` across hostile-input entry points in `high/asn1.rs`, `high/pkcs1.rs`, `high/pkcs8.rs`, `high/sec1.rs`, `high/spki.rs`, `high/ecdsa.rs`, `high/ed25519.rs`, `high/rsa.rs`, `high/frost.rs`, `high/oprf.rs` (`high/oprf/voprf.rs`), `high/opaque.rs`, `high/hpke.rs`, `high/vrf.rs`, `mid/mldsa.rs`, `mid/mlkem.rs`, and `mid/slhdsa.rs`. Any entry point whose full algorithm proof is still pending in `m4/verified` can prove `PanicFree` directly over its opaque low-level calls where those calls never fail for well-typed arguments.
- **Pin and replay:** Pin every top-level `PanicFree` theorem in `Rind/<Arch>/Axioms.lean`, verify under `admin/prove lean` (including `admin/kernel-replay.lean`, `nanoda_bin`, and `con-ron`), and record coverage in `AUDIT.md` and `proofs/README.md`.

## Related

- [RSA SPKI and PKCS#8 key loading are proven](/quest/m4/verified/der-keys-and-ecdsa-signatures.md) - already covers RSA DER container decoding on valid and malformed inputs
- [No pinned theorem rests on hypotheses that cannot hold together](/quest/m4/verified/hypothesis-witnesses.md) - ensures `PanicFree` theorems are non-vacuous
