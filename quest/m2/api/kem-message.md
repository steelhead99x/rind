# [S] ML-KEM encapsulates from a caller-supplied message

## Goal

A caller whose interface hands it the random source, such as the KEM traits' `encapsulate_with_rng`, or a test that replays known-answer vectors, encapsulates ML-KEM with 32 random bytes it supplies, through `rind::kem`'s public API, and the shared secret is FIPS 203's for that message, byte for byte. Nothing changes for the caller that encapsulates with the system random source.

## Plan

`rind::kem` draws ML-KEM's 32-byte message from the system source with no way to supply it. An adapter that ignored the caller's RNG would silently drop the randomness the caller chose, so [rind-kem](/quest/m2/rustcrypto/traits.md) cannot honestly implement `kem` 0.3's `Encapsulate`, and a known-answer replay through the public API is impossible. That quest's adapter waits on this one; this quest does not touch it.

[steelhead99x/rind#162](https://github.com/steelhead99x/rind/pull/162) (`claude/kem-supplied-message`, a fork PR) carries the work. Its measured and tested results: Wycheproof's and ACVP's ML-KEM encapsulation vectors pass through the public type for all three sets; aws-lc-rs decapsulates what a supplied message encapsulates; a dropped `Message` is zero in every byte (`rind/tests/zeroing.rs`); `admin/ctgrind unit --release -- high::kem` runs 18 tests with 0 errors under valgrind; `admin/mutants --in-diff` found one missed mutant (`Debug for Message`), killed by a test added afterwards; and its strict gate (`CI_STRICT=1`) passed. A review by a model other than the writer scored it 9.5/10 with no High or Medium finding.

Decided 2026-11-29 (maintainer, /quest-run): ✅ A, a public `kem::Message` newtype consumed by `Message::encapsulate(key)`, with `EncapsulationKey::encapsulate()` unchanged (rejected: B `encapsulate_with_message`, C a breaking `encapsulate`, D no KEM traits).
Decided 2026-11-29 (maintainer, /quest-run): ✅ its own small quest PR first (rejected: folding it into #896's adapter work).

The design, with the rejected alternatives:

- Add one public type, `kem::Message`, in the shape the repo already uses for caller-supplied secret randomness (`ed25519::Seed`, `ml_dsa::Seed`, `vrf::Seed`, X-Wing's `Seed<A>`): a newtype that wipes on drop.
  - `Message::from_random_bytes(&mut [u8; 32])` takes fresh random bytes and zeroes the caller's array, so the caller keeps no copy to reuse.
  - `Message::encapsulate(self, &EncapsulationKey<A>)` consumes the message, so one message is used once. The type has no `Clone`, `Copy`, `Default`, or public bytes, and its `Debug` prints none.
  - Its docs say the bytes must be fresh, uniform, from a CSPRNG, and never reused, guessable, or attacker-chosen, because the secret derives from them; the type cannot check that.
  - `EncapsulationKey::encapsulate` stays the one way to encapsulate with the system source. `Message` is a value the caller holds, not a second method on the key, and it is not a shim: nothing could do its job without it.
  - Only the public `Message` wipes on drop. `mid::mlkem::Message` stays unwiped, so the message `encapsulate` draws is an unwiped stack temporary, as REVIEW.md says, and `Message::encapsulate` copies its 32 bytes into that type for the call.
- Rejected, so don't raise them again without new evidence:
  - Breaking `encapsulate` to take a random source or a `Message` each call, which is what `quest context`'s "make the breaking change to `foo`" would mean. Every caller that wants the system source then builds one by hand, it breaks `rind-rustls`, `rind-openmls`, `rind-aws-lc-rs`, and the benches for the sake of one adapter, and it makes `rind::rng::RandomSource` public.
  - `EncapsulationKey::encapsulate_with_message(&[u8; 32])`. It is the `foo_with_x` form `quest context` forbids, and a borrowed array can be reused, logged, or kept, so the secret is easy to repeat by accident.
  - Leaving the KEM traits out of the RustCrypto adapter and deleting that line of its quest. The adapter then cannot serve generic code over `kem`, which is what the quest is for.
- No existing public or crate-visible seam does the job: `mid::mlkem`'s `encaps_internal` is `pub(crate)`, and a feature or `doc(hidden)` export of it would be the same second entry point with fewer guards.
- X-Wing's derandomized encapsulation takes a 64-byte seed and HPKE derives its keys separately, so neither reuses this 32-byte type; it stays ML-KEM's.
- It is additive and adds no wire change, so no `!`.

Work to land, as its own quest PR: #162's `Message` with its tests: the vectors for all three sets, same message and key giving the same ciphertext and secret and another message not, aws-lc-rs decapsulating the result, the zeroing test, and `admin/ctgrind` marking the message secret. The traits quest's `rind-kem` then calls `Message::from_random_bytes(&mut m).encapsulate(&key)` on the bytes the trait's `CryptoRng` fills.

## Related

- [rind-kem implements RustCrypto's KEM traits](/quest/m2/rustcrypto/traits.md) - the consumer, `rind-kem`'s `Encapsulate::encapsulate_with_rng`
