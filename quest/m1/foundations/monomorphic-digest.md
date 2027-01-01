# [M] Monomorphic typed digest API and non-consuming fork_finish

## Goal

Replace the `&'static Algorithm` function-pointer dispatch table on `rind::digest` with monomorphic generic types parameterized by shared hash marker enums (`digest::{Sha256, Sha384, Sha512, Sha512_256, Sha3_256, Sha3_384, Sha3_512}` and `digest::legacy::{Md5, Sha1}`):

- Expose sealed `digest::Algorithm` (`const OUTPUT_LEN: usize`, `type Output: AsRef<[u8]> + Copy`, hidden inner context/ops), `digest::Context<H>`, `digest::Digest<H>` (`#[must_use]`, exact-sized, no `PartialEq`, with `as_bytes(&self) -> &H::Output`), `digest::digest::<H>(data)`, and non-consuming `digest::Context::<H>::fork_finish(&self) -> Digest<H>` (preserving consuming `finish(self)` and `finish_reset(&mut self)` while eliminating `rind-rustls/src/hash.rs`'s 240-byte context clone and shrinking `hash::Context<H>` from 240 B to 112 B).
- Preserve the `legacy` submodule guard per `docs/architecture.md:25`: `Md5` and `Sha1` live strictly under `rind::digest::legacy`.
- Retire `DigestDispatch.lean` and `DigestAlgorithm.lean` (and their `check_quote` entries) so Aeneas translates `rind::digest` directly.
- Unblock [monomorphic-ecdsa](/quest/m0/monomorphic-ecdsa.md) immediately once this lands, without waiting on monomorphic-aead or [monomorphic-hmac-hkdf-pbkdf2](/quest/m0/monomorphic-hmac-hkdf-pbkdf2.md).

All workspace callers, adapters, tests, benchmarks, `docs/migrating/guide.md`, and digest Lean proofs pass.

Non-goals: keeping `&'static digest::Algorithm` alongside `Context<H>` / `Digest<H>` (one way to do each job per `AGENTS.md`), or monomorphizing `hmac`, `hkdf`, and `pbkdf2` here (owned by [monomorphic-hmac-hkdf-pbkdf2](/quest/m0/monomorphic-hmac-hkdf-pbkdf2.md)).

## Plan

Split from `monomorphic-digest-hmac-hkdf` on 2026-12-28 (`/quest-plan` parallel-unblocking audit) so `rind::digest` runs in parallel with monomorphic-aead (PR `#2970`) and unblocks [monomorphic-ecdsa](/quest/m0/monomorphic-ecdsa.md) directly off `monomorphic-aead`'s critical path.

Decided 2026-12-24 & 2026-12-25 (maintainer, `/quest-plan`):
- ✅ Replace `&'static Algorithm` with monomorphic typed `digest::Context<H>`, `digest::Digest<H>` (`#[must_use]`, exact-sized, no `PartialEq`), `digest::digest::<H>`, and `digest::Context::<H>::fork_finish(&self)` using shared hash marker enums (`Sha256`, `Sha384`, `Sha512`, `Sha512_256`, `Sha3_256`, `Sha3_384`, `Sha3_512`; `legacy::{Md5, Sha1}`) that `hmac`, `hkdf`, `pbkdf2`, and `ecdsa` reuse.

Implementation steps:

1. **Trait and marker design (`rind/src/high/digest.rs`, `rind/src/lib.rs`):**
   - Define uninhabited marker enums `Sha256`, `Sha384`, `Sha512`, `Sha512_256`, `Sha3_256`, `Sha3_384`, `Sha3_512` (re-exported in `rind::digest`) and `Md5`, `Sha1` (re-exported strictly under `rind::digest::legacy`) implementing sealed `digest::Algorithm`. Follow [PR #2699](https://github.com/kixel-ai/rind/pull/2699)'s Aeneas pattern: omit `UnwindSafe` / `RefUnwindSafe` supertrait bounds on the sealed trait (`AeneasVerif/aeneas#1642`), implement both explicitly on `Context<H>` and `Digest<H>` with compile-time `const` assertions and generic-caller tests, and split methods into a subtrait if any method references its own impl (`AeneasVerif/aeneas#1264`).
   - Expose `digest::Context::<H>::fork_finish(&self) -> Digest<H>` directly over `State::finish(&self)` and preserve the 16-byte alignment layout invariant tested in `digest::tests::layout`.
   - Retain a tiny `pub(crate)` untyped buffer helper (`digest::RawDigest`, renamed from the old untyped `Digest` struct) solely for `hmac.rs`, `hkdf.rs`, and `pbkdf2.rs` until [monomorphic-hmac-hkdf-pbkdf2](/quest/m0/monomorphic-hmac-hkdf-pbkdf2.md) deletes it alongside `HmacDispatch.lean` (keeping `hmac`, `hkdf`, and `pbkdf2`'s public APIs untouched in this PR).
   - Keep `ecdsa::PublicKey::verify_digest` / `KeyPair::sign_digest` bridging temporarily if `monomorphic-ecdsa` has not landed yet (e.g. taking `&Digest<H>` or a `pub(crate)` hash-id view on `Digest<H>`), deleted when [monomorphic-ecdsa](/quest/m0/monomorphic-ecdsa.md) lands.
2. **Update workspace callers and adapters:**
   - Update `rind-rustls/src/hash.rs` (using `Context<Sha256>` / `Context<Sha384>` and `fork_finish(&self)`, shrinking `hash::Context<H>` from 240 B to 112 B), plus `rind-ring`, `rind-aws-lc-rs`, `rind-dimpl`, `rind-str0m`, `rind-jsonwebtoken`, `rind-rcgen`, `rind-object-store`, `rind-bench`, `rind-tests`, `fuzz`, and `docs/migrating/guide.md`.
3. **Proofs, TCB reduction, and verification:**
   - Re-extract with Aeneas and prove `digest` over the translated monomorphic Rust across x86_64, aarch64, portable, and MCU; delete `DigestDispatch.lean` and `DigestAlgorithm.lean` and drop their `check_quote` / `admin/lean_foundations.py` entries (updating `HmacDispatch.lean` / `Hkdf.lean` to reference `RawDigest` without rewriting their proofs).
   - Verify `just prove lean --changed`, `admin/ctgrind`, `rind-rustls/tests/allocations.rs`, paired `swole` benchmarks (`digest`, `rustls`), and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Lean proof checking and Aeneas extraction run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Monomorphic typed HMAC, HKDF, and PBKDF2 APIs](/quest/m0/monomorphic-hmac-hkdf-pbkdf2.md) - builds `hmac::Algorithm: digest::Algorithm` on top of this quest and retires `RawDigest` and `HmacDispatch.lean`
- [Monomorphic typed ECDSA API with compile-time digest hash matching](/quest/m0/monomorphic-ecdsa.md) - binds `ecdsa::Scheme::Hash` to `digest::Algorithm` and `digest::Digest<H>` immediately after this lands
- [Every hand model of untranslated Rust is retired](/quest/m4/aeneas-fn-pointers.md) - this quest directly retires `DigestDispatch` and `DigestAlgorithm`
