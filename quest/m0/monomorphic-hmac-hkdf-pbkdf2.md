# [L] Monomorphic typed HMAC, HKDF, and PBKDF2 APIs

## Goal

Replace the `&'static Algorithm` function-pointer dispatch tables on `rind::hmac`, `rind::hkdf`, and `rind::pbkdf2` with monomorphic generic types parameterized by the shared hash markers introduced by [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md) (`digest::{Sha256, Sha384, Sha512}` and `digest::legacy::Sha1`, re-exported strictly under `{hmac,hkdf,pbkdf2}::legacy` per `docs/architecture.md:25`):

- `hmac::Key<H>`, `hmac::Context<H>` (adding constant-time streaming `verify(self, expected: &[u8]) -> Result<(), Error>` and `verify_reset(&mut self, expected: &[u8]) -> Result<(), Error>`), `hmac::Tag<H>` (`#[must_use]`, exact-sized, redacted `Debug`, no `PartialEq`, constant-time `verify(&self, expected: &[u8])` and compile-time-bounded `verify_truncated<const N: usize>(&self, expected: &[u8; N])` enforcing `const { assert!(N >= 4 && N <= H::OUTPUT_LEN) }` so network input can never choose a short or empty prefix, wiped on drop with `ZeroizeOnDrop`), `hmac::sign::<H>(&key, data)`, and `hmac::verify::<H>(&key, data, tag)`, reusing `digest::{Sha256, Sha384, Sha512}` and `digest::legacy::Sha1` via a sealed `hmac::Algorithm: digest::Algorithm` subtrait.
- `hkdf::Salt<H>` and `hkdf::Prk<H>` reusing the same `hmac::Algorithm` markers, replacing `Prk::new(&[u8])` with `Prk::<H>::from_uniform_bytes(bytes: &H::Output) -> Self` (and `rind::hkdf::legacy::prk_from_slice<H: Algorithm>(bytes: &[u8]) -> Prk<H>` solely for `rind-ring`/`rind-aws-lc-rs` `Prk::new_less_safe` parity), with `Prk::<H>::expand<K: KeyType>(&self, info: &[&[u8]]) -> K` (implemented directly on the five output key types `aead::Key<A>`, `aead::quic::HeaderProtectionKey<A>`, `aead::RandomizedNonceKey`, `hmac::Key<H>`, and `hkdf::Prk<H>`, called as `prk.expand::<aead::Key<Aes128Gcm>>(info)` with no value argument) and `expand` / `fill` computing each block directly over `&self.0.inner` / `&self.0.outer` using concrete `H::Context` on the stack with halving-recursive `update_parts` (eliminating the 576-byte `hmac::Streaming` frame, `HmacKey` clone, and 4–6 indirect calls per TLS 1.3 `HkdfLabel`, bounding stack depth to `<= 64` frames for any `info` part count, and staying 100% Aeneas-translated with zero hand models).
- `pbkdf2::Secret<H>` reusing `hmac::Algorithm` markers (dropping `PBKDF2_HMAC_*` statics).
- Retire `HmacDispatch.lean` (and its `check_quote` entries) and the temporary `digest::RawDigest` bridge from [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md) so Aeneas translates HMAC/HKDF/PBKDF2 dispatch directly.
- Shrink `rind-rustls` handshake footprint (`Expander<H>`: 168 B → 80 B for SHA-256 across 22 allocations).

All workspace callers, adapters, tests, benchmarks, `docs/migrating/guide.md`, and Lean proofs pass.

Non-goals: keeping `&'static Algorithm` alongside the typed API (one way to do each job per `AGENTS.md`), adding new 2-way AMD/ARM HMAC key-setup assembly, changing `rind::digest` (completed by [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md)), or changing `rind::hpke`'s RFC 9180 runtime-negotiated suite descriptors (HPKE dispatches internally onto `hkdf::Prk<H>`).

## Plan

Split from `monomorphic-digest-hmac-hkdf` on 2026-12-28 (`/quest-plan` parallel-unblocking audit) so [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md) runs immediately in parallel with monomorphic-aead and unblocks [monomorphic-ecdsa](/quest/m0/monomorphic-ecdsa.md) directly.

Decided 2026-12-24 (maintainer, `/quest-plan`):

- ✅ Replace `&'static Algorithm` with monomorphic typed APIs across `aead`, `digest`, `hmac`, `hkdf`, and `pbkdf2` matching `rind::kem`'s marker-type pattern, plus `digest::Context::<H>::fork_finish(&self)` (rejected: keeping `&'static Algorithm` everywhere; monomorphic `aead` only; adding a crate-internal `expand_block` fn pointer to `hmac::Ops<H>` while keeping `&'static Algorithm`; adding 2-way AMD/ARM HMAC assembly).
- ✅ Reuse shared hash marker types (`Sha1`, `Sha256`, `Sha384`, `Sha512`) across `digest`, `hmac`, `hkdf`, and `pbkdf2`, and return exact-sized `Digest<H>` / `Tag<H>` wrappers (preserving redacted `Tag` `Debug` and no accidental non-CT `PartialEq`) rather than separate per-module markers or raw `[u8; N]` (rejected: separate per-module algorithm markers).

Amended 2026-12-25 (backlog cleanup):

- ✅ Promote this quest and monomorphic-aead from `m4/api-cleanup/` into `m1/foundations/` so `AeadDispatch`, `QuicDispatch`, `DigestDispatch`, `DigestAlgorithm`, and `HmacDispatch` retire directly in `m1` instead of holding `m1` TLS 1.3 `✓` rows behind `m4`.

Amended 2026-12-25 (maintainer, `/quest-plan`):

- ✅ Add constant-time `hmac::Context::<H>::verify` / `verify_reset` and `hmac::Tag::<H>::verify` / `verify_truncated<const N: usize>(&self, expected: &[u8; N])` (with compile-time `N >= 4 && N <= H::OUTPUT_LEN` floor), mark `Digest<H>` and `Tag<H>` `#[must_use]`, wipe `hmac::Tag<H>` on drop (`Drop` + `ZeroizeOnDrop` + `tests/zeroing.rs`), and clarify `AGENTS.md`'s wiping rule to cover PRF outputs (rejected: keeping `hmac::Tag` unwiped; omitting streaming `Context::verify`; variable-length slice `verify_prefix`).

Amended 2026-12-29 (maintainer, `/quest-plan` 24h PR audit):

- ✅ Fold `hkdf::Prk::<H>::from_uniform_bytes(&H::Output)` + `hkdf::legacy::prk_from_slice` directly into this unstarted quest (deleting the separate `hkdf-prk-safe-constructor` quest from `#3145` to eliminate a second breaking pass and proof re-extraction; rejected: keeping a separate follow-up quest).

Amended 2026-12-29 (`/quest-import`, [#3157](https://github.com/kixel-ai/rind/issues/3157), culprit [PR #2659](https://github.com/kixel-ai/rind/pull/2659) `64f3ee349`):

- ✅ Replace `update_parts`'s linear recursion in `rind/src/high/hkdf.rs` with halving recursion `(i, n/2)` / `(i + n/2, n - n/2)` proved via `rind.joinedRange` from `proofs/Rind/Parts.lean` (landed by monomorphic-aead / [PR #2970](https://github.com/kixel-ai/rind/pull/2970)) inside this quest, bounding stack depth to `<= 64` frames for any `usize` part count while staying Aeneas-translatable under `AeneasVerif/aeneas#1186` and avoiding double 4-target Aeneas extraction (rejected: capping `info.len()`, waiting for `AeneasVerif/aeneas#1186`, or landing a standalone pre-monomorphic fix).

Amended 2026-12-31 (maintainer, `/quest-plan` release-readiness audit): ✅ promote from `m1/foundations/` into `m0` as a `rind` `0.6.0` release blocker (holding `0.6.0` for the remaining monomorphic/RSA breaking API wave and `#3157`, waiting on claimed [PR #3152](https://github.com/kixel-ai/rind/pull/3152) in `m1` rather than moving claimed `monomorphic-digest.md`).

Implementation steps:

1. **HMAC trait and wiping (`rind/src/high/hmac.rs`):**
   - Implement sealed `hmac::Algorithm: digest::Algorithm` for `Sha1`, `Sha256`, `Sha384`, `Sha512`, re-exporting `Sha256`, `Sha384`, `Sha512` at the top level of `hmac`, `hkdf`, and `pbkdf2` and re-exporting `Sha1` strictly under `hmac::legacy::Sha1`, `hkdf::legacy::Sha1`, and `pbkdf2::legacy::Sha1` (preserving the `legacy::` guard in `rind/src/lib.rs:512,567,602` and `docs/migrating/guide.md`). Follow [PR #2699](https://github.com/kixel-ai/rind/pull/2699)'s Aeneas pattern (`UnwindSafe`/`RefUnwindSafe` implemented explicitly on public wrappers with compile-time assertions).
   - Keep `hmac::Key<H>` and `hmac::Context<H>` wiping on drop (`zeroise_value`), and wipe `hmac::Tag<H>` on drop too (adding `hmac::Tag<H>` to `rind/src/zeroize_on_drop.rs` and `rind-tests/tests/zeroing.rs`, running `admin/drop-manifest --fix`, and updating `AGENTS.md`'s wiping bullet for PRF outputs). Add `hmac::Context::<H>::verify` / `verify_reset` and `hmac::Tag::<H>::verify` / `verify_truncated<const N: usize>(&self, expected: &[u8; N])` (constant-time via `constant_time::verify`, with `const { assert!(N >= 4 && N <= H::OUTPUT_LEN) }`), and mark `Tag<H>` `#[must_use]`.
   - Delete the temporary `digest::RawDigest` bridge left by [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md).
2. **Direct monomorphic HKDF-Expand and safe `Prk` constructor (supersedes per-op `hmac::Ops` fast path):**
   - In `rind/src/high/hkdf.rs` and `rind/src/lib.rs`, make `Salt<H>` wrap `hmac::Key<H>` and `Prk<H>` wrap `hmac::Key<H>`, replace `Prk::<H>::new(&[u8])` with `pub fn from_uniform_bytes(bytes: &H::Output) -> Self` (adding a `compile_fail` doctest confirming `&[0u8; 16]` fails for `Sha256`), and export `rind::hkdf::legacy::prk_from_slice<H: Algorithm>(bytes: &[u8]) -> Prk<H>` for `rind-ring` / `rind-aws-lc-rs`'s `Prk::new_less_safe` parity (routing native callers `rind/src/high/hpke.rs` and `rind-rustls/src/hmac.rs` through `from_uniform_bytes`).
   - Compute each HKDF-Expand block in `Prk::<H>::expand_into` directly on a stack-local concrete `H::Context` initialized from `self.0.inner.resume()`, feeding previous block + `update_parts(info)` + `[counter]`, then finishing directly through `self.0.outer.finish_with(...)` — zero `hmac::Streaming` enum, zero `HmacKey` clone, zero indirect calls, and 100% Aeneas-translatable. Keep `write_blocks` bounded at `<= 255` recursive frames (`rind/src/high/hkdf.rs:101-120,128-145`), and replace `update_parts`'s linear recursion (`rind/src/high/hkdf.rs:158-180`) with halving recursion over `(i, n / 2)` and `(i + n / 2, n - n / 2)` (matching `rind/src/mid/util.rs`'s `total_len_from` from [PR #2970](https://github.com/kixel-ai/rind/pull/2970)) so stack depth is `<= 64` frames for any `usize` part count while staying Aeneas-translatable under `AeneasVerif/aeneas#1186` (`UPSTREAM.md:269`). Add debug-safe large-part-count tests (including 65,536 one-byte parts on a 2 MiB debug stack) and partition-parity tests (against a single joined slice, empty slices, and varied splits) in `rind/src/high/hkdf/test.rs`.
   - Replace `hkdf::KeyType`'s value-taking `expand(info, key_type: L)` (and the temporary `PhantomData` AEAD bridge from monomorphic-aead) with `pub fn expand<K: KeyType>(&self, info: &[&[u8]]) -> K` where `KeyType: sealed::Sealed + Sized` has `const KEY_LEN: usize` and `fn from_bytes(_: Internal, bytes: &[u8]) -> Self`, implemented directly on all five output key types: `aead::Key<A>`, `aead::quic::HeaderProtectionKey<A>`, `aead::RandomizedNonceKey`, `hmac::Key<H>`, and `hkdf::Prk<H>`.
3. **PBKDF2 and internal callers (`hpke`, `signature`, `mlkem`, `mldsa`):**
   - Make `pbkdf2::Secret<H: hmac::Algorithm>` generic over `H` (`pbkdf2::Secret::<Sha256>::new(secret)`).
   - Update `rind/src/high/hpke.rs` to dispatch its RFC 9180 `Kdf` internally onto `hkdf::Salt<Sha256/384/512>` / `hkdf::Prk<...>`, keeping HPKE's public API unchanged.
   - Update `rind-rustls` (`src/hmac.rs` using `Expander<Sha256>`/`Expander<Sha384>` and TLS 1.2 `hmac::Key<H>`), plus `rind-ring`, `rind-aws-lc-rs`, `rind-dimpl`, `rind-str0m`, `rind-jsonwebtoken`, `rind-rcgen`, `rind-object-store`, `rind-bench`, `rind-tests`, `fuzz`, and `docs/migrating/guide.md`.
4. **Proofs, TCB reduction, and verification:**
   - Re-extract with Aeneas (`proofs/extract/{x86_64,aarch64,portable,shared}.toml` plus `proofs/extract/mcu.toml` for `hmac`) and prove `hmac` across x86_64, aarch64, portable, and MCU, and `hkdf` (re-proving `update_parts_spec` and `finish_block_spec` in `proofs/Rind/X86_64/Hkdf.lean:151-226` over `rind.joinedRange` from `proofs/Rind/Parts.lean`, propagated via `proofs/copies.toml:262,400,697`) and `pbkdf2` across x86_64, aarch64, and portable; delete `HmacDispatch.lean` and drop its `check_quote` / `admin/lean_foundations.py` entries.
   - Verify `cargo nextest run -p rind -- high::hkdf` (unoptimized `dev` profile, exercising the 2 MiB debug stack), `just test hash` (which covers `hkdf` in `rind` and `rind-tests`, including Wycheproof vectors), `just prove lean --changed`, `admin/bench-report check`, `admin/ctgrind`, `rind-tests/tests/zeroing.rs`, `rind-rustls/tests/allocations.rs`, paired `swole` benchmarks (`hmac`, `hkdf`, `pbkdf2`, `rustls`), and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Lean proof checking and Aeneas extraction run on Linux (`azure-x64` or `azure-arm`)

## Waiting

- kixel-ai/rind: [PR #3152](https://github.com/kixel-ai/rind/pull/3152) ([monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md)) lands on `main`, introducing the shared `digest::Algorithm` hash markers (`Sha256`, `Sha384`, `Sha512`, `legacy::Sha1`) that `hmac::Algorithm` extends. Check with `gh pr view 3152 --repo kixel-ai/rind --json state`.

## Closes

- [#3157](https://github.com/kixel-ai/rind/issues/3157)

## Related

- [Monomorphic typed digest API and non-consuming fork_finish](/quest/m1/foundations/monomorphic-digest.md) - introduces the shared `digest::Algorithm` hash markers
- [Verify rind's pre-1.0 public API surface end-to-end](/quest/m0/verify-pre-1-0-api.md) - closing `0.6.0` API verification sweep waiting on this quest
- [Every hand model of untranslated Rust is retired](/quest/m4/aeneas-fn-pointers.md) - this quest directly retires `HmacDispatch`
