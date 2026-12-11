# [L] Split charon/aeneas Funs.lean per algorithm family, parallelize, and cache

## Goal

Break `rind`'s monolithic per-architecture `proofs/Rind/<Arch>/Funs.lean` rebuild cascade by splitting `charon`/`aeneas` extractions into per-algorithm-family namespaces, running extractions in parallel, and caching extracted `{Types,Funs}.lean` artifacts by input hash, so editing one Rust algorithm only invalidates that algorithm's Lean proofs rather than every proof on the architecture.

Non-goals: changing any proven Rust semantics, weakening Aeneas translation checks or axioms, or altering proof coverage.

## Plan

Decided 2026-11-27 (maintainer, `/quest-plan`):
- ✅ Place in `m2`: per `quest/README.md`, `m2` holds proof groundwork that keeps `rind` correct and fast; this is a larger structural refactor (`[L]`) that complements `m0`'s cache work without blocking MoQ's `m1` switch.
- ✅ Split `charon`/`aeneas` extractions into per-algorithm-family namespaces (following `extract_kdf`'s existing pattern) AND parallelize and cache extractions, migrating incrementally family by family without breaking existing proofs (rejected: parallelizing and caching the monolithic `Funs.lean` files without splitting them per family, which still invalidates all proofs on an architecture on any 1-line Rust edit).

Baseline (2026-11-27):
- `admin/prove`'s `extract`, `extract_kdf`, `extract_der`, and `extract_armv7` calls run every `charon` + `aeneas` extraction serially (`X86_64`, `Aarch64`, `X86_64/Kdf`, `Aarch64/Kdf`, `Der`, `Armv7`, `Portable`, `Mcu`, plus `dalek`), and `to_lean` clobbers a single `$out/lean` scratch directory so extractions cannot overlap; parallelizing covers every one of them, or the ones left serial still race the rest on `$out/lean`.
- The loops after the extractions write many `Aarch64`, `Portable`, `Mcu`, and `Armv7` proof files as `sed` copies of `X86_64` ones (`Mcu` of `Portable`). Each family split changes those copy lists and the derived directories' imports in the same commit.
- A per-family namespace renames each family definition (`rind.x86_64.mid.mlkem.*` becomes `rind.x86_64.mlkem.mid.mlkem.*`). A call across extractions uses the actual translated callee from the target's namespace or a model in `FunsExternal.lean` proved against that callee with no new axioms. Shared proof modules split by family too: `X86_64/S2nBignum.lean` proves the P-256 Montgomery wrapper and `KeccakDispatch.lean` imports it, so a P-256 edit would still rebuild SHA-3's proofs. (Found re-reviewing [kixel-ai/rind#1149](https://github.com/kixel-ai/rind/pull/1149).)
- Because `X86_64/Funs.lean` and `Aarch64/Funs.lean` each hold the entire translated Rust surface for that arch, editing a single Rust function (for example in `mlkem`) regenerates the whole `Funs.lean` and forces Lake to re-elaborate every downstream proof module for that architecture (AES-GCM, SHA-2, SHA-3, ChaCha20, P-256, P-384, RSA, Ed25519, ML-KEM).
- Measured 2026-11-27 in [kixel-ai/rind#1176](https://github.com/kixel-ai/rind/pull/1176), building all of `Rind` on a 24-core host: `X86_64/Funs.lean` takes 549 s, 346 s of it elaboration, which Lean runs on one thread, and `Aarch64/Funs.lean` 318 s. With the bignum proofs' chain cut there, the corpus's critical path, 1,117 s, runs through `X86_64/Funs.lean` and then the RSA proofs, so splitting it is now what shortens a full build on a many-core host.

Approach:
1. **Parallelize and content-address `charon`/`aeneas` extractions (landed in [kixel-ai/rind#1182](https://github.com/kixel-ai/rind/pull/1182)):**
   - Each extraction now runs in its own `$out/lean-<name>` directory up to `RIND_PROVE_TRANSLATIONS`, cached via `aeneas_cached`, with ML-KEM extracted as its own family.
2. **Split remaining monolithic `X86_64` and `Aarch64` families out of `Funs.lean`:**
   - Following `extract_kdf` and `extract_family` (`MlKem`), split the remaining six independent algorithm families (`Ed25519`/`X25519`, `P256`/`P384`/`Ecdsa`, `Rsa`, `Aes`/`AesGcm`, `ChaCha`, `Sha3`) incrementally so each commit keeps `admin/prove lean` green with identical theorem statements and zero new axioms.
   - Keep shared foundational primitives (e.g., `Error`, `low::ct`, core hash contracts) in a small shared base extraction or opaque boundary so families do not duplicate heavy definitions, and preserve `admin/prove`'s global-name isolation invariant.
3. **Measure impact:**
   - Measure before/after `admin/prove lean` wall time and CPU seconds for a 1-line edit inside each newly split algorithm family, reporting how many of the ~660 Lean modules in `proofs/Rind/` re-elaborate before vs after.

Progress (2026-11-28, [kixel-ai/rind#1182](https://github.com/kixel-ai/rind/pull/1182)):
- Landed: ML-KEM is a family of its own on x86_64 and aarch64 (`extract_family`, `family_lean`, `proofs/Rind/X86_64/MlKem/{Types,Funs}External.lean`, written for aarch64 too). Translations run Aeneas in parallel, each in its own `$out/lean-<name>`, up to `RIND_PROVE_TRANSLATIONS` at once (by default one per 4 GiB of memory and at most one per CPU, which would be three on a 16 GB host; `prove.yml`'s hosted lean job sets two), and install only what changed. Each family is its own `aeneas_cached` entry, so it shares through whatever store `cached` reads, [kixel-ai/rind#1180](https://github.com/kixel-ai/rind/pull/1180)'s included, with no key of its own.
- Measured on a 24-core host shared with other agents: a one-line comment in `rind/src/mid/mlkem.rs` took `admin/prove lean` from 14:19 wall and 4,114 CPU-s, rebuilding 203 Lean modules (both targets' `Funs` and everything above them), to 6:08 and 734 CPU-s, rebuilding 16 (the two ML-KEM translations, their proofs, and `Axioms`). Up to the end of `lake build`: 602 s to 112 s. An unchanged run: 4:49 to 4:27. The `SimdVectors.lean` check accounted for 230 to 257 seconds in those runs. A separate follow-up can measure whether import, elaboration, or `#guard` evaluation takes most of that time, then explore caching in Lake. Each host still needs vectors generated for its own CPU.
- Charon still runs for every translation, about 5 s each once its target directory is warm, taking turns on Cargo's lock while Aeneas runs.
- Next, roughly by payoff: Ed25519 (its 1,024-word tables elaborate in the target's `Funs`), P-256 and P-384 with ECDSA (their generator tables, the largest literals there), RSA (x86_64 and portable, on the critical path [kixel-ai/rind#1176](https://github.com/kixel-ai/rind/pull/1176) measured), AES and AES-GCM, ChaCha20 and ChaCha20-Poly1305, and SHA-3's sponge, which ML-KEM reaches from the target. The hashes, HMAC, and the error types stay in the target's translation, which every family reaches.
- What the next family will meet, as ML-KEM did:
  - Items only the family reached leave the target's translation and come with the family, such as `core.marker.PhantomData` and `ct_copy` for ML-KEM. One two families share must stay in the target's: start it from there.
  - The family translates the error types, whose constructors it builds, and `family_lean` compares shared declarations before dropping them. Two siblings' `@[discriminant]` instances would take the same global name (`instDiscriminantKeyFormatErrorIsize_1`, with HKDF's). The slice equality dictionary also matches after Lean verifies the explicitly generated inequality field is the target's default.
  - A constant the target translates as a value, the family, which leaves it opaque, reads as a computation: its `FunsExternal` gives it with a `@[step]` spec, and a proof stepping over it takes one more `step` (`SHAKE_PAD_BYTE`).
  - Hand models (`Dispatch`, `EcdsaDispatch`, `RsaDispatch`, and the like) build on the target's translation, and a translation cannot call a model built on itself, so a family whose Rust calls a model needs its own pass above that model, as HKDF's does. `S2nBignum.lean` states axioms about translated wrappers in `low::<arch>::adx_mux`, which Ed25519 and the curves call: they stay in the target's translation.
  - The proofs `open rind.<arch>.<family>`; the target's names win over the family's where both exist.

## Related

- [Aeneas translation cache and SSH-shared Lake outputs](https://github.com/kixel-ai/rind/pull/1138) - shared cross-host cache work
- [rind's HOL Light proofs are ported to Lean](/quest/m5/verified/hol-light-to-lean.md) - porting ~54k lines of x86_64/aarch64 HOL Light proofs to Lean will also benefit from split extractions
