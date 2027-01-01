# [S] Restate chosen-salt RSA PSS PanicFree claims via WP.spec and remove panic-guard do-block special cases

## Goal

Restate the 12 chosen-salt RSA PSS `PanicFree` conjuncts across `x86_64`, `aarch64`, `portable`, and `mcu` over single translated Rust functions using `WP.spec` postconditions, delete `admin/panic-guard`'s `do`-block special-case machinery, and fail closed if any `PanicFree` claim targets `Aeneas.Std.bind`.

Non-goals: continuing draft [PR #3304](https://github.com/kixel-ai/rind/pull/3304) (Approach 1, superseded by this quest per maintainer decision), adding a Lean `Expr` bind-chain call inventory to `admin/panic-guard.lean`, weakening any RSA PSS panic-freedom theorem or ratchet rule, or altering hand-model handling for non-`Aeneas.Std.bind` claims.

## Plan

Decided 2027-01-01 (Maintainer, `/quest-import` `#3303`): ✅ take Approach 2 — restate the 12 chosen-salt RSA PSS claims via `WP.spec` postconditions over single translated Rust functions, delete `admin/panic-guard`'s `do`-block special-case code, and fail closed on `Aeneas.Std.bind` claims, superseding draft [PR #3304](https://github.com/kixel-ai/rind/pull/3304) (rejected: Approach 1 continuing draft PR `#3304` plus a stacked Lean `Expr` bind-chain call-inventory PR; skipping `#3303`).

Verified evidence in current `main`:
- All 12 `function = "Aeneas.Std.bind"` entries (the only non-`rind.*` function entries among all 1,007 `[[theorem]]` entries in `proofs/panic-guard.toml`) live at `proofs/panic-guard.toml:4251-4382`, coming from 4 hand-authored target files:
  - `proofs/Rind/X86_64/PanicFree.lean:124-136,159-175` (inside `-- COPY-BEGIN x86_64` / `-- COPY-END x86_64` at lines `86-231`, `proofs/copies.toml:269`; see `rsa_spki_verify_panic_free` `WP.spec` precedent at `proofs/Rind/X86_64/PanicFree.lean:199-208`).
  - `proofs/Rind/Aarch64/Rsa.lean:136-152,164-180`.
  - `proofs/Rind/Portable/PanicFree.lean:50-62,81-97`.
  - `proofs/Rind/Mcu/RsaPanicFree.lean:40-52,71-87`.
- Translated Rust items: `rind/src/high/signature/rsa.rs:121-135` (`VerificationAlgorithm::pss_sha{256,384,512}`) and `rind/src/high/signature/rsa.rs:382` (`PublicKey::verify`).
- Existing `WP.spec` support: `admin/panic-guard.lean:97-117` already extracts `WP.spec` (emitting `kind = "spec"` for the outer call, subject to `c.kind == "PanicFree" || functions.contains c.function` at line `155`) and descends into its postcondition lambda (lines `111-116`), binding `returned : call = ok x` into premises (tested by `nested_panic_free` in `admin/panic-guard-fixture.lean:56-58` and `admin/panic-guard:669-670`).

Implementation steps:

1. **Restate all 12 chosen-salt RSA PSS claims over single translated Rust functions (keeping existing theorem names):**
   - Across `proofs/Rind/X86_64/PanicFree.lean:124-136,159-175`, `proofs/Rind/Aarch64/Rsa.lean:136-152,164-180`, `proofs/Rind/Portable/PanicFree.lean:50-62,81-97`, and `proofs/Rind/Mcu/RsaPanicFree.lean:40-52,71-87`, replace each `PanicFree (do let algorithm ← VerificationAlgorithm.pss_sha* salt; PublicKey.verify pk algorithm message signature)` conjunct with **both**:
     1. `PanicFree (VerificationAlgorithm.pss_sha* salt)` (required so `VerificationAlgorithm.pss_sha*` itself emits `kind = "PanicFree"` and stays pinned by the `bare` entry-point ratchet at `admin/panic-guard:844-848`; without it, `admin/panic-guard.lean:155` drops the outer `WP.spec` row when `pss_sha*` has no `#[expect(...)]` site, and a later weakening to `∀ algorithm, pss_sha* salt = ok algorithm → PanicFree (PublicKey.verify ...)` would emit an identical manifest entry and silently lose `pss_sha*`'s panic-freedom), and
     2. `VerificationAlgorithm.pss_sha* salt ⦃ algorithm => PanicFree (PublicKey.verify pk algorithm message signature) ⦄` (following the `rsa_spki_verify_panic_free` precedent at `proofs/Rind/X86_64/PanicFree.lean:199-208`).
   - Keep the existing theorem names (`rsa_sha256_any_salt_1024_verify_panic_free`, `rsa_sha256_verify_panic_free`, `rsa_sha512_verify_panic_free`) so existing non-vacuity witness checks in `Checks/RsaWitnesses.lean`, `RsaWitnesses.lean`, and `proofs/required-witnesses.txt` continue to cover them on all four targets.
2. **Preserve ratchet specificity for postcondition-bound arguments (do not weaken `Rust.replaces`):**
   - `Rust.replaces` (`admin/panic-guard:898-903`) ignores theorem names when `new.function == old.function` and treats any fresh `fixed = ()` claim as replacing any lost claim on that function. A naive `WP.spec` restatement gives `PublicKey.verify pk algorithm message signature` `fixed = ()` (since `algorithm` is a bound variable), which would allow a fresh chosen-salt claim to excuse dropping an unrelated `PublicKey.verify` claim (e.g., `PKCS1_SHA256`) or allow a reworded `pss_sha512` claim to replace a dropped `pss_sha384` claim.
   - Make the guard distinguish these claims by their producing call: either have `admin/panic-guard.lean` (`fixedArgs` / `claims`) record the producing call (e.g., `VerificationAlgorithm.pss_sha384 salt`) in `fixed` whenever an argument is bound by a `returned : call = ok arg` premise, or have `Rust.replaces` compare the producing calls in `returned` premises so a `returned`-constrained claim cannot replace a differently constrained claim or (under a different theorem name) an unconstrained `fixed = ()` claim. Note that `admin/panic-guard:902-903` (`or named and not old.fixed`, tested by `test_a_claim_needs_a_reason_to_change` at `admin/panic-guard-test:340-351`) intentionally allows narrowing a `fixed = ()` claim under the *same* theorem name when a `[[change]]` reason is supplied; preserve that existing contract (never allowing cross-name replacement of `fixed = ()` or any swap between differently constrained claims).
   - Add negative unit tests in `admin/panic-guard-test` proving: (a) a fresh `WP.spec` chosen-salt `PublicKey.verify` claim cannot replace a dropped `PublicKey.verify` claim with a fixed constant algorithm (such as `PKCS1_SHA256`), (b) a reworded `pss_sha512` claim cannot replace a dropped `pss_sha384` claim, and (c) a fresh `returned`-constrained claim under a different theorem name cannot replace an unconstrained `fixed = ()` claim.
3. **Delete `do`-block special cases and fail closed on `Aeneas.Std.bind`:**
   - Remove the `do`-block special-case branches in `admin/panic-guard`: `Rust.has` (`admin/panic-guard:875-877` `do`-block path, preserving the existing `rind.*` hand-model check since all other 995 entries in `proofs/panic-guard.toml` are `rind.*`) and `Rust.replaces` (`admin/panic-guard:904-908`).
   - Remove the `pp.fieldNotation.generalized false` workaround in `admin/panic-guard.lean:156-158`.
   - Add a fail-closed check in the extractor/`refresh` path (`admin/panic-guard.lean` and/or `admin/panic-guard`) and in `check()` on the committed manifest—**not** in `read()`, because `admin/panic-guard ratchet origin/main` parses `origin/main`'s base manifest (which still contains the 12 `Aeneas.Std.bind` entries) with `read()`—rejecting any `PanicFree` claim whose head function is `Aeneas.Std.bind` with a clear error pointing to `WP.spec` postconditions.
   - Remove `method_panic_free` from `admin/panic-guard-fixture.lean:46-51` and `admin/panic-guard:666`, update `admin/panic-guard-test:385-433`, and add a negative fixture/unit test proving `Aeneas.Std.bind` claims are rejected fail-closed (`AGENTS.md`).
4. **Regenerate manifest and validate:**
   - Run `just prove lean --changed` and regenerate `proofs/panic-guard.toml` with a `[[change]]` entry explaining the restatement from `Aeneas.Std.bind` `do`-blocks to single-function `PanicFree` + `WP.spec` postconditions (confirming zero `function = "Aeneas.Std.bind"` entries remain).
   - Because deleting the `do`-block branches causes `Rust.has` to treat the old `Aeneas.Std.bind` entries as gone during the migration commit, explicitly list all 12 old-to-new claim pairs (4 targets × 3 PSS hashes, covering both `PanicFree (pss_sha*)` and `WP.spec`-scoped `PublicKey.verify`) in the implementation PR body and verify every one in the manifest diff.
   - Run `admin/panic-guard-test`, `admin/panic-guard check`, `admin/panic-guard ratchet origin/main`, `just prove lean --changed`, and `just ci`.
   - Note in the implementation PR body that it supersedes draft [PR #3304](https://github.com/kixel-ai/rind/pull/3304).

## Closes

- [#3303](https://github.com/kixel-ai/rind/issues/3303)

## Related

- [Total hostile-input panic-freedom is machine-checked in Lean](/quest/m2/tcb/panic-freedom/README.md) - parent panic-freedom epic defining `PanicFree` and the automated guard
- [Close false-green holes in zeroing tests, panic-lints, and constant-time gates](/quest/m0/fix-false-green-zeroing-panic-and-ct-gates.md) - sibling gate-hardening quest
