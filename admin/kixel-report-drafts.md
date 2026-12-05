# kixel-ai/rind report drafts

Drafts only, for [kixel-reports](/quest/m2/kixel-reports.md). Nothing here is posted until the maintainer has approved the text of each draft. Then, as decided on 2026-12-05 ([steelhead99x/rind#432](https://github.com/steelhead99x/rind/pull/432)), an agent files the public issues and the maintainer files the private advisories himself ([CONTRIBUTING.md](/CONTRIBUTING.md#upstream), [kixel-ai/rind#1516](https://github.com/kixel-ai/rind/pull/1516)). Once a draft is posted, link the issue from its quest bullet and delete the draft here; delete this file once every draft is posted or dropped. [upstream-report-drafts](/admin/upstream-report-drafts.md) holds the drafts for every other upstream.

Each draft was checked on 2026-12-05 against kixel-ai/rind `main` at 5b877a5b, and its `file:line` references are to that revision. The fork's `main` (d9da65e4) is byte-identical to that revision in the files the rind-openssl and rind-signature drafts cite and in `rind-aws-lc-rs/src/spki.rs`. Its `rind-aws-lc-rs/src/agreement.rs` and `signature.rs` differ elsewhere, since the fork still has the `fips` feature that kixel-ai/rind#1477 dropped, but they make the same copies. Searches of kixel-ai/rind's issues and pull requests for each finding's keywords found no report. Recheck each draft against upstream's `main`, and search its tracker again, on the day it is posted.

[SECURITY.md](/SECURITY.md) counts a panic, or a cost the input can make unbounded, and a secret-dependent branch, as vulnerabilities, to be reported privately through [kixel-ai/rind's advisory form](https://github.com/kixel-ai/rind/security/advisories/new), never in a public issue. Each draft's **Route** line says which way it goes: each also names the rule that decided it, from AGENTS.md, CONTRIBUTING.md#upstream and SECURITY.md. Drafts 1, 3, 5, 6 and 9 go as private advisories, and 2, 4, 7 and 8 as public issues, with 8 (and 7, if read as an offer) waiting on a conflict with CONTRIBUTING.md's route for offers. kixel-ai/rind has no `UPSTREAM.md` entry, since it is the upstream the fork syncs from, so each report is linked from its quest bullet only, and a private advisory only once it is public.

Each draft ends with a `(Written by …)` line naming the model that wrote it. Replace it with the posting session's own footer when posting.

## Triage

| Finding | Status on upstream `main` 5b877a5b |
| --- | --- |
| rind-openssl, ECDH short buffers | fixed by [kixel-ai/rind#1399](https://github.com/kixel-ai/rind/pull/1399): `derive` copies `min(outlen, len)` and refuses only a zero `outlen`; dropped |
| rind-openssl, curve-name case | fixed by [kixel-ai/rind#1399](https://github.com/kixel-ai/rind/pull/1399): `Curve::from_name` folds case for the short names; dropped |
| rind-openssl, unreadable `kdf-type` | still applies; [draft 1](#1-rind-openssl-a-kdf-type-that-is-not-a-utf-8-string-is-ignored) |
| rind-openssl, P-521 DER maximum | still applies; [draft 2](#2-rind-openssl-p-521-signing-wants-a-141-byte-buffer-where-openssl-reports-139) |
| rind-openssl, `priv` import scratch | still applies; [draft 3](#3-rind-openssl-importing-priv-copies-the-whole-parameter-before-checking-its-length) |
| rind-signature, no inherent `SigningKey::verify` | still applies; [draft 4](#4-rind-signature-ed25519-signingkey-has-no-inherent-verify) |
| rind-signature, multipart `concat()` | still applies; [draft 5](#5-rind-signature-multipart-signing-and-verification-copy-the-whole-message) |
| rind-aws-lc-rs, unbounded SPKI copies | still applies, though aws-lc-rs copies the same way; [draft 6](#6-rind-aws-lc-rs-parsedpublickey-copies-unbounded-input-infallibly) |
| Fork offer: fallible Zen 5 AES-GCM cache | still applies: upstream allocates with `Box::new`; [draft 7](#7-offer-allocate-the-zen-5-aes-gcm-cache-fallibly) |
| Fork offer: unrolled portable SHA-1 | still applies: upstream loops with `step_by(5)`; [draft 8](#8-offer-portable-sha-1-writes-out-all-80-rounds) |
| OPAQUE account-presence branch ([opaque-account-timing](/quest/m2/opaque-account-timing.md)) | still applies: `respond` matches on `credential.record`; [draft 9](#9-opaque-respond-branches-on-whether-the-account-exists) |

## Drafts

### 1. rind-openssl: a `kdf-type` that is not a UTF-8 string is ignored

Route: private advisory. Rule: SECURITY.md's "Correct results" clause: derive succeeds and hands back the raw ECDH secret where the caller asked for an X9.63-derived key. This moves draft 1 out of the maintainer's 2026-12-05 public list, and he has to confirm the move.


Title: rind-openssl: ECDH ignores a `kdf-type` it cannot read, and derives the raw secret

`set_params` in `rind-openssl/src/ecdh.rs:124-130` refuses `kdf-type` only when `Param::utf8()` returns a nonempty name. `utf8()` (`rind-openssl/src/params.rs:138-145`) returns `None` for any type but `OSSL_PARAM_UTF8_STRING`, and for a null `data`. So a `kdf-type` passed as `OSSL_PARAM_UTF8_PTR` (for example `"X963KDF"` set by hand through `EVP_PKEY_CTX_set_params`) is treated as absent: the setter succeeds and `derive` returns the raw ECDH x coordinate, not the derived key the caller asked for. OpenSSL's default provider reads `kdf-type` with `OSSL_PARAM_get_utf8_string`, which fails for such a parameter, so its `set_ctx_params` fails.

**Fix:** treat a present `kdf-type` as unsupported unless `utf8()` returns `Some(b"")`, so an unreadable value fails as a nonempty one does. Test it with a `UTF8_PTR` parameter.

(Written by Claude Opus 5.5)

### 2. rind-openssl: P-521 signing wants a 141-byte buffer, where OpenSSL reports 139

Route: public issue. Rule: CONTRIBUTING.md#upstream (report a bug as found). The failure is closed, an interop refusal and not a SECURITY.md vulnerability.


Title: rind-openssl: P-521's maximum DER signature is computed as 141 bytes; OpenSSL's is 139

`Curve::max_signature_len` (`rind-openssl/src/ec.rs:160-165`) counts a sign byte for each `INTEGER`, which gives 141 for P-521, and `sizes_are_what_openssl_reports` (`ec.rs:1420`) expects that. But r and s are below the order, whose top byte is 0x01, so each fits in 66 content bytes with no sign byte: 2 × (2 + 66) = 136 content, plus a 3-byte header, is 139, which OpenSSL's `ECDSA_size` and `EVP_PKEY_get_size` report for a default-provider P-521 key. `begin_sign` (`rind-openssl/src/ecdsa.rs:279-293`) refuses any buffer shorter than `max_signature_len`, so a caller that sizes its buffer with `EVP_PKEY_get_size` on a default-provider key, and has rind sign with SHA-512, gets "the output buffer is too small". P-256 (72) and P-384 (104) are right, since their orders' top bytes are 0xff.

**Fix:** count the sign byte only when the order's bit length is a multiple of 8, so each `INTEGER` holds `ceil(bits / 8) + (bits % 8 == 0)` content bytes, and expect `[72, 104, 139]`. The parameter cap in `ecdsa.rs:198` then follows.

(Written by Claude Opus 5.5)

### 3. rind-openssl: importing `priv` copies the whole parameter before checking its length

Route: private advisory. Rule: SECURITY.md's "Hostile input" clause (an aborting allocation sized by the input); kept private by the maintainer's 2026-12-05 split.


Title: rind-openssl: a long zero-padded `priv` is copied in full, infallibly, before its length is checked

`Param::unsigned_be` (`rind-openssl/src/params.rs:187-197`) copies the whole `OSSL_PARAM_UNSIGNED_INTEGER` with `to_vec()` and reverses it, and the EC import (`rind-openssl/src/ec.rs:878-895`) only then checks, in constant time, that the bytes beyond the curve's width are zero. A `priv` parameter that is mostly zero padding, as an `OSSL_PARAM_BLD` or hand-built array can carry, so allocates as much as the caller's buffer, and a refused allocation aborts the host process rather than failing the import. OpenSSL's `OSSL_PARAM_get_BN` fails such an import instead.

**Fix:** read the native-order bytes in place: fold the excess bytes into one byte behind `black_box` and check it with `constant_time::verify`, as the import already does, then copy at most `scalar_len()` bytes into the wiping buffer. The copy then no longer depends on the parameter's size.

(Written by Claude Opus 5.5)

### 4. rind-signature: Ed25519 `SigningKey` has no inherent `verify`

Route: public issue. Rule: CONTRIBUTING.md ("A change that restores upstream's API fixes a bug"), so it is a bug report, not a feature request under AGENTS.md.


Title: rind-signature: `ed25519::SigningKey::verify` needs the `Verifier` import, unlike ed25519-dalek's

ed25519-dalek 3.0.0 has an inherent `SigningKey::verify(&self, &[u8], &Signature)` (`src/signing.rs:337`), so `key.verify(msg, &sig)` compiles there without importing `signature::Verifier`. rind-signature's `SigningKey` offers only the trait method (`rind-signature/src/ed25519.rs:268-272`), so the same call does not compile after swapping the crate in unless the trait is imported.

**Fix:** add an inherent `pub fn verify(&self, msg: &[u8], signature: &Signature) -> Result<(), Error>` that forwards to the verifying key, with a test that calls it from a module without the `Verifier` import.

(Written by Claude Opus 5.5)

### 5. rind-signature: multipart signing and verification copy the whole message

Route: private advisory. Rule: SECURITY.md's "Hostile input" clause (a panic, and a copy sized by the caller's input).


Title: rind-signature: `multipart_sign`/`multipart_verify` `concat()` the parts into one buffer

Every multipart path joins the parts with `msg.concat()` before signing or verifying: ECDSA at `rind-signature/src/ecdsa.rs:138, 155, 277, 290`, Ed25519 at `ed25519.rs:115, 264`, RSA at `rsa.rs:189, 264, 373, 472`, and ML-DSA at `ml_dsa.rs:106, 207`. That allocates a second copy of the message, so verifying a large image held as slices can exhaust memory, and on a 32-bit target a list that repeats one large slice can describe more than `usize::MAX` bytes, which panics or aborts in `concat`. RustCrypto's `ecdsa` 0.17 feeds each part into the digest in turn (`signing.rs:197`, `verifying.rs:182`).

**Fix:** for fixed-width and DER ECDSA, update a `rind::digest::Context` with each part and call `sign_digest` / `verify_digest` (`rind/src/high/signature/ecdsa.rs:426, 668`). For ML-DSA, feed each part to rind's streaming `signer(b"")` / `verifier(b"")` (`rind/src/high/signature/ml_dsa.rs:97, 260`), with the empty context the adapter already uses. Ed25519 and RSA have no streaming entry point in rind yet, and pure Ed25519 signing reads the message twice, so those keep their signature semantics and stream once rind offers a way.

(Written by Claude Opus 5.5)

### 6. rind-aws-lc-rs: `ParsedPublicKey` copies unbounded input infallibly

Route: private advisory. Rule: SECURITY.md's "Hostile input" clause; the maintainer kept it private on 2026-12-05, although aws-lc-rs copies the same way.


Title: rind-aws-lc-rs: a valid SPKI with any amount of trailing data is copied whole with an aborting allocation

`Spki::key` (`rind-aws-lc-rs/src/spki.rs:21-33`) accepts a valid `SubjectPublicKeyInfo` followed by any number of trailing bytes, as aws-lc's `EVP_parse_public_key` does. The agreement `ParsedPublicKey::new` (`rind-aws-lc-rs/src/agreement.rs:356`) and the signature `ParsedPublicKey::from_parts` (`rind-aws-lc-rs/src/signature.rs:302`) then keep a copy of the whole input with `bytes.into()`, so the copy's size is the caller's input size, and a refused allocation aborts rather than returning `KeyRejected`.

aws-lc-rs 1.19.0 copies the same way (`agreement.rs:748`, `to_vec().into_boxed_slice()`), so this is hardening beyond aws-lc-rs, not a parity bug; rind's adapters otherwise reserve fallibly (as kixel-ai/rind#1257 did for the FIPS scatter seal).

**Fix:** reserve the copy with `try_reserve_exact` and return `KeyRejected` when it fails. Open [kixel-ai/rind#1528](https://github.com/kixel-ai/rind/issues/1528), which extends the same SPKI reading to Ed25519, RSA and ML-DSA keys, may want the same.

(Written by Claude Opus 5.5)

### 7. Offer: allocate the Zen 5 AES-GCM cache fallibly

Route: public issue. Rule: CONTRIBUTING.md#upstream (report a bug as found): an abort on a refused allocation that no input controls is a bug, not a SECURITY.md vulnerability. The fork's fix is linked as the suggested fix. CONTRIBUTING.md routes offers of fork changes through [upstream-reports](/quest/m5/upstream-reports.md), so if this is read as an offer, that rule conflicts with the quest's Plan, which offers it in this batch.


Title: aes-gcm: the Zen 5 key cache aborts when it cannot allocate; the fork falls back to BoringSSL's kernel

`LazyVgKey::init` (`rind/src/low/x86_64/aes_gcm_vg.rs:59`) and its `Clone` (`aes_gcm_vg.rs:100`) allocate VG's key context with `Box::new`, so on a Zen 5 key's first record of at least `VG_FROM` (9,216 bytes, `rind/src/low/x86_64/aes_gcm.rs:589`), or when a key whose cache is already made is cloned, a refused allocation aborts the process, including while opening a record whose tag is invalid. The context is an optional speedup: BoringSSL's kernel handles the same record.

steelhead99x/rind allocates it with `alloc` instead ([steelhead99x/rind#375](https://github.com/steelhead99x/rind/pull/375), and [bbbbd634](https://github.com/steelhead99x/rind/commit/bbbbd634808e6230a0c0e8faa4d6c9594e823f4e) for the clone). A failed allocation stores a `FAILED` marker in the cell, so that key, and its clones, run BoringSSL's kernel from then on without retrying. Its test `failed_cache_allocation_falls_back` uses a global allocator that refuses `VgKey`'s layout. A mutation that stops storing the marker makes the test fail. The constant-time harness's first open with an invalid tag and a refused allocation (`traced_first_open_without_cache`) passes natively. This was not run on Zen 5 hardware or under SDE.

The win is robustness, not speed: records never take the new path unless an allocation fails. The proofs' `FunsExternal.lean` signature for `get` changes to return an `Option`. We are glad to send it as a pull request.

(Written by Claude Opus 5.5)

### 8. Offer: portable SHA-1 writes out all 80 rounds

Route: public issue, by the maintainer's pick (accepted 2026-12-05 on steelhead99x/rind#412). Conflict: this is an offer of a fork change, not a bug, and CONTRIBUTING.md routes such offers through [upstream-reports](/quest/m5/upstream-reports.md), whose Waiting says not yet. Its purpose, letting [portable-sha1](/quest/m2/speed/portable-sha1.md) close, may also fall under AGENTS.md's "never file ... pull requests to unblock rind". It waits for the maintainer to settle that.


Title: perf(portable): SHA-1 rounds with constant schedule indexes, 0.93–0.95× aws-lc's instructions

`rind/src/low/generic/sha1.rs:87-98` runs the rounds as four `for t in (..).step_by(5)` loops. LLVM leaves one group rolled, so it indexes the 16-word schedule window at run time. From 1200 B up, the weekly bench's portable tier timed it at 1.15 to 1.26× aws-lc's integer C for SHA-1, and up to 1.30× for HMAC-SHA-1, in [run 46185734689](https://github.com/kixel-ai/rind/actions/runs/46185734689) (the `gaps.toml` portable SHA-1 entry).

[steelhead99x/rind#348](https://github.com/steelhead99x/rind/pull/348) ([33bf0401](https://github.com/steelhead99x/rind/commit/33bf04018e8b84820025180cce1ecd10c4fc49a3)) writes out all 80 rounds, so each index is a constant, as aws-lc's `sha1_block_data_order_nohw` does. It also adds a proptest of the block function against RustCrypto's `sha1::block_api::compress`. With the portable row forced on a shared 2-core Xeon VM ([steelhead99x/rind#412](https://github.com/steelhead99x/rind/pull/412)), `swole sim` counts rind at 0.93 to 0.95× aws-lc's instructions from 1200 B up for SHA-1, and 0.86 to 0.94× for HMAC-SHA-1. callgrind gives about 1,355 instructions per block, against 1,530 for the loop and 1,442 for aws-lc's C. The block function grows from 4.0 to 4.7 KiB on x86_64. It passes `admin/ctgrind` on the portable backend with the HMAC key and message secret. armv7 runs aws-lc's routine, so it is unaffected. Wall-clock numbers on that VM were noisy, so the weekly bench should confirm the tier. We are glad to send it as a pull request.

(Written by Claude Opus 5.5)

### 9. OPAQUE: `respond` branches on whether the account exists

Route: private advisory. Rule: SECURITY.md's "Constant time" clause (a branch on whether the account exists, which RFC 9807 keeps secret).


Title: OPAQUE: the server's KE2 takes a different path for an unknown account

RFC 9807 has the server answer an unknown account with a fake record, so that its reply does not tell an attacker whether the account exists. `ServerSetup::respond` (`rind/src/high/opaque.rs:872-880`) picks the record with `match credential.record { Some(..) => .., None => .. }`, a branch on whether the account exists, which ctgrind would flag if that presence were marked secret. Each arm builds the record differently, the `None` arm concatenating a fake public key, the fake masking key and zeros, so the two paths can differ in time, and the timing of KE2 can reveal account presence.

steelhead99x/rind fixed it in [steelhead99x/rind#380](https://github.com/steelhead99x/rind/pull/380): `Credential::record` is always a record. `ServerSetup::fake_record` supplies RFC 9807's fake one for an unknown account, and `ServerSetup::load_record` loads either from one lookup. `respond` selects the masking key, and `ServerLogin::finish` its verdict, on a secret flag without a branch. The server's own lookup must hide presence too: `load_record` takes record-sized bytes whether or not the account exists (such as a placeholder row on a miss), and refuses bytes of the wrong length before selecting. `high::opaque::tests::account_presence_stays_secret` checks it under ctgrind. The API change to `Credential` is breaking. We are glad to send it as a pull request once you have triaged the report.

(Written by Claude Opus 5.5)
