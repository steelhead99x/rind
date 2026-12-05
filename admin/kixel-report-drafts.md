# kixel-ai/rind report drafts

Drafts only, for [kixel-reports](/quest/m2/kixel-reports.md). Nothing here is posted until the maintainer has approved the text of each draft. Then, as decided on 2026-12-05 ([steelhead99x/rind#432](https://github.com/steelhead99x/rind/pull/432)), an agent files the public issues and the maintainer files the private advisories himself. Drafts 2 and 4 were filed on 2026-12-05 as [kixel-ai/rind#1579](https://github.com/kixel-ai/rind/issues/1579) and [kixel-ai/rind#1580](https://github.com/kixel-ai/rind/issues/1580), so their text is gone from here; the five advisories' text still awaits his OK ([CONTRIBUTING.md](/CONTRIBUTING.md#upstream), [kixel-ai/rind#1516](https://github.com/kixel-ai/rind/pull/1516)). Link a public issue from its quest bullet as soon as it is filed, and a private advisory only once it is published, then delete the draft here. Delete this file only once every draft is linked (each advisory published) or dropped. [upstream-report-drafts](/admin/upstream-report-drafts.md) holds the drafts for every other upstream.

Each draft was checked on 2026-12-05 against kixel-ai/rind `main` at 5b877a5b, and its `file:line` references are to that revision. A second check the same day ([steelhead99x/rind#435](https://github.com/steelhead99x/rind/pull/435)) found `main` still at 5b877a5bb77aa2308734b8703d71ed891e16653b, reread every cited line there, and reproduced each finding on x86_64 Linux (OpenSSL 3.0.13, rustc 1.97) in a scratch worktree of that revision; each draft's **Reproduced** line says how, and its **Verdict** line weighs it against kixel-ai/rind's SECURITY.md. The fork's `main` (d9da65e4) is byte-identical to that revision in the files the rind-openssl and rind-signature drafts cite and in `rind-aws-lc-rs/src/spki.rs`. Its `rind-aws-lc-rs/src/agreement.rs` and `signature.rs` differ elsewhere, since the fork still has the `fips` feature that kixel-ai/rind#1477 dropped, but they make the same copies. Searches of kixel-ai/rind's issues and pull requests for each finding's keywords found no report. Recheck each draft against upstream's `main`, and search its tracker again, on the day it is posted.

[SECURITY.md](/SECURITY.md) counts a panic, or a cost the input can make unbounded, and a secret-dependent branch, as vulnerabilities, to be reported privately through [kixel-ai/rind's advisory form](https://github.com/kixel-ai/rind/security/advisories/new), never in a public issue. Each draft's **Route** line says which way it goes and names the rule that decided it, from AGENTS.md, CONTRIBUTING.md#upstream or SECURITY.md. Drafts 1, 3, 5, 6 and 7 go as private advisories, and 2 and 4 as public issues. The two offers of fork changes (the fallible Zen 5 AES-GCM cache and the unrolled portable SHA-1) are not issues here: CONTRIBUTING.md#upstream routes offers through [upstream-reports](/quest/m5/upstream-reports.md), so their drafts are in [upstream-report-drafts](/admin/upstream-report-drafts.md#kixel-airind). kixel-ai/rind has no `UPSTREAM.md` entry, since it is the upstream the fork syncs from, so each report is linked from its quest bullet only.

Each draft ends with a `(Written by …)` line naming the model that wrote it. Replace it with the posting session's own footer when posting.

## Triage

| Finding | Status on upstream `main` 5b877a5b |
| --- | --- |
| rind-openssl, ECDH short buffers | fixed by [kixel-ai/rind#1399](https://github.com/kixel-ai/rind/pull/1399): `derive` copies `min(outlen, len)` and refuses only a zero `outlen`; dropped |
| rind-openssl, curve-name case | fixed by [kixel-ai/rind#1399](https://github.com/kixel-ai/rind/pull/1399): `Curve::from_name` folds case for the short names; dropped |
| rind-openssl, unreadable `kdf-type` | still applies; [draft 1](#1-rind-openssl-a-kdf-type-that-is-not-a-utf-8-string-is-ignored) |
| rind-openssl, P-521 DER maximum | filed as [kixel-ai/rind#1579](https://github.com/kixel-ai/rind/issues/1579) |
| rind-openssl, `priv` import scratch | still applies; [draft 3](#3-rind-openssl-importing-priv-copies-the-whole-parameter-before-checking-its-length) |
| rind-signature, no inherent `SigningKey::verify` | filed as [kixel-ai/rind#1580](https://github.com/kixel-ai/rind/issues/1580) |
| rind-signature, multipart `concat()` | still applies; [draft 5](#5-rind-signature-multipart-signing-and-verification-copy-the-whole-message) |
| rind-aws-lc-rs, unbounded SPKI copies | still applies, though aws-lc-rs copies the same way; [draft 6](#6-rind-aws-lc-rs-parsedpublickey-copies-unbounded-input-infallibly) |
| Fork offer: fallible Zen 5 AES-GCM cache | still applies: upstream allocates with `Box::new`; an offer, moved to [m5's offers](/admin/upstream-report-drafts.md#kixel-airind) |
| Fork offer: unrolled portable SHA-1 | still applies: upstream loops with `step_by(5)`; an offer, moved to [m5's offers](/admin/upstream-report-drafts.md#kixel-airind) |
| OPAQUE account-presence branch ([opaque-account-timing](/quest/m2/opaque-account-timing.md)) | still applies: `login_with` and `respond` branch on `credential.record`, a branch [kixel-ai/rind#1054](https://github.com/kixel-ai/rind/pull/1054) kept on purpose; [draft 7](#7-opaque-respond-branches-on-whether-the-account-exists) |

## Verification

Rechecked 2026-12-05 on kixel-ai/rind `main` 5b877a5bb77aa2308734b8703d71ed891e16653b. Every finding reproduces, but none clearly meets SECURITY.md's bar for a private advisory: none is reachable through a hostile key, signature, ciphertext, or encoding at a cost beyond one copy of what the caller already holds. Draft 7's branch is one upstream recorded as accepted. Each draft's Route line is the maintainer's 2026-12-05 decision and stays until he changes it; the Verdict lines recommend a route.

| Draft | Reproduced | SECURITY.md category | Recommendation |
| --- | --- | --- | --- |
| 1, `kdf-type` as `UTF8_PTR` | yes: rind returns the raw secret | none: only a hand-built parameter that OpenSSL's default provider refuses reaches it | public issue (low) |
| 3, padded `priv` | yes: +256 MiB, abort | weak "Hostile input": one copy of the caller's own parameter, not reached through OpenSSL's decoders | public issue (low) |
| 5, multipart `concat()` | yes: 16 MiB held, +256 MiB, abort; the 32-bit panic simulated | weak: the message is not hostile input under SECURITY.md, and the size comes from the caller's own list of parts | public issue (low) |
| 6, SPKI trailing bytes | yes: +256 MiB, abort | weak "Hostile input": one copy of the peer's input, the copy aws-lc-rs also makes | public issue (low hardening), or drop |
| 7, OPAQUE presence branch | yes: memcheck flags `opaque.rs:853` and `:872`; no timing difference measured | "Constant time" by the letter, but kept by decision in kixel-ai/rind#1054 | drop the advisory; offer steelhead99x/rind#380 through [upstream-reports](/quest/m5/upstream-reports.md) |

## Drafts

### 1. rind-openssl: a `kdf-type` that is not a UTF-8 string is ignored

Route: private advisory. Rule: SECURITY.md's "Correct results" clause: derive succeeds and hands back the raw ECDH secret where the caller asked for an X9.63-derived key. Decided by that documented rule on 2026-12-05 (#432), which moved it out of the maintainer's first public list.

Checked: 5b877a5bb77a, `ecdh.rs:124-130` and `params.rs:138-145` unchanged.

Reproduced: a test in `rind-openssl/tests/ec.rs`, run against the system's OpenSSL 3.0.13, sets `kdf-type = "X963KDF"` on a P-256 derive context with `EVP_PKEY_CTX_set_params`. As `OSSL_PARAM_UTF8_PTR`, rind's `set_params` returns 1, and derive returns 32 bytes equal to the raw ECDH secret; the default provider returns 0. As `UTF8_STRING`, rind refuses and the default provider accepts. `EVP_PKEY_CTX_set_ecdh_kdf_type(X9_63)` is refused by rind, and a `UTF8_PTR` `kdf-type` sent with `kdf-outlen`, as any working X9.63 request is, is refused by both.

Verdict: valid bug, low. Only a caller that hand-builds a `UTF8_PTR` `kdf-type` with no other KDF parameter reaches it: OpenSSL's default provider refuses that parameter, OpenSSL's own setter sends `UTF8_STRING`, and no attacker chooses a parameter's type. It is a validation gap, not a wrong computation under "Correct results". Recommend a public issue.

Title: rind-openssl: ECDH ignores a `kdf-type` it cannot read, and derives the raw secret

`set_params` in `rind-openssl/src/ecdh.rs:124-130` refuses `kdf-type` only when `Param::utf8()` returns a nonempty name. `utf8()` (`rind-openssl/src/params.rs:138-145`) returns `None` for any type but `OSSL_PARAM_UTF8_STRING`, and for a null `data`. So a `kdf-type` passed as `OSSL_PARAM_UTF8_PTR` (for example `"X963KDF"` set by hand through `EVP_PKEY_CTX_set_params`) is treated as absent: the setter succeeds and `derive` returns the raw ECDH x coordinate, not the derived key the caller asked for. OpenSSL's default provider reads `kdf-type` with `OSSL_PARAM_get_utf8_string`, which fails for such a parameter, so its `set_ctx_params` fails.

**Fix:** treat a present `kdf-type` as unsupported unless `utf8()` returns `Some(b"")`, so an unreadable value fails as a nonempty one does. Test it with a `UTF8_PTR` parameter.

(Written by Claude Opus 5.5)

### 2. rind-openssl: P-521 signing wants a 141-byte buffer, where OpenSSL reports 139

Filed 2026-12-05 as [kixel-ai/rind#1579](https://github.com/kixel-ai/rind/issues/1579).

### 3. rind-openssl: importing `priv` copies the whole parameter before checking its length

Route: private advisory. Rule: SECURITY.md's "Hostile input" clause (an aborting allocation sized by the input); kept private by the maintainer's 2026-12-05 split.

Checked: 5b877a5bb77a, `params.rs:187-197` and `ec.rs:878-895` unchanged.

Reproduced: a test in `rind-openssl/tests/ec.rs` imports a P-256 key pair with `EVP_PKEY_fromdata`, its `priv` a 256 MiB native `UNSIGNED_INTEGER` (the scalar, then zeros), each provider in a child process. The default provider imports the same key with no rise in peak RSS. rind imports it too, but peak RSS rises by 256 MiB. With the address space capped at 64 MiB above its size before the import, the default provider still imports it, and rind's process aborts (SIGABRT, "memory allocation of 268435456 bytes failed").

Verdict: valid, low. The size is the caller's own `OSSL_PARAM` buffer, copied once, so the cost grows only with what the caller already holds. OpenSSL's decoders export a key's `priv` padded only to the order's width (read from OpenSSL's source, not tested here), so a hostile key file does not reach this copy. That is weaker than SECURITY.md's "a cost the input can make unbounded". Recommend a public issue.

Title: rind-openssl: a long zero-padded `priv` is copied in full, infallibly, before its length is checked

`Param::unsigned_be` (`rind-openssl/src/params.rs:187-197`) copies the whole `OSSL_PARAM_UNSIGNED_INTEGER` with `to_vec()` and reverses it, and the EC import (`rind-openssl/src/ec.rs:878-895`) only then checks, in constant time, that the bytes beyond the curve's width are zero. A `priv` parameter that is mostly zero padding, as an `OSSL_PARAM_BLD` or hand-built array can carry, so allocates as much as the caller's buffer, and a refused allocation aborts the host process rather than failing the import. OpenSSL's default provider imports the same parameter with no copy of the padding (`BN_native2bn` skips the zeros), and still imports it when a second copy would not fit.

**Fix:** read the native-order bytes in place: fold the excess bytes into one byte behind `black_box` and check it with `constant_time::verify`, as the import already does, then copy at most `scalar_len()` bytes into the wiping buffer. The copy then no longer depends on the parameter's size.

(Written by Claude Opus 5.5)

### 4. rind-signature: Ed25519 `SigningKey` has no inherent `verify`

Filed 2026-12-05 as [kixel-ai/rind#1580](https://github.com/kixel-ai/rind/issues/1580).

### 5. rind-signature: multipart signing and verification copy the whole message

Route: private advisory. Rule: SECURITY.md's "Hostile input" clause (a panic, and a copy sized by the caller's input).

Checked: 5b877a5bb77a, all twelve `concat()` sites at the lines below unchanged.

Reproduced: a program against rind-signature (`p256`) holds one 16 MiB buffer and calls `multipart_sign`, then `multipart_verify`, on 16 references to it. Peak RSS rises by 255 MiB, and with the address space capped at 64 MiB above its size the process aborts in `alloc::slice::concat` (`Vec::with_capacity`) under `ecdsa.rs:277`. No 32-bit target is installed here, so the 32-bit case was simulated: 2048 references to one 1 MiB buffer sum to 2^31, past a 32-bit `isize::MAX`, and `Vec::with_capacity` past `isize::MAX` panics with "capacity overflow" on the same `raw_vec::handle_error` path the abort took. 4096 references overflow a 32-bit `usize`.

Verdict: valid, low. The memory grows with the length the parts describe, not with what the caller holds, and RustCrypto's `ecdsa` streams instead, so the adapter diverges from its upstream. But the message is the caller's data, not a key, signature, ciphertext, or encoding under SECURITY.md's "Hostile input", and only a list of parts the caller builds repeats a buffer. Recommend a public issue.

Title: rind-signature: `multipart_sign`/`multipart_verify` `concat()` the parts into one buffer

Every multipart path joins the parts with `msg.concat()` before signing or verifying: ECDSA at `rind-signature/src/ecdsa.rs:138, 155, 277, 290`, Ed25519 at `ed25519.rs:115, 264`, RSA at `rsa.rs:189, 264, 373, 472`, and ML-DSA at `ml_dsa.rs:106, 207`. That allocates a second copy of the message, so verifying a large image held as slices can exhaust memory, and a list that repeats one slice allocates the length it describes: 16 references to one 16 MiB buffer allocate 256 MiB. On a 32-bit target, such a list describing more than `isize::MAX` bytes (2048 references to 1 MiB) makes `concat` panic with "capacity overflow". RustCrypto's `ecdsa` 0.17 feeds each part into the digest in turn (`signing.rs:197`, `verifying.rs:182`).

**Fix:** for fixed-width and DER ECDSA, update a `rind::digest::Context` with each part and call `sign_digest` / `verify_digest` (`rind/src/high/signature/ecdsa.rs:426, 668`). For ML-DSA, feed each part to rind's streaming `signer(b"")` / `verifier(b"")` (`rind/src/high/signature/ml_dsa.rs:97, 260`), with the empty context the adapter already uses. Ed25519 and RSA have no streaming entry point in rind yet, and pure Ed25519 signing reads the message twice, so those keep their signature semantics and stream once rind offers a way.

(Written by Claude Opus 5.5)

### 6. rind-aws-lc-rs: `ParsedPublicKey` copies unbounded input infallibly

Route: private advisory. Rule: SECURITY.md's "Hostile input" clause; the maintainer kept it private on 2026-12-05, although aws-lc-rs copies the same way.

Checked: 5b877a5bb77a, `spki.rs:21-33`, `agreement.rs:356` and `signature.rs:302` unchanged; `UnparsedPublicKey::parse` (`agreement.rs:293-295`) reaches the same copy, so `agree_ephemeral` (`agreement.rs:463`) makes it for every peer key.

Reproduced: a program against rind-aws-lc-rs passes a 91-byte P-256 SPKI followed by 256 MiB of trailing bytes to `ParsedPublicKey::try_from(&UnparsedPublicKey::new(&ECDH_P256, ..))`. It parses (format `X509`), and peak RSS rises by 256 MiB. With the address space capped at 64 MiB above its size, the process aborts (SIGABRT) in `Box<[u8]>::from` at `agreement.rs:356`.

Verdict: valid, low. The input is hostile (a peer's key), but the cost is one copy of bytes the caller already holds, so it never grows faster than the input. aws-lc-rs 1.19.0 makes the same copy before it even parses (`agreement.rs:748`), and AGENTS.md says to follow aws-lc-rs when in doubt. Recommend a public issue, as hardening beyond aws-lc-rs, or dropping it.

Title: rind-aws-lc-rs: a valid SPKI with any amount of trailing data is copied whole with an aborting allocation

`Spki::key` (`rind-aws-lc-rs/src/spki.rs:21-33`) accepts a valid `SubjectPublicKeyInfo` followed by any number of trailing bytes, as aws-lc's `EVP_parse_public_key` does. The agreement `ParsedPublicKey::new` (`rind-aws-lc-rs/src/agreement.rs:356`) and the signature `ParsedPublicKey::from_parts` (`rind-aws-lc-rs/src/signature.rs:302`) then keep a copy of the whole input with `bytes.into()`, so the copy's size is the caller's input size, and a refused allocation aborts rather than returning `KeyRejected`.

aws-lc-rs 1.19.0 copies the same way (`agreement.rs:748`, `to_vec().into_boxed_slice()`), so this is hardening beyond aws-lc-rs, not a parity bug; rind's adapters otherwise reserve fallibly (as kixel-ai/rind#1257 did for the FIPS scatter seal).

**Fix:** reserve the copy with `try_reserve_exact` and return `KeyRejected` when it fails. Open [kixel-ai/rind#1528](https://github.com/kixel-ai/rind/issues/1528), which extends the same SPKI reading to Ed25519, RSA and ML-DSA keys, may want the same.

(Written by Claude Opus 5.5)

### 7. OPAQUE: `respond` branches on whether the account exists

Route: private advisory. Rule: SECURITY.md's "Constant time" clause (a branch on whether the account exists, which RFC 9807 keeps secret).

Checked: 5b877a5bb77a, `opaque.rs:872-880` unchanged; `login_with` also branches on presence at `opaque.rs:853` (`credential.record.is_some_and(..)`).

Reproduced: a program against rind (ristretto255 suite) marks the 8 bytes of `Credential::record` undefined with valgrind's `VALGRIND_MAKE_MEM_UNDEFINED`, treating presence as secret, and calls `ServerSetup::login`. Memcheck reports "Conditional jump or move depends on uninitialised value(s)" at `opaque.rs:853` for both a known and an unknown account, and at `opaque.rs:872` (`respond`). Timing 20,000 interleaved logins of each kind, pinned to one core, three runs, found no difference: the means of the fastest 90% differed by +365, -125 and +97 ns, about 165 µs per login.

Verdict: the branch is real, but upstream already decided to keep it. [kixel-ai/rind#1054](https://github.com/kixel-ai/rind/pull/1054)'s Decisions: "`respond` keeps branching on the caller's `Some`/`None` record", because it is the caller's own `Option`, copies at most 129 bytes before identical work, and opaque-ke 4.0.1 branches the same way. `login`'s docs make the caller's lookup responsible for hiding presence. With no measurable difference, this is a known, accepted design and not a new vulnerability. Recommend dropping the advisory and offering steelhead99x/rind#380 as a fork change through [upstream-reports](/quest/m5/upstream-reports.md) (CONTRIBUTING.md#upstream routes offers there).

Title: OPAQUE: the server's KE2 takes a different path for an unknown account

RFC 9807 has the server answer an unknown account with a fake record, so that its reply does not tell an attacker whether the account exists. `ServerSetup::respond` (`rind/src/high/opaque.rs:872-880`) picks the record with `match credential.record { Some(..) => .., None => .. }`, and `login_with` (`opaque.rs:853`) checks the record's suite with `is_some_and`: both branch on whether the account exists, and memcheck flags both once that presence is marked secret. [kixel-ai/rind#1054](https://github.com/kixel-ai/rind/pull/1054) kept the `respond` branch on purpose; this report asks to revisit that decision. Each arm builds the record differently, the `None` arm concatenating a fake public key, the fake masking key and zeros, so the two paths can differ in time, and the timing of KE2 can reveal account presence.

steelhead99x/rind fixed it in [steelhead99x/rind#380](https://github.com/steelhead99x/rind/pull/380): `Credential::record` is always a record. `ServerSetup::fake_record` supplies RFC 9807's fake one for an unknown account, and `ServerSetup::load_record` loads either from one lookup. `respond` selects the masking key, and `ServerLogin::finish` its verdict, on a secret flag without a branch. The server's own lookup must hide presence too: `load_record` takes record-sized bytes whether or not the account exists (such as a placeholder row on a miss), and refuses bytes of the wrong length before selecting. `high::opaque::tests::account_presence_stays_secret` checks it under ctgrind. The API change to `Credential` is breaking. We are glad to send it as a pull request once you have triaged the report.

(Written by Claude Opus 5.5)
