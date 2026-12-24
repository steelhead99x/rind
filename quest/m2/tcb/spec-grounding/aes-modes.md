# [M] Remaining AES mode specs are proven equal to audited ones

## Goal

Each AES mode spec still in `admin/lean_foundations.py`'s `SPECS_AWAITING_GROUNDING` is proven equal to an audited upstream spec on exactly the domain that spec covers, and that slice leaves the list.

## Plan

Decided 2026-12-21 (maintainer, [rind#2434](https://github.com/kixel-ai/rind/pull/2434#issuecomment-7918331535) and `/quest-import` on [rind#2446](https://github.com/kixel-ai/rind/issues/2446)): ✅ prove only each exact audited domain when an upstream spec appears, keeping uncovered modes at `?` (rejected: generalizing [rind#2434](https://github.com/kixel-ai/rind/pull/2434)'s bounded 128-bit-counter AES-128/256 CTR proof beyond HACL*'s domain; treating test vectors as grounding).

No audited upstream spec covers these entries in HACL* `f557259007db`, aws-lc-verification `797302470c17`, fiat-crypto, SymCrypt, or s2n-bignum (checked 2026-12-21):

- **Eligible for earlier promotion via transitive hash-pinned maintainer review** (per the 2026-12-21 amendment, [signed foundations](/CONTRIBUTING.md#signed-foundations), and [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md)):
  - `Rind.Exec.Aes`'s `rind.vale.aesHeaderMask` (RFC 9001 AES header protection).
  - `Rind.Exec.AesModes`' generic `rind.vale.ctrBlock` / `rind.vale.aesCtr` and `rind.vale.cbcEncrypt` / `rind.vale.cbcDecrypt` (SP 800-38A CTR/CBC). ([rind#2434](https://github.com/kixel-ai/rind/pull/2434) already grounded `aesCtr128` below `2^32` bytes in HACL*'s `Spec.Agile.CTR`.)
- **Remaining externally grounded only:**
  - `Rind.Exec.AesModes`' `rind.vale.pkcs7Pad` and `rind.vale.pkcs7Unpad` (RFC 5652 PKCS#7 padding).
  - `Rind.GcmSpec`'s `rind.vale.gcmDecryptTrunc` (SP 800-38D truncated GCM tags; Vale and aws-lc-verification prove full 16-byte tags only).
  - `Rind.Exec.AesKw`'s `rind.vale.kwAE`, `kwAD`, `kwpAE` and `kwpAD`, with W and its inverse, for AES-128 and AES-192, and for AES-256 KWP ciphertexts of `2^32` bytes or more. `Rind.CryptolAesKwEq` grounds the rest of AES-256 as `kwAE256`, `kwAD256`, `kwpAE256` and `kwpAD256`, in the cryptol-specs aws-lc-verification proves aws-lc against, which fix AES-256.

When a publicly maintained upstream spec with named human reviewers appears for any item above, prefer verbatim vendored Lean or transliterate it (as `Rind.HaclAes` and `Rind.CryptolAesKw` are, with transitive-closure hash-pinned CODEOWNERS sign-off under `HUMAN_REVIEWED_FOUNDATIONS` `transliterated-spec` before unblocking `✓`), split out only its exact audited domain by name, taking a proof of its inputs (as `kwAE256` and `aesCtr128` do), and prove that slice equal. Until externally grounded (and hash-pinned if transliterated) or (for the eligible tiny specs above) signed off in `HUMAN_REVIEWED_FOUNDATIONS`, every path stated through these specs stays `?`.

## Hosts

- linux - `admin/prove lean` replays the proofs only on Linux and Windows

## Waiting

- Upstream: an audited spec of one of the modes above. Check HACL*'s and aws-lc-verification's newest revisions, fiat-crypto, SymCrypt and s2n-bignum for AES-128 or AES-192 key wrap, CBC, PKCS#7, CTR beyond HACL*'s domain, QUIC header protection, or truncated GCM tags.

## Closes

- [#2446](https://github.com/kixel-ai/rind/issues/2446)
