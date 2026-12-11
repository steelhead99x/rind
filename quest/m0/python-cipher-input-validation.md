# [S] Reject duplicate GCM tags and non-buffer inputs in pyrind-cryptography

## Goal

`pyrind_cryptography`'s cipher contexts and KDFs match `pyca/cryptography` on argument validation: `_GcmDecryptor.finalize_with_tag` rejects a second tag when one was supplied to `GCM(..., tag=...)`, and every message, AAD, tag, and key-material entry point rejects non-buffer inputs (such as `int`) with `TypeError` instead of silently coercing via `bytes(...)`.

## Plan

Planned with the maintainer on 2026-12-11 (`/quest-plan`): ✅ fix GCM double-tag handling, CBC/GCM buffer checks, and sibling unvalidated `bytes(...)` sites (including `X963KDF`, `ConcatKDFHash`, and `ConcatKDFHMAC`) publicly in `m0` (rejected: fixing only `ciphers/base.py` without auditing sibling `bytes(...)` sites).

Affected paths verified on `main`:

- `rind-python/cryptography/pyrind_cryptography/hazmat/primitives/ciphers/base.py`:
  - `_GcmDecryptor.finalize` delegates directly to `self.finalize_with_tag(self._tag)`, so calling `finalize_with_tag(tag2)` on a decryptor constructed with `GCM(iv, tag=tag1)` silently overrides `tag1` instead of raising `ValueError` as `pyca/cryptography` does. Split out a private `_finalize(self, tag)` helper; in `finalize_with_tag(self, tag)`, check `self._done` and `self._tag is not None` in pyca's exact error precedence (raising `ValueError` on a duplicate tag), and validate `tag` with `_keys.check_bytes("tag", tag)` before reading its length or bytes.
  - `_CbcContext.update`, `_GcmEncryptor.authenticate_additional_data`, `_GcmEncryptor.update`, `_GcmDecryptor.authenticate_additional_data`, and `_GcmDecryptor.update` call `bytes(data)` without `_keys.check_bytes("data", data)`. Passing an `int` like `16` allocates 16 zero bytes instead of raising `TypeError`. Validate buffer-protocol input with `_keys.check_bytes` (preserving whole-message GCM semantics and leaving context state unchanged on `TypeError`).
- `rind-python/cryptography/pyrind_cryptography/hazmat/primitives/kdf/x963kdf.py` and `concatkdf.py`:
  - `X963KDF._derive` (`x963kdf.py:22`), `ConcatKDFHash._derive` (`concatkdf.py:28`), and `ConcatKDFHMAC._derive` (`concatkdf.py:47`) call `bytes(key_material)` without checking that `key_material` is bytes-like, so passing `16` silently derives from 16 zero bytes. Validate `key_material` against `pyca/cryptography`'s exact contract (and audit `_OneShot.derive` and every remaining `bytes(...)` call in `rind-python/cryptography/pyrind_cryptography/` for the same class of bug).

Verification:

- Add paired differential tests against `pyca/cryptography` covering:
  - GCM decryptor constructed with `tag` rejecting `finalize_with_tag` (same tag, different tag, and non-buffer tag) with the same exception type as pyca, and verifying context state matches pyca;
  - CBC `update` / `update_into`, GCM `update` / `update_into` / `authenticate_additional_data`, `X963KDF.derive`, `ConcatKDFHash.derive`, and `ConcatKDFHMAC.derive` rejecting `int`, `list`, and `str` with `TypeError` (while still accepting the buffer types pyca accepts).
- Run `just ci` (including the Python check module).
