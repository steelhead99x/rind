# [XS] Preserve Python CBC/KDF contexts on recoverable errors and release GCM buffers

## Goal

`pyrind-cryptography` matches `pyca/cryptography` when recoverable input errors occur on CBC `finalize()` and `_OneShot` KDF `derive_into()`, leaving the context usable for a retry, and its GCM encryptor and decryptor drop their buffered message and AAD chunks as soon as they reach a terminal state.

## Plan

- `rind-python/cryptography/pyrind_cryptography/hazmat/primitives/ciphers/base.py`:
  - In `_CbcContext.finalize()`, check `if self._buffer:` before setting `self._done = True`, so calling `finalize()` with a partial block raises `ValueError` without locking out a subsequent `update()` and `finalize()`.
  - In `_GcmEncryptor.finalize()` and `_GcmDecryptor.finalize_with_tag()`, clear `self._data` and `self._aad` in a `finally` block once the context enters a terminal state (success or terminal error such as `InvalidTag`), while keeping buffered chunks intact across recoverable errors and preserving `.tag` access on a finalized encryptor.
- `rind-python/cryptography/pyrind_cryptography/hazmat/primitives/kdf/__init__.py`:
  - In `_OneShot.derive_into()`, validate `view.readonly` (and buffer length) before calling `self.derive(key_material)` (which sets `self._used = True`). This fixes all six `_OneShot` KDFs (`HKDF`, `HKDFExpand`, `PBKDF2HMAC`, `ConcatKDFHash`, `ConcatKDFHMAC`, `X963KDF`), matching `CipherContext.update_into`.
- Add comparison tests against `pyca/cryptography` checking both the raised exception and the subsequent retry call on CBC and `_OneShot` KDFs, plus a test confirming GCM contexts drop references to buffered chunks after finalization.

## Closes

- [#1318](https://github.com/kixel-ai/rind/issues/1318)
- [#1320](https://github.com/kixel-ai/rind/issues/1320)
