# [S] Wipe native heap staging buffers for secrets in rind-dart

## Goal

Native C-heap staging allocations used by `rind-dart`'s non-leaf FFI calls for derived keys and private-key material (`Pbkdf2Secret`, `Argon2Secret`, and RSA `KeyPair` / `DecryptingKey` private-key import) are reliably zeroed before `malloc.free` on both success and error paths. Dart-heap GC buffers (leaf `output()` calls) and plaintexts (including RSA-OAEP decrypted messages) remain out of scope per `README.md#wiping-keys` and `AGENTS.md`.

## Plan

Planned with the maintainer on 2026-12-11 (`/quest-plan`): ✅ fix PBKDF2 plus sibling Dart native-heap secret staging paths (Argon2id derive/verify and RSA private-key import) publicly in `m0` (rejected: private advisory fork; fixing PBKDF2 alone; wiping OAEP plaintext).

Affected paths verified on `main`:

- `rind-dart/lib/src/native.dart`: `nativeCopy` currently frees `malloc`'d buffers with plain `malloc.free`. Its comment applies rind's stack-temporary exception to C-heap allocations that hold newly derived keys or private-key DER.
- `rind-dart/lib/src/pbkdf2.dart`: `Pbkdf2Secret.derive` allocates a redundant zeroed Dart `Uint8List(length)`, passes it to `nativeCopy`, derives the key into the C-heap allocation, copies it to a new `Uint8List`, and frees the native buffer unwiped; `verify` also stages `previouslyDerived` via `nativeCopy`.
- `rind-dart/lib/src/argon2.dart`: `Argon2Secret.derive` and `verify` follow the exact same `nativeCopy` pattern.
- `rind-dart/lib/src/rsa.dart`: `KeyPair._parse` (`fromPkcs8`/`fromPkcs1`) and `DecryptingKey._` (`fromPkcs8`/`fromPkcs1`) stage private-key DER in unwiped `nativeCopy` buffers. (`DecryptingKey.decrypt` outputs plaintext and stays unwiped.)

Implementation:

- Add `zeroize = "1.9"` (already in workspace `Cargo.lock`) to `rind-dart/Cargo.toml` and export a small leaf FFI helper `rind_dart_zeroise(ptr: *mut u8, len: usize)` from `rind-dart/src/lib.rs` that calls `zeroize::Zeroize::zeroize` on the slice when `len > 0` (since `rind::low::zeroise` is `pub(crate)`), guaranteeing volatile wiping that Dart AOT cannot eliminate.
- Add wiping staging helpers in `rind-dart/lib/src/native.dart`:
  - `nativeSecretCopy` (allocates via `malloc` with the 1-byte minimum for empty inputs, copies secret input bytes, and wipes with `rind_dart_zeroise` in `finally` before `malloc.free`);
  - `nativeSecretOutput` (allocates `length == 0 ? 1 : length` bytes via `calloc` so Rust's `from_raw_parts_mut` always receives initialized memory and no dummy Dart `Uint8List` is allocated, runs the FFI call, copies out the written bytes, and wipes with `rind_dart_zeroise` in `finally` before `malloc.free`, including when `check(...)` throws).
- Update `pbkdf2.dart` (`derive`, `verify`), `argon2.dart` (`derive`, `verify`), and `rsa.dart` (`KeyPair._parse`, `DecryptingKey._`) to use the wiping helpers. Keep public inputs (`salt`, `message`, `ciphertext`, `label`) and plaintext outputs (`DecryptingKey.decrypt`, `KeyPair.sign`) on non-wiping staging, and clarify `nativeCopy`'s doc comment so it applies only to non-secret data.
- Add regression tests in `rind-dart` covering `Pbkdf2Secret.derive` (success and error), `Argon2Secret.derive`, and RSA key import, plus a direct check verifying `rind_dart_zeroise` and the wiping helpers clear native memory before free (including on thrown exceptions).
- Run `just ci` (including the Dart check module).
