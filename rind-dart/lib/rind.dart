// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

/// rind's cryptography for Dart and Flutter, through FFI to the formally
/// verified rind library.
///
/// Signatures and RSA-OAEP are in `package:rind/ecdsa.dart`,
/// `package:rind/ed25519.dart`, and `package:rind/rsa.dart`, each imported
/// under its name, as rind's modules are. Algorithms only legacy protocols
/// should use are in `package:rind/legacy.dart` and
/// `package:rind/rsa_legacy.dart`.
library;

export 'src/bindings.dart'
    hide digestMd5, digestSha1, hkdfSha1, hmacSha1, pbkdf2HmacSha1;
export 'src/error.dart';
