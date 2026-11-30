// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// Its own library, so its names match rind's `rsa` module's.
@DefaultAsset(nativeAssetId)
library;

import 'dart:ffi';
import 'dart:typed_data';

import 'error.dart';
import 'native.dart';

/// The modulus size of a generated RSA key.
enum KeySize {
  /// A 2048-bit modulus.
  rsa2048,

  /// A 3072-bit modulus.
  rsa3072,

  /// A 4096-bit modulus.
  rsa4096,

  /// A 6144-bit modulus.
  rsa6144,

  /// An 8192-bit modulus.
  rsa8192,
}

/// An algorithm a [KeyPair] signs with: a padding and a hash.
///
/// Each signs as the [VerificationAlgorithm] of the same name verifies.
final class SigningAlgorithm {
  const SigningAlgorithm._(this._id, this._name);

  /// RSASSA-PSS with SHA-256, MGF1-SHA-256, and a salt of [saltLength]
  /// bytes, throwing [RangeError] unless it is 0 to 65535. A modulus too
  /// short for the salt refuses to sign with it.
  SigningAlgorithm.pssSha256Salt(int saltLength)
    : this._(_pss(3, saltLength), 'RSA_PSS_SHA256_SALT_$saltLength');

  /// RSASSA-PSS with SHA-384, MGF1-SHA-384, and a salt of [saltLength]
  /// bytes, throwing [RangeError] unless it is 0 to 65535. A modulus too
  /// short for the salt refuses to sign with it.
  SigningAlgorithm.pssSha384Salt(int saltLength)
    : this._(_pss(4, saltLength), 'RSA_PSS_SHA384_SALT_$saltLength');

  /// RSASSA-PSS with SHA-512, MGF1-SHA-512, and a salt of [saltLength]
  /// bytes, throwing [RangeError] unless it is 0 to 65535. A modulus too
  /// short for the salt refuses to sign with it.
  SigningAlgorithm.pssSha512Salt(int saltLength)
    : this._(_pss(5, saltLength), 'RSA_PSS_SHA512_SALT_$saltLength');

  final int _id;
  final String _name;

  /// RSASSA-PKCS1-v1_5 with SHA-256.
  static const pkcs1Sha256 = SigningAlgorithm._(0, 'RSA_PKCS1_SHA256');

  /// RSASSA-PKCS1-v1_5 with SHA-384.
  static const pkcs1Sha384 = SigningAlgorithm._(1, 'RSA_PKCS1_SHA384');

  /// RSASSA-PKCS1-v1_5 with SHA-512.
  static const pkcs1Sha512 = SigningAlgorithm._(2, 'RSA_PKCS1_SHA512');

  /// RSASSA-PSS with SHA-256, MGF1-SHA-256, and a salt as long as the hash.
  static const pssSha256 = SigningAlgorithm._(3, 'RSA_PSS_SHA256');

  /// RSASSA-PSS with SHA-384, MGF1-SHA-384, and a salt as long as the hash.
  static const pssSha384 = SigningAlgorithm._(4, 'RSA_PSS_SHA384');

  /// RSASSA-PSS with SHA-512, MGF1-SHA-512, and a salt as long as the hash.
  static const pssSha512 = SigningAlgorithm._(5, 'RSA_PSS_SHA512');

  @override
  String toString() => _name;
}

/// An algorithm a [PublicKey] verifies with: a padding, a hash, and the
/// smallest modulus it accepts, 2048 bits for each here and others in
/// `package:rind/rsa_legacy.dart`. A PSS salt too long for a modulus raises
/// that floor.
final class VerificationAlgorithm {
  const VerificationAlgorithm._(this._id, this._name);

  /// RSASSA-PSS with SHA-256 and a salt of exactly [saltLength] bytes, as
  /// [SigningAlgorithm.pssSha256Salt] signs, throwing [RangeError] unless it
  /// is 0 to 65535. A modulus too short for the salt refuses to verify with
  /// it.
  VerificationAlgorithm.pssSha256Salt(int saltLength)
    : this._(_pss(3, saltLength), 'RSA_PSS_SHA256_SALT_$saltLength');

  /// RSASSA-PSS with SHA-384 and a salt of exactly [saltLength] bytes, as
  /// [SigningAlgorithm.pssSha384Salt] signs, throwing [RangeError] unless it
  /// is 0 to 65535. A modulus too short for the salt refuses to verify with
  /// it.
  VerificationAlgorithm.pssSha384Salt(int saltLength)
    : this._(_pss(4, saltLength), 'RSA_PSS_SHA384_SALT_$saltLength');

  /// RSASSA-PSS with SHA-512 and a salt of exactly [saltLength] bytes, as
  /// [SigningAlgorithm.pssSha512Salt] signs, throwing [RangeError] unless it
  /// is 0 to 65535. A modulus too short for the salt refuses to verify with
  /// it.
  VerificationAlgorithm.pssSha512Salt(int saltLength)
    : this._(_pss(5, saltLength), 'RSA_PSS_SHA512_SALT_$saltLength');

  final int _id;
  final String _name;

  /// RSASSA-PKCS1-v1_5 with SHA-256.
  static const pkcs1Sha256 = VerificationAlgorithm._(0, 'RSA_PKCS1_SHA256');

  /// RSASSA-PKCS1-v1_5 with SHA-384.
  static const pkcs1Sha384 = VerificationAlgorithm._(1, 'RSA_PKCS1_SHA384');

  /// RSASSA-PKCS1-v1_5 with SHA-512.
  static const pkcs1Sha512 = VerificationAlgorithm._(2, 'RSA_PKCS1_SHA512');

  /// RSASSA-PSS with SHA-256 and a salt as long as the hash.
  static const pssSha256 = VerificationAlgorithm._(3, 'RSA_PSS_SHA256');

  /// RSASSA-PSS with SHA-384 and a salt as long as the hash.
  static const pssSha384 = VerificationAlgorithm._(4, 'RSA_PSS_SHA384');

  /// RSASSA-PSS with SHA-512 and a salt as long as the hash.
  static const pssSha512 = VerificationAlgorithm._(5, 'RSA_PSS_SHA512');

  /// RSASSA-PSS with SHA-256 and a salt of any length.
  static const pssSha256AnySalt = VerificationAlgorithm._(
    6,
    'RSA_PSS_SHA256_ANY_SALT',
  );

  /// RSASSA-PSS with SHA-384 and a salt of any length.
  static const pssSha384AnySalt = VerificationAlgorithm._(
    7,
    'RSA_PSS_SHA384_ANY_SALT',
  );

  /// RSASSA-PSS with SHA-512 and a salt of any length.
  static const pssSha512AnySalt = VerificationAlgorithm._(
    8,
    'RSA_PSS_SHA512_ANY_SALT',
  );

  @override
  String toString() => _name;
}

// The id of PSS with the hash of PSS id [pss] and a salt of [saltLength]
// bytes, as `rind_dart_rsa_sign` and the other RSA calls decode it.
int _pss(int pss, int saltLength) {
  if (saltLength < 0 || saltLength > 0xffff) {
    throw RangeError.range(saltLength, 0, 0xffff, 'saltLength');
  }
  return 1 << 24 | saltLength << 8 | pss;
}

/// RSASSA-PKCS1-v1_5 with SHA-1, for old signatures.
const pkcs1Sha1 = VerificationAlgorithm._(100, 'RSA_PKCS1_SHA1');

/// RSASSA-PKCS1-v1_5 with SHA-1, for old keys of 1024 bits or more.
const pkcs1Min1024Sha1 = VerificationAlgorithm._(101, 'RSA_PKCS1_1024_SHA1');

/// RSASSA-PKCS1-v1_5 with SHA-256, for old keys of 1024 bits or more.
const pkcs1Min1024Sha256 = VerificationAlgorithm._(
  102,
  'RSA_PKCS1_1024_SHA256',
);

/// RSASSA-PKCS1-v1_5 with SHA-512, for old keys of 1024 bits or more.
const pkcs1Min1024Sha512 = VerificationAlgorithm._(
  103,
  'RSA_PKCS1_1024_SHA512',
);

/// RSASSA-PKCS1-v1_5 with SHA-384, for keys of 3072 bits or more only.
const pkcs1Min3072Sha384 = VerificationAlgorithm._(
  104,
  'RSA_PKCS1_3072_SHA384',
);

/// An RSA public key, which verifies with any [VerificationAlgorithm]
/// whose modulus floor it meets.
final class PublicKey extends _Handle {
  PublicKey._(Pointer<Void> pointer) : super(pointer, _publicKeyFinalizer);

  PublicKey._parse(int source, Uint8List bytes, [Uint8List? exponent])
    : this._(_new(source, bytes, exponent ?? Uint8List(0)));

  static Pointer<Void> _new(int source, Uint8List bytes, Uint8List exponent) =>
      newHandle(
        (out) => _publicKeyNew(
          source,
          bytes.address,
          bytes.length,
          exponent.address,
          exponent.length,
          out,
        ),
      );

  /// Parses a PKCS#1 `RSAPublicKey`, throwing [RindError.keyRejected] for a
  /// malformed one. A modulus below an algorithm's floor parses, and
  /// [verify] refuses it.
  PublicKey(Uint8List der) : this._parse(0, der);

  /// Parses a `SubjectPublicKeyInfo`, throwing [RindError.keyRejected] for a
  /// malformed one or one naming another algorithm.
  PublicKey.fromSpki(Uint8List der) : this._parse(1, der);

  /// Loads a key from its big-endian modulus [n] and exponent [e], as a JWK
  /// carries them.
  PublicKey.fromComponents({required Uint8List n, required Uint8List e})
    : this._parse(2, n, e);

  /// Checks that [signature] is the key's signature of [message] under
  /// [algorithm], throwing [RindError.badSignature] if not, or
  /// [RindError.keyRejected] if the modulus is below [algorithm]'s floor or
  /// too short for its PSS salt.
  void verify(
    VerificationAlgorithm algorithm,
    Uint8List message,
    Uint8List signature,
  ) {
    check(
      _publicKeyVerify(
        _pointer,
        algorithm._id,
        message.address,
        message.length,
        signature.address,
        signature.length,
      ),
    );
  }

  /// The modulus's length in bytes, which is its signatures' length too.
  int get modulusLength => check(_publicKeyModulusLen(_pointer));

  /// The key's PKCS#1 `RSAPublicKey` encoding, as [PublicKey.new] takes it.
  Uint8List get bytes => _export(0);

  /// Encodes the key as a `SubjectPublicKeyInfo`.
  Uint8List toSpki() => _export(1);

  Uint8List _export(int spki) => output(
    exportLength,
    (out) => _publicKeyExport(_pointer, spki, out.address, out.length),
  );
}

/// An RSA key pair.
///
/// Generating a key and signing take milliseconds to seconds, so run them
/// off the UI isolate, as with `Isolate.run`.
final class KeyPair extends _Handle {
  KeyPair._(Pointer<Void> pointer) : super(pointer, _keyPairFinalizer);

  static Pointer<Void> _parse(int source, Uint8List der) => nativeCopy(
    der,
    (bytes) =>
        newHandle((out) => _keyPairNew(source, 0, bytes, der.length, out)),
  );

  /// Generates a random key pair of [size].
  KeyPair.generate(KeySize size)
    : this._(newHandle((out) => _keyPairNew(0, size.index, nullptr, 0, out)));

  /// Parses a PKCS#8 private key.
  KeyPair.fromPkcs8(Uint8List der) : this._(_parse(1, der));

  /// Parses a PKCS#1 `RSAPrivateKey`.
  KeyPair.fromPkcs1(Uint8List der) : this._(_parse(2, der));

  /// The public key, which verifies the key pair's signatures.
  late final PublicKey publicKey = PublicKey._(
    newHandle((out) => _keyPairPublicKey(_pointer, out)),
  );

  /// Signs [message] with [algorithm].
  Uint8List sign(SigningAlgorithm algorithm, Uint8List message) =>
      nativeCopy(message, (input) {
        return nativeCopy(Uint8List(_modulusLength), (out) {
          final len = check(
            _sign(
              _pointer,
              algorithm._id,
              input,
              message.length,
              out,
              _modulusLength,
            ),
          );
          return Uint8List.fromList(out.asTypedList(len));
        });
      });

  /// Encodes the private key as PKCS#8.
  Uint8List toPkcs8() => output(
    exportLength,
    (out) => _keyPairExport(_pointer, 1, out.address, out.length),
  );
}

/// An RSA-OAEP algorithm: its hash, which MGF1 uses too.
final class OaepAlgorithm {
  const OaepAlgorithm._(this._id, this._name);

  final int _id;
  final String _name;

  /// RSA-OAEP with SHA-256.
  static const sha256 = OaepAlgorithm._(0, 'RSA-OAEP-SHA256');

  /// RSA-OAEP with SHA-384.
  static const sha384 = OaepAlgorithm._(1, 'RSA-OAEP-SHA384');

  /// RSA-OAEP with SHA-512.
  static const sha512 = OaepAlgorithm._(2, 'RSA-OAEP-SHA512');

  @override
  String toString() => _name;
}

/// RSA-OAEP with SHA-1, for protocols that still require it.
const oaepSha1 = OaepAlgorithm._(100, 'RSA-OAEP-SHA1');

/// An RSA private key that decrypts RSA-OAEP ciphertexts.
///
/// Generating a key and decrypting take milliseconds to seconds, so run
/// them off the UI isolate, as with `Isolate.run`.
final class DecryptingKey extends _Handle {
  DecryptingKey._(this.algorithm, int source, int size, Uint8List der)
    : super(
        nativeCopy(
          der,
          (bytes) => newHandle(
            (out) => _decryptingKeyNew(
              algorithm._id,
              source,
              size,
              bytes,
              der.length,
              out,
            ),
          ),
        ),
        _decryptingKeyFinalizer,
      );

  /// Generates a random key of [size] for [algorithm].
  DecryptingKey.generate(OaepAlgorithm algorithm, KeySize size)
    : this._(algorithm, 0, size.index, Uint8List(0));

  /// Parses a PKCS#8 private key for [algorithm].
  DecryptingKey.fromPkcs8(OaepAlgorithm algorithm, Uint8List der)
    : this._(algorithm, 1, 0, der);

  /// Parses a PKCS#1 `RSAPrivateKey` for [algorithm].
  DecryptingKey.fromPkcs1(OaepAlgorithm algorithm, Uint8List der)
    : this._(algorithm, 2, 0, der);

  /// The algorithm the key decrypts with.
  final OaepAlgorithm algorithm;

  /// The public key, which encrypts to this key.
  late final EncryptingKey publicKey = EncryptingKey._(
    algorithm,
    newHandle((out) => _decryptingKeyPublicKey(_pointer, out)),
  );

  /// Decrypts [ciphertext] sealed with [label], throwing
  /// [RindError.decryptFailed] if it does not decrypt.
  Uint8List decrypt(Uint8List ciphertext, {Uint8List? label}) {
    label ??= Uint8List(0);
    return nativeCopy(ciphertext, (input) {
      return nativeCopy(label!, (labelPointer) {
        return nativeCopy(Uint8List(_modulusLength), (out) {
          final len = check(
            _decrypt(
              _pointer,
              input,
              ciphertext.length,
              labelPointer,
              label!.length,
              out,
              _modulusLength,
            ),
          );
          return Uint8List.fromList(out.asTypedList(len));
        });
      });
    });
  }

  /// Encodes the private key as PKCS#8.
  Uint8List toPkcs8() => output(
    exportLength,
    (out) => _decryptingKeyExport(_pointer, 1, out.address, out.length),
  );
}

/// An RSA public key that encrypts with RSA-OAEP.
final class EncryptingKey extends _Handle {
  EncryptingKey._(this.algorithm, Pointer<Void> pointer)
    : super(pointer, _encryptingKeyFinalizer);

  EncryptingKey._parse(
    OaepAlgorithm algorithm,
    int source,
    Uint8List bytes, [
    Uint8List? exponent,
  ]) : this._(
         algorithm,
         _new(algorithm, source, bytes, exponent ?? Uint8List(0)),
       );

  static Pointer<Void> _new(
    OaepAlgorithm algorithm,
    int source,
    Uint8List bytes,
    Uint8List exponent,
  ) => newHandle(
    (out) => _encryptingKeyNew(
      algorithm._id,
      source,
      bytes.address,
      bytes.length,
      exponent.address,
      exponent.length,
      out,
    ),
  );

  /// Parses a PKCS#1 `RSAPublicKey` for [algorithm], refusing a modulus
  /// below 2048 bits.
  EncryptingKey(OaepAlgorithm algorithm, Uint8List der)
    : this._parse(algorithm, 0, der);

  /// Parses a `SubjectPublicKeyInfo` for [algorithm], refusing one naming
  /// another algorithm or a modulus below 2048 bits.
  EncryptingKey.fromSpki(OaepAlgorithm algorithm, Uint8List der)
    : this._parse(algorithm, 1, der);

  /// Loads a key for [algorithm] from its big-endian modulus [n] and
  /// exponent [e], as a JWK carries them.
  EncryptingKey.fromComponents(
    OaepAlgorithm algorithm, {
    required Uint8List n,
    required Uint8List e,
  }) : this._parse(algorithm, 2, n, e);

  /// The algorithm the key encrypts with.
  final OaepAlgorithm algorithm;

  /// Encrypts [message] with [label], returning a ciphertext as long as the
  /// modulus, and throwing [RindError.wrongLength] for a message longer
  /// than [maxMessageLength].
  Uint8List encrypt(Uint8List message, {Uint8List? label}) {
    label ??= Uint8List(0);
    return output(
      _modulusLength,
      (out) => _encrypt(
        _pointer,
        message.address,
        message.length,
        label!.address,
        label.length,
        out.address,
        out.length,
      ),
    );
  }

  /// The longest message the key encrypts, in bytes.
  int get maxMessageLength => check(_encryptingKeyMaxMessageLen(_pointer));

  /// The key's PKCS#1 `RSAPublicKey` encoding, as [EncryptingKey.new]
  /// takes it.
  Uint8List get bytes => _export(0);

  /// Encodes the key as a `SubjectPublicKeyInfo`.
  Uint8List toSpki() => _export(1);

  Uint8List _export(int spki) => output(
    exportLength,
    (out) => _encryptingKeyExport(_pointer, spki, out.address, out.length),
  );
}

// A native object, freed with [finalizer] when this is collected.
abstract base class _Handle implements Finalizable {
  _Handle(this._pointer, NativeFinalizer finalizer) {
    finalizer.attach(this, _pointer, detach: this);
  }

  final Pointer<Void> _pointer;
}

// RSA-8192's modulus, which bounds RSA's signatures, ciphertexts, and
// plaintexts.
const _modulusLength = 1024;

@Native<HandleFree>(symbol: 'rind_dart_rsa_key_pair_free')
external void _keyPairFree(Pointer<Void> pair);
final _keyPairFinalizer = finalizer(Native.addressOf(_keyPairFree));

// Not a leaf call: generating a key takes up to seconds.
@Native<
  IntPtr Function(Uint32, Uint32, Pointer<Uint8>, Size, Pointer<Pointer<Void>>)
>(symbol: 'rind_dart_rsa_key_pair_new')
external int _keyPairNew(
  int source,
  int size,
  Pointer<Uint8> bytes,
  int bytesLen,
  Pointer<Pointer<Void>> out,
);

@Native<
  IntPtr Function(
    Pointer<Void>,
    Uint32,
    Pointer<Uint8>,
    Size,
    Pointer<Uint8>,
    Size,
  )
>(symbol: 'rind_dart_rsa_sign')
external int _sign(
  Pointer<Void> pair,
  int algorithm,
  Pointer<Uint8> message,
  int messageLen,
  Pointer<Uint8> out,
  int outLen,
);

@Native<IntPtr Function(Pointer<Void>, Uint32, Pointer<Uint8>, Size)>(
  symbol: 'rind_dart_rsa_key_pair_export',
  isLeaf: true,
)
external int _keyPairExport(
  Pointer<Void> pair,
  int what,
  Pointer<Uint8> out,
  int outLen,
);

@Native<IntPtr Function(Pointer<Void>, Pointer<Pointer<Void>>)>(
  symbol: 'rind_dart_rsa_key_pair_public_key',
  isLeaf: true,
)
external int _keyPairPublicKey(Pointer<Void> pair, Pointer<Pointer<Void>> out);

@Native<HandleFree>(symbol: 'rind_dart_rsa_public_key_free')
external void _publicKeyFree(Pointer<Void> key);
final _publicKeyFinalizer = finalizer(Native.addressOf(_publicKeyFree));

@Native<
  IntPtr Function(
    Uint32,
    Pointer<Uint8>,
    Size,
    Pointer<Uint8>,
    Size,
    Pointer<Pointer<Void>>,
  )
>(symbol: 'rind_dart_rsa_public_key_new', isLeaf: true)
external int _publicKeyNew(
  int source,
  Pointer<Uint8> bytes,
  int bytesLen,
  Pointer<Uint8> exponent,
  int exponentLen,
  Pointer<Pointer<Void>> out,
);

@Native<
  IntPtr Function(
    Pointer<Void>,
    Uint32,
    Pointer<Uint8>,
    Size,
    Pointer<Uint8>,
    Size,
  )
>(symbol: 'rind_dart_rsa_public_key_verify', isLeaf: true)
external int _publicKeyVerify(
  Pointer<Void> key,
  int algorithm,
  Pointer<Uint8> message,
  int messageLen,
  Pointer<Uint8> signature,
  int signatureLen,
);

@Native<IntPtr Function(Pointer<Void>, Uint32, Pointer<Uint8>, Size)>(
  symbol: 'rind_dart_rsa_public_key_export',
  isLeaf: true,
)
external int _publicKeyExport(
  Pointer<Void> key,
  int spki,
  Pointer<Uint8> out,
  int outLen,
);

@Native<IntPtr Function(Pointer<Void>)>(
  symbol: 'rind_dart_rsa_public_key_modulus_len',
  isLeaf: true,
)
external int _publicKeyModulusLen(Pointer<Void> key);

@Native<HandleFree>(symbol: 'rind_dart_decrypting_key_free')
external void _decryptingKeyFree(Pointer<Void> key);
final _decryptingKeyFinalizer = finalizer(Native.addressOf(_decryptingKeyFree));

// Not a leaf call: generating a key takes up to seconds.
@Native<
  IntPtr Function(
    Uint32,
    Uint32,
    Uint32,
    Pointer<Uint8>,
    Size,
    Pointer<Pointer<Void>>,
  )
>(symbol: 'rind_dart_decrypting_key_new')
external int _decryptingKeyNew(
  int algorithm,
  int source,
  int size,
  Pointer<Uint8> bytes,
  int bytesLen,
  Pointer<Pointer<Void>> out,
);

@Native<IntPtr Function(Pointer<Void>, Pointer<Pointer<Void>>)>(
  symbol: 'rind_dart_decrypting_key_public_key',
  isLeaf: true,
)
external int _decryptingKeyPublicKey(
  Pointer<Void> key,
  Pointer<Pointer<Void>> out,
);

@Native<
  IntPtr Function(
    Pointer<Void>,
    Pointer<Uint8>,
    Size,
    Pointer<Uint8>,
    Size,
    Pointer<Uint8>,
    Size,
  )
>(symbol: 'rind_dart_decrypt')
external int _decrypt(
  Pointer<Void> key,
  Pointer<Uint8> ciphertext,
  int ciphertextLen,
  Pointer<Uint8> label,
  int labelLen,
  Pointer<Uint8> out,
  int outLen,
);

@Native<IntPtr Function(Pointer<Void>, Uint32, Pointer<Uint8>, Size)>(
  symbol: 'rind_dart_decrypting_key_export',
  isLeaf: true,
)
external int _decryptingKeyExport(
  Pointer<Void> key,
  int what,
  Pointer<Uint8> out,
  int outLen,
);

@Native<HandleFree>(symbol: 'rind_dart_encrypting_key_free')
external void _encryptingKeyFree(Pointer<Void> key);
final _encryptingKeyFinalizer = finalizer(Native.addressOf(_encryptingKeyFree));

@Native<
  IntPtr Function(
    Uint32,
    Uint32,
    Pointer<Uint8>,
    Size,
    Pointer<Uint8>,
    Size,
    Pointer<Pointer<Void>>,
  )
>(symbol: 'rind_dart_encrypting_key_new', isLeaf: true)
external int _encryptingKeyNew(
  int algorithm,
  int source,
  Pointer<Uint8> bytes,
  int bytesLen,
  Pointer<Uint8> exponent,
  int exponentLen,
  Pointer<Pointer<Void>> out,
);

@Native<
  IntPtr Function(
    Pointer<Void>,
    Pointer<Uint8>,
    Size,
    Pointer<Uint8>,
    Size,
    Pointer<Uint8>,
    Size,
  )
>(symbol: 'rind_dart_encrypt', isLeaf: true)
external int _encrypt(
  Pointer<Void> key,
  Pointer<Uint8> message,
  int messageLen,
  Pointer<Uint8> label,
  int labelLen,
  Pointer<Uint8> out,
  int outLen,
);

@Native<IntPtr Function(Pointer<Void>, Uint32, Pointer<Uint8>, Size)>(
  symbol: 'rind_dart_encrypting_key_export',
  isLeaf: true,
)
external int _encryptingKeyExport(
  Pointer<Void> key,
  int spki,
  Pointer<Uint8> out,
  int outLen,
);

@Native<IntPtr Function(Pointer<Void>)>(
  symbol: 'rind_dart_encrypting_key_max_message_len',
  isLeaf: true,
)
external int _encryptingKeyMaxMessageLen(Pointer<Void> key);
