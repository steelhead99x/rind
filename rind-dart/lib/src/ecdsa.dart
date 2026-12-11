// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// Its own library, so its names match rind's `ecdsa` module's.
@DefaultAsset(nativeAssetId)
library;

import 'dart:ffi';
import 'dart:typed_data';

import 'error.dart';
import 'native.dart';

/// An algorithm a [KeyPair] signs with: a curve, a hash, and a signature
/// encoding, ASN.1 DER or fixed-length `r || s`.
///
/// Each signs as the [VerificationAlgorithm] of the same name verifies.
enum SigningAlgorithm {
  /// ECDSA on P-256 with SHA-256, DER-encoded.
  p256Sha256Asn1(0),

  /// ECDSA on P-256 with SHA-256, fixed-length, as JWS's ES256.
  p256Sha256Fixed(1),

  /// ECDSA on P-384 with SHA-384, DER-encoded.
  p384Sha384Asn1(2),

  /// ECDSA on P-384 with SHA-384, fixed-length, as JWS's ES384.
  p384Sha384Fixed(3),

  /// ECDSA on P-521 with SHA-512, DER-encoded.
  p521Sha512Asn1(4),

  /// ECDSA on P-521 with SHA-512, fixed-length, as JWS's ES512.
  p521Sha512Fixed(5);

  const SigningAlgorithm(this._id);

  final int _id;
}

/// An algorithm a [PublicKey] verifies with: a curve, a hash, and a
/// signature encoding.
enum VerificationAlgorithm {
  /// ECDSA on P-256 with SHA-256, DER-encoded.
  p256Sha256Asn1(0),

  /// ECDSA on P-256 with SHA-384, DER-encoded.
  p256Sha384Asn1(1),

  /// ECDSA on P-256 with SHA-512, DER-encoded.
  p256Sha512Asn1(2),

  /// ECDSA on P-384 with SHA-256, DER-encoded.
  p384Sha256Asn1(3),

  /// ECDSA on P-384 with SHA-384, DER-encoded.
  p384Sha384Asn1(4),

  /// ECDSA on P-384 with SHA-512, DER-encoded.
  p384Sha512Asn1(5),

  /// ECDSA on P-521 with SHA-256, DER-encoded.
  p521Sha256Asn1(6),

  /// ECDSA on P-521 with SHA-384, DER-encoded.
  p521Sha384Asn1(7),

  /// ECDSA on P-521 with SHA-512, DER-encoded.
  p521Sha512Asn1(8),

  /// ECDSA on P-256 with SHA-256, fixed-length.
  p256Sha256Fixed(9),

  /// ECDSA on P-384 with SHA-384, fixed-length.
  p384Sha384Fixed(10),

  /// ECDSA on P-521 with SHA-512, fixed-length.
  p521Sha512Fixed(11);

  const VerificationAlgorithm(this._id);

  final int _id;
}

/// An ECDSA public key, which verifies with the algorithm it was parsed
/// for.
final class PublicKey extends _Handle {
  PublicKey._(Pointer<Void> pointer) : super(pointer, _publicKeyFinalizer);

  PublicKey._parse(VerificationAlgorithm algorithm, int source, Uint8List bytes)
    : this._(
        newHandle(
          (out) => _publicKeyNew(
            algorithm._id,
            source,
            bytes.address,
            bytes.length,
            out,
          ),
        ),
      );

  /// Parses an X9.62 [point] for [algorithm], uncompressed, compressed, or
  /// hybrid, throwing [RindError.keyRejected] for a malformed one or one off
  /// the curve. [bytes] is always the uncompressed point.
  PublicKey(VerificationAlgorithm algorithm, Uint8List point)
    : this._parse(algorithm, 0, point);

  /// Parses a `SubjectPublicKeyInfo` for [algorithm], throwing
  /// [RindError.keyRejected] for a malformed one or one naming another
  /// algorithm or curve.
  PublicKey.fromSpki(VerificationAlgorithm algorithm, Uint8List der)
    : this._parse(algorithm, 1, der);

  /// Checks that [signature] is the key's signature of [message], throwing
  /// [RindError.badSignature] if not.
  void verify(Uint8List message, Uint8List signature) {
    check(
      _publicKeyVerify(
        _pointer,
        message.address,
        message.length,
        signature.address,
        signature.length,
      ),
    );
  }

  /// The key's X9.62 uncompressed point, as [PublicKey.new] takes it.
  Uint8List get bytes => _export(0);

  /// Encodes the key as a `SubjectPublicKeyInfo`.
  Uint8List toSpki() => _export(1);

  Uint8List _export(int spki) => output(
    exportLength,
    (out) => _publicKeyExport(_pointer, spki, out.address, out.length),
  );
}

/// An ECDSA key pair, which signs with the algorithm it was made for.
final class KeyPair extends _Handle {
  KeyPair._(this.algorithm, int source, Uint8List bytes, [Uint8List? publicKey])
    : super(
        _new(algorithm, source, bytes, publicKey ?? Uint8List(0)),
        _keyPairFinalizer,
      );

  static Pointer<Void> _new(
    SigningAlgorithm algorithm,
    int source,
    Uint8List bytes,
    Uint8List publicKey,
  ) => newHandle(
    (out) => _keyPairNew(
      algorithm._id,
      source,
      bytes.address,
      bytes.length,
      publicKey.address,
      publicKey.length,
      out,
    ),
  );

  /// Generates a random key pair for [algorithm].
  KeyPair.generate(SigningAlgorithm algorithm)
    : this._(algorithm, 0, Uint8List(0));

  /// Parses a PKCS#8 private key for [algorithm]'s curve.
  KeyPair.fromPkcs8(SigningAlgorithm algorithm, Uint8List der)
    : this._(algorithm, 1, der);

  /// Parses a SEC1 `ECPrivateKey` for [algorithm]'s curve.
  KeyPair.fromSec1(SigningAlgorithm algorithm, Uint8List der)
    : this._(algorithm, 2, der);

  /// Loads a fixed-length big-endian [scalar], refused unless [publicKey],
  /// an X9.62 point, is its public key, as a JWK's `d` and `x`/`y` carry
  /// them.
  KeyPair.fromScalarAndPublicKey(
    SigningAlgorithm algorithm,
    Uint8List scalar,
    Uint8List publicKey,
  ) : this._(algorithm, 3, scalar, publicKey);

  /// The algorithm the key pair signs with.
  final SigningAlgorithm algorithm;

  /// The public key, which verifies the key pair's signatures with the
  /// [VerificationAlgorithm] of [algorithm]'s name.
  late final PublicKey publicKey = PublicKey._(
    newHandle((out) => _keyPairPublicKey(_pointer, out)),
  );

  /// Signs [message].
  Uint8List sign(Uint8List message) => output(
    _maxSignatureLength,
    (out) => _sign(
      _pointer,
      message.address,
      message.length,
      out.address,
      out.length,
    ),
  );

  Uint8List _export(int what) => output(
    exportLength,
    (out) => _keyPairExport(_pointer, what, out.address, out.length),
  );

  /// Encodes the private key as PKCS#8.
  Uint8List toPkcs8() => _export(1);

  /// Encodes the private key as a SEC1 `ECPrivateKey`.
  Uint8List toSec1() => _export(2);

  /// The private key's fixed-length big-endian scalar.
  Uint8List toScalar() => _export(3);
}

// A native object, freed with [finalizer] when this is collected.
abstract base class _Handle implements Finalizable {
  _Handle(this._pointer, NativeFinalizer finalizer) {
    finalizer.attach(this, _pointer, detach: this);
  }

  final Pointer<Void> _pointer;
}

// The longest signature, P-521's DER-encoded one.
const _maxSignatureLength = 139;

@Native<HandleFree>(symbol: 'rind_dart_ecdsa_key_pair_free')
external void _keyPairFree(Pointer<Void> pair);
final _keyPairFinalizer = finalizer(Native.addressOf(_keyPairFree));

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
>(symbol: 'rind_dart_ecdsa_key_pair_new', isLeaf: true)
external int _keyPairNew(
  int algorithm,
  int source,
  Pointer<Uint8> bytes,
  int bytesLen,
  Pointer<Uint8> publicKey,
  int publicKeyLen,
  Pointer<Pointer<Void>> out,
);

@Native<
  IntPtr Function(Pointer<Void>, Pointer<Uint8>, Size, Pointer<Uint8>, Size)
>(symbol: 'rind_dart_ecdsa_sign', isLeaf: true)
external int _sign(
  Pointer<Void> pair,
  Pointer<Uint8> message,
  int messageLen,
  Pointer<Uint8> out,
  int outLen,
);

@Native<IntPtr Function(Pointer<Void>, Uint32, Pointer<Uint8>, Size)>(
  symbol: 'rind_dart_ecdsa_key_pair_export',
  isLeaf: true,
)
external int _keyPairExport(
  Pointer<Void> pair,
  int what,
  Pointer<Uint8> out,
  int outLen,
);

@Native<IntPtr Function(Pointer<Void>, Pointer<Pointer<Void>>)>(
  symbol: 'rind_dart_ecdsa_key_pair_public_key',
  isLeaf: true,
)
external int _keyPairPublicKey(Pointer<Void> pair, Pointer<Pointer<Void>> out);

@Native<HandleFree>(symbol: 'rind_dart_ecdsa_public_key_free')
external void _publicKeyFree(Pointer<Void> key);
final _publicKeyFinalizer = finalizer(Native.addressOf(_publicKeyFree));

@Native<
  IntPtr Function(Uint32, Uint32, Pointer<Uint8>, Size, Pointer<Pointer<Void>>)
>(symbol: 'rind_dart_ecdsa_public_key_new', isLeaf: true)
external int _publicKeyNew(
  int algorithm,
  int source,
  Pointer<Uint8> bytes,
  int bytesLen,
  Pointer<Pointer<Void>> out,
);

@Native<
  IntPtr Function(Pointer<Void>, Pointer<Uint8>, Size, Pointer<Uint8>, Size)
>(symbol: 'rind_dart_ecdsa_public_key_verify', isLeaf: true)
external int _publicKeyVerify(
  Pointer<Void> key,
  Pointer<Uint8> message,
  int messageLen,
  Pointer<Uint8> signature,
  int signatureLen,
);

@Native<IntPtr Function(Pointer<Void>, Uint32, Pointer<Uint8>, Size)>(
  symbol: 'rind_dart_ecdsa_public_key_export',
  isLeaf: true,
)
external int _publicKeyExport(
  Pointer<Void> key,
  int spki,
  Pointer<Uint8> out,
  int outLen,
);
