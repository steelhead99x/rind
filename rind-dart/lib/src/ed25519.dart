// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// Its own library, so its names match rind's `ed25519` module's.
@DefaultAsset(nativeAssetId)
library;

import 'dart:ffi';
import 'dart:typed_data';

import 'error.dart';
import 'native.dart';

/// An Ed25519 public key.
final class PublicKey extends _Handle {
  PublicKey._(Pointer<Void> pointer) : super(pointer, _publicKeyFinalizer);

  PublicKey._parse(int source, Uint8List bytes)
    : this._(
        newHandle(
          (out) => _publicKeyNew(source, bytes.address, bytes.length, out),
        ),
      );

  /// Parses a public key from its 32 bytes, throwing
  /// [RindError.keyRejected] for a malformed one.
  PublicKey(Uint8List bytes) : this._parse(0, bytes);

  /// Parses a `SubjectPublicKeyInfo`, throwing [RindError.keyRejected] for a
  /// malformed one or one naming another algorithm.
  PublicKey.fromSpki(Uint8List der) : this._parse(1, der);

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

  /// The key's 32 bytes, as [PublicKey.new] takes them.
  Uint8List get bytes => _export(0);

  /// Encodes the key as a `SubjectPublicKeyInfo`.
  Uint8List toSpki() => _export(1);

  Uint8List _export(int spki) => output(
    exportLength,
    (out) => _publicKeyExport(_pointer, spki, out.address, out.length),
  );
}

/// An Ed25519 key pair.
final class KeyPair extends _Handle {
  KeyPair._(int source, Uint8List bytes, [Uint8List? publicKey])
    : super(_new(source, bytes, publicKey ?? Uint8List(0)), _keyPairFinalizer);

  static Pointer<Void> _new(int source, Uint8List bytes, Uint8List publicKey) =>
      newHandle(
        (out) => _keyPairNew(
          source,
          bytes.address,
          bytes.length,
          publicKey.address,
          publicKey.length,
          out,
        ),
      );

  /// Generates a random key pair.
  KeyPair.generate() : this._(0, Uint8List(0));

  /// Parses a PKCS#8 v1 or v2 private key.
  KeyPair.fromPkcs8(Uint8List der) : this._(1, der);

  /// Loads a key pair from its 32-byte seed.
  KeyPair.fromSeed(Uint8List seed) : this._(2, seed);

  /// Loads a key pair from its 32-byte seed, refused unless [publicKey] is
  /// its public key.
  KeyPair.fromSeedAndPublicKey(Uint8List seed, Uint8List publicKey)
    : this._(3, seed, publicKey);

  /// The public key, which verifies the key pair's signatures.
  late final PublicKey publicKey = PublicKey._(
    newHandle((out) => _keyPairPublicKey(_pointer, out)),
  );

  /// Signs [message].
  Uint8List sign(Uint8List message) => output(
    64,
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

  /// Encodes the private key as PKCS#8 v2, with its public key.
  Uint8List toPkcs8() => _export(1);

  /// Encodes the private key as PKCS#8 v1, without its public key.
  Uint8List toPkcs8v1() => _export(2);

  /// The private key's 32-byte seed.
  Uint8List toSeed() => _export(3);
}

// A native object, freed with [finalizer] when this is collected.
abstract base class _Handle implements Finalizable {
  _Handle(this._pointer, NativeFinalizer finalizer) {
    finalizer.attach(this, _pointer, detach: this);
  }

  final Pointer<Void> _pointer;
}

@Native<HandleFree>(symbol: 'rind_dart_ed25519_key_pair_free')
external void _keyPairFree(Pointer<Void> pair);
final _keyPairFinalizer = finalizer(Native.addressOf(_keyPairFree));

@Native<
  IntPtr Function(
    Uint32,
    Pointer<Uint8>,
    Size,
    Pointer<Uint8>,
    Size,
    Pointer<Pointer<Void>>,
  )
>(symbol: 'rind_dart_ed25519_key_pair_new', isLeaf: true)
external int _keyPairNew(
  int source,
  Pointer<Uint8> bytes,
  int bytesLen,
  Pointer<Uint8> publicKey,
  int publicKeyLen,
  Pointer<Pointer<Void>> out,
);

@Native<
  IntPtr Function(Pointer<Void>, Pointer<Uint8>, Size, Pointer<Uint8>, Size)
>(symbol: 'rind_dart_ed25519_sign', isLeaf: true)
external int _sign(
  Pointer<Void> pair,
  Pointer<Uint8> message,
  int messageLen,
  Pointer<Uint8> out,
  int outLen,
);

@Native<IntPtr Function(Pointer<Void>, Uint32, Pointer<Uint8>, Size)>(
  symbol: 'rind_dart_ed25519_key_pair_export',
  isLeaf: true,
)
external int _keyPairExport(
  Pointer<Void> pair,
  int what,
  Pointer<Uint8> out,
  int outLen,
);

@Native<IntPtr Function(Pointer<Void>, Pointer<Pointer<Void>>)>(
  symbol: 'rind_dart_ed25519_key_pair_public_key',
  isLeaf: true,
)
external int _keyPairPublicKey(Pointer<Void> pair, Pointer<Pointer<Void>> out);

@Native<HandleFree>(symbol: 'rind_dart_ed25519_public_key_free')
external void _publicKeyFree(Pointer<Void> key);
final _publicKeyFinalizer = finalizer(Native.addressOf(_publicKeyFree));

@Native<IntPtr Function(Uint32, Pointer<Uint8>, Size, Pointer<Pointer<Void>>)>(
  symbol: 'rind_dart_ed25519_public_key_new',
  isLeaf: true,
)
external int _publicKeyNew(
  int source,
  Pointer<Uint8> bytes,
  int bytesLen,
  Pointer<Pointer<Void>> out,
);

@Native<
  IntPtr Function(Pointer<Void>, Pointer<Uint8>, Size, Pointer<Uint8>, Size)
>(symbol: 'rind_dart_ed25519_public_key_verify', isLeaf: true)
external int _publicKeyVerify(
  Pointer<Void> key,
  Pointer<Uint8> message,
  int messageLen,
  Pointer<Uint8> signature,
  int signatureLen,
);

@Native<IntPtr Function(Pointer<Void>, Uint32, Pointer<Uint8>, Size)>(
  symbol: 'rind_dart_ed25519_public_key_export',
  isLeaf: true,
)
external int _publicKeyExport(
  Pointer<Void> key,
  int spki,
  Pointer<Uint8> out,
  int outLen,
);
