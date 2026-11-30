// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// One library, so the native handles stay private to it. The signature and
// RSA libraries keep theirs private the same way.
library;

import 'dart:ffi';
import 'dart:typed_data';

import 'error.dart';
import 'native.dart';

part 'aead.dart';
part 'agreement.dart';
part 'cipher.dart';
part 'digest.dart';
part 'ffi.dart';
part 'hkdf.dart';
part 'hmac.dart';
part 'kem.dart';
part 'pbkdf2.dart';
part 'rand.dart';
