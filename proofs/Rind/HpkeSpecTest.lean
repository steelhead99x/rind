module
public import Rind.HpkeSpec
meta import Rind.HpkeSpec
@[expose] public section
open rind.spec rind.spec.hpke

/-!
Known-answer tests of `Rind.HpkeSpec`, whose transliteration of RFC 9180 is
trusted: its appendix A.1.1, DHKEM(X25519, HKDF-SHA256), HKDF-SHA256, and
AES-128-GCM in base mode, from DH through the shared secret to the key schedule's
context, secret, key, base nonce, and exporter secret, and two exports.
-/

namespace rind.spec.hpke.test

/-- The bytes `s` spells in hex. -/
def hex (s : String) : List Byte :=
  let d (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let rec go : List Char → List Byte
    | a :: b :: rest => BitVec.ofNat 8 (16 * d a + d b) :: go rest
    | _ => []
  go s.toList

def hmacSha256 := hmac sha256.hash 64

/-- A.1.1's `suite_id`: KEM 0x0020, KDF 0x0001, AEAD 0x0001. -/
def suiteId : List Byte := hpkeSuiteId 0x20 1 1

def info : List Byte := hex "4f6465206f6e2061204772656369616e2055726e"

def sharedSecret : List Byte :=
  hex "fe0e18c9f024ce43799ae393c7e8fe8fce9d218875e8227b0187c04e7d2ea1fc"

def exporterSecret : List Byte :=
  hex "45ff1c2e220db587171952c0592d5f5ebe103f1561a2614e38f2ffd47e99e3f8"

-- X25519(skEm, pkRm) = X25519(skRm, enc), computed with OpenSSL from A.1.1.
def dh : List Byte := hex "b3b5c19eab3f088ac18f23f774ff6414ba4fde45404d10085efc3e4dc9c72e35"
def enc : List Byte := hex "37fda3567bdbd628e88668c3c8d7e97d1d1253b6d4ea6d44c150f741f1bf4431"
def pkRm : List Byte := hex "3948cfe0ad1ddb695d780e59077195da6c56506b027329794ab02bca80815c4d"

#guard extractAndExpand hmacSha256 32 0x20 dh (enc ++ pkRm) == sharedSecret
#guard kemSuiteId 0x20 == hex "4b454d0020"
#guard suiteId == hex "48504b45002000010001"
#guard keyScheduleContext hmacSha256 suiteId info ==
  hex ("00725611c9d98c07c03f60095cd32d400d8347d45ed67097bbad50fc56da742d07" ++
    "cb6cffde367bb0565ba28bb02c90744a20f5ef37f30523526106f637abb05449")
#guard keyScheduleSecret hmacSha256 suiteId sharedSecret ==
  hex "12fff91991e93b48de37e7daddb52981084bd8aa64289c3788471d9a9712f397"
#guard scheduleKey hmacSha256 32 suiteId sharedSecret info 16 ==
  hex "4531685d41d65f03dc48f6b8302c05b0"
#guard scheduleBaseNonce hmacSha256 32 suiteId sharedSecret info 12 ==
  hex "56d890e5accaaf011cff4b7d"
#guard scheduleExporterSecret hmacSha256 32 suiteId sharedSecret info == exporterSecret
#guard secretExport hmacSha256 32 suiteId exporterSecret [] 32 ==
  hex "3853fe2b4035195a573ffc53856e77058e15d9ea064de3e59f4961d0095250ee"
#guard secretExport hmacSha256 32 suiteId exporterSecret (hex "00") 32 ==
  hex "2e8f0b54673c7029649d4eb9d5e33bf1872cf76d623ff164ac185da9e88c21a5"

end rind.spec.hpke.test
