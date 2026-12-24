module
public import Rind.Exec.HashSpec
@[expose] public section

open rind.exec

/-!
# What HPKE's key schedule computes

RFC 9180's `LabeledExtract` and `LabeledExpand` (section 4), a DHKEM's
`ExtractAndExpand` (section 4.1), base mode's `KeySchedule` (section 5.1), and
`Export` (section 5.3), transliterated over HKDF with any PRF, as `Rind.HashSpec` states it. Labels are their ASCII
bytes, and `I2OSP(n, 2)` the two big-endian bytes of `n`.
-/

namespace rind.spec.hpke

/-- The ASCII bytes of a label RFC 9180 writes as a string, given as its
characters, which the kernel reduces as it does not a `String`. -/
def ascii (s : List Char) : List Byte := s.map fun c => BitVec.ofNat 8 c.toNat

/-- `I2OSP(n, 2)`: `n` as two big-endian bytes, of an `n` below 2^16. -/
def i2osp2 (n : Nat) : List Byte := (BitVec.ofNat 16 n).bytesBE

/-- `"HPKE-v1"`, the version label every labeled step starts with. -/
def version : List Byte := ascii ['H', 'P', 'K', 'E', '-', 'v', '1']

/-! RFC 9180's labels, each named as it reads. -/
def labelKem : List Byte := ascii ['K', 'E', 'M']
def labelHpke : List Byte := ascii ['H', 'P', 'K', 'E']
def labelEaePrk : List Byte := ascii ['e', 'a', 'e', '_', 'p', 'r', 'k']
def labelSharedSecret : List Byte :=
  ascii ['s', 'h', 'a', 'r', 'e', 'd', '_', 's', 'e', 'c', 'r', 'e', 't']
def labelPskIdHash : List Byte := ascii ['p', 's', 'k', '_', 'i', 'd', '_', 'h', 'a', 's', 'h']
def labelInfoHash : List Byte := ascii ['i', 'n', 'f', 'o', '_', 'h', 'a', 's', 'h']
def labelSecret : List Byte := ascii ['s', 'e', 'c', 'r', 'e', 't']
def labelKey : List Byte := ascii ['k', 'e', 'y']
def labelBaseNonce : List Byte := ascii ['b', 'a', 's', 'e', '_', 'n', 'o', 'n', 'c', 'e']
def labelExp : List Byte := ascii ['e', 'x', 'p']
def labelSec : List Byte := ascii ['s', 'e', 'c']

/-- A KEM's `suite_id`: `"KEM" || I2OSP(kem_id, 2)` (section 4.1). -/
def kemSuiteId (kemId : Nat) : List Byte := labelKem ++ i2osp2 kemId

/-- The key schedule's `suite_id`: `"HPKE" || I2OSP(kem_id, 2) ||
I2OSP(kdf_id, 2) || I2OSP(aead_id, 2)` (section 5.1). -/
def hpkeSuiteId (kemId kdfId aeadId : Nat) : List Byte :=
  labelHpke ++ i2osp2 kemId ++ i2osp2 kdfId ++ i2osp2 aeadId

section
variable (prf : List Byte → List Byte → List Byte) (hashLen : Nat)

/-- `LabeledExtract(salt, label, ikm)`: HKDF-Extract of `"HPKE-v1" ||
suite_id || label || ikm` under `salt`. -/
def labeledExtract (suiteId salt label ikm : List Byte) : List Byte :=
  hkdfExtract prf salt (version ++ suiteId ++ label ++ ikm)

/-- `LabeledExpand(prk, label, info, L)`: HKDF-Expand of `prk` with info
`I2OSP(L, 2) || "HPKE-v1" || suite_id || label || info`. -/
def labeledExpand (suiteId prk label info : List Byte) (L : Nat) : List Byte :=
  hkdfExpand prf hashLen prk (i2osp2 L ++ version ++ suiteId ++ label ++ info) L

/-- A DHKEM's `ExtractAndExpand(dh, kem_context)` (section 4.1), whose shared
secret is `Nsecret` bytes, the KDF's `Nh` for every DHKEM RFC 9180 defines. -/
def extractAndExpand (kemId : Nat) (dh kemContext : List Byte) : List Byte :=
  let eaePrk := labeledExtract prf (kemSuiteId kemId) [] labelEaePrk dh
  labeledExpand prf hashLen (kemSuiteId kemId) eaePrk labelSharedSecret kemContext hashLen

/-- Base mode's `key_schedule_context`: `mode || psk_id_hash || info_hash`,
with mode 0 and the empty `psk_id` (section 5.1). -/
def keyScheduleContext (suiteId info : List Byte) : List Byte :=
  [0] ++ labeledExtract prf suiteId [] labelPskIdHash [] ++
    labeledExtract prf suiteId [] labelInfoHash info

/-- Base mode's `secret`: `LabeledExtract(shared_secret, "secret", psk)`, with
the empty `psk` (section 5.1). -/
def keyScheduleSecret (suiteId sharedSecret : List Byte) : List Byte :=
  labeledExtract prf suiteId sharedSecret labelSecret []

/-- Base mode's `key`, `Nk` bytes (section 5.1). -/
def scheduleKey (suiteId sharedSecret info : List Byte) (nk : Nat) : List Byte :=
  labeledExpand prf hashLen suiteId (keyScheduleSecret prf suiteId sharedSecret) labelKey
    (keyScheduleContext prf suiteId info) nk

/-- Base mode's `base_nonce`, `Nn` bytes (section 5.1). -/
def scheduleBaseNonce (suiteId sharedSecret info : List Byte) (nn : Nat) : List Byte :=
  labeledExpand prf hashLen suiteId (keyScheduleSecret prf suiteId sharedSecret) labelBaseNonce
    (keyScheduleContext prf suiteId info) nn

/-- Base mode's `exporter_secret`, `Nh` bytes (section 5.1). -/
def scheduleExporterSecret (suiteId sharedSecret info : List Byte) : List Byte :=
  labeledExpand prf hashLen suiteId (keyScheduleSecret prf suiteId sharedSecret) labelExp
    (keyScheduleContext prf suiteId info) hashLen

/-- `Export(exporter_context, L)` (section 5.3). -/
def secretExport (suiteId exporterSecret exporterContext : List Byte) (L : Nat) : List Byte :=
  labeledExpand prf hashLen suiteId exporterSecret labelSec exporterContext L

end

/-- RFC 9180 §5.2, with rind's 64-bit counter zero-extended to 96 bits. -/
def computeNonce (base : List Byte) (seq : BitVec 64) : List Byte :=
  List.zipWith (· ^^^ ·) base (List.replicate 4 0 ++ seq.bytesBE)

/-- The input to SHAKE256 for draft-ietf-hpke-pq's DeriveKeyPair. -/
def deriveSeedInput (kemId : Nat) (ikm : List Byte) (n : Nat) : List Byte :=
  ikm ++ version ++ kemSuiteId kemId ++ i2osp2 13 ++
    ascii ['D','e','r','i','v','e','K','e','y','P','a','i','r'] ++ i2osp2 n

/-- RFC 9180 §7.1.3, before X25519 clamps its scalar for multiplication. -/
def deriveX25519 (prf : List Byte → List Byte → List Byte) (ikm : List Byte) : List Byte :=
  let suite := kemSuiteId 32
  let prk := labeledExtract prf suite [] (ascii ['d','k','p','_','p','r','k']) ikm
  labeledExpand prf 32 suite prk (ascii ['s','k']) [] 32

/-- The big-endian integer represented by a candidate scalar. -/
def scalarValue (sk : List Byte) : Nat :=
  sk.foldl (fun a b => 256 * a + b.toNat) 0

/-- One RFC 9180 §7.1.3 attempt, including the P-521 mask. -/
def candidate (prf : List Byte → List Byte → List Byte) (nh kemId nsk order : Nat)
    (prk : List Byte) (i : Nat) : Option (List Byte) :=
  let suite := kemSuiteId kemId
  let raw := labeledExpand prf nh suite prk (ascii ['c','a','n','d','i','d','a','t','e'])
    [BitVec.ofNat 8 i] nsk
  let sk := if kemId == 18 then raw.modify 0 (· &&& 1) else raw
  let k := scalarValue sk
  if 0 < k ∧ k < order then some sk else none

/-- RFC 9180 §7.1.3, the first nonzero candidate below the curve order.
P-521 has only one significant bit in its first octet. -/
def deriveNist (prf : List Byte → List Byte → List Byte) (nh kemId nsk order : Nat)
    (ikm : List Byte) : Option (List Byte) :=
  let suite := kemSuiteId kemId
  let prk := labeledExtract prf suite [] (ascii ['d','k','p','_','p','r','k']) ikm
  (List.range 256).findSome? (candidate prf nh kemId nsk order prk)

end rind.spec.hpke
