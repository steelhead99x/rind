module
public import Rind.Oprf
public import Rind.Sha2
public import Rind.Ed25519
public import Rind.Xmd.Rfc
public import Proofs.Curve25519.Ristretto.Map
@[expose] public section
open Aeneas Aeneas.Std rind.spec rind.spec.xmd curve25519

/-!
# RFC 9497's ciphersuites

Section 4's ciphersuites as `Rind.Oprf`'s `Suite`s.

ristretto255's elements are RFC 9496's representatives: the even points of
edwards25519, each standing for its class under `edwards.Rel`, which the
encoding, the identity test, and the group operations respect.
-/

namespace rind.spec.oprf

/-- RFC 9380's `expand_message_xmd` with SHA-512 to 64 bytes, which
ristretto255-SHA512's `HashToGroup` and `HashToScalar` take; empty outside
its domain, which no input the protocol hashes reaches. -/
def xmdSha512 (msg dst : List U8) : List U8 :=
  ((expand (fun m => (sha512 (m.map (⟨·⟩))).map (·.bv)) 128 64 (msg.map (·.bv)) (dst.map (·.bv)) 64).getD
    []).map (⟨·⟩)

open Classical in
/-- RFC 9497 section 4.1's ristretto255-SHA512: `DeserializeElement` is RFC
9496's `Decode`, refusing the identity. -/
noncomputable def ristretto255 : Suite where
  E := edwards.Point
  identifier := [114#u8, 105#u8, 115#u8, 116#u8, 114#u8, 101#u8, 116#u8, 116#u8, 111#u8, 50#u8, 53#u8, 53#u8,
    45#u8, 83#u8, 72#u8, 65#u8, 53#u8, 49#u8, 50#u8]
  order := n25519
  isIdentity P := edwards.Rel P 0
  generator := basepoint
  serialize P := leBytesOf 32 (Ristretto.encodeRepNat P)
  deserialize b :=
    if b.length = 32 then (Ristretto.decodeRepNat (leNat b)).filter (¬edwards.Rel · 0) else none
  serializeScalar n := leBytesOf 32 n
  deserializeScalar b := if b.length = 32 ∧ leNat b < n25519 then some (leNat b) else none
  hash := sha512
  hashToGroup msg dst := Ristretto.fromUniformRepNat (leNat (xmdSha512 msg dst))
  hashToScalar msg dst := leNat (xmdSha512 msg dst) % n25519

end rind.spec.oprf
