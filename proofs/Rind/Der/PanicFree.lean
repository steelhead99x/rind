module
public import Rind.Der.Keys
public import Rind.PanicFree
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# DER readers never panic

The DER readers every target links, `Keys.lean`'s key containers and
`EcdsaSig.lean`'s signatures, are total on every byte slice, so each is
`PanicFree` for every input, the algorithm list and parameters included.
-/

namespace rind.der

theorem ecdsa_sig_from_bytes_panic_free (b : Slice U8) :
    PanicFree (high.asn1.Type.from_bytes.default
      high.asn1.pkix.EcdsaSigValue.Insts.RindHighAsn1Type b) :=
  .of_spec (from_bytes_spec b)

theorem der_to_fixed_panic_free (sig fixed : Slice U8) (L : Nat) (hL : fixed.length = 2 * L) :
    PanicFree (high.ecdsa.der_to_fixed sig fixed) :=
  .of_spec (der_to_fixed_spec sig fixed L hL)

theorem decode_rsa_public_key_panic_free (der : Slice U8) :
    PanicFree (high.asn1.decode_key high.asn1.pkix.RSAPublicKey.Insts.RindHighAsn1Type der) :=
  .of_spec (decode_rsa_public_key_spec der)

theorem pkcs8_decode_panic_free (slice : Slice U8) (algorithms : Slice high.asn1.ObjectId)
    (parameters : Option high.asn1.Any) :
    PanicFree (high.pkcs8.Key.decode slice algorithms parameters) :=
  .of_spec (pkcs8_decode_spec slice algorithms parameters)

theorem sec1_decode_panic_free (der : Slice U8) (curve : high.asn1.ObjectId) :
    PanicFree (high.sec1.decode der curve) :=
  .of_spec (sec1_decode_spec der curve)

theorem sec1_decode_pkcs8_panic_free (der : Slice U8) (curve : high.asn1.ObjectId) :
    PanicFree (high.sec1.decode_pkcs8 der curve) :=
  .of_spec (sec1_decode_pkcs8_spec der curve)

theorem spki_decode_panic_free (der : Slice U8) (algorithms : Slice high.asn1.ObjectId)
    (parameters : Option high.asn1.Any) :
    PanicFree (high.spki.decode der algorithms parameters) :=
  .of_spec (spki_decode_spec der algorithms parameters)

theorem pkcs1_components_panic_free (bytes : Slice U8) :
    PanicFree (high.rsa.pkcs1_components bytes) :=
  .of_spec (pkcs1_components_spec bytes)

theorem spki_components_panic_free (bytes : Slice U8) :
    PanicFree (high.rsa.spki_components bytes) :=
  .of_spec (spki_components_spec bytes)

theorem private_components_panic_free (bytes : Slice U8) :
    PanicFree (high.rsa.private_components bytes) :=
  .of_spec (private_components_spec bytes)

theorem pkcs8_private_components_panic_free (bytes : Slice U8) :
    PanicFree (high.rsa.pkcs8_private_components bytes) :=
  .of_spec (pkcs8_private_components_spec bytes)

end rind.der
