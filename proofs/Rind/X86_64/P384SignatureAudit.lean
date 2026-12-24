module
public import Rind.X86_64.VgHmacAudit
public import Rind.X86_64.EcdsaPublicWitnesses
public section

open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist
namespace rind.x86_64

/-! `VgHmacAudit` supplies the executions of VG's HMAC-SHA-384 key setup,
which P-384's nonce generator runs and `p384_ecdsa_sign` takes as
`RunsHmac512`, so `P384Signature` imports no VG proof. -/

/-- `p384_ecdsa_sign`, assuming only what the system and the CPU checks return. -/
theorem p384_ecdsa_sign_closed (h : Runs) (hvg : RunsP384) (hfill : getrandom.Returns 16#usize)
    (hsha : RunsSha512) (kp : high.signature.ecdsa.KeyPair) (d : Nat) (hkp : EcdsaKeyPairOf384 kp d)
    (msg : Slice U8) (hm : msg.length ≤ maxInput) :
    high.signature.ecdsa.KeyPair.sign kp msg ⦃ r =>
      (∀ sig, r = .Ok sig → high.signature.ecdsa.Signature.Insts.CoreConvertAsRefSliceU8.as_ref sig ⦃ b =>
        b.length = 96 ∧ ∃ k, 0 < k ∧ k < n384 ∧
          ecdsaP384Sign d k (sha384E msg.val) = some (beNat (b.val.take 48), beNat (b.val.drop 48)) ∧
          beNat (b.val.take 48) ≠ 0 ∧ beNat (b.val.drop 48) ≠ 0 ⦄) ∧
      ∀ err, r = .Err err → err = .RngFailed ⦄div :=
  p384_ecdsa_sign h hvg hfill (runsHmac512 hsha) kp d hkp msg hm

theorem witness.p384EcdsaSignClosed (h : Runs) (hv : RunsP384) (hs : RunsSha512)
    (hf : getrandom.Returns 16#usize) : hypotheses_of% p384_ecdsa_sign_closed := by
  obtain ⟨-, -, -, -, rest⟩ := witness.p384EcdsaSign h hv (runsHmac512 hs) hf
  exact ⟨h, hv, hf, hs, rest⟩

end rind.x86_64
