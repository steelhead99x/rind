module
-- The standalone driver imports each audit with private definitions visible.
-- None of these imports belongs in an Aeneas target.
import Lean
meta import VerifiedGarbage.Spec.ChaCha20Poly1305.Contract
meta import VerifiedGarbage.Spec.Ctr.Contract
meta import VerifiedGarbage.Spec.EcKey.P256
meta import VerifiedGarbage.Spec.EcKey.P384
meta import VerifiedGarbage.Spec.Ecdh.Generic
meta import VerifiedGarbage.Spec.Ecdsa.P256
meta import VerifiedGarbage.Spec.Ecdsa.P384
meta import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
meta import VerifiedGarbage.Spec.Ed25519.Contract
meta import VerifiedGarbage.Spec.Ed25519.ExpandedSign
meta import VerifiedGarbage.Spec.Ed25519.KeyPair
meta import VerifiedGarbage.Spec.Gcm.Contiguous
meta import VerifiedGarbage.Spec.Gcm.Prepared
meta import VerifiedGarbage.Spec.Hmac.Generic
meta import VerifiedGarbage.Spec.MlKem.EncapsH
meta import VerifiedGarbage.Spec.Pbkdf2.Generic
meta import VerifiedGarbage.Spec.Poly1305.Contract
meta import VerifiedGarbage.Spec.X25519.Contract
import all Rind.VgAvxIfma
import all Rind.VgAudit.Artifacts.AesCtr.X86_64
import all Rind.VgAudit.Artifacts.AesGcm.AArch64
import all Rind.VgAudit.Artifacts.AesGcm.X86_64
import all Rind.VgAudit.Artifacts.ChaCha20.AArch64
import all Rind.VgAudit.Artifacts.ChaCha20.X86_64
import all Rind.VgAudit.Artifacts.ChaCha20Poly1305.AArch64
import all Rind.VgAudit.Artifacts.ChaCha20Poly1305.X86_64
import all Rind.VgAudit.Artifacts.EcP256.AArch64
import all Rind.VgAudit.Artifacts.EcP256.X86_64
import all Rind.VgAudit.Artifacts.EcP384.AArch64
import all Rind.VgAudit.Artifacts.EcP384.X86_64
import all Rind.VgAudit.Artifacts.EcdhP256.AArch64
import all Rind.VgAudit.Artifacts.EcdhP256.X86_64
import all Rind.VgAudit.Artifacts.EcdsaP256.AArch64
import all Rind.VgAudit.Artifacts.EcdsaP256.X86_64
import all Rind.VgAudit.Artifacts.EcdsaP384.AArch64
import all Rind.VgAudit.Artifacts.EcdsaP384.X86_64
import all Rind.VgAudit.Artifacts.Ed25519.X86_64
import all Rind.VgAudit.Artifacts.HmacSha384.X86_64
import all Rind.VgAudit.Artifacts.HmacSha512.X86_64
import all Rind.VgAudit.Artifacts.MlKem.AArch64
import all Rind.VgAudit.Artifacts.MlKem.X86_64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha1.AArch64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha256.AArch64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha384.AArch64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha512.AArch64
import all Rind.VgAudit.Artifacts.Poly1305.X86_64
import all Rind.VgAudit.Artifacts.Rsa.AArch64
import all Rind.VgAudit.Artifacts.Rsa.X86_64
import all Rind.VgAudit.Artifacts.X25519.X86_64
import all Rind.VgAudit.Proof.Sha512.AArch64.Sha3Backend
import all Rind.VgAudit.Proof.Variants.RsaPrivateCrt.X86_64.Ifma
import all Rind.VgAudit.Proof.Variants.RsaPublicPrecomputed.X86_64.Ifma

open Lean Meta Elab

set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
set_option format.width 110
set_option pp.deepTerms true

/- Project the contract of the checked program. The type indices carry the
printer list and symbol, including for the two VEX programs whose symbols
alone would select the wrong program. -/
private def readSource (src : Name) : MetaM (String × Expr) := do
  let value := mkConst src
  let ty ← inferType value
  unless ty.isAppOfArity ``rind.vg.Source 3 do throwError "expected a VG source: {src}"
  let .lit (.strVal sym) := ty.getAppArgs[2]! | throwError "nonliteral VG symbol: {src}"
  let program := ty.getAppArgs[1]!
  let arch := src.getPrefix
  let expected ← if src == ``rind.vg.x86_64.vexExchange || src == ``rind.vg.x86_64.vexVerify then
      pure ``AvxIfma.vexRoutines
    else if arch == `rind.vg.x86_64 then pure ``Cosim.ProgsX86_64.x86_64Routines
    else if arch == `rind.vg.aarch64 then pure ``Cosim.Progs.aarch64Routines
    else throwError "unknown VG target: {src}"
  unless program.isConstOf expected do throwError "wrong printer list for {src}"
  let contract ← mkAppM ``rind.vg.Source.contract #[value]
  return (sym, contract)

/- The width sometimes projects through an ABI containing private tables.
PBKDF2 also projects its streaming hash through a backend proof. Substitute
only definitionally equal spec terms, and reject every other proof name. -/
private def specOnly (term : Expr) : MetaM Expr := do
  let result ← Meta.transform term (pre := fun e => do
    if e.isAppOf ``VG.Abi.ptrBits then
      unless ← isDefEq e (mkNatLit 64) do throwError "unsupported pointer width {e}"
      return .done (mkNatLit 64)
    if e.isAppOf ``VG.Spec.Hmac.Instance.S then
      for h in [``VG.Spec.Hmac.sha1S, ``VG.Spec.Hmac.sha256S, ``VG.Spec.Hmac.sha384S, ``VG.Spec.Hmac.sha512S] do
        if ← isDefEq e (mkConst h) then return .done (mkConst h)
      throwError "unsupported HMAC instance {e}"
    return .continue)
  for n in result.getUsedConstants do
    if (`VG.Proof).isPrefixOf n || (`VG.Impl).isPrefixOf n then
      throwError "proof dependency {n} in {result}"
  return result

/- Check that printing a term and elaborating it again at its contract type
did not change any implicit arguments, instances or overloaded literals. -/
private def render (term : Expr) : Term.TermElabM String := do
  -- The public-key matcher abstracts over the curve instance. A fresh
  -- nested match is extensionally equal but not definitionally equal.
  let showMatch := !term.getUsedConstants.contains `VG.Spec.EcKey.Instance.publicKeyContract.match_1
  let printed ← withOptions (fun o => o.setBool `pp.match showMatch) (ppExpr term)
  let text := printed.pretty.replace " x =>" " _x =>"
  let .ok stx := Parser.runParserCategory (← getEnv) `term text
    | throwError "cannot parse VG term: {text}"
  let parsed ← Term.elabTermEnsuringType stx (some (← inferType term))
  Term.synthesizeSyntheticMVarsNoPostponing
  let parsed ← instantiateMVars parsed
  if parsed.hasMVar || !(← withTransparency .all <| isDefEq term parsed) then
    throwError "VG term changed during printing: {text}"
  return text

-- The SysV caller keeps its buffers above the stack space for nested
-- return addresses, one for public exponentiation and two for CRT.
example (k : VG.Contract VG.X86_64.isa) (s : VG.X86_64.State) :
    k.clear.pre s = (k.pre s ∧ ∀ r ∈ s.rd ++ s.wr, r.Disjoint ⟨s.gpr .rsp - 8, 8⟩) := rfl

example (k : VG.Contract VG.X86_64.isa) (s : VG.X86_64.State) :
    (k.clearN 2).pre s = (k.pre s ∧ ∀ r ∈ s.rd ++ s.wr, r.Disjoint ⟨s.gpr .rsp - 16, 16⟩) := rfl

private unsafe def extract (src : Name) : Term.TermElabM Unit := do
  let (sym, contract) ← readSource src
  if let some k ← whnfUntil contract ``VG.Sig.contract then
    let args := k.getAppArgs
    let abi := if src.getPrefix == `rind.vg.x86_64 then ``VG.X86_64.abi else ``VG.AArch64.abi
    -- Static tables can strengthen wf and reserved. They must never
    -- change the interpretation of the Rust pointers or the return value.
    for field in [``VG.Abi.ptrBits, ``VG.Abi.args, ``VG.Abi.argArea, ``VG.Abi.mem,
                  ``VG.Abi.ret, ``VG.Abi.retExt, ``VG.Abi.alignsBufs] do
      let actual ← mkAppM field #[args[1]!]
      let expected ← mkAppM field #[mkConst abi]
      unless ← isDefEq actual expected do throwError "wrong {field} for {src}"
    let sig ← specOnly args[2]!
    let pre ← specOnly args[3]!
    let post ← specOnly args[4]!
    let rust ← evalExpr String (mkConst ``String) (← mkAppM ``VG.Sig.rust #[sig])
    let decl := Json.mkObj [("source", toJson src.toString), ("symbol", toJson sym),
      ("rust", toJson rust), ("sig", toJson (← render sig)),
      ("pre", toJson (← render pre)), ("post", toJson (← render post))]
    IO.println decl.compress
  else
    let raw ← whnf contract
    unless raw.isAppOfArity ``VG.Contract.mk 5 do throwError "unknown contract for {src}"
    let expected ← match sym with
      | "vg_sha512_compress_sha512" => pure (mkConst ``VG.Proof.Sha512.compressAArch64)
      | "vg_rsa_public_precomputed_checked_ifma" => mkAppM ``VG.Contract.clear #[mkConst ``VG.Proof.Rsa.X86_64.pdChkContract]
      | "vg_rsa_private_crt_precomputed_ifma" | "vg_rsa_private_crt_precomputed_ifma512" =>
        mkAppM ``VG.Contract.clearN #[mkNatLit 2, mkConst ``VG.Proof.Bignum.X86_64.crtContractP]
      | _ => throwError "unregistered raw contract {src}"
    unless ← isDefEq contract expected do throwError "wrong raw contract for {src}"
    let pre ← whnf raw.getAppArgs[1]!
    let pre ← if sym.startsWith "vg_rsa_private" then do
      let base ← whnf (mkConst ``VG.Proof.Bignum.X86_64.crtContractP)
      whnf base.getAppArgs[1]!
    else if sym == "vg_rsa_public_precomputed_checked_ifma" then do
      let base ← whnf (mkConst ``VG.Proof.Rsa.X86_64.pdChkContract)
      whnf base.getAppArgs[1]!
    else pure pre
    if sym == "vg_sha512_compress_sha512" then
      unless ← isDefEq (mkConst ``VG.Impl.Sha512.AArch64.scratchBytes) (mkNatLit 640) do
        throwError "SHA-512 scratch layout changed"
    let post ← whnf raw.getAppArgs[2]!
    let frame ← withOptions (fun o => o.setBool `pp.structureInstances false) (render pre)
    let fields := [("source", toJson src.toString), ("symbol", toJson sym),
      ("pre", toJson frame), ("post", toJson (← render post))]
    let fields := if sym == "vg_sha512_compress_sha512" then
      ("sig", toJson "rind.aarch64.sha512_compress_sig") :: fields else fields
    IO.println (Json.mkObj fields).compress

run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_aes_ctr_vaes
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_aes_gcm_prepare_aes
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_aes_gcm_seal_contiguous_prepared_aes
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_aes_gcm_open_prepared_aes
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_aes_gcm_prepare_vpclmul_avx512
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_aes_gcm_open_prepared_vaes_vpclmul_avx512
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_chacha20_init
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_chacha20_apply_neon
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_chacha20_apply_sve2
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_chacha20_init
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_chacha20_apply_avx2
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_chacha20_apply_avx512vl
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_poly1305_update_avx2
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_poly1305_update_ifma
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_chacha20_poly1305_seal_sve2
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_chacha20_poly1305_open_sve2
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_chacha20_poly1305_seal_neon
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_chacha20_poly1305_open_neon
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_chacha20_poly1305_seal_ifma
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_chacha20_poly1305_open_ifma
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_ec_p256_public_key
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_ec_p256_public_key_adx
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_ec_p384_public_key
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_ec_p384_public_key
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_ec_p384_public_key_avx2
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_ecdh_p256
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_ecdh_p256_adx
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_ecdh_p256_ifma
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_ecdsa_p256_verify
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_ecdsa_p256_verify_adx
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_ecdsa_p256_verify_ifma
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_ecdsa_p384_verify
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_ecdsa_p384_verify_avx2
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_ed25519_key_pair_avx2_ifma
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_ed25519_sign_expanded_avx2_ifma
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_ed25519_verify_avx2_ifma
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_hmac_sha384_init_avx512
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_hmac_sha512_init_avx512
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_mlkem768_check_ek
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_mlkem768_encaps_x2_sha3_keccak_sha3
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_mlkem768_encaps_h_x2_sha3_keccak_sha3
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_mlkem768_check_ek
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_mlkem768_check_ek_avx2
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_mlkem768_encaps
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_mlkem768_encaps_avx
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_mlkem768_encaps_avx2
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_mlkem768_encaps_avx512
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_mlkem768_encaps_h
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_mlkem768_encaps_h_avx
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_mlkem768_encaps_h_avx2
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_mlkem768_encaps_h_avx512
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_mlkem768_keygen_avx512
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_mlkem768_decaps_avx512
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_pbkdf2_hmac_sha1_sha2
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_pbkdf2_hmac_sha256_sha2
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_pbkdf2_hmac_sha384_sha512
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_pbkdf2_hmac_sha512_sha512
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_rsa_public_precompute
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_rsa_public_precompute_adx
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_x25519_exchange_ifma
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_x25519_base_ifma
run_cmd Command.liftTermElabM <| extract ``rind.vg.aarch64.vg_sha512_compress_sha512
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_rsa_private_crt_precomputed_ifma
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_rsa_private_crt_precomputed_ifma512
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vg_rsa_public_precomputed_checked_ifma
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vexExchange
run_cmd Command.liftTermElabM <| extract ``rind.vg.x86_64.vexVerify
