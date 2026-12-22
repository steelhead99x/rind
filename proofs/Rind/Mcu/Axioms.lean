module
public import Rind.Mcu.Md5
public import Rind.Mcu.Sha512
public import Rind.Mcu.HmacApi
public import Rind.Mcu.ChaCha20Poly1305Api
@[expose] public section
open rind.mcu

/-!
The axioms the SHA-512 family's theorems on 32-bit microcontrollers rest on:
Lean's own, and nothing else. The rolled SHA-512 block function is proven
here; `RunsSha512`, a hypothesis of the SHA-512 family's theorems, states only
its entry checks.
MD5's digest API rests on no axiom, only on `Rind.Hide`'s hand model of
the optimiser barrier its steps run; `RunsMd5`, its hypothesis, states only
its entry checks.
A change here is a change to the trust base.
-/

/-- info: 'rind.mcu.sha512_family_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha512_family_digest

/-- info: 'rind.mcu.sha512_family_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha512_family_context

/-- info: 'rind.mcu.sign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sign_spec

/-- info: 'rind.mcu.verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_spec

/-- info: 'rind.mcu.context_with_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms context_with_key_spec

/-- info: 'rind.mcu.context_update_spec'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms context_update_spec'

/-- info: 'rind.mcu.context_sign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms context_sign_spec

/-- info: 'rind.mcu.chacha20_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_new

/-- info: 'rind.mcu.chacha20_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha20_mask

/-- info: 'rind.mcu.chacha.hchacha20_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha.hchacha20_spec

/-- info: 'rind.mcu.chacha.cipher_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chacha.cipher_spec

/-- info: 'rind.mcu.poly.absorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms poly.absorb

/-- info: 'rind.mcu.poly.split_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms poly.split_spec

/-- info: 'rind.mcu.poly.carry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms poly.carry_spec

/-- info: 'rind.mcu.poly.normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms poly.normalize

/-!
The Poly1305 word identities use `bv_decide`. As in `Rind.Armv7.Axioms`,
allow the compiled LRAT checker's certificates and Lean's own axioms.
The opaque alignment choice has no specification axiom. Both loads must
give the same answer.
-/

open Lean Elab Command in
elab "#bv_axioms " id:ident : command => do
  let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axs ← liftCoreM <| collectAxioms thm
  let other := axs.filter fun a =>
    a != ``propext && a != ``Classical.choice && a != ``Quot.sound &&
      (a.toString.splitOn "._native.bv_decide.ax_").length != 2
  unless other.isEmpty do throwError "{thm} depends on axioms: {other}"

#bv_axioms poly.mac_spec
#bv_axioms chacha20poly1305.seal_spec
#bv_axioms chacha20poly1305.open_spec
#bv_axioms chacha20poly1305.encrypt_spec
#bv_axioms chacha20poly1305.decrypt_spec
#bv_axioms chacha20poly1305.xencrypt_spec
#bv_axioms chacha20poly1305.xdecrypt_spec
#bv_axioms chacha20poly1305.chacha20_poly1305_new
#bv_axioms chacha20poly1305.chacha20_poly1305_seal
#bv_axioms chacha20poly1305.chacha20_poly1305_seal_append_tag
#bv_axioms chacha20poly1305.chacha20_poly1305_open_separate_tag
#bv_axioms chacha20poly1305.chacha20_poly1305_open
#bv_axioms chacha20poly1305.randomized_nonce_key_new
#bv_axioms chacha20poly1305.randomized_nonce_key_seal_append_tag
#bv_axioms chacha20poly1305.randomized_nonce_key_seal_append_tag_vec
#bv_axioms chacha20poly1305.randomized_nonce_key_open

/-- info: 'rind.mcu.md5_digest_api_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_digest_api_spec

/-- info: 'rind.mcu.md5_context_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms md5_context_spec
