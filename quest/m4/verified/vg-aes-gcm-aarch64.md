# [M] pyca/verified-garbage's aarch64 AES-GCM: constant time and the spec bridge

## Goal

`Rind/Aarch64/VgAesGcm.lean`'s three axioms rest on no unproven link between VG's spec and rind's, and VG's constant-time theorems of `vg_aes_gcm_{seal,open}_with_powers_aes` and `vg_aes_gcm_store_powers_aes` are restated beside them, as `Rind/Aarch64/VgChaCha20Poly1305Ct.lean` restates ChaCha20-Poly1305's.

## Plan

- Bridge: the axioms state VG's `Spec.Gcm.sealWithPowersContract` and `openWithPowersContract` in `Rind.Vale`'s `gcmEncrypt` and `gcmDecrypt`, trusting that VG's `Spec.Gcm.aesGcmEncrypt` and `decryptWith` are the same NIST SP 800-38D functions for a 96-bit IV and a 128-bit tag. Add `VerifiedGarbage.Spec.Gcm.Powers8` to `admin/import-vg-models`' `ROOTS`, state the axioms over VG's spec as `Rind/Aarch64/VgChaCha20Poly1305.lean`'s do, and prove it equals `gcmEncrypt` and `gcmDecrypt` (`Rind/GcmSpec.lean` and `Rind/S2nGcm.lean` have the vocabulary), as `Rind.VgChaCha20Poly1305` does for RFC 8439.
- Constant time: add `Cosim.Progs` entries for the `_aes` variants of the three routines, as `chacha20Poly1305SealSve2` is, and state `VG.ConstantTime` of each under `sealWithPowersContract`, `openWithPowersContract`, and `storePowersContract`, citing VG's registrations (once [vg-proofs/vendor-and-check](/quest/m4/verified/vg-proofs/vendor-and-check.md) has vendored VG's checked proofs, prove them directly as theorems from VG's checked artifacts rather than axioms; otherwise [vg-proofs/bridge-from-checked](/quest/m4/verified/vg-proofs/bridge-from-checked.md) converts them). `admin/ctgrind`'s `vg-aes-gcm-open-result` suppression, which covers the open's branch on its result, is the check until then, and neither it nor `ct_qemu_aes_gcm` (which asserts `eight_way.is_some()`) traces VG's seal or open with a secret key, nonce, and message: add an `eight_way: None` AES-192 pass tracing seal and open with a right and a wrong tag, as `ct_qemu_chacha20poly1305` does, and narrow the suppression.
- The cell: `LazyVgKey::get`'s context (rind's round keys, which `HwKeyIs` proves are FIPS 197's, the hash subkey from `encrypt_block`, then `vg_aes_gcm_store_powers_aes`) is an axiom today, as `VgKey::new` is inline assembly and a transmute Aeneas cannot translate: model it by hand, quoting the Rust, so `vgKeyRepr` is proven from the round keys rather than assumed.
- Decided 2026-12-01 (maintainer, [on the PR that added the axioms](https://github.com/kixel-ai/rind/pull/1262#issuecomment-7329023548)): the three axioms land as a trusted restatement, like the s2n-bignum axioms, with this quest owning the bridge and the constant-time theorems; they are not proven in that PR and the routines are not marked `UNCOVERED`.

## Related

- [aarch64's AES-192-GCM kernels are proven](/quest/m4/verified/aes-gcm-aarch64-192.md) - shares the AES-192-GCM proof files it extends
