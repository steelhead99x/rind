# [M] Prove x86_64 VAES AES-CTR and AES-CBC decryption

## Goal

On x86_64 CPUs with VAES, `aes{128,192,256}-ctr` and `aes{128,192,256}-cbc-decrypt` already run 256-bit VAES kernels marked ⚡. They earn the ✓ once rind composes VG's Lean CTR proofs, and a proof of rind's own CBC decryption program, into `AesModesApi.lean`.

## Plan

- **CTR** (done in Rust): from four blocks on CPUs with AVX2 and VAES, `HwKey::ctr32` (`rind/src/low/x86_64/aes_ctr.rs`) runs VG's proved 256-bit `vg_aes_ctr_vaes` (`VG.Spec.Ctr.aesContract`) on rind's round keys, split where the 32-bit counter wraps, since VG's contract counts over all 128 bits. Zen 3 and Zen 5 measured 0.48-0.53x aws-lc-rs's time at 16 KB on 256-bit vectors, so no wider kernel is needed.
- **CBC decrypt** (done in Rust): from sixteen blocks on CPUs with AVX2 and VAES, `aes_cbc::decrypt` runs rind's own routine on rind's inverse schedule (`HwDecKey`): `proofs/verified-garbage/RindIsa/X86_64/AesCbcVaes.lean`'s program, VG's `vg_aes_cbc_decrypt_unwiped_vaes` reading the equivalent inverse cipher's round keys instead of computing them, which `admin/aes-cbc-vaes` encodes and `admin/prove lean` checks rind's build emits. `Rind/X86_64/AesCbcVaesAsm.lean` proves its constant time.
- **Proofs**: the CTR theorems take `RunsAwsLcCtr` and the CBC decryption ones `RunsAwsLcCbc` (no VAES). Vendor `VerifiedGarbage.Spec.Ctr.Contract`, restate VG's CTR functional and `ConstantTime` theorems as axioms under the composition rule over a thin single-call wrapper, and prove the wrap-splitting loop. Prove the CBC program meets `Rind.Spec.Cbc.aesDecryptInvContract` in rind's x86_64 model, following VG's proof of `vg_aes_cbc_decrypt_unwiped_vaes` (`Proof/AesCbc/X86_64/{Decrypt,VaesDecrypt}.lean`), and that the equivalent inverse cipher on `invExpandKey` computes `aesInv`. Then compose both into `AesModesApi.lean` without the CPU hypotheses, pin in `proofs/Rind/X86_64/Axioms.lean`, document in `proofs/README.md`, and flip ALGORITHMS.md's ⚡ to ✓. `admin/bench-report` has no `aes*-ctr` or `aes*-cbc` `OPERATIONS` rows; add `benchmarks/verified.toml` entries only if those rows are registered first.
