# [M] Prove x86_64 VAES AES-CTR and AES-CBC decryption

## Goal

On x86_64 CPUs with VAES, `aes{128,192,256}-ctr` and `aes{128,192,256}-cbc-decrypt` already run 256-bit VAES kernels marked ⚡. They earn the ✓ once rind composes VG's Lean CTR proofs, and a proof of rind's own CBC decryption program, into `AesModesApi.lean`.

## Plan

- **CTR** (done in Rust): from four blocks on CPUs with AVX2 and VAES, `HwKey::ctr32` (`rind/src/low/x86_64/aes_ctr.rs`) runs VG's proved 256-bit `vg_aes_ctr_vaes` (`VG.Spec.Ctr.aesContract`) on rind's round keys, split where the 32-bit counter wraps, since VG's contract counts over all 128 bits. Zen 3 and Zen 5 measured 0.48-0.53x aws-lc-rs's time at 16 KB on 256-bit vectors, so no wider kernel is needed.
- **CBC decrypt** (done in Rust): from sixteen blocks on CPUs with AVX2 and VAES, `aes_cbc::decrypt` runs rind's own routine on rind's inverse schedule (`HwDecKey`): `proofs/verified-garbage/RindIsa/X86_64/AesCbcVaes.lean`'s program, VG's `vg_aes_cbc_decrypt_unwiped_vaes` reading the equivalent inverse cipher's round keys instead of computing them, which `admin/aes-cbc-vaes` encodes and `admin/prove lean` checks rind's build emits. `Rind/X86_64/AesCbcVaesAsm.lean` proves its constant time.
- **Proofs**: the CTR theorems take `RunsAwsLcCtr` and the CBC decryption ones `RunsAwsLcCbc` (no VAES). Vendor `VerifiedGarbage.Spec.Ctr.Contract`, restate VG's CTR functional and `ConstantTime` theorems as axioms under the composition rule over a thin single-call wrapper, and prove the wrap-splitting loop. Prove the CBC program meets `Rind.Spec.Cbc.aesDecryptInvContract` in rind's x86_64 model, following VG's proof of `vg_aes_cbc_decrypt_unwiped_vaes` (`Proof/AesCbc/X86_64/{Decrypt,VaesDecrypt}.lean`), and that the equivalent inverse cipher on `invExpandKey` computes `aesInv`. Then compose both into `AesModesApi.lean` without the CPU hypotheses, pin in `proofs/Rind/X86_64/Axioms.lean`, document in `proofs/README.md`, and flip ALGORITHMS.md's ⚡ to ✓. `admin/bench-report` has no `aes*-ctr` or `aes*-cbc` `OPERATIONS` rows; add `benchmarks/verified.toml` entries only if those rows are registered first.

Fork notes (steelhead99x/rind), for the CTR half: This fork proved its own VAES CTR before syncing upstream's ([steelhead99x/rind#433](https://github.com/steelhead99x/rind/pull/433), commit fcaf278d0). The sync took upstream's Rust (the maintainer's pick, 2026-12-07) and dropped that proof, because it covered a different dispatch: only runs of 16 blocks or more whose counter does not wrap. Its pieces can be recovered with `git show fcaf278d0:<path>`:

- `proofs/verified-garbage/VerifiedGarbage/Spec/Ctr.lean` and `Spec/Ctr/Contract.lean`, vendored by `admin/import-vg-models` (re-add `VerifiedGarbage.Spec.Ctr.Contract` to its list and to LICENSE's list of vendored models).
- `proofs/Rind/X86_64/VgAesModes.lean`'s `vg_ctr32_spec`, restating VG's CTR contract in FIPS 197's terms, and its `admin/vg-citations.toml` entries, so `admin/vg-binding` covers `vg_aes_ctr_vaes` again (then drop its `UNCOVERED` entry).
- `AesModesLow.lean`'s `vg_ctr_block`: VG's whole-block counter increment equals aws-lc's 32-bit increment on a run that does not wrap.

What the CTR half needs on upstream's path, from those pieces:

- `vg_ctr32` calls VG's routine once per run up to each wrap and restarts the counter at `ivec`'s first 12 bytes: prove that loop is SP 800-38A's CTR over the whole input, from `vg_ctr32_spec` on each run and `vg_ctr_block` within it.
- Its runs start from four blocks, not sixteen; VG's contract holds for any whole number of blocks, so only the threshold in the hypotheses changes.
- `HwKey::vg_schedule` hands VG the AES-NI round keys: show they are the FIPS 197 schedule VG's contract names (the fork's `AesKey.lean` changes did this for its layout).
- Compose into `AesModesApi.lean` without `RunsAwsLcCtr`, pin the axioms in `proofs/Rind/X86_64/Axioms.lean`, update `proofs/README.md`, and flip ALGORITHMS.md's ⚡ on VAES AES-CTR to ✓. Run `admin/prove lean` and `admin/vg-binding`.

A later idea, not part of this quest: the fork also ran VG's `vg_aes_cbc_decrypt_vaes_avx512` for CBC decryption with AVX-512, measured 1.2-2.2x aws-lc's speed on Sapphire Rapids from 256 bytes (fcaf278d0's ALGORITHMS.md). Upstream's CBC kernel has no 512-bit variant; whether one pays on upstream's routine needs its own measurement.
