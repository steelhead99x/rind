# [M] Port the fork's VAES AES-CTR proof onto upstream's four-block, wrap-splitting path

## Goal

On x86_64 CPUs with AVX2 and VAES, rind's AES-CTR earns the ✓ again: `HwKey::ctr32` (`rind/src/low/x86_64/aes_ctr.rs`), which runs pyca/verified-garbage's `vg_aes_ctr_vaes` from four blocks and splits each call where the 32-bit counter wraps (kixel-ai/rind#1439), is proven to compute SP 800-38A's CTR mode, without `AesModesLow`'s `RunsAwsLcCtr` hypothesis.

Non-goals: CBC decryption's functional proof, which [vaes-aes-ctr-cbc](/quest/m2/speed/vaes-aes-ctr-cbc.md) owns, and changing the dispatch or its thresholds.

## Plan

This fork proved its own VAES CTR before syncing upstream's ([steelhead99x/rind#433](https://github.com/steelhead99x/rind/pull/433), commit fcaf278d0). The sync took upstream's Rust (the maintainer's pick, 2026-12-06) and dropped that proof, because it covered a different dispatch: only runs of 16 blocks or more whose counter does not wrap. Its pieces can be recovered with `git show fcaf278d0:<path>`:

- `proofs/verified-garbage/VerifiedGarbage/Spec/Ctr.lean` and `Spec/Ctr/Contract.lean`, vendored by `admin/import-vg-models` (re-add `VerifiedGarbage.Spec.Ctr.Contract` to its list and to LICENSE's list of vendored models).
- `proofs/Rind/X86_64/VgAesModes.lean`'s `vg_ctr32_spec`, restating VG's CTR contract in FIPS 197's terms, and its `admin/vg-citations.toml` entries, so `admin/vg-binding` covers `vg_aes_ctr_vaes` again (then drop its `UNCOVERED` entry).
- `AesModesLow.lean`'s `vg_ctr_block`: VG's whole-block counter increment equals aws-lc's 32-bit increment on a run that does not wrap.

What is new on upstream's path:

- `vg_ctr32` calls VG's routine once per run up to each wrap and restarts the counter at `ivec`'s first 12 bytes: prove that loop is SP 800-38A's CTR over the whole input, from `vg_ctr32_spec` on each run and `vg_ctr_block` within it.
- Its runs start from four blocks, not sixteen; VG's contract holds for any whole number of blocks, so only the threshold in the hypotheses changes.
- `HwKey::vg_schedule` hands VG the AES-NI round keys: show they are the FIPS 197 schedule VG's contract names (the fork's `AesKey.lean` changes did this for its layout).
- Compose into `AesModesApi.lean` without `RunsAwsLcCtr`, pin the axioms in `proofs/Rind/X86_64/Axioms.lean`, update `proofs/README.md`, and flip ALGORITHMS.md's ⚡ on VAES AES-CTR to ✓. Run `admin/prove lean` and `admin/vg-binding`.

A later idea, not part of this quest: the fork also ran VG's `vg_aes_cbc_decrypt_vaes_avx512` for CBC decryption with AVX-512, measured 1.2-2.2x aws-lc's speed on Sapphire Rapids from 256 bytes (fcaf278d0's ALGORITHMS.md). Upstream's CBC kernel has no 512-bit variant; whether one pays on upstream's routine needs its own measurement.

## Related

- [Prove x86_64 VAES AES-CTR and AES-CBC decryption](/quest/m2/speed/vaes-aes-ctr-cbc.md) - the upstream quest whose CTR half this ports the fork's proof into
