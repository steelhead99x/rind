import Rind.X86_64.AesKey
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# AES-CTR and AES-CBC decryption on pyca/verified-garbage's VAES routines

Where the CPU has VAES, `low::x86_64::aes_ctr::hw_ctr32` runs
pyca/verified-garbage's (VG's) `vg_aes_ctr_vaes` on runs of 16 blocks or more
whose 32-bit counter does not wrap, and `low::x86_64::aes_cbc::hw_decrypt` runs
`vg_aes_cbc_decrypt_vaes_avx512`, or `vg_aes_cbc_decrypt_vaes` without
AVX-512, on 16 blocks or more. The two axioms below restate VG's contracts,
`VG.Spec.Ctr.aesContract` and `VG.Spec.Cbc.aesDecryptContract`, about the Rust
wrappers that call them, `aes_ctr::vg_ctr32` and `aes_cbc::vg_decrypt`, in the vocabulary
`Rind.X86_64.AesModesLow` states the modes in: the blocks read little-endian
as `Quad32`s, and FIPS 197's cipher and inverse cipher of the AES key words
`kw`, whose round keys the wrapper's `HwKey` holds (`HwKeyIs`).
`Rind.X86_64.AesModesLow` composes them with aws-lc's routines into
`hw_ctr32_spec` and `hw_cbc_decrypt_spec`.

Trusted beyond VG's proofs, as each restatement is:

- that VG's `CIPH_K` and `CIPH⁻¹_K` (`VG.Spec.Cbc.aes` and `aesInv` of the key
  bytes, over `VG.Spec.Aes`) are `aesEncrypt` and `aesDecrypt` of the key's
  words, with a block's bytes in FIPS 197's order read little-endian: both are
  FIPS 197. No theorem here proves the two equal;
- that each wrapper passes the routine its `HwKey`'s round keys as the key
  schedule `vg_aes_expand_key` writes (`VG.Spec.Aes.KeySchedule`): the FIPS
  197 schedule from byte 0 of the `AES_KEY` layout, 240 readable bytes, and
  the rounds 10, 12, or 14 its variant names (`HwKey::vg_schedule`).

Each precondition of VG's contracts holds for every call safe Rust makes: the
rounds are 10, 12, or 14; the counter block or IV, the blocks, and the
scratch are distinct Rust objects, so none overlaps another, the schedule,
the return address, or the stack below it; no object wraps the address space;
and the token proves the CPU features. Each axiom states only what its
wrapper returns, not VG's wipe of its scratch, its memory safety, or that it
runs in constant time. VG's theorems rest on its models of the instructions,
which `admin/prove vg` cosimulates for each instruction of VG's code rind
runs, on the CPU or, where it lacks a feature, under Intel SDE.
-/

namespace rind.x86_64

/-! ## VG's counter blocks, transliterated from `VG.Spec.Ctr` -/

/-- VG's `Ctr.toNat`: a block of bytes as a big-endian integer:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Spec/Ctr.lean#L41 -/
def ctrToNat (x : List (BitVec 8)) : Nat := x.foldl (fun a b => 256 * a + b.toNat) 0

/-- VG's `Ctr.ofNat`: the `k`-byte big-endian representation of `x mod 256ᵏ`:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Spec/Ctr.lean#L44 -/
def ctrOfNat (x k : Nat) : List (BitVec 8) :=
  (List.range k).map fun i => BitVec.ofNat 8 (x / 256 ^ (k - 1 - i))

/-- VG's `Ctr.inc`, SP 800-38A appendix B.1's standard incrementing function
on the whole 16-byte block, `[X + 1 mod 2¹²⁸]₁₂₈`:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Spec/Ctr.lean#L48
Counter block `j` of a run from `t`, `VG.Spec.Ctr.counters t n`'s `j`-th, is
`Nat.repeat ctrInc j t`. -/
def ctrInc (t : List (BitVec 8)) : List (BitVec 8) := ctrOfNat (ctrToNat t + 1) 16

/-! ## verified-garbage's routines, restated -/

/-- `vg_aes_ctr_vaes`, VG's AES-CTR on 256-bit VAES vectors, meets
`VG.Spec.Ctr.aesContract`
(https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Spec/Ctr/Contract.lean#L57),
registered at
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/AesCtr/X86_64.lean#L21
with its `vaes` variant
(https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/AesCtr32/X86_64.lean#L17),
whose emitted code `ctr_scrubbed` proves
(https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Aes/X86_64/FinalScrub.lean#L112):
each block becomes itself XORed with the cipher of its counter block, the
counter block from `ivec` incremented modulo `2¹²⁸` once per block before it.
The counter block VG leaves for a further call stays in the wrapper. -/
@[step]
axiom vg_ctr32_spec (k : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hk : HwKeyIs alg kw k) (ivec : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    (t : low.x86_64.cpu.HaveVaesForVgAes) :
    low.x86_64.aes_ctr.vg_ctr32 k ivec blocks t ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val = loadBytes blocks.val[i]!.val ^^^
        aesEncrypt alg kw (leBytesToQuad32 (Nat.repeat ctrInc i (bvs ivec.val))) ⦄

/-- `vg_aes_cbc_decrypt_vaes_avx512` and `vg_aes_cbc_decrypt_vaes`, VG's AES-CBC
decryption on 512- and 256-bit VAES vectors, which `aes_cbc::vg_decrypt` runs by its
`Vg` argument, both meet `VG.Spec.Cbc.aesDecryptContract`
(https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Spec/Cbc/Contract.lean#L77).
The first is registered at
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/AesCbc/X86_64.lean#L19
and its code proven by `decryptVaes512_scrubbedFn`
(https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/AesCbc/X86_64/Wiped.lean#L319);
the second at
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/AesCbc/X86_64.lean#L52
with its `vaes` blocks variant
(https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/AesBlocks/X86_64.lean#L17)
and `avx` zeroizer
(https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/Zeroize/X86_64.lean#L11),
its code proven by `decrypt_scrubbedFn`
(https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/AesCbc/X86_64/Wiped.lean#L278).
Each block becomes the inverse cipher of itself XORed with the IV for the
first and the previous input block for the rest; the routine reads the
cipher's key schedule, which the decryption key holds as `forward`. The IV VG
leaves for a further call stays in the wrapper. -/
@[step]
axiom vg_decrypt_spec (k : low.x86_64.aes.HwDecKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hk : HwKeyIs alg kw k.forward) (iv : Std.Array U8 16#usize)
    (blocks : Slice (Std.Array U8 16#usize)) (vg : low.x86_64.aes_cbc.Vg) :
    low.x86_64.aes_cbc.vg_decrypt k iv blocks vg ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val =
        aesDecrypt alg kw (loadBytes blocks.val[i]!.val) ^^^
          if i = 0 then loadBytes iv.val else loadBytes blocks.val[i - 1]!.val ⦄

end rind.x86_64
