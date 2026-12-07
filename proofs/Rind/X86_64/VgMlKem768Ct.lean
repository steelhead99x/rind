module
public import Cosim.ProgsX86_64
public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.TCB.X86_64.Target
@[expose] public section

/-!
# The leakage of VG's ML-KEM-768 on x86_64

`low::x86_64::mlkem768_vg` calls pyca/verified-garbage's (VG's) routines for
ML-KEM-768's key generation (AVX-512), encapsulation (with `H(ek)` given or
not, at the widest of AVX-512, AVX2, AVX, or neither that the CPU has), and
decapsulation (AVX-512). `Rind.X86_64.VgMlKem` restates what they return.
These axioms state the other half of VG's `Verified`: that each routine's
leakage trace, its addresses and branches, depends only on what its contract
declares public (`VG.ConstantTime`, which `VG.Verified` is made of, in the
vendored `VerifiedGarbage/TCB/Code.lean`, over the vendored
`VerifiedGarbage/TCB/Artifact.lean`'s `Sig.contract`): `ρ`, which is in the
encapsulation key, and no secret. `vg_mlkem768_check_ek` and its AVX2 variant
have no such axiom: they read only the encapsulation key, which is public, so
what they leak is no secret's. Each says nothing about rind's Rust
wrapper, nor about what its routine returns.

The code is VG's own term, `VG.Impl.*` as `admin/import-vg-models` vendors it,
written as `Cosim/ProgsX86_64.lean` writes the `Prog` VG's
`Artifacts/MlKem/X86_64.lean` registers: the function as emitted with its
cleanup (`Impl.MlKem.X86_64.Fn.keyGen` and the others), which calls the
routine's body, wipes its scratch, and clears the registers and the stack.
The contracts are `Spec.MlKem.keyGenContract`, `encapsContract`,
`encapsHContract`, and `decapsContract` of VG's x86_64 calling convention for
56 bytes of stack, `keyGenApi.contract` and the others, which VG's
`KemScrub.keyGen_scrubbed`, `encaps_scrubbed`, `encapsH_scrubbed`, and
`decaps_scrubbed` prove `VerifiedScrubbed` of that code under, whose
`verified` field is `Verified`.

What these rest on: VG's Lean proof, and that rind's object code is that
`Prog`. `admin/vg-bytes` checks rind's bytes against VG's printed assembly of
the same `Prog`, so the link from `Prog` to bytes rests on VG's printer and
encoder (`TCB/X86_64/Print.lean`, `Encode.lean`), which are vendored and in the
trusted base: `admin/prove vg` checks the model of each instruction against
the CPU, not that the printer prints what a `Prog` is. That a `Prog` written
here is the registration's, and not another with the same text, rests on that
printer being injective on it, which it is not in general (it prints `frame`
and `block` alike and loses how a block is grouped).
-/

namespace rind.x86_64

open VG VG.Spec.MlKem

/-- `vg_mlkem768_keygen_avx512` is constant time under `keyGenContract`:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/MlKem/X86_64/KemScrub.lean#L89
(`keyGen_scrubbed`, the `verified` the registration in `Artifacts/MlKem/X86_64.lean`
binds to that code, at the variant's implementations). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/MlKem/X86_64.lean#L37 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/MlKemSample4/X86_64.lean#L13 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/Zeroize/X86_64.lean#L11. -/
axiom vg_mlkem768_keygen_avx512_ct :
    ConstantTime X86_64.isa (keyGenContract X86_64.abi 56).pre (keyGenContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.keygenAvx512

/-- `vg_mlkem768_encaps_h_avx512` is constant time under `encapsHContract`:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/MlKem/X86_64/KemScrub.lean#L117
(`encapsH_scrubbed`, the `verified` the registration in `Artifacts/MlKem/X86_64.lean`
binds to that code, at the variant's implementations). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/MlKem/X86_64.lean#L43 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/MlKemSample4/X86_64.lean#L13 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/Zeroize/X86_64.lean#L11. -/
axiom vg_mlkem768_encaps_h_avx512_ct :
    ConstantTime X86_64.isa (encapsHContract X86_64.abi 56).pre (encapsHContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.encapsHAvx512

/-- `vg_mlkem768_encaps_avx512` is constant time under `encapsContract`:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/MlKem/X86_64/KemScrub.lean#L145
(`encaps_scrubbed`, the `verified` the registration in `Artifacts/MlKem/X86_64.lean`
binds to that code, at the variant's implementations). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/MlKem/X86_64.lean#L49 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/MlKemSample4/X86_64.lean#L13 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/Zeroize/X86_64.lean#L11. -/
axiom vg_mlkem768_encaps_avx512_ct :
    ConstantTime X86_64.isa (encapsContract X86_64.abi 56).pre (encapsContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.encapsAvx512

/-- `vg_mlkem768_decaps_avx512` is constant time under `decapsContract`:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/MlKem/X86_64/KemScrub.lean#L173
(`decaps_scrubbed`, the `verified` the registration in `Artifacts/MlKem/X86_64.lean`
binds to that code, at the variant's implementations). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/MlKem/X86_64.lean#L55 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/MlKemSample4/X86_64.lean#L13 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/Zeroize/X86_64.lean#L11. -/
axiom vg_mlkem768_decaps_avx512_ct :
    ConstantTime X86_64.isa (decapsContract X86_64.abi 56).pre (decapsContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.decapsAvx512

/-- `vg_mlkem768_encaps_h_avx2` is constant time under `encapsHContract`:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/MlKem/X86_64/KemScrub.lean#L117
(`encapsH_scrubbed`, the `verified` the registration in `Artifacts/MlKem/X86_64.lean`
binds to that code, at the variant's implementations). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/MlKem/X86_64.lean#L43 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/MlKemSample4/X86_64.lean#L11 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/Zeroize/X86_64.lean#L11. -/
axiom vg_mlkem768_encaps_h_avx2_ct :
    ConstantTime X86_64.isa (encapsHContract X86_64.abi 56).pre (encapsHContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.encapsHAvx2

/-- `vg_mlkem768_encaps_avx2` is constant time under `encapsContract`:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/MlKem/X86_64/KemScrub.lean#L145
(`encaps_scrubbed`, the `verified` the registration in `Artifacts/MlKem/X86_64.lean`
binds to that code, at the variant's implementations). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/MlKem/X86_64.lean#L49 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/MlKemSample4/X86_64.lean#L11 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/Zeroize/X86_64.lean#L11. -/
axiom vg_mlkem768_encaps_avx2_ct :
    ConstantTime X86_64.isa (encapsContract X86_64.abi 56).pre (encapsContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.encapsAvx2

/-- `vg_mlkem768_encaps_h_avx` is constant time under `encapsHContract`:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/MlKem/X86_64/KemScrub.lean#L117
(`encapsH_scrubbed`, the `verified` the registration in `Artifacts/MlKem/X86_64.lean`
binds to that code, at the variant's implementations). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/MlKem/X86_64.lean#L43 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/MlKemSample4/X86_64.lean#L15 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/Zeroize/X86_64.lean#L11. -/
axiom vg_mlkem768_encaps_h_avx_ct :
    ConstantTime X86_64.isa (encapsHContract X86_64.abi 56).pre (encapsHContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.encapsHAvx

/-- `vg_mlkem768_encaps_avx` is constant time under `encapsContract`:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/MlKem/X86_64/KemScrub.lean#L145
(`encaps_scrubbed`, the `verified` the registration in `Artifacts/MlKem/X86_64.lean`
binds to that code, at the variant's implementations). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/MlKem/X86_64.lean#L49 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/MlKemSample4/X86_64.lean#L15 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/Zeroize/X86_64.lean#L11. -/
axiom vg_mlkem768_encaps_avx_ct :
    ConstantTime X86_64.isa (encapsContract X86_64.abi 56).pre (encapsContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.encapsAvx

/-- `vg_mlkem768_encaps_h` is constant time under `encapsHContract`:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/MlKem/X86_64/KemScrub.lean#L117
(`encapsH_scrubbed`, the `verified` the registration in `Artifacts/MlKem/X86_64.lean`
binds to that code, at the variant's implementations). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/MlKem/X86_64.lean#L43 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/MlKemSample4/X86_64.lean#L15 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/Zeroize/X86_64.lean#L13. -/
axiom vg_mlkem768_encaps_h_ct :
    ConstantTime X86_64.isa (encapsHContract X86_64.abi 56).pre (encapsHContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.encapsHBase

/-- `vg_mlkem768_encaps` is constant time under `encapsContract`:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/MlKem/X86_64/KemScrub.lean#L145
(`encaps_scrubbed`, the `verified` the registration in `Artifacts/MlKem/X86_64.lean`
binds to that code, at the variant's implementations). The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/MlKem/X86_64.lean#L49 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/MlKemSample4/X86_64.lean#L15 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/Zeroize/X86_64.lean#L13. -/
axiom vg_mlkem768_encaps_ct :
    ConstantTime X86_64.isa (encapsContract X86_64.abi 56).pre (encapsContract X86_64.abi 56).pub
      Cosim.ProgsX86_64.encapsBase

end rind.x86_64
