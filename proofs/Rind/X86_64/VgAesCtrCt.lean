module
public import Cosim.ProgsX86_64
public import VerifiedGarbage.Spec.Ctr.Contract
@[expose] public section

namespace rind.x86_64

open VG VG.Spec.Ctr

/-- `vg_aes_ctr_vaes` is constant time under `aesContract` with 8 bytes of
stack. Its `ctrLeak` makes only the low 32 bits of the counter public.
`ctr_scrubbed` proves `VerifiedScrubbed` for the emitted code, whose
`verified` field gives `ConstantTime`.
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Aes/X86_64/FinalScrub.lean#L112
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/AesCtr/X86_64.lean#L21
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/AesCtr32/X86_64.lean#L17
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Aes/X86_64/Variant.lean#L311
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Spec/Ctr/Contract.lean#L57 -/
axiom vg_aes_ctr_vaes_ct :
    ConstantTime X86_64.isa (aesContract X86_64.abi 8).pre (aesContract X86_64.abi 8).pub
      Cosim.ProgsX86_64.aesCtrVaes

end rind.x86_64
