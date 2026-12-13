module
public import VerifiedGarbage.Impl.AesCtr.X86_64.Fn
public import VerifiedGarbage.Impl.MlKem.X86_64.Fn
public import VerifiedGarbage.Impl.Zeroize.X86_64
public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Impl.Xdh.X86_64
public import VerifiedGarbage.Impl.X25519.X86_64.Ifma
public import VerifiedGarbage.Impl.Ed25519.X86_64.VerifyMessage
public import VerifiedGarbage.Impl.Ed25519.X86_64.VerifyIfma
public import VerifiedGarbage.Impl.Ed25519.X86_64.BaseOdd
public import VerifiedGarbage.Spec.X25519.Contract
public import VerifiedGarbage.Spec.Ed25519.Contract
@[expose] public section

/-!
# The code of VG's x86_64 routines that rind states leakage axioms about

As `Cosim/Progs.lean`, for x86_64: each is the `Prog` pyca/verified-garbage's
(VG's) `Artifacts/MlKem/X86_64.lean` registers a function as, the function as
emitted with its cleanup (`Impl.MlKem.X86_64.Fn.keyGen` and the others), over
an implementation of `vg_mlkem_sample_ntt4` (`Sample4Impl`) and one of
`vg_zeroize` (`ZeroizeImpl`), at the cleanup's level `KemScrub.level`, the
wider of the two's levels: `evex` for the AVX-512 implementation, whose code
writes `zmm16` to `zmm31`, `avx` for the AVX2 one or the AVX `vg_zeroize`,
and `sse` for the scalar pair. `admin/vg-bytes --progs` checks the printed
text of what this writes against VG's assembly, where another level or
callee would show.
-/

namespace Cosim.ProgsX86_64

open VG VG.Impl.MlKem.X86_64

/-- `vg_aes_ctr_vaes`, whose contract is `Spec.Ctr.aesContract X86_64.abi 8`. -/
def aesCtrVaes : Prog VG.X86_64.isa :=
  Impl.AesCtr.X86_64.Fn.ctr .avx .vaes

/-- `vg_mlkem768_keygen_avx512`, whose contract is `Spec.MlKem.keyGenContract X86_64.abi 56`. -/
def keygenAvx512 : Prog VG.X86_64.isa :=
  Fn.keyGen .evex Callee4.avx512 "_avx512" "vg_zeroize_avx_core" Impl.Zeroize.X86_64.zeroizeAvx

/-- `vg_mlkem768_encaps_h_avx512`, whose contract is `Spec.MlKem.encapsHContract`. -/
def encapsHAvx512 : Prog VG.X86_64.isa :=
  Fn.encapsH .evex Callee4.avx512 "_avx512" "vg_zeroize_avx_core" Impl.Zeroize.X86_64.zeroizeAvx

/-- `vg_mlkem768_encaps_avx512`, whose contract is `Spec.MlKem.encapsContract`. -/
def encapsAvx512 : Prog VG.X86_64.isa :=
  Fn.encaps .evex Callee4.avx512 "_avx512" "vg_zeroize_avx_core" Impl.Zeroize.X86_64.zeroizeAvx

/-- `vg_mlkem768_decaps_avx512`, whose contract is `Spec.MlKem.decapsContract`. -/
def decapsAvx512 : Prog VG.X86_64.isa :=
  Fn.decaps .evex Callee4.avx512 "_avx512" "vg_zeroize_avx_core" Impl.Zeroize.X86_64.zeroizeAvx

/-! ## Encapsulation with the narrower implementations

The CPUs without AVX-512 run `encaps` and `encaps_h` with `Callee4.avx2` and
the AVX `vg_zeroize`, `Callee4.scalar` and the AVX one, or `Callee4.scalar`
and the scalar `vg_zeroize_core`. -/

def encapsAvx2 := Fn.encaps .avx Callee4.avx2 "_avx2" "vg_zeroize_avx_core" Impl.Zeroize.X86_64.zeroizeAvx
def encapsHAvx2 := Fn.encapsH .avx Callee4.avx2 "_avx2" "vg_zeroize_avx_core" Impl.Zeroize.X86_64.zeroizeAvx
def encapsAvx := Fn.encaps .avx Callee4.scalar "" "vg_zeroize_avx_core" Impl.Zeroize.X86_64.zeroizeAvx
def encapsHAvx := Fn.encapsH .avx Callee4.scalar "" "vg_zeroize_avx_core" Impl.Zeroize.X86_64.zeroizeAvx
def encapsBase := Fn.encaps .sse Callee4.scalar "" "vg_zeroize_core" Impl.Zeroize.X86_64.zeroize
def encapsHBase := Fn.encapsH .sse Callee4.scalar "" "vg_zeroize_core" Impl.Zeroize.X86_64.zeroize

/-! ## X25519 and Ed25519 verification with AVX512_IFMA

The code `admin/avx-ifma/convert.py` re-encodes for AVX-IFMA, which
`AvxIfma/Progs.lean` re-encodes alike, each the function as emitted with its
cleanup: `Artifacts/X25519/X86_64.lean`'s exchange (`Fn.exchangeEvex`), with
24 bytes of stack, at the level `evex`, as the code writes `ymm16` to
`ymm18`, and `Artifacts/Ed25519/X86_64.lean`'s `verifyWith` of the AVX2
SHA-512 (`Callee.avx2`, `_avx2`), the ADX field multiplications, and
`Ifma.windows`, with 184, at the level `avx`, the one `admin/vg-bytes
--progs` finds VG's text at. -/

/-- `vg_x25519_exchange_ifma`, whose contract is `Spec.X25519.exchangeContract X86_64.abi 24`. -/
def exchangeIfma : Prog VG.X86_64.isa :=
  Impl.Xdh.X86_64.Fn.exchangeEvex "vg_x25519_ifma" Impl.X25519.X86_64.x25519Ifma 32

/-- `vg_ed25519_verify_avx2_ifma`, whose contract is `Spec.Ed25519.verifyContract
(X86_64.abi.withConsts Impl.Ed25519.X86_64.baseOddConsts) 184`. -/
def verifyAvx2Ifma : Prog VG.X86_64.isa :=
  Impl.Ed25519.X86_64.VerifyMessage.Fn.verify .avx Impl.X25519.X86_64.adx Impl.Ed25519.X86_64.Ifma.windows
    "_ifma" Impl.Sha512.X86_64.Stream.Callee.avx2 "_avx2"

end Cosim.ProgsX86_64
