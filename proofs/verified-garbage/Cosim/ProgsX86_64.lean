import VerifiedGarbage.Impl.MlKem.X86_64.Fn
import VerifiedGarbage.Impl.Zeroize.X86_64
import VerifiedGarbage.Spec.MlKem.Contract
import VerifiedGarbage.Spec.MlKem.EncapsH
import VerifiedGarbage.TCB.X86_64.Target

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

end Cosim.ProgsX86_64
