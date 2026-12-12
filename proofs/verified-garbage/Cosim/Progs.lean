module
public import VerifiedGarbage.Impl.AesGcm.AArch64.Fn
public import VerifiedGarbage.Impl.ChaCha20Poly1305.AArch64.SealGather
public import VerifiedGarbage.Impl.Gcm.AArch64.Fn
public import VerifiedGarbage.TCB.AArch64.Target
@[expose] public section

/-!
# The code of VG's routines that rind states leakage axioms about

Each is the `Prog` pyca/verified-garbage's (VG's) registration builds the
function from, written as its `Artifacts/<Routine>/<Arch>.lean` writes it, so
that `proofs/Rind/<Arch>/Vg<Routine>Ct.lean`'s axioms are about it, and
`vg-print` prints it, for `admin/vg-bytes` to check against VG's assembly
text and rind's machine code.
-/

namespace Cosim.Progs

open VG VG.Impl

/-- What VG's `Proof.Variants.AesGcm.AArch64.aes` variant calls, as its
`GcmImpl.calls` builds it: the AESE counter mode, its out-of-place form, the
AESE key expansion, and the PMULL `vg_ghash_aes`, without the interleaved
loops. -/
def aesGcmCalls : AesGcm.AArch64.Calls :=
  ⟨Aes.AArch64.Ctr32.aese, Aes.AArch64.Ctr32.aeseTo,
   ⟨"vg_aes_expand_key_scratch_aes", Aes.AArch64.Aese.expandKey⟩,
   ⟨"vg_ghash_aes", Gcm.AArch64.Pmull.ghash⟩, true, false, "_aes"⟩

/-- `GhashWithImpl.aes`'s code, the `vg_ghash_with_powers` the variant calls. -/
def ghashWithPowers : AesGcm.AArch64.Fn :=
  ⟨"vg_ghash_with_powers_aes", Gcm.AArch64.Pmull.ghashW⟩

/-- `Artifacts/AesGcm/AArch64.lean`'s `withPowersArtifacts` seal at the `aes`
variant, as emitted with its cleanup. -/
def aesGcmSealWithPowers : Prog AArch64.isa :=
  AesGcm.AArch64.Fn.sealWithPowers aesGcmCalls ghashWithPowers

/-- The same artifacts' open, at the same variant. -/
def aesGcmOpenWithPowers : Prog AArch64.isa :=
  AesGcm.AArch64.Fn.openWithPowers aesGcmCalls ghashWithPowers

/-- The same file's `vg_aes_gcm_store_powers_aes`: `Impl.Gcm.AArch64.Fn.keyPowers`. -/
def aesGcmStorePowers : Prog AArch64.isa := Gcm.AArch64.Fn.keyPowers

/-- `Artifacts/ChaCha20Poly1305/AArch64.lean`'s `seal` as emitted with its
cleanup, `Impl.ChaCha20Poly1305.AArch64.Fn.sealWhole`, at the SVE2 variant
`Proof.ChaCha20.AArch64.XorImpl.sve2` (its callee `XorCallee.sve2`, stitched). -/
def chacha20Poly1305SealSve2 : Prog AArch64.isa :=
  ChaCha20Poly1305.AArch64.Fn.sealWhole ChaCha20.AArch64.XorCallee.sve2 true

/-- The same file's `open_zero`, `vg_chacha20_poly1305_open`, at the same
variant: `Fn.openZero`. -/
def chacha20Poly1305OpenSve2 : Prog AArch64.isa :=
  ChaCha20Poly1305.AArch64.Fn.openZero ChaCha20.AArch64.XorCallee.sve2 true

end Cosim.Progs
