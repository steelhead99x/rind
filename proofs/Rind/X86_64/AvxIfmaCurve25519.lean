module
public import Rind.X86_64.VgCurve25519
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# X25519 and Ed25519 verification on AVX-IFMA, rind's re-encoding of VG's

On CPUs with AVX-IFMA and no AVX-512, `low::x86_64::curve25519_avx_ifma`
calls `low::x86_64::avx_ifma`'s routines: pyca/verified-garbage's (VG's)
AVX-512 IFMA X25519 exchange and Ed25519 verification, re-encoded with VEX
by `admin/avx-ifma`. Each axiom states, about the opaque Rust wrapper that
`Curve25519AvxIfma::check` constructs only on a CPU with the features its
routine runs on, the postcondition of the contract that routine's code meets:

* X25519: `AvxIfma.exchange_verified`
  (`proofs/verified-garbage/AvxIfma/Exchange.lean`), rind's Lean theorem,
  proves the re-encoded exchange, `AvxIfma.exchange`, meets VG's
  `exchangeContract` with 120 bytes of stack, from VG's theorem that VG's
  exchange meets it with 24. Its hypothesis is VG's theorem, which
  `Rind.X86_64.VgCurve25519` restates for VG's own code, at the revision
  `admin/import-vg` pins (7768cb5e).
* Ed25519 verification: the re-encoding names no register VEX cannot and no
  other EVEX instruction, so its code is VG's own `Prog`, `AvxIfma.verify`,
  with each `vpmadd52luq` and `vpmadd52huq` encoded with VEX, and VG's
  theorem of it is the contract.

`admin/prove vg` builds `AvxIfma`, whose `Axioms` module pins the theorem to
Lean's standard axioms; `admin/vg-bytes` checks each function rind runs here
is the text `vg-print x86_64-vex` prints of those `Prog`s, byte for byte; and
the cosimulation runs each of their instructions, the VEX forms included, on
the CPU or under Intel SDE against VG's model.

The contracts' preconditions hold for every call from safe Rust, as for VG's
routines: each buffer is a distinct object, the scratch the wrapper's own, so
none overlaps another, the return address, or the stack below it, or wraps
the address space; and the token proves the CPU features. What each routine
may leak is left out.

Trusted: each restatement, that the wrapper passes the routine its
arguments' memory, VG's proofs and models, as `Rind.X86_64.VgRsa` lists, and
LLVM's assembler, which encodes the VEX forms `admin/vg-bytes` compares.
-/

namespace rind.x86_64

open low.x86_64.curve25519_avx_ifma (Curve25519AvxIfma)

/-- The re-encoded `vg_x25519_exchange_ifma`'s `exchangeContract`: it writes
`X25519(k, u)` over `res`, for the scalar `k` and u-coordinate `u` in the
words' memory. `AvxIfma.exchange_verified`
(`proofs/verified-garbage/AvxIfma/Exchange.lean`) proves it from VG's
theorem of its own code as emitted, cleanup included,
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/X25519/X86_64/Scrub.lean#L81
(`exchangeIfma_scrubbed`'s `verified`), registered at
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/X25519/X86_64.lean#L29. Its return value, whether that is all zero, the wrapper
drops. -/
@[step]
axiom avx_ifma_x25519_spec (self : Curve25519AvxIfma) (res scalar point : Std.Array U64 4#usize) :
    Curve25519AvxIfma.x25519 self res scalar point ⦃ r =>
      VG.Spec.Ed25519.encodeLE 32 (wordsNat r.val) =
        VG.Spec.X25519.x25519 (VG.Spec.Ed25519.encodeLE 32 (wordsNat scalar.val))
          (VG.Spec.Ed25519.encodeLE 32 (wordsNat point.val)) ⦄

/-- The re-encoded `vg_ed25519_verify_avx2_ifma`'s `verifyContract`, VG's
code with VEX encodings, whose 1 the wrapper returns as `true`,
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Ed25519/X86_64/Scrub.lean#L126
(`verify_scrubbed`'s `verified`, which `verifyWith` registers with the IFMA
windows in `artifactsFor`,
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/Ed25519/X86_64.lean#L88).
It holds for any key, message,
and signature. The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/Ed25519/X86_64.lean#L35 and
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/Sha512Compress/X86_64.lean#L13. -/
@[step]
axiom avx_ifma_ed25519_verify_spec (self : Curve25519AvxIfma) (pk : Std.Array U8 32#usize) (msg : Slice U8)
    (sig : Std.Array U8 64#usize) :
    Curve25519AvxIfma.ed25519_verify self pk msg sig ⦃ b =>
      b = VG.Spec.Ed25519.verify (bvs pk.val) (bvs msg.val) (bvs sig.val) ⦄

end rind.x86_64
