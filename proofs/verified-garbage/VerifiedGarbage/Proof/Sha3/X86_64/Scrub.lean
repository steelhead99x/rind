module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubChunks
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubChunks

public import VerifiedGarbage.Spec.Sha3.Instances
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Sha3.X86_64.Instances
import VerifiedGarbage.Proof.Sha3.Stream
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Spec.Sha3.Instances
meta import VerifiedGarbage.Proof.Framework.X86_64.Scrub
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Proof.Sha3.X86_64.Instances
meta import VerifiedGarbage.Proof.Sha3.Stream
meta import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSelAll
public import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
public meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubSelAll

/-!
# SHA-3 and SHAKE's functions on x86-64, without secret residue

Each instance's `absorb`, and SHAKE's `finalize` and `squeeze`, with any
permutation (`Variant`), followed by `Impl.Scrub.X86_64.scrubSel`
(`X86_64.Scrub.verifiedScrubbedSel`), which clears every caller-saved
register and the granules of its stack that the residue analysis
(`X86_64.RTaint`) finds may hold secrets. Their postconditions read the
memory on return only within the buffers (`X86_64.Scrub.PostOut`,
`Proof/Sha3/PostOut.lean`).

The residue analyses and the cleanups' other conditions follow the
permutation's code, so each permutation proves them where it is defined
(`Variant`), in one declaration each, which walks the code the functions
share once; the rest is proven here once for any permutation.

SHA-3's fixed digest copy avoids generic squeezing. Its finalizer clears
the 680-byte stack with aligned stores after writing the digest.
-/

@[expose] public section

namespace VG.Proof.Sha3.X86_64.Scrub

open VG.Spec.Sha3 VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64
open VG.Proof.Sha3.X86_64 (Permutation hole)

/-- A state satisfying `updateContract`'s precondition (with no data), with
656 bytes of stack. -/
def absorbSat : X86_64.State := { Proof.Sha3.X86_64.Instances.updateSat with wr := [⟨0x1000, 200⟩] }

theorem absorbSat_pre {rate : Nat} (h0 : 0 < rate) :
    ∃ s, (updateContract X86_64.abi rate 656).pre s := by
  refine ⟨absorbSat, ?_⟩
  sig_pre [updateContract, updateSig, updatePre, updatePost, X86_64.abi, X86_64.argRegs, absorbSat,
    Proof.Sha3.X86_64.Instances.updateSat, Proof.Sha3.X86_64.Stream.Absorb.sat]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | exact h0

/-- The residue analyses of the functions with the permutation `c`. -/
abbrev Residues (c : Impl.Sha3.X86_64.Stream.Callee) (rs : List (Nat × Nat)) : Prop :=
  SelResidue Spec.Sha3.finalizeShake128Api.sig 656 [] rs (Impl.Sha3.X86_64.Instances.xofFinalize c Spec.Sha3.xofShake128.rate) ∧
  SelResidue Spec.Sha3.squeezeShake128Api.sig 656 [] [(8, 41)] (Impl.Sha3.X86_64.Instances.xofSqueeze c Spec.Sha3.xofShake128.rate) ∧
  SelResidue Spec.Sha3.finalizeShake256Api.sig 656 [] rs (Impl.Sha3.X86_64.Instances.xofFinalize c Spec.Sha3.xofShake256.rate) ∧
  SelResidue Spec.Sha3.squeezeShake256Api.sig 656 [] [(8, 41)] (Impl.Sha3.X86_64.Instances.xofSqueeze c Spec.Sha3.xofShake256.rate) ∧
  SelResidue Spec.Sha3.updateSha3_224Api.sig 656 [] [(8, 41)] (Impl.Sha3.X86_64.Instances.absorb c Spec.Sha3.hashSha3_224.rate) ∧
  SelResidue Spec.Sha3.updateSha3_256Api.sig 656 [] [(8, 41)] (Impl.Sha3.X86_64.Instances.absorb c Spec.Sha3.hashSha3_256.rate) ∧
  SelResidue Spec.Sha3.updateSha3_384Api.sig 656 [] [(8, 41)] (Impl.Sha3.X86_64.Instances.absorb c Spec.Sha3.hashSha3_384.rate) ∧
  SelResidue Spec.Sha3.updateSha3_512Api.sig 656 [] [(8, 41)] (Impl.Sha3.X86_64.Instances.absorb c Spec.Sha3.hashSha3_512.rate) ∧
  SelResidue Spec.Sha3.updateShake128Api.sig 656 [] [(8, 41)] (Impl.Sha3.X86_64.Instances.absorb c Spec.Sha3.xofShake128.rate)

/-- The cleanups' other conditions (`scrubSideG`) of the functions with the
permutation `c`, in one conjunction. -/
abbrev Sides (c : Impl.Sha3.X86_64.Stream.Callee) (rs : List (Nat × Nat)) : Prop :=
  scrubSideG (Impl.Sha3.X86_64.Instances.xofFinalize c Spec.Sha3.xofShake128.rate) 656 0 c.vec true (runKs rs) (chunksA 656)
    (gsAll (runKs rs)) [] = true ∧
  scrubSideG (Impl.Sha3.X86_64.Instances.xofSqueeze c Spec.Sha3.xofShake128.rate) 656 64 c.vec true (runKs [(8, 41)]) (chunksA 656)
    (gsAll (runKs [(8, 41)])) [] = true ∧
  scrubSideG (Impl.Sha3.X86_64.Instances.xofFinalize c Spec.Sha3.xofShake256.rate) 656 0 c.vec true (runKs rs) (chunksA 656)
    (gsAll (runKs rs)) [] = true ∧
  scrubSideG (Impl.Sha3.X86_64.Instances.xofSqueeze c Spec.Sha3.xofShake256.rate) 656 64 c.vec true (runKs [(8, 41)]) (chunksA 656)
    (gsAll (runKs [(8, 41)])) [] = true ∧
  scrubSideG (Impl.Sha3.X86_64.Instances.absorb c Spec.Sha3.hashSha3_224.rate) 656 64 c.vec true (runKs [(8, 41)]) (chunksA 656)
    (gsAll (runKs [(8, 41)])) [] = true ∧
  scrubSideG (Impl.Sha3.X86_64.Instances.absorb c Spec.Sha3.hashSha3_256.rate) 656 64 c.vec true (runKs [(8, 41)]) (chunksA 656)
    (gsAll (runKs [(8, 41)])) [] = true ∧
  scrubSideG (Impl.Sha3.X86_64.Instances.absorb c Spec.Sha3.hashSha3_384.rate) 656 64 c.vec true (runKs [(8, 41)]) (chunksA 656)
    (gsAll (runKs [(8, 41)])) [] = true ∧
  scrubSideG (Impl.Sha3.X86_64.Instances.absorb c Spec.Sha3.hashSha3_512.rate) 656 64 c.vec true (runKs [(8, 41)]) (chunksA 656)
    (gsAll (runKs [(8, 41)])) [] = true ∧
  scrubSideG (Impl.Sha3.X86_64.Instances.absorb c Spec.Sha3.xofShake128.rate) 656 64 c.vec true (runKs [(8, 41)]) (chunksA 656)
    (gsAll (runKs [(8, 41)])) [] = true ∧
  scrubSideG (Impl.Sha3.X86_64.Instances.finalize c Spec.Sha3.hashSha3_224.rate Spec.Sha3.hashSha3_224.len) 680 0 c.vec true (wipeKs (chunksA 680)) (chunksA 680)
    (gsAll (wipeKs (chunksA 680))) [] = true ∧
  scrubSideG (Impl.Sha3.X86_64.Instances.finalize c Spec.Sha3.hashSha3_256.rate Spec.Sha3.hashSha3_256.len) 680 0 c.vec true (wipeKs (chunksA 680)) (chunksA 680)
    (gsAll (wipeKs (chunksA 680))) [] = true ∧
  scrubSideG (Impl.Sha3.X86_64.Instances.finalize c Spec.Sha3.hashSha3_384.rate Spec.Sha3.hashSha3_384.len) 680 0 c.vec true (wipeKs (chunksA 680)) (chunksA 680)
    (gsAll (wipeKs (chunksA 680))) [] = true ∧
  scrubSideG (Impl.Sha3.X86_64.Instances.finalize c Spec.Sha3.hashSha3_512.rate Spec.Sha3.hashSha3_512.len) 680 0 c.vec true (wipeKs (chunksA 680)) (chunksA 680)
    (gsAll (wipeKs (chunksA 680))) [] = true

/-- A permutation, with what SHA-3's functions' cleanups need of their code
with it: their residue analyses and other conditions, which the permutation's
module proves (`residue`, `sides`, by `taint_decide_sels` and `lit_decide`). -/
structure Variant extends Permutation where
  /-- The runs of granules that SHAKE's `finalize` wipes with this permutation. -/
  xofFinRuns : List (Nat × Nat)
  residue : Residues callee xofFinRuns
  sides : Sides callee xofFinRuns
  /-- What the whole-frame cleanup of a function that calls it needs of the
  permutation's own code (`calleeSide`), at the level of its vector
  instructions: callers generic over it prove theirs from it (`Fill`). -/
  side : calleeSide callee.code callee.vec.level 0 = true


/-! ## The functions as emitted -/

theorem finalizeShake128_codeSp (P : Permutation) : (Impl.Sha3.X86_64.Instances.xofFinalize P.callee Spec.Sha3.xofShake128.rate).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.all_of_fillDeep (Proof.Sha3.X86_64.Instances.xofFinalize_fill _ _) P.spSafe
    (Code.all_of_spTest (by lit_decide))

theorem squeezeShake128_codeSp (P : Permutation) : (Impl.Sha3.X86_64.Instances.xofSqueeze P.callee Spec.Sha3.xofShake128.rate).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.all_of_fillDeep (Proof.Sha3.X86_64.Instances.xofSqueeze_fill _ _) P.spSafe
    (Code.all_of_spTest (by lit_decide))

theorem finalizeShake256_codeSp (P : Permutation) : (Impl.Sha3.X86_64.Instances.xofFinalize P.callee Spec.Sha3.xofShake256.rate).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.all_of_fillDeep (Proof.Sha3.X86_64.Instances.xofFinalize_fill _ _) P.spSafe
    (Code.all_of_spTest (by lit_decide))

theorem squeezeShake256_codeSp (P : Permutation) : (Impl.Sha3.X86_64.Instances.xofSqueeze P.callee Spec.Sha3.xofShake256.rate).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.all_of_fillDeep (Proof.Sha3.X86_64.Instances.xofSqueeze_fill _ _) P.spSafe
    (Code.all_of_spTest (by lit_decide))

theorem absorbSha3_224_codeSp (P : Permutation) : (Impl.Sha3.X86_64.Instances.absorb P.callee Spec.Sha3.hashSha3_224.rate).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.all_of_fillDeep (Proof.Sha3.X86_64.Instances.absorb_fill _ _) P.spSafe
    (Code.all_of_spTest (by lit_decide))

theorem absorbSha3_256_codeSp (P : Permutation) : (Impl.Sha3.X86_64.Instances.absorb P.callee Spec.Sha3.hashSha3_256.rate).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.all_of_fillDeep (Proof.Sha3.X86_64.Instances.absorb_fill _ _) P.spSafe
    (Code.all_of_spTest (by lit_decide))

theorem absorbSha3_384_codeSp (P : Permutation) : (Impl.Sha3.X86_64.Instances.absorb P.callee Spec.Sha3.hashSha3_384.rate).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.all_of_fillDeep (Proof.Sha3.X86_64.Instances.absorb_fill _ _) P.spSafe
    (Code.all_of_spTest (by lit_decide))

theorem absorbSha3_512_codeSp (P : Permutation) : (Impl.Sha3.X86_64.Instances.absorb P.callee Spec.Sha3.hashSha3_512.rate).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.all_of_fillDeep (Proof.Sha3.X86_64.Instances.absorb_fill _ _) P.spSafe
    (Code.all_of_spTest (by lit_decide))

theorem absorbShake128_codeSp (P : Permutation) : (Impl.Sha3.X86_64.Instances.absorb P.callee Spec.Sha3.xofShake128.rate).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.all_of_fillDeep (Proof.Sha3.X86_64.Instances.absorb_fill _ _) P.spSafe
    (Code.all_of_spTest (by lit_decide))

theorem finalizeSha3_224_codeSp (P : Permutation) : (Impl.Sha3.X86_64.Instances.finalize P.callee Spec.Sha3.hashSha3_224.rate Spec.Sha3.hashSha3_224.len).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.all_of_fillDeep (Proof.Sha3.X86_64.Instances.finalize_fill _ _ _) P.spSafe
    (Code.all_of_spTest (by lit_decide))

theorem finalizeSha3_256_codeSp (P : Permutation) : (Impl.Sha3.X86_64.Instances.finalize P.callee Spec.Sha3.hashSha3_256.rate Spec.Sha3.hashSha3_256.len).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.all_of_fillDeep (Proof.Sha3.X86_64.Instances.finalize_fill _ _ _) P.spSafe
    (Code.all_of_spTest (by lit_decide))

theorem finalizeSha3_384_codeSp (P : Permutation) : (Impl.Sha3.X86_64.Instances.finalize P.callee Spec.Sha3.hashSha3_384.rate Spec.Sha3.hashSha3_384.len).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.all_of_fillDeep (Proof.Sha3.X86_64.Instances.finalize_fill _ _ _) P.spSafe
    (Code.all_of_spTest (by lit_decide))

theorem finalizeSha3_512_codeSp (P : Permutation) : (Impl.Sha3.X86_64.Instances.finalize P.callee Spec.Sha3.hashSha3_512.rate Spec.Sha3.hashSha3_512.len).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.all_of_fillDeep (Proof.Sha3.X86_64.Instances.finalize_fill _ _ _) P.spSafe
    (Code.all_of_spTest (by lit_decide))

theorem scalar_residue : Residues Permutation.scalar.callee [(8, 13), (456, 13)] := by
  taint_decide_sels

theorem scalar_sides : Sides Permutation.scalar.callee [(8, 13), (456, 13)] := by
  lit_decide

theorem scalar_side : calleeSide Impl.Sha3.X86_64.Stream.Callee.scalar.code VecLevel.sse.level 0 = true := by
  lit_decide

def Variant.scalar : Variant where
  toPermutation := .scalar
  xofFinRuns := [(8, 13), (456, 13)]
  residue := scalar_residue
  sides := scalar_sides
  side := scalar_side

end VG.Proof.Sha3.X86_64.Scrub
