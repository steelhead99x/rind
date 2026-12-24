module

public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Variant
public import VerifiedGarbage.Impl.Pbkdf2.Md.X86_64.Fn
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.X86_64.Registration
public import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Sha256.Stream
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Hmac.AnyKey
import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.AnyKeyEntry

-- separate module: generic over the hash functions, of which SHA-256 is the first to use it

/-!
# Streaming functions that return without secret residue (x86-64)

`FinImpl`: HMAC's `finalize` over a variant, followed by its cleanup, with
what the cleanup needs of its code, which the variant evaluates. Its postcondition reads the memory on return only
within `out` (`hmacFinOut`).

`InitImpl`: an implementation of HMAC's `init` for a key of any length, as a
registration file binds it. `MdHash.initSel` is a variant's, with the
cleanup after each of its two branches, every granule of the branch's own
frame wiped (`Impl.Pbkdf2.Md.X86_64.Fn.hmacInit`): no residue analysis is needed, and one cleanup
after both would wipe the larger frame of the branch for long keys for
every key. The frame of the branch for a key of at most a block holds only
the working space its code uses (`initFrame`), so that is all it wipes.
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.Md.X86_64

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64

/-- HMAC's `finalize`'s postcondition reads the memory on return only within
`out`, the HMAC's bytes. -/
theorem hmacFinOut (I : Spec.Hmac.Instance) (hD : I.S.digestBytes < 2 ^ 64) (stack : Nat) :
    PostOut (I.finalizeContract abi stack) ((Spec.Hmac.finalizeSig I.S).retBits 64) := by
  unfold Spec.Hmac.Instance.finalizeContract Spec.Hmac.finalizeContract
  exact postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨inn, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨otr, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨ct, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨out, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [Spec.Hmac.finalizeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
    have ho : ∀ i < I.S.digestBytes, m₂ (out + BitVec.ofNat 64 i) = m₁ (out + BitVec.ofNat 64 i) :=
      fun i hi => (hb.2.2 _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hD, hi]))).symm
    intro k0 text h1 h2 hri hc hro
    show Spec.Sha256.bytesAt m₂ out I.S.digestBytes = _
    rw [Sha256.Stream.bytesAt_congr ho]
    exact h k0 text h1 h2 hri hc hro

/-- HMAC's `init`'s postcondition reads the memory on return only within
its two states, for a key of at most a block and of any length. -/
theorem hmacInitOut (I : Spec.Hmac.Instance) (hR : Proof.Hmac.ReprLocal I.S) (hS : I.S.stateBytes < 2 ^ 64)
    (stack : Nat) : PostOut (I.initContract abi stack) ((Spec.Hmac.initSig I.S).retBits 64) := by
  unfold Spec.Hmac.Instance.initContract Spec.Hmac.initContract
  exact postOut_of_local (leak := none) ScrubAbi.plain (Proof.Hmac.initPostOut_local I.S _ hR hS)

theorem hmacInitAnyOut (I : Spec.Hmac.Instance) (hR : Proof.Hmac.ReprLocal I.S) (hS : I.S.stateBytes < 2 ^ 64)
    (stack : Nat) : PostOut (I.initAnyKeyContract abi stack) ((Spec.Hmac.initSig I.S).retBits 64) := by
  unfold Spec.Hmac.Instance.initAnyKeyContract Spec.Hmac.initAnyKeyContract
  exact postOut_of_local (leak := none) ScrubAbi.plain (Proof.Hmac.initPostOut_local I.S _ hR hS)

/-- HMAC's `init` for a key of at most a block (`initCode`'s first branch),
as an `Api` of its own: the branch is verified against a contract of its own
(`MdHash.hmacShortF`), and this is what its proof states it of. It is never
registered. -/
def shortApi (I : Spec.Hmac.Instance) : Api :=
  { I.initAnyKeyApi with contracts := some fun A stack => I.initContract A stack }

/-- `initCode`'s branch for a key of at most a block, before its cleanup. -/
def MdHash.shortPlain (v : MdHash) : Unscrubbed (shortApi v.I) target where
  code := Impl.StackScratch.X86_64.withStackScratch (initFrame v.H) .r8 v.H.hmacInit
  contract := v.I.initContract abi (16 + initFrame v.H)
  stack := 16 + initFrame v.H
  verified := v.hmacShortF
  spSafe := v.hmacShortFSp

/-- `initCode`'s branch for a longer key, before its cleanup. -/
def MdHash.anyPlain (v : MdHash) : Unscrubbed v.I.initAnyKeyApi target where
  code := Impl.StackScratch.X86_64.withStackScratch (anyFrame v.H) .r8 v.H.hmacInitAny
  stack := 24 + anyFrame v.H
  verified := v.hmacAnyF
  spSafe := v.hmacAnyFSp

/-- `vg_hmac_<hash>_init` as emitted over `v` (`Impl.Pbkdf2.Md.X86_64.Fn.hmacInit`),
each of its two branches followed by its cleanup at the level `lv`, with
every granule of the branch's own frame wiped (no residue analysis is
needed, and one cleanup after both would wipe the larger frame of the branch
for long keys for every key), meets its contract in constant time and
returns without secret residue, given what the cleanup of each branch needs
of its code (`h₁`, `h₂`, by `lit_decide`). -/
theorem initFn_scrubbed (v : MdHash) (lv : VecLevel) (hS : v.I.S.stateBytes < 2 ^ 64)
    (hn : 16 + initFrame v.H ≤ 24 + anyFrame v.H)
    (h₁ : scrubSideG v.shortPlain.code (16 + initFrame v.H) ((Spec.Hmac.initSig v.I.S).retBits 64) lv true
      (wipeKs (chunksA (16 + initFrame v.H))) (chunksA (16 + initFrame v.H))
      (gsAll (wipeKs (chunksA (16 + initFrame v.H)))) [] = true)
    (h₂ : scrubSideG v.anyPlain.code (24 + anyFrame v.H) ((Spec.Hmac.initSig v.I.S).retBits 64) lv true
      (wipeKs (chunksA (24 + anyFrame v.H))) (chunksA (24 + anyFrame v.H))
      (gsAll (wipeKs (chunksA (24 + anyFrame v.H)))) [] = true) :
    VerifiedScrubbed target (Impl.Pbkdf2.Md.X86_64.Fn.hmacInit lv v.I.S.H.blockSize v.H)
      (v.I.initAnyKeyContract abi (24 + anyFrame v.H))
      ((Spec.Hmac.initSig v.I.S).retBits 64) :=
  have s := verifiedScrubbedAll v.shortPlain lv (hmacInitOut v.I v.reprLocal hS _) h₁
  have l := verifiedScrubbedAll v.anyPlain lv (hmacInitAnyOut v.I v.reprLocal hS _) h₂
  ⟨initEntry_verified s.verified l.verified (by omega_using []) hn v.hBlock v.hmacInitF.2.2,
    initEntry_noResidue s.noResidue l.noResidue (by omega_using []) hn v.hBlock, fun ty _ h => by cases ty <;> cases h⟩

theorem initFn_spSafe (v : MdHash) (lv : VecLevel) :
    (Impl.Pbkdf2.Md.X86_64.Fn.hmacInit lv v.I.S.H.blockSize v.H).all (fun i => !isa.writesSp i) = true := by
  have h₁ : (scrubAll lv 0 (16 + (8 + 8 * (v.H.stream.W + 6)))
      (Impl.StackScratch.X86_64.withStackScratch (8 + 8 * (v.H.stream.W + 6)) .r8 v.H.hmacInit)).all
      (fun i => !isa.writesSp i) = true := scrubKs_spSafe v.hmacShortFSp
  have h₂ : (scrubAll lv 0 (24 + (8 + 8 * (v.H.W + v.H.S)))
      (Impl.StackScratch.X86_64.withStackScratch (8 + 8 * (v.H.W + v.H.S)) .r8
        v.H.hmacInitAny)).all (fun i => !isa.writesSp i) = true := scrubKs_spSafe v.hmacAnyFSp
  unfold Impl.Pbkdf2.Md.X86_64.Fn.hmacInit
  generalize scrubAll lv 0 (16 + (8 + 8 * (v.H.stream.W + 6))) _ = a at h₁ ⊢
  generalize scrubAll lv 0 (24 + (8 + 8 * (v.H.W + v.H.S))) _ = b at h₂ ⊢
  simp only [Impl.Pbkdf2.Md.X86_64.initEntry, Code.iteCold, Code.all, h₁, h₂, Bool.and_true]
  rfl

/-- An implementation of HMAC's `init` for a key of any length, of instance
`I` (`vg_hmac_<hash>_init`): its code as emitted, cleanup included, and the
theorem about that code, which its registration binds. -/
structure InitImpl (I : Spec.Hmac.Instance) where
  /-- What follows the function's name. -/
  suffix : String
  /-- CPU features it is chosen only with, beyond those its code needs
  (`Registration.extra`): for an `init` that is faster only on some of the
  CPUs that can run it, which a feature its code does not use tells apart. -/
  extra : List String := []
  /-- The level of the vector registers its cleanup clears, and the code of
  the hash function it is made with. -/
  level : VecLevel
  H : Impl.Pbkdf2.Md.X86_64.Hash
  /-- The bytes of stack it uses. -/
  stack : Nat
  scrubbed : VerifiedScrubbed target (Impl.Pbkdf2.Md.X86_64.Fn.hmacInit level I.S.H.blockSize H)
    (I.initAnyKeyContract abi stack) ((Spec.Hmac.initSig I.S).retBits 64)
  spSafe : (Impl.Pbkdf2.Md.X86_64.Fn.hmacInit level I.S.H.blockSize H).all (fun i => !isa.writesSp i) = true

/-- HMAC's `init` over the variant `v`, `Fn.hmacInit` at the level `lv`, chosen
only with the features `extra` too, from what the cleanup of each branch
needs of its code, which the variant evaluates (`h₁`, `h₂`). -/
def MdHash.initSel (v : MdHash) (lv : VecLevel) (extra : List String) (hS : v.I.S.stateBytes < 2 ^ 64)
    (hn : 16 + initFrame v.H ≤ 24 + anyFrame v.H)
    (h₁ : scrubSideG v.shortPlain.code (16 + initFrame v.H) ((Spec.Hmac.initSig v.I.S).retBits 64) lv true
      (wipeKs (chunksA (16 + initFrame v.H))) (chunksA (16 + initFrame v.H))
      (gsAll (wipeKs (chunksA (16 + initFrame v.H)))) [] = true)
    (h₂ : scrubSideG v.anyPlain.code (24 + anyFrame v.H) ((Spec.Hmac.initSig v.I.S).retBits 64) lv true
      (wipeKs (chunksA (24 + anyFrame v.H))) (chunksA (24 + anyFrame v.H))
      (gsAll (wipeKs (chunksA (24 + anyFrame v.H)))) [] = true) : InitImpl v.I where
  suffix := v.suffix
  extra := extra
  level := lv
  H := v.H
  stack := 24 + anyFrame v.H
  scrubbed := initFn_scrubbed v lv hS hn h₁ h₂
  spSafe := initFn_spSafe v lv

/-- What `MdHash.initSel` needs of the code of both branches. -/
noncomputable def MdHash.initSides (v : MdHash) (lv : VecLevel) : Bool :=
  scrubSideG v.shortPlain.code (16 + initFrame v.H) ((Spec.Hmac.initSig v.I.S).retBits 64) lv true
      (wipeKs (chunksA (16 + initFrame v.H))) (chunksA (16 + initFrame v.H))
      (gsAll (wipeKs (chunksA (16 + initFrame v.H)))) [] &&
    scrubSideG v.anyPlain.code (24 + anyFrame v.H) ((Spec.Hmac.initSig v.I.S).retBits 64) lv true
      (wipeKs (chunksA (24 + anyFrame v.H))) (chunksA (24 + anyFrame v.H))
      (gsAll (wipeKs (chunksA (24 + anyFrame v.H)))) []

/-- `MdHash.initSel` from `initSides`. -/
def MdHash.initSelB (v : MdHash) (lv : VecLevel) (hS : v.I.S.stateBytes < 2 ^ 64)
    (hn : 16 + initFrame v.H ≤ 24 + anyFrame v.H) (h : v.initSides lv = true) : InitImpl v.I :=
  v.initSel lv [] hS hn ((Bool.and_eq_true _ _).mp h).1 ((Bool.and_eq_true _ _).mp h).2

end VG.Proof.Pbkdf2.Md.X86_64
