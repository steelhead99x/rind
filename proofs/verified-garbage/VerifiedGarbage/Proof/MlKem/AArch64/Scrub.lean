module

public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.MlKem.Scrubbed
public import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Inst
public import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Hole
public import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Prf
public import VerifiedGarbage.Proof.Framework.QualifiedName
public import VerifiedGarbage.Impl.MlKem.AArch64.Fn
import VerifiedGarbage.Proof.Framework.AArch64.SideFillI
import VerifiedGarbage.Proof.MlKem.AArch64.CallWipe
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.Consts
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# ML-KEM on AArch64, without secret residue

The postconditions of key generation, encapsulation (hashing the key, or
with `H(ek)` given) and decapsulation of ML-KEM-768 and ML-KEM-1024 read the
memory on return only within their outputs and their scratch space
(`Scrub.ScrubAllOk`, as x86-64's `Proof/MlKem/X86_64/CallWipe.lean` proves
them): each implementation, generic over the Keccak-f[1600] implementations
it calls, returns with every register it may write cleared and its whole
stack zeroed (`Impl.MlKem.AArch64.Fn`, whose theorems are at the end).
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Scrub

open VG.AArch64 VG.AArch64.Scrub

/-- The `n` bytes at `q` read the memory only within a region at `q` of at
least `n` bytes. -/
theorem bytesAt_of {m₁ m₂ : Mem} {q : Addr} {N n : Nat} (hn : n ≤ N)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    Spec.Sha3.bytesAt m₂ q n = Spec.Sha3.bytesAt m₁ q n := by
  simp only [Spec.Sha3.bytesAt]
  refine List.map_congr_left fun i hi => (h _ ?_).symm
  have hi := List.mem_range.mp hi
  simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega_using [hn, hi]

/-- `Outcome` of one output holds of another equal to it. -/
theorem outcome_of {α : Type} {f : Nat → Option α} {r : BitVec 32} {x y : α} (e : x = y)
    (h : Spec.MlKem.Outcome f r y) : Spec.MlKem.Outcome f r x := e ▸ h

/-- `Outcome` of a pair of outputs holds of another pair equal to it. -/
theorem outcome_of₂ {α β : Type} {f : Nat → Option (α × β)} {r : BitVec 32} {a₁ a₂ : α} {b₁ b₂ : β}
    (ea : a₁ = a₂) (eb : b₁ = b₂) (h : Spec.MlKem.Outcome f r (a₂, b₂)) :
    Spec.MlKem.Outcome f r (a₁, b₁) := ea ▸ eb ▸ h

variable (W : Nat) (c₀ : String × List (BitVec 64)) (cs : List (String × List (BitVec 64)))

theorem keyGenOk (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.keyGenContract (abi.withConsts (c₀ :: cs)) W) W
      (Spec.MlKem.keyGenSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem.keyGenSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [seed, ek, dk, sc], _ =>
      simp only [Spec.MlKem.keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2 h2⟩
      exact outcome_of₂ (bytesAt_of (Nat.le_refl _) hb.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.1) h1

theorem encapsOk (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsContract (abi.withConsts (c₀ :: cs)) W) W
      (Spec.MlKem.encapsSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem.encapsSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [ek, msg, key, ct, sc], _ =>
      simp only [Spec.MlKem.encapsSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2.2 h2⟩
      exact outcome_of₂ (bytesAt_of (Nat.le_refl _) hb.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.1) h1

theorem encapsHOk (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsHContract (abi.withConsts (c₀ :: cs)) W) W
      (Spec.MlKem.encapsHSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem.encapsHSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [ek, hek, msg, key, ct, sc], _ =>
      simp only [Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2.2.2 h2⟩
      exact outcome_of₂ (bytesAt_of (Nat.le_refl _) hb.2.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1) h1

theorem encapsH1024Ok (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsH1024Contract (abi.withConsts (c₀ :: cs)) W) W
      (Spec.MlKem1024.encapsHSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem1024.encapsHSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [ek, hek, msg, key, ct, sc], _ =>
      simp only [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2.2.2 h2⟩
      exact outcome_of₂ (bytesAt_of (Nat.le_refl _) hb.2.2.2.1) (bytesAt_of (Nat.le_refl _) hb.2.2.2.2.1) h1

theorem decapsOk (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.decapsContract (abi.withConsts (c₀ :: cs)) W) W
      (Spec.MlKem.decapsSig.retBits abi.ptrBits) :=
  scrubAllOk_consts (sig := Spec.MlKem.decapsSig) (Nat.le_of_ble_eq_true rfl) hW (Nat.le_refl _)
    fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [dk, ct, key, sc], _ =>
      simp only [Spec.MlKem.decapsSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, Scrubbed.wiped_congr hb.2.2.2 h2⟩
      exact outcome_of (bytesAt_of (Nat.le_refl _) hb.2.2.1) h1

section
open VG.Proof.MlKem.AArch64.Optimized (constants)

theorem keyGenOk_tables (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.keyGenContract (abi.withConsts constants) W) W (Spec.MlKem.keyGenSig.retBits abi.ptrBits) :=
  keyGenOk W _ _ hW

theorem encapsOk_tables (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsContract (abi.withConsts constants) W) W (Spec.MlKem.encapsSig.retBits abi.ptrBits) :=
  encapsOk W _ _ hW

theorem encapsHOk_tables (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsHContract (abi.withConsts constants) W) W (Spec.MlKem.encapsHSig.retBits abi.ptrBits) :=
  encapsHOk W _ _ hW

theorem encapsH1024Ok_tables (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.encapsH1024Contract (abi.withConsts constants) W) W (Spec.MlKem1024.encapsHSig.retBits abi.ptrBits) :=
  encapsH1024Ok W _ _ hW

theorem decapsOk_tables (W : Nat) (hW : 0 < W := by decide) :
    ScrubAllOk (Scrubbed.decapsContract (abi.withConsts constants) W) W (Spec.MlKem.decapsSig.retBits abi.ptrBits) :=
  decapsOk W _ _ hW

end

/-! ## The functions, as emitted

Each function with its cleanup (`Impl.MlKem.AArch64.Fn`) meets its contract
in constant time and returns without secret residue, whatever the Keccak
implementations it calls: what its registration binds. Its code is the code
built with the single-state permutation's body empty, with those holes
filled (`Code.fillCalls`); what the cleanup needs of the code is evaluated
of that closed code, by the kernel, once for the baseline two-state functions
and once for the SHA-3 extension's (`Scrub.verifiedScrubbedOfFill`). -/

section Fns

/-- `ScrubAllOk` of a contract under `A.withFns (n :: L)`, from that under `A`. -/
theorem fnsOk {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits}
    {wa : Bool} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {st W rb : Nat} {n : String} {L : List String}
    (h : ScrubAllOk (sig.contract A pre post wa st leak) W rb) :
    ScrubAllOk (sig.contract (A.withFns (n :: L)) pre post wa st leak) W rb :=
  ⟨h.sp, h.post, fun _ _ hp => h.pub _ _ (Proof.Sha3.AArch64.pub_fnsA hp).1⟩

open VG.Proof.MlKem.AArch64.FixedHash (hole)
open VG.Proof.MlKem.AArch64.FixedHash.Inst (parts)
open VG.Proof.MlKem.AArch64.Optimized (constants)
open VG.Impl.MlKem.AArch64 (lay768)
open VG.Impl.MlKem1024.AArch64 (lay1024)
open VG.Impl.MlKem.AArch64.Fn (perms)

/-! What the cleanups need of the closed code of every function, that no
instruction of it writes PSTATE.DIT, in one evaluation: the functions, and
the two kinds of paired sampler, share most of their code, which the kernel
generates once. -/

private abbrev keyGenE (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.keyGen sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.keyGen (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) hole lay768)

private abbrev encapsE (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.encaps sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.encaps (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) (Impl.MlKem.AArch64.Fn.prf hole) lay768)

private abbrev encapsHE (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.encapsH sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.encapsH (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) (Impl.MlKem.AArch64.Fn.prf hole) lay768)

private abbrev decapsE (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.decaps sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.decaps (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) (Impl.MlKem.AArch64.Fn.prf hole) lay768)

private abbrev keyGen1024E (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.keyGen1024 sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.keyGen (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) hole lay1024)

private abbrev encaps1024E (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.encaps1024 sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.encaps (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) (Impl.MlKem.AArch64.Fn.prf hole) lay1024)

private abbrev encapsH1024E (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.encapsH1024 sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.encapsH (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) (Impl.MlKem.AArch64.Fn.prf hole) lay1024)

private abbrev decaps1024E (sha3 : Bool) (sfx n : String) : Prog isa :=
  Impl.MlKem.AArch64.Wipe.decaps1024 sfx n (perms sha3)
    (Impl.MlKem.AArch64.Kem16P.decaps (via := true) sha3 (Impl.MlKem.AArch64.FixedHash.code hole) (Impl.MlKem.AArch64.Fn.prf hole) lay1024)

private noncomputable def noDits (sha3 : Bool) (sfx n : String) : Bool :=
  sideAllI (perms sha3) (fun i => !i.writesDit) (keyGenE sha3 sfx n) && (
  sideAllI (perms sha3) (fun i => !i.writesDit) (encapsE sha3 sfx n) && (
  sideAllI (perms sha3) (fun i => !i.writesDit) (encapsHE sha3 sfx n) && (
  sideAllI (perms sha3) (fun i => !i.writesDit) (decapsE sha3 sfx n) && (
  sideAllI (perms sha3) (fun i => !i.writesDit) (keyGen1024E sha3 sfx n) && (
  sideAllI (perms sha3) (fun i => !i.writesDit) (encaps1024E sha3 sfx n) && (
  sideAllI (perms sha3) (fun i => !i.writesDit) (encapsH1024E sha3 sfx n) && (
  sideAllI (perms sha3) (fun i => !i.writesDit) (decaps1024E sha3 sfx n))))))))

private theorem noDits_both (sfx n : String) : (noDits false sfx n && noDits true sfx n) = true := by
  kernel_rfl

private theorem noDits_spec (sha3 : Bool) (sfx n : String) :
    sideAllI (perms sha3) (fun i => !i.writesDit) (keyGenE sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (encapsE sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (encapsHE sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (decapsE sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (keyGen1024E sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (encaps1024E sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (encapsH1024E sha3 sfx n) = true ∧
    sideAllI (perms sha3) (fun i => !i.writesDit) (decaps1024E sha3 sfx n) = true := by
  have h := noDits_both sfx n
  simp only [noDits, Bool.and_eq_true] at h
  cases sha3
  · exact h.1
  · exact h.2

private theorem encaps_of (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encaps sfx sha3 v.callee)
      (Scrubbed.encapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) 192) 32 := by
  cases sha3
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := encapsE false sfx v.callee.name)
      (Proof.MlKem.AArch64.Wipe.encapsP768_scrubbed v sfx) (fnsOk (encapsOk_tables 192)) (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec false sfx v.callee.name).2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := encapsE true sfx v.callee.name)
      (Proof.MlKem.AArch64.Wipe.encapsP768_scrubbed v sfx) (fnsOk (encapsOk_tables 192)) (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec true sfx v.callee.name).2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)

/-- `encaps_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encapsContract`). -/
theorem encaps_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encaps (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Scrubbed.encapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  encaps_of x2.sha3 v _

/-- `vg_mlkem768_encaps` over `x2` and `v`, as emitted. -/
theorem encaps_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encaps (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem.encapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  Scrubbed.encaps_spec (encaps_wiped x2 v) id

/-- What it leaves in `scratch` is public. -/
theorem encaps_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    Spec.MlKem.encapsOut.Of abi (Impl.MlKem.AArch64.Fn.encaps (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem.encapsContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) :=
  Scrubbed.encaps_public (encaps_wiped x2 v)

private theorem encapsH_of (sha3 : Bool) (v : Proof.Sha3.AArch64.Permutation) (sfx : String) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encapsH sfx sha3 v.callee)
      (Scrubbed.encapsHContract ((abi.withConsts constants).withFns (v.callee.name :: perms sha3)) 192) 32 := by
  cases sha3
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := encapsHE false sfx v.callee.name)
      (Proof.MlKem.AArch64.Wipe.encapsHP768_scrubbed v sfx) (fnsOk (encapsHOk_tables 192)) (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec false sfx v.callee.name).2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)
  · exact verifiedScrubbedOfFillIC (n := v.callee.name)
      (e := encapsHE true sfx v.callee.name)
      (Proof.MlKem.AArch64.Wipe.encapsHP768_scrubbed v sfx) (fnsOk (encapsHOk_tables 192)) (by kernel_rfl)
      (sideAll_noDit_of_calleeSide v.scrub) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames)
      (noDits_spec true sfx v.callee.name).2.2.1
      (by decide) (Nat.le_of_ble_eq_true (by kernel_rfl)) (by decide)
      (fun _ _ hp => (Proof.Sha3.AArch64.pub_fnsA hp).2)

/-- `encapsH_scrubbed`, with the bytes of `scratch` it zeroes (`Scrubbed.encapsHContract`). -/
theorem encapsH_wiped (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encapsH (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Scrubbed.encapsHContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  encapsH_of x2.sha3 v _

/-- `vg_mlkem768_encaps_h` over `x2` and `v`, as emitted. -/
theorem encapsH_scrubbed (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    VerifiedScrubbed target (Impl.MlKem.AArch64.Fn.encapsH (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem.encapsHContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) 32 :=
  Scrubbed.encapsH_spec (encapsH_wiped x2 v) id

/-- What it leaves in `scratch` is public. -/
theorem encapsH_public (x2 : Proof.Sha3.AArch64.X2Permutation) (v : Proof.Sha3.AArch64.Permutation) :
    Spec.MlKem.encapsHOut.Of abi (Impl.MlKem.AArch64.Fn.encapsH (qualifiedName "" (parts x2 v)) x2.sha3
      v.callee)
      (Spec.MlKem.encapsHContract ((abi.withConsts constants).withFns (v.callee.name :: perms x2.sha3)) 192) :=
  Scrubbed.encapsH_public (encapsH_wiped x2 v)

end Fns

end VG.Proof.MlKem.AArch64.Scrub
