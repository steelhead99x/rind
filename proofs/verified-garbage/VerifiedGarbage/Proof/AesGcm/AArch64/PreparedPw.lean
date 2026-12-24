module

public import VerifiedGarbage.Proof.Framework.AArch64.PtrArg
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Spec.Gcm.Prepared
public import VerifiedGarbage.Proof.Gcm.Powers8
public import VerifiedGarbage.Spec.Gcm.Contiguous
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.Proof.AesGcm.AArch64.GhashImpls
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.Public
public import VerifiedGarbage.Impl.AesGcm.AArch64.Prepare
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.AesGcm.Scratch
import VerifiedGarbage.Proof.AesGcm.ScratchPowers8
import VerifiedGarbage.Proof.AesGcm.ScratchPrepared16
public import VerifiedGarbage.Proof.AesGcm.SealBuffers
import VerifiedGarbage.Proof.AesGcm.Rounds

/-!
# AES-GCM's prepared functions on AArch64, from those with the powers

AArch64's prepared key context (`Spec.Gcm.Layout.narrow`, 392 bytes) holds the
key context in its first 256 bytes, its 8 prepared powers in the 128 after
them, the same encoding as the buffer the `*_with_powers` functions read
(`Proof.Gcm.Powers8Repr`), and their count, always 8. Each `*_prepared`
function is its `*_with_powers` function, which `withPtrArg` passes the
address `ctx + 256` as the buffer (`scrubbed_prepared`): its proof, with the
key context widened to the prepared one (`Verified.widenFirst`,
`noResidue_widenFirst`), then given the buffer's address
(`Verified.ptrArg`, `noResidue_ptrArg`).
-/

@[expose] public section

namespace VG.Proof.AesGcm.AArch64.PreparedPw

open VG VG.AArch64 VG.AArch64.Scrub VG.Impl.Scrub.AArch64 VG.Impl.StackScratch.AArch64

/-! ## The cleanup's frames and calls -/

theorem inames_scrubAll {W rb : Nat} {cl : Clear} {c : Prog isa} :
    inames (scrubAll W rb cl c) = inames c := by
  unfold scrubAll scrubTail scrubTailLoop scrubTailG scrubLoopBody withRet
  split <;> [simp [inames]; (split <;> simp [inames])]

theorem depth_scrubAll {W rb : Nat} {cl : Clear} {c : Prog isa} (h : 16 * c.aarch64Depth ≤ W) :
    16 * (scrubAll W rb cl c).aarch64Depth ≤ W := by
  unfold scrubAll scrubTail scrubTailLoop scrubTailG scrubLoopBody withRet
  split
  · simp only [Code.aarch64Depth, ← Nat.mul_max_mul_left, Nat.max_le]; omega
  · split <;> simp only [Code.aarch64Depth, AArch64.Instr.frameUnits, ← Nat.mul_max_mul_left, Nat.max_le] <;>
      omega

/-- What `scrubSide` says of the frames and indirect calls of code, which
`scrubAll` keeps. -/
theorem of_scrubSide {c : Prog isa} {W rb : Nat} {cl : Clear} (h : scrubSide c W rb cl [] = true)
    (hW : W ≠ 0) : inames (scrubAll W rb cl c) = [] ∧ 16 * (scrubAll W rb cl c).aarch64Depth ≤ W := by
  simp only [scrubSide, hW, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, hd⟩, ht⟩, -⟩, -⟩, -⟩, -⟩ := h
  refine ⟨?_, depth_scrubAll hd⟩
  rw [inames_scrubAll]
  simp only [tablesCall, tableFns, List.all_eq_true] at ht
  cases hn : inames c with
  | nil => rfl
  | cons f fs => exact absurd (ht f (by simp [hn])) (by simp)

/-! ## The prepared function -/

/-- The powers' parameter. -/
abbrev pwP : String × Param := Proof.Gcm.withPowersParam

/-- The signature with the key context and the powers, of `rest`. -/
abbrev sigI (rest : List (String × Param)) (ret : Option IntTy) : Sig :=
  firstArraySig "ctx" .u64 32 (rest ++ [pwP]) ret

/-- The signature with the prepared key context, of `rest`. -/
abbrev sigO (rest : List (String × Param)) (ret : Option IntTy) : Sig :=
  firstArraySig "ctx" .u64 49 rest ret

section
variable {rest : List (String × Param)} {ret : Option IntTy}

/-- The function on the prepared key context, from its function with the
powers: the key context widened, then passed the powers at `ctx + 256`. -/
theorem scrubbed_prepared {F : Prog isa} {W rb bytes : Nat}
    {preI : Curry ((sigI rest ret).words abi.ptrBits) (Mem → Prop)}
    {postI : (sigI rest ret).Post abi.ptrBits}
    {leakI : Option (Curry ((sigI rest ret).words abi.ptrBits) (Mem → List Nat))}
    {preM : Curry (((sigO rest ret).withRo "pw" .u64 16).words abi.ptrBits) (Mem → Prop)}
    {preO : Curry ((sigO rest ret).words abi.ptrBits) (Mem → Prop)}
    {postO : (sigO rest ret).Post abi.ptrBits}
    {leakO : Option (Curry ((sigO rest ret).words abi.ptrBits) (Mem → List Nat))}
    (hF : VerifiedScrubbed target F ((sigI rest ret).contract abi preI postI true W leakI) rb)
    (hk : 8 ≤ ((sigO rest ret).words abi.ptrBits).length) (hl : Sig.noLists rest = true)
    (hlO : Sig.noLists (sigO rest ret).params = true)
    (hb : PtrFits (nStack (sigO rest ret)) bytes 256)
    (hic : inames F = []) (hd : 16 * F.aarch64Depth ≤ W)
    (h0 : FirstPubAddr (sigO rest ret)) (hall : AllPub64 (sigO rest ret))
    (hpw : PtrInBuf (sigO rest ret) .u64 16 256)
    (hpM : ∀ vs m, vs.length = ((sigI rest ret).words abi.ptrBits).length →
      Curry.apply _ preM vs m → Curry.apply _ preI vs m)
    (hextra : ∀ s₁ s₂,
      (((sigO rest ret).withRo "pw" .u64 16).contract abi preM postI true W leakI).pre s₁ →
      (((sigO rest ret).withRo "pw" .u64 16).contract abi preM postI true W leakI).pre s₂ →
      (((sigO rest ret).withRo "pw" .u64 16).contract abi preM postI true W leakI).pub s₁ s₂ →
      ∀ x, (⟨s₁.gpr .x0, 49 * Elem.u64.size⟩ : Region).Contains x 1 →
        ¬ (⟨s₁.gpr .x0, 32 * Elem.u64.size⟩ : Region).Contains x 1 →
        (∀ a ∈ Sig.bufs (rest ++ [pwP]) (allArgs ((sigO rest ret).withRo "pw" .u64 16) s₁).tail,
          ¬ a.1.Contains x 1) →
        s₁.mem x = s₂.mem x)
    (hpre : ∀ vs m₁ m₂, vs.length = ((sigO rest ret).words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs (sigO rest ret).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply _ preO vs m₁ →
      Curry.apply _ preM (vs ++ [vs.headD 0 + BitVec.ofNat 64 256]) m₂)
    (hpost : ∀ vs m₁ m₂ m' r, vs.length = ((sigO rest ret).words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs (sigO rest ret).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (((sigO rest ret).withRo "pw" .u64 16).words abi.ptrBits) postI
        (vs ++ [vs.headD 0 + BitVec.ofNat 64 256]) m₂ m' r →
      Curry.apply _ postO vs m₁ m' r)
    (hpostOut : ∀ vs mm m₁ m₂ r, vs.length = ((sigO rest ret).words abi.ptrBits).length →
      Curry.apply _ preO vs mm →
      (∀ b ∈ Sig.bufs (sigO rest ret).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply _ postO vs mm m₁ r → Curry.apply _ postO vs mm m₂ r)
    (hleak : ∀ vs₁ vs₂ m₁ m₂ m₁' m₂', vs₁.length = ((sigO rest ret).words abi.ptrBits).length →
      vs₂.length = ((sigO rest ret).words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs (sigO rest ret).params vs₁, ∀ a, b.1.Contains a 1 → m₁' a = m₁ a) →
      (∀ b ∈ Sig.bufs (sigO rest ret).params vs₂, ∀ a, b.1.Contains a 1 → m₂' a = m₂ a) →
      leakAgree leakO vs₁ m₁ vs₂ m₂ →
      leakAgree (ws := ((sigO rest ret).withRo "pw" .u64 16).words abi.ptrBits) leakI
        (vs₁ ++ [vs₁.headD 0 + BitVec.ofNat 64 256]) m₁'
        (vs₂ ++ [vs₂.headD 0 + BitVec.ofNat 64 256]) m₂')
    (hsat : ∃ s, ((sigO rest ret).contract abi preO postO true (W + bytes) leakO).pre s) :
    VerifiedScrubbed target (withPtrArg bytes (nStack (sigO rest ret)) .x0 256 F)
      ((sigO rest ret).contract abi preO postO true (W + bytes) leakO) rb := by
  have hA : ArgsOk (sigO rest ret) := let ⟨_, hs⟩ := hsat; argsOk_of_pre hs
  have hsatM : ∃ s, (((sigO rest ret).withRo "pw" .u64 16).contract abi preM postI true W leakI).pre s :=
    let ⟨s, hs⟩ := hsat
    ⟨_, narrowP_pre (post' := postI) (leak' := leakI) hA hk hb hpw hpre hs hlO⟩
  have hk' : 8 ≤ ((sigI rest ret).words abi.ptrBits).length := by
    have e : ((sigI rest ret).words abi.ptrBits).length =
        (((sigO rest ret).withRo "pw" .u64 16).words abi.ptrBits).length := rfl
    rw [e, Sig.words_withRo, List.length_append]
    omega
  have hl' : Sig.noLists (rest ++ [pwP]) = true := Sig.noLists_withRo (sig := { params := rest }) "pw" .u64 16 hl
  have hVM : Verified target F (((sigO rest ret).withRo "pw" .u64 16).contract abi preM postI true W leakI) :=
    Verified.widenFirst (n := 32) (n' := 49) (by decide) hk' hl' hF.verified hpM hsatM
  have hRM : NoResidue F (((sigO rest ret).withRo "pw" .u64 16).contract abi preM postI true W leakI) rb :=
    noResidue_widenFirst (n := 32) (n' := 49) (by decide) hk' hl' hF.verified hF.noResidue hpM hextra
  exact ⟨Verified.ptrArg hVM hk hb hpw h0 hpre hpost hpostOut hleak hsat hlO,
    noResidue_ptrArg hVM hRM hk hb hpw h0 hall hic hd hpre hleak hlO,
    fun ty _ h => by cases ty <;> cases h⟩

end

/-! ## The prepared powers and the buffer of the functions with the powers -/

/-- The first 8 prepared powers of a key context are the buffer of its powers
at its byte 256. -/
theorem preparedPowers8Repr_iff {m : Mem} {p : Addr} :
    Spec.Gcm.PreparedPowers8Repr m p ↔ Proof.Gcm.Powers8Repr m (p + BitVec.ofNat 64 256) (Spec.Gcm.ctxH m p) := by
  have e (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [Spec.Gcm.PreparedPowers8Repr, Proof.Gcm.Powers8Repr, e]
  refine ⟨fun h k hk => ?_, fun h k hk => ?_⟩
  · rw [show 256 + (16 + 32 * k) = 272 + 32 * k by omega]; exact h k hk
  · rw [show 272 + 32 * k = 256 + (16 + 32 * k) by omega]; exact h k hk

/-! ## `vg_aes_gcm_open_prepared` -/

/-- The parameters of `vg_aes_gcm_open` after its key context. -/
abbrev openRest : List (String × Param) := Spec.Gcm.openSig.params.tail

abbrev openO : Sig := sigO openRest (some .u32)
abbrev openM : Sig := openO.withRo "pw" .u64 16

/-- `openWithPowersPre`, of the powers at byte 256 of a prepared key context,
whose count is 8. -/
def openPreM : Curry (openM.words abi.ptrBits) (Mem → Prop) :=
  fun ctx rounds nonce nonceLen aad aadLen data len tag tagLen pw m =>
    Proof.Gcm.openWithPowersPre abi.ptrBits ctx rounds nonce nonceLen aad aadLen data len tag tagLen pw m ∧
      pw = ctx + BitVec.ofNat 64 256 ∧ Spec.Gcm.powerCount m ctx .narrow = 8

theorem openPreM_imp : ∀ vs m, vs.length = ((sigI openRest (some .u32)).words abi.ptrBits).length →
    Curry.apply _ openPreM vs m →
      Curry.apply ((sigI openRest (some .u32)).words abi.ptrBits) (Proof.Gcm.openWithPowersPre abi.ptrBits) vs m := by
  intro vs m hl h
  rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8,
    _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, vs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [Spec.Gcm.openSig, Proof.Gcm.withPowersParam, Sig.words, Param.words] at hl
  exact h.1

/-- The powers lie in the prepared key context, the first buffer. -/
theorem open_pw : PtrInBuf openO .u64 16 256 := by
  intro vs hl hnw
  rcases vs with _ | ⟨a1, vs⟩
  · simp [Spec.Gcm.openSig, Sig.words, Param.words] at hl
  have hb : ((⟨a1, 49 * Elem.u64.size⟩ : Region), false) ∈ Sig.bufs openO.params (a1 :: vs) := by
    simp [Sig.bufs]
  have hw := hnw _ hb
  simp only [Elem.size] at hw ⊢
  refine ⟨_, hb, rfl, ?_, ?_⟩
  · show ((a1 + BitVec.ofNat 64 256) - a1).toNat + 16 * 8 ≤ 49 * 8
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
  · show (a1 + BitVec.ofNat 64 256).toNat + 16 * 8 ≤ 2 ^ 64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 256) (by decide),
      Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## Agreeing within the buffers -/

/-- Memories that agree within the buffers of the signature with the longer
first array agree within those of the one with the shorter. -/
theorem agree_narrowFirst {n n' : Nat} (hn : n ≤ n') {rest : List (String × Param)} {ret : Option IntTy}
    {m₁ m₂ : Mem} {vs : List (BitVec 64)}
    (h : ∀ b ∈ Sig.bufs (firstArraySig "ctx" .u64 n' rest ret).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) :
    ∀ b ∈ Sig.bufs (firstArraySig "ctx" .u64 n rest ret).params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a := by
  cases vs with
  | nil => intro b hb; simp [Sig.bufs] at hb
  | cons v vs =>
    intro b hb a ha
    simp only [Sig.bufs, List.mem_cons] at hb h
    rcases hb with rfl | hb
    · exact h _ (.inl rfl) a (Region.sub_prefix (Nat.mul_le_mul_right _ hn) a ha)
    · exact h b (.inr hb) a ha

/-- `openPost` reads the memory on entry only within the buffers. -/
theorem openPost_local {ctx rounds nonce nl aad al data len tag tl : BitVec 64} {m₁ m₂ m' : Mem}
    {r : BitVec 32} (hc : SealBuffers.Agree m₁ m₂ ctx 256) (hN : SealBuffers.Agree m₁ m₂ nonce nl.toNat)
    (hA : SealBuffers.Agree m₁ m₂ aad al.toNat) (hD : SealBuffers.Agree m₁ m₂ data len.toNat)
    (hT : SealBuffers.Agree m₁ m₂ tag tl.toNat)
    (h : Spec.Gcm.openPost 64 ctx rounds nonce nl aad al data len tag tl m₂ m' r) :
    Spec.Gcm.openPost 64 ctx rounds nonce nl aad al data len tag tl m₁ m' r := by
  intro key hk
  have := h key (SealBuffers.keyRounds_local hc hk)
  rwa [AesGcm.bytesAt_congr (AesGcm.agree_of hN), AesGcm.bytesAt_congr (AesGcm.agree_of hA),
    AesGcm.bytesAt_congr (AesGcm.agree_of hD), AesGcm.bytesAt_congr (AesGcm.agree_of hT)] at this

/-- `openPost` reads the memory on return only within the data. -/
theorem openPost_out {ctx rounds nonce nl aad al data len tag tl : BitVec 64} {m m₁ m₂ : Mem}
    {r : BitVec 32} (hD : SealBuffers.Agree m₁ m₂ data len.toNat)
    (h : Spec.Gcm.openPost 64 ctx rounds nonce nl aad al data len tag tl m m₁ r) :
    Spec.Gcm.openPost 64 ctx rounds nonce nl aad al data len tag tl m m₂ r := by
  intro key hk
  have := h key hk
  rw [AesGcm.bytesAt_congr (AesGcm.agree_of hD)]
  exact this

/-! ## `open`'s contracts -/

theorem open_hpost : ∀ vs m₁ m₂ m' r, vs.length = (openO.words abi.ptrBits).length →
    (∀ b ∈ Sig.bufs openO.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (openM.words abi.ptrBits) (Proof.Gcm.openWithPowersPost abi.ptrBits)
      (vs ++ [vs.headD 0 + BitVec.ofNat 64 256]) m₂ m' r →
    Curry.apply (openO.words abi.ptrBits) (Spec.Gcm.openPost abi.ptrBits) vs m₁ m' r := by
  intro vs m₁ m₂ m' r hl hb h
  rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8,
    _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, vs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [Spec.Gcm.openSig, Sig.words, Param.words] at hl
  simp only [openRest, Spec.Gcm.openSig, Sig.bufs, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
  exact openPost_local (fun a ha => hb.1 a (Region.sub_prefix (by decide) a ha))
    hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 h

theorem open_hpostOut : ∀ vs mm m₁ m₂ r, vs.length = (openO.words abi.ptrBits).length →
    Curry.apply (openO.words abi.ptrBits) (Spec.Gcm.openPreparedPre abi.ptrBits .narrow) vs mm →
    (∀ b ∈ Sig.bufs openO.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (openO.words abi.ptrBits) (Spec.Gcm.openPost abi.ptrBits) vs mm m₁ r →
    Curry.apply (openO.words abi.ptrBits) (Spec.Gcm.openPost abi.ptrBits) vs mm m₂ r := by
  intro vs mm m₁ m₂ r hl _ hb h
  rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8,
    _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, vs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [Spec.Gcm.openSig, Sig.words, Param.words] at hl
  simp only [openRest, Spec.Gcm.openSig, Sig.bufs, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
  exact openPost_out hb.2.2.2.1 h

theorem open_hleak : ∀ vs₁ vs₂ m₁ m₂ m₁' m₂', vs₁.length = (openO.words abi.ptrBits).length →
    vs₂.length = (openO.words abi.ptrBits).length →
    (∀ b ∈ Sig.bufs openO.params vs₁, ∀ a, b.1.Contains a 1 → m₁' a = m₁ a) →
    (∀ b ∈ Sig.bufs openO.params vs₂, ∀ a, b.1.Contains a 1 → m₂' a = m₂ a) →
    leakAgree (ws := openO.words abi.ptrBits) (some (Spec.Gcm.openPreparedLeak abi.ptrBits .narrow))
      vs₁ m₁ vs₂ m₂ →
    leakAgree (ws := openM.words abi.ptrBits) (some (Proof.Gcm.openWithPowersLeak abi.ptrBits))
      (vs₁ ++ [vs₁.headD 0 + BitVec.ofNat 64 256]) m₁' (vs₂ ++ [vs₂.headD 0 + BitVec.ofNat 64 256]) m₂' := by
  intro vs₁ vs₂ m₁ m₂ m₁' m₂' l₁ l₂ a₁ a₂ h
  have k₁ := AesGcm.openLeak_local abi.ptrBits vs₁ m₁' m₁ l₁ (agree_narrowFirst (n := 32) (n' := 49) (by decide) a₁)
  have k₂ := AesGcm.openLeak_local abi.ptrBits vs₂ m₂' m₂ l₂ (agree_narrowFirst (n := 32) (n' := 49) (by decide) a₂)
  rcases vs₁ with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8,
    _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, vs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [Spec.Gcm.openSig, Sig.words, Param.words] at l₁
  rcases vs₂ with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8,
    _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, vs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [Spec.Gcm.openSig, Sig.words, Param.words] at l₂
  simp only [leakAgree] at h ⊢
  have h' := (List.cons.inj h).2
  exact k₁.trans (h'.trans k₂.symm)

/-! ## The prepared key context's powers and count -/

/-- Memories that agree on a prepared key context agree on its count. -/
theorem powerCount_congr {m₁ m₂ : Mem} {p : Addr} (h : SealBuffers.Agree m₁ m₂ p 392) :
    Spec.Gcm.powerCount m₂ p .narrow = Spec.Gcm.powerCount m₁ p .narrow := by
  show (m₂.readW (p + BitVec.ofNat 64 384) 64).toNat = (m₁.readW (p + BitVec.ofNat 64 384) 64).toNat
  congr 1
  refine Mem.readW_congr fun i hi => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact AesGcm.agree_of h (384 + i) (by omega)

/-- On a prepared key context of AArch64's layout, its 8 prepared powers: the
buffer of the functions with the powers, at its byte 256, and its count, 8. -/
theorem prepared_powers {m₁ m₂ : Mem} {p : Addr} (h : SealBuffers.Agree m₁ m₂ p 392)
    (hr : Spec.Gcm.PreparedRepr m₁ p .narrow) :
    Proof.Gcm.Powers8Repr m₂ (p + BitVec.ofNat 64 256) (Spec.Gcm.ctxH m₂ p) ∧
      Spec.Gcm.powerCount m₂ p .narrow = 8 := by
  have hc : Spec.Gcm.powerCount m₁ p .narrow = 8 := hr.2.2.2 8 rfl
  have p8 := preparedPowers8Repr_iff.mp (hr.1 (by omega))
  refine ⟨?_, (powerCount_congr h).trans hc⟩
  rw [AesGcm.ctxH_congr fun i hi => AesGcm.agree_of h i (by omega)]
  refine AesGcm.powers8Repr_congr (fun i hi => ?_) p8
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact AesGcm.agree_of h (256 + i) (by omega)

/-- A byte of the prepared key context outside the key context and the powers
is in its count. -/
theorem count_slot {c x : Addr} (h₁ : (⟨c, 392⟩ : Region).Contains x 1) (h₂ : ¬ (⟨c, 256⟩ : Region).Contains x 1)
    (h₃ : ¬ (⟨c + BitVec.ofNat 64 256, 128⟩ : Region).Contains x 1) :
    (x - (c + BitVec.ofNat 64 384)).toNat < 8 := by
  simp only [Region.Contains, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h₁ h₂ h₃ ⊢
  have := x.isLt; have := c.isLt
  generalize x.toNat = X at *
  generalize c.toNat = C at *
  omega

/-- Two prepared key contexts of AArch64's layout agree on their counts' bytes. -/
theorem count_agree {m₁ m₂ : Mem} {c x : Addr} (h₁ : Spec.Gcm.powerCount m₁ c .narrow = 8)
    (h₂ : Spec.Gcm.powerCount m₂ c .narrow = 8) (hx : (x - (c + BitVec.ofNat 64 384)).toNat < 8) :
    m₁ x = m₂ x := by
  refine mem_eq_of_readW (a := c + BitVec.ofNat 64 384) ?_ hx
  have e₁ : (m₁.readW (c + BitVec.ofNat 64 384) 64).toNat = 8 := h₁
  have e₂ : (m₂.readW (c + BitVec.ofNat 64 384) 64).toNat = 8 := h₂
  exact BitVec.eq_of_toNat_eq (e₁.trans e₂.symm)

theorem open_hpre : ∀ vs m₁ m₂, vs.length = (openO.words abi.ptrBits).length →
    (∀ b ∈ Sig.bufs openO.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (openO.words abi.ptrBits) (Spec.Gcm.openPreparedPre abi.ptrBits .narrow) vs m₁ →
    Curry.apply (openM.words abi.ptrBits) openPreM (vs ++ [vs.headD 0 + BitVec.ofNat 64 256]) m₂ := by
  intro vs m₁ m₂ hl hb h
  rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8,
    _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, vs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [Spec.Gcm.openSig, Sig.words, Param.words] at hl
  simp only [openRest, Spec.Gcm.openSig, Sig.bufs, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Elem.size] at hb
  obtain ⟨pw, hc⟩ := prepared_powers hb.1 h.2
  exact ⟨⟨h.1, pw⟩, rfl, hc⟩

theorem open_hextra {W : Nat} : ∀ s₁ s₂,
    (openM.contract abi openPreM (Proof.Gcm.openWithPowersPost abi.ptrBits) true W
      (some (Proof.Gcm.openWithPowersLeak abi.ptrBits))).pre s₁ →
    (openM.contract abi openPreM (Proof.Gcm.openWithPowersPost abi.ptrBits) true W
      (some (Proof.Gcm.openWithPowersLeak abi.ptrBits))).pre s₂ →
    (openM.contract abi openPreM (Proof.Gcm.openWithPowersPost abi.ptrBits) true W
      (some (Proof.Gcm.openWithPowersLeak abi.ptrBits))).pub s₁ s₂ →
    ∀ x, (⟨s₁.gpr .x0, 49 * Elem.u64.size⟩ : Region).Contains x 1 →
      ¬ (⟨s₁.gpr .x0, 32 * Elem.u64.size⟩ : Region).Contains x 1 →
      (∀ a ∈ Sig.bufs (openRest ++ [pwP]) (allArgs openM s₁).tail, ¬ a.1.Contains x 1) →
      s₁.mem x = s₂.mem x := by
  intro s₁ s₂ h₁ h₂ hp x hw hn hr
  have hA : ArgsOk openM := argsOk_of_pre h₁
  have hl : Sig.noLists openM.params = true := by decide
  have eA : ∀ s : State, allArgs openM s = [s.gpr .x0, s.gpr .x1, s.gpr .x2, s.gpr .x3, s.gpr .x4,
      s.gpr .x5, s.gpr .x6, s.gpr .x7, stackArg s 0, stackArg s 1, stackArg s 2] := fun _ => rfl
  have hargs := allArgs_eq_of_pub hA hl (by decide) hp
  rw [eA, eA] at hargs
  obtain ⟨hx0, -⟩ := List.cons.inj hargs
  have p₁ := ((pre_args hA hl).mp h₁).2.2.2.2.2.2
  have p₂ := ((pre_args hA hl).mp h₂).2.2.2.2.2.2
  rw [eA] at p₁ p₂ hr
  obtain ⟨-, hpw₁, hc₁⟩ := p₁
  obtain ⟨-, -, hc₂⟩ := p₂
  have hpwR : ((⟨stackArg s₁ 2, 16 * Elem.u64.size⟩ : Region), false) ∈
      Sig.bufs (openRest ++ [pwP]) [s₁.gpr .x1, s₁.gpr .x2, s₁.gpr .x3, s₁.gpr .x4, s₁.gpr .x5,
        s₁.gpr .x6, s₁.gpr .x7, stackArg s₁ 0, stackArg s₁ 1, stackArg s₁ 2] := by
    simp [openRest, Spec.Gcm.openSig, pwP, Proof.Gcm.withPowersParam, Sig.bufs]
  have h3 := hr _ hpwR
  change Spec.Gcm.powerCount s₁.mem (s₁.gpr .x0) .narrow = 8 at hc₁
  change Spec.Gcm.powerCount s₂.mem (s₂.gpr .x0) .narrow = 8 at hc₂
  change stackArg s₁ 2 = s₁.gpr .x0 + BitVec.ofNat 64 256 at hpw₁
  rw [hpw₁] at h3
  rw [← hx0] at hc₂
  exact count_agree hc₁ hc₂ (count_slot hw hn h3)

/-- A state of `vg_aes_gcm_open_prepared`'s contract: the prepared key context
at `0x1000`, of zeros but its count, 8. -/
def openPSat : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 10 | .x2 => 0x2000 | .x4 => 0x3000 | .x6 => 0x4000 | _ => 0
  sp := 0x8000
  mem a := if a = 0x1180 then 8 else 0
  rd := [⟨0x1000, 392⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0, 0⟩, ⟨0x8000, 16⟩]
  wr := [⟨0x4000, 0⟩]

theorem openPSat_ctx : Spec.Gcm.PreparedRepr openPSat.mem 0x1000 .narrow := by
  have hc : Spec.Gcm.powerCount openPSat.mem 0x1000 .narrow = 8 := by decide
  have hz : ∀ i < 384, openPSat.mem (0x1000 + BitVec.ofNat 64 i) = 0 := by
    intro i hi
    show (if (0x1000 : Addr) + BitVec.ofNat 64 i = 0x1180 then 8 else 0) = 0
    refine ite_eq_right_of_eq_false _ _ (eq_false fun h => ?_)
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega)] at this
    simp at this; omega
  have hH : Spec.Gcm.ctxH openPSat.mem 0x1000 = 0 := by
    rw [AesGcm.ctxH_congr (m₁ := fun _ => 0) fun i hi => hz i (by omega)]
    have hb : ∀ p k, (Spec.Aes.bytesAt (fun _ => 0) p k) = List.replicate k 0 := fun p k => by
      rw [Spec.Aes.bytesAt, List.map_const', List.length_range]
    simp only [Spec.Gcm.ctxH, Spec.Gcm.blockAt]; rw [hb]; decide
  refine ⟨fun _ => preparedPowers8Repr_iff.mpr ?_, fun h => absurd h (by rw [hc]; decide),
    fun h => absurd h (by rw [hc]; decide), fun n hn => ?_⟩
  · refine AesGcm.powers8Repr_of_zeroMem hH fun i hi => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hz (256 + i) (by omega)
  · obtain rfl : 8 = n := Option.some.inj hn
    exact hc

theorem openPSat_pre {S : Nat} (hS : S = 832 ∨ S = 1088 ∨ S = 2624) :
    (openO.contract abi (Spec.Gcm.openPreparedPre abi.ptrBits .narrow) (Spec.Gcm.openPost abi.ptrBits) true S
      (some (Spec.Gcm.openPreparedLeak abi.ptrBits .narrow))).pre openPSat := by
  rcases hS with rfl | rfl | rfl <;>
  · sig_pre [openRest, Spec.Gcm.openSig, Spec.Gcm.openPreparedPre, Spec.Gcm.openPost,
      Spec.Gcm.openPreparedLeak, AArch64.abi, AArch64.argRegs, AArch64.stackArg, AArch64.stackArgAddr,
      List.getD, List.range, List.range.loop, List.cons_append, List.nil_append, openPSat, stackArg,
      stackArgAddr, Mem.readW, Mem.read]
    sig_and_intros
    all_goals first
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)
      | exact openPSat_ctx

/-! ## For every signature -/

section
variable {rest : List (String × Param)} {ret : Option IntTy}

/-- The powers lie in the prepared key context, the first buffer. -/
theorem pw_first : PtrInBuf (sigO rest ret) .u64 16 256 := by
  intro vs hl hnw
  rcases vs with _ | ⟨a1, vs⟩
  · simp [Sig.words, Param.words] at hl
  have hb : ((⟨a1, 49 * Elem.u64.size⟩ : Region), false) ∈ Sig.bufs (sigO rest ret).params (a1 :: vs) := by
    simp [Sig.bufs]
  have hw := hnw _ hb
  simp only [Elem.size] at hw ⊢
  refine ⟨_, hb, rfl, ?_, ?_⟩
  · show ((a1 + BitVec.ofNat 64 256) - a1).toNat + 16 * 8 ≤ 49 * 8
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
  · show (a1 + BitVec.ofNat 64 256).toNat + 16 * 8 ≤ 2 ^ 64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 256) (by decide),
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- The bytes the prepared key context adds to the key context and the powers
that no buffer holds: its count's, which is 8 in both runs, if the
precondition puts the powers at its byte 256 and says its count is 8
(`hM`). -/
theorem hextra_of {W : Nat}
    {preM : Curry (((sigO rest ret).withRo "pw" .u64 16).words abi.ptrBits) (Mem → Prop)}
    {postI : (sigI rest ret).Post abi.ptrBits}
    {leakI : Option (Curry ((sigI rest ret).words abi.ptrBits) (Mem → List Nat))}
    (hk : 8 ≤ ((sigO rest ret).words abi.ptrBits).length)
    (hlM : Sig.noLists ((sigO rest ret).withRo "pw" .u64 16).params = true)
    (hall : AllPub64 ((sigO rest ret).withRo "pw" .u64 16))
    (hM : ∀ vs m, vs.length = (((sigO rest ret).withRo "pw" .u64 16).words abi.ptrBits).length →
      Curry.apply _ preM vs m →
      vs.getLast? = some (vs.headD 0 + BitVec.ofNat 64 256) ∧ Spec.Gcm.powerCount m (vs.headD 0) .narrow = 8) :
    ∀ s₁ s₂,
      (((sigO rest ret).withRo "pw" .u64 16).contract abi preM postI true W leakI).pre s₁ →
      (((sigO rest ret).withRo "pw" .u64 16).contract abi preM postI true W leakI).pre s₂ →
      (((sigO rest ret).withRo "pw" .u64 16).contract abi preM postI true W leakI).pub s₁ s₂ →
      ∀ x, (⟨s₁.gpr .x0, 49 * Elem.u64.size⟩ : Region).Contains x 1 →
        ¬ (⟨s₁.gpr .x0, 32 * Elem.u64.size⟩ : Region).Contains x 1 →
        (∀ a ∈ Sig.bufs (rest ++ [pwP]) (allArgs ((sigO rest ret).withRo "pw" .u64 16) s₁).tail,
          ¬ a.1.Contains x 1) →
        s₁.mem x = s₂.mem x := by
  intro s₁ s₂ h₁ h₂ hp x hw hn hr
  have hA : ArgsOk ((sigO rest ret).withRo "pw" .u64 16) := argsOk_of_pre h₁
  have hargs := allArgs_eq_of_pub hA hlM hall hp
  have hk' : 8 ≤ (((sigO rest ret).withRo "pw" .u64 16).words abi.ptrBits).length := by
    rw [Sig.words_withRo, List.length_append]; omega
  have p₁ := ((pre_args hA hlM).mp h₁).2.2.2.2.2.2
  have p₂ := ((pre_args hA hlM).mp h₂).2.2.2.2.2.2
  obtain ⟨hl₁, hc₁⟩ := hM _ _ (allArgs_length _ s₁) p₁
  obtain ⟨-, hc₂⟩ := hM _ _ (allArgs_length _ s₂) p₂
  rw [← hargs] at hc₂
  rw [allArgs_head _ hk' s₁] at hl₁ hc₁ hc₂
  -- The powers' buffer, the last buffer.
  have e := allArgs_withRo (sigO rest ret) "pw" .u64 16 hk s₁
  rw [e, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at hl₁
  rw [e] at hr
  have hlen := allArgs_length (sigO rest ret) s₁
  have e₂ : allArgs (sigO rest ret) s₁ = s₁.gpr .x0 :: (allArgs (sigO rest ret) s₁).tail := by
    rw [allArgs, argRegs_take hk]; rfl
  have htl : (allArgs (sigO rest ret) s₁).tail.length = (rest.flatMap fun p => p.2.words abi.ptrBits).length := by
    rw [e₂] at hlen; simpa [Sig.words, Param.words] using hlen
  simp only [pwP, Proof.Gcm.withPowersParam] at hr
  rw [e₂, List.cons_append, List.tail_cons, Sig.bufs_append_ro _ "pw" .u64 16 _ rest _ htl] at hr
  have h3 := hr _ (List.mem_append_right _ (List.mem_singleton_self _))
  rw [hl₁] at h3
  exact count_agree hc₁ hc₂ (count_slot hw hn h3)

end

/-! ## `vg_aes_gcm_open_prepared` -/

open VG.Proof.AesGcm.AArch64 in
/-- `vg_aes_gcm_open_prepared` calling `w`, as emitted, cleanup included. -/
theorem openPrepared_scrubbed (g : GcmVariant) (w : GhashWithImpl) :
    VerifiedScrubbed AArch64.target (Impl.AesGcm.AArch64.Prepare.openPrepared g.calls w.fn)
      (Spec.Gcm.openPreparedContract AArch64.abi (g.calls.pwWn + 32 + 32) .narrow) 32 := by
  obtain ⟨hic, hd⟩ := of_scrubSide (Scrubbed.openWithPowers_side g.impl.callsOk w) (by omega)
  have hS : g.calls.pwWn + 32 + 32 = 832 ∨ g.calls.pwWn + 32 + 32 = 1088 ∨ g.calls.pwWn + 32 + 32 = 2624 := by
    rcases Scrubbed.pw_cases g.impl.callsOk with ⟨-, h | h⟩ | ⟨-, h | h⟩ <;>
      (rw [show g.calls.pwWn = g.impl.calls.pwWn from rfl, h]; decide)
  exact scrubbed_prepared (rest := openRest) (ret := some .u32) (bytes := 32) (preM := openPreM)
    (leakI := some (Proof.Gcm.openWithPowersLeak abi.ptrBits)) (leakO := some (Spec.Gcm.openPreparedLeak abi.ptrBits .narrow))
    (openWithPowers_scrubbed g w) (by decide) (by decide) (by decide) (by decide) hic hd (by decide)
    (by decide) open_pw openPreM_imp open_hextra open_hpre open_hpost open_hpostOut open_hleak
    ⟨_, openPSat_pre hS⟩

/-- A state of `vg_aes_gcm_open_to_prepared`'s contract: the prepared key
context at `0x1000`, of zeros but its count, 8. -/
def openToPSat : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 10 | .x2 => 0x2000 | .x4 => 0x3000 | .x6 => 0x4000 | _ => 0
  sp := 0x8000
  mem a := if a = 0x1180 then 8 else 0
  rd := [⟨0x1000, 392⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, 0⟩, ⟨0, 0⟩, ⟨0x8000, 32⟩]
  wr := [⟨0, 0⟩]

open VG.Impl.AesGcm.AArch64 VG.Impl.AesGcm.AArch64.Contiguous in
/-- The paths of `vg_aes_gcm_seal_contiguous` each clear their stack, which
holds their frames, and call nothing indirectly. -/
theorem select_facts {v : GcmImpl} {g : GhashWithImpl} (f : Contiguous.BackendFacts v g) :
    inames (select v.calls g.fn) = [] ∧ 16 * (select v.calls g.fn).aarch64Depth ≤ 2640 := by
  have hw := f.sizes
  obtain ⟨fb₁, fb₂⟩ := of_scrubSide f.fallbackSide (by omega)
  obtain ⟨pt₁, pt₂⟩ := of_scrubSide (f.prepared true) (by omega)
  obtain ⟨pf₁, pf₂⟩ := of_scrubSide (f.prepared false) (by omega)
  obtain ⟨sh₁, sh₂⟩ := of_scrubSide Contiguous.shortSide (by decide)
  obtain ⟨md₁, md₂⟩ := of_scrubSide
    (show scrubSide MediumDirect.frame 752 0 Impl.AesGcm.AArch64.Fn.own [] = true by kernel_rfl) (by decide)
  simp only [Contiguous.Standalone.frame] at fb₁ fb₂
  unfold select
  simp only [Standalone.prog, DirectGather.shortWork]
  split
  · exact ⟨fb₁, by omega⟩
  · split
    all_goals refine ⟨?_, ?_⟩
    all_goals first
      | simp only [inames, fb₁, pt₁, pf₁, sh₁, md₁, List.append_nil]; done
      | simp only [Code.aarch64Depth, ← Nat.mul_max_mul_left, Nat.max_le]; omega

/-- The parameters of `vg_aes_gcm_seal_contiguous` after its key context. -/
abbrev sealRest : List (String × Param) := (Spec.Gcm.sealContiguousSig 32).params.tail

abbrev sealO : Sig := sigO sealRest none
abbrev sealM : Sig := sealO.withRo "pw" .u64 16

/-- `sealWithPowersPre`, of the powers at byte 256 of a prepared key context,
whose count is 8. -/
def sealPreM : Curry (sealM.words abi.ptrBits) (Mem → Prop) :=
  fun ctx rounds nonce nonceLen aad aadLen _src dst len tag pw m =>
    Proof.Gcm.sealWithPowersPre abi.ptrBits ctx rounds nonce nonceLen aad aadLen dst len tag pw m ∧
      pw = ctx + BitVec.ofNat 64 256 ∧ Spec.Gcm.powerCount m ctx .narrow = 8

theorem sealPreM_imp : ∀ vs m, vs.length = ((sigI sealRest none).words abi.ptrBits).length →
    Curry.apply _ sealPreM vs m →
      Curry.apply ((sigI sealRest none).words abi.ptrBits)
        (fun ctx rounds nonce nl aad al _src dst len tag =>
          Proof.Gcm.sealWithPowersPre abi.ptrBits ctx rounds nonce nl aad al dst len tag) vs m := by
  intro vs m hl h
  rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, vs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [Spec.Gcm.sealContiguousSig, Proof.Gcm.withPowersParam, Sig.words, Param.words] at hl
  exact h.1

theorem seal_hM : ∀ vs m, vs.length = (sealM.words abi.ptrBits).length →
    Curry.apply _ sealPreM vs m →
      vs.getLast? = some (vs.headD 0 + BitVec.ofNat 64 256) ∧ Spec.Gcm.powerCount m (vs.headD 0) .narrow = 8 := by
  intro vs m hl h
  rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, vs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [Spec.Gcm.sealContiguousSig, Sig.words, Param.words, Sig.withRo] at hl
  exact ⟨congrArg some h.2.1, h.2.2⟩

/-- `sealContiguousPost` reads the memory on entry only within the buffers. -/
theorem sealPost_local {ctx rounds nonce nl aad al src dst len tag : BitVec 64} {m₁ m₂ m' : Mem}
    {r : BitVec 0} (hc : SealBuffers.Agree m₁ m₂ ctx 256) (hN : SealBuffers.Agree m₁ m₂ nonce nl.toNat)
    (hA : SealBuffers.Agree m₁ m₂ aad al.toNat) (hS : SealBuffers.Agree m₁ m₂ src len.toNat)
    (h : Spec.Gcm.sealContiguousPost 64 ctx rounds nonce nl aad al src dst len tag m₂ m' r) :
    Spec.Gcm.sealContiguousPost 64 ctx rounds nonce nl aad al src dst len tag m₁ m' r := by
  intro key hk
  have := h key (SealBuffers.keyRounds_local hc hk)
  rwa [AesGcm.bytesAt_congr (AesGcm.agree_of hN), AesGcm.bytesAt_congr (AesGcm.agree_of hA),
    AesGcm.bytesAt_congr (AesGcm.agree_of hS)] at this

/-- `sealContiguousPost` reads the memory on return only within the
destination and the tag. -/
theorem sealPost_out {ctx rounds nonce nl aad al src dst len tag : BitVec 64} {m m₁ m₂ : Mem}
    {r : BitVec 0} (hD : SealBuffers.Agree m₁ m₂ dst len.toNat) (hT : SealBuffers.Agree m₁ m₂ tag 16)
    (h : Spec.Gcm.sealContiguousPost 64 ctx rounds nonce nl aad al src dst len tag m m₁ r) :
    Spec.Gcm.sealContiguousPost 64 ctx rounds nonce nl aad al src dst len tag m m₂ r := by
  intro key hk
  have := h key hk
  rw [AesGcm.bytesAt_congr (AesGcm.agree_of hD), AesGcm.bytesAt_congr (AesGcm.agree_of hT)]
  exact this

theorem seal_hpost : ∀ vs m₁ m₂ m' r, vs.length = (sealO.words abi.ptrBits).length →
    (∀ b ∈ Sig.bufs sealO.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sealM.words abi.ptrBits)
      (fun ctx rounds nonce nl aad al src dst len tag _pw =>
        Spec.Gcm.sealContiguousPost abi.ptrBits ctx rounds nonce nl aad al src dst len tag)
      (vs ++ [vs.headD 0 + BitVec.ofNat 64 256]) m₂ m' r →
    Curry.apply (sealO.words abi.ptrBits) (Spec.Gcm.sealContiguousPost abi.ptrBits) vs m₁ m' r := by
  intro vs m₁ m₂ m' r hl hb h
  rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, vs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [Spec.Gcm.sealContiguousSig, Sig.words, Param.words] at hl
  simp only [sealRest, Spec.Gcm.sealContiguousSig, Sig.bufs, List.tail_cons] at hb
  have hc := hb _ (List.mem_cons_self ..)
  have hN := hb (⟨a3, a4.toNat * Elem.u8.size⟩, false) (by split <;> simp)
  have hA := hb (⟨a5, a6.toNat * Elem.u8.size⟩, false) (by split <;> simp)
  have hS : SealBuffers.Agree m₁ m₂ a7 a9.toNat := by
    by_cases e : a7 = a8
    · have := hb (⟨a8, a9.toNat * Elem.u8.size⟩, true) (by simp [e])
      rw [e]; simpa [Elem.size] using this
    · have := hb (⟨a7, a9.toNat * Elem.u8.size⟩, false) (by simp [e])
      simpa [Elem.size] using this
  simp only [Elem.size, Nat.mul_one] at hN hA
  exact sealPost_local (r := r) (fun a ha => hc a (Region.sub_prefix (by decide) a ha)) hN hA hS h

theorem seal_hpostOut : ∀ vs mm m₁ m₂ r, vs.length = (sealO.words abi.ptrBits).length →
    Curry.apply (sealO.words abi.ptrBits)
      (fun ctx rounds nonce nl aad al _src dst len tag =>
        Spec.Gcm.sealPreparedPre abi.ptrBits .narrow ctx rounds nonce nl aad al dst len tag) vs mm →
    (∀ b ∈ Sig.bufs sealO.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sealO.words abi.ptrBits) (Spec.Gcm.sealContiguousPost abi.ptrBits) vs mm m₁ r →
    Curry.apply (sealO.words abi.ptrBits) (Spec.Gcm.sealContiguousPost abi.ptrBits) vs mm m₂ r := by
  intro vs mm m₁ m₂ r hl _ hb h
  rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, vs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [Spec.Gcm.sealContiguousSig, Sig.words, Param.words] at hl
  simp only [sealRest, Spec.Gcm.sealContiguousSig, Sig.bufs, List.tail_cons] at hb
  have hD := hb (⟨a8, a9.toNat * Elem.u8.size⟩, true) (by split <;> simp)
  have hT := hb (⟨a10, 16 * Elem.u8.size⟩, true) (by split <;> simp)
  simp only [Elem.size, Nat.mul_one] at hD hT
  exact sealPost_out (r := r) hD hT h

theorem seal_hpre : ∀ vs m₁ m₂, vs.length = (sealO.words abi.ptrBits).length →
    (∀ b ∈ Sig.bufs sealO.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (sealO.words abi.ptrBits)
      (fun ctx rounds nonce nl aad al _src dst len tag =>
        Spec.Gcm.sealPreparedPre abi.ptrBits .narrow ctx rounds nonce nl aad al dst len tag) vs m₁ →
    Curry.apply (sealM.words abi.ptrBits) sealPreM (vs ++ [vs.headD 0 + BitVec.ofNat 64 256]) m₂ := by
  intro vs m₁ m₂ hl hb h
  rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, vs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [Spec.Gcm.sealContiguousSig, Sig.words, Param.words] at hl
  simp only [sealRest, Spec.Gcm.sealContiguousSig, Sig.bufs, List.tail_cons] at hb
  have hc := hb _ (List.mem_cons_self ..)
  obtain ⟨pw, hcnt⟩ := prepared_powers hc h.2
  exact ⟨⟨h.1, pw⟩, rfl, hcnt⟩

/-- A state of `vg_aes_gcm_seal_contiguous_prepared`'s contract: the prepared
key context at `0x1000`, of zeros but its count, 8, sealing in place. -/
def sealPSat : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 10 | .x2 => 0x2000 | .x3 => 12 | .x4 => 0x3000
    | .x5 => 5 | .x6 => 0x4000 | .x7 => 0x4000 | _ => 0
  sp := 0x9000
  mem a := if a = 0x9000 then 16 else if a = 0x9009 then 0x60 else if a = 0x1180 then 8 else 0
  rd := [⟨0x1000, 392⟩, ⟨0x2000, 12⟩, ⟨0x3000, 5⟩, ⟨0x9000, 16⟩]
  wr := [⟨0x4000, 16⟩, ⟨0x6000, 16⟩]

theorem sealPSat_ctx : Spec.Gcm.PreparedRepr sealPSat.mem 0x1000 .narrow := by
  have e : ∀ i < 392, sealPSat.mem (0x1000 + BitVec.ofNat 64 i) = openPSat.mem (0x1000 + BitVec.ofNat 64 i) := by
    intro i hi
    show (if (0x1000 : Addr) + BitVec.ofNat 64 i = 0x9000 then 16 else if (0x1000 : Addr) + BitVec.ofNat 64 i = 0x9009 then 0x60
      else if (0x1000 : Addr) + BitVec.ofNat 64 i = 0x1180 then 8 else 0) =
      (if (0x1000 : Addr) + BitVec.ofNat 64 i = 0x1180 then 8 else 0)
    have h1 : ¬ (0x1000 : Addr) + BitVec.ofNat 64 i = 0x9000 := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega)] at this
      simp at this; omega
    have h2 : ¬ (0x1000 : Addr) + BitVec.ofNat 64 i = 0x9009 := fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega)] at this
      simp at this; omega
    simp only [h1, h2, ↓reduceIte]
  obtain ⟨h8, h16, h48, hf⟩ := openPSat_ctx
  have hc : Spec.Gcm.powerCount sealPSat.mem 0x1000 .narrow = 8 := by
    rw [powerCount_congr (m₁ := openPSat.mem) (fun a ha => ?_)]
    · exact hf 8 rfl
    · obtain ⟨i, hi, rfl⟩ : ∃ i < 392, a = 0x1000 + BitVec.ofNat 64 i :=
        ⟨(a - 0x1000).toNat, ha, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
      exact (e i hi).symm
  have p8 := preparedPowers8Repr_iff.mp (h8 (by have := hf 8 rfl; omega))
  have p8' : Spec.Gcm.PreparedPowers8Repr sealPSat.mem 0x1000 := by
    refine preparedPowers8Repr_iff.mpr ?_
    rw [AesGcm.ctxH_congr (m₁ := openPSat.mem) fun i hi => e i (by omega)]
    refine AesGcm.powers8Repr_congr (fun i hi => ?_) p8
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e (256 + i) (by omega)
  refine ⟨fun _ => p8',
    fun h => absurd h (by rw [hc]; decide), fun h => absurd h (by rw [hc]; decide), fun n hn => ?_⟩
  obtain rfl : 8 = n := Option.some.inj hn
  exact hc

theorem sealPSat_pre :
    (sealO.contract abi
      (fun ctx rounds nonce nl aad al _src dst len tag =>
        Spec.Gcm.sealPreparedPre abi.ptrBits .narrow ctx rounds nonce nl aad al dst len tag)
      (Spec.Gcm.sealContiguousPost abi.ptrBits) true (2640 + 32)
      (some fun ctx rounds nonce nl aad al _src dst len tag =>
        Spec.Gcm.sealPreparedLeak abi.ptrBits .narrow ctx rounds nonce nl aad al dst len tag)).pre sealPSat := by
  sig_pre [Sig.bufs.eq_7, Sig.lists.eq_7, Sig.descs.eq_7, Sig.alignedBufs.eq_7, sealRest,
    Spec.Gcm.sealContiguousSig, Spec.Gcm.sealPreparedPre, abi, argRegs, List.cons_append, List.nil_append,
    stackArg, stackArgAddr, Mem.readW, Mem.read, sealPSat]
  all_goals
    repeat' apply And.intro
    all_goals first
      | exact sealPSat_ctx
      | exact sealPSat_ctx.1
      | exact sealPSat_ctx.2.1
      | exact sealPSat_ctx.2.2.1
      | exact sealPSat_ctx.2.2.2
      | exact Region.disjoint_of_sep (by decide)
      | decide

open VG.Proof.AesGcm.AArch64 in
/-- `vg_aes_gcm_seal_contiguous_prepared`, as emitted, cleanup included. -/
theorem sealContiguousPrepared_scrubbed (g : GcmVariant) :
    VerifiedScrubbed AArch64.target
      (Impl.AesGcm.AArch64.Prepare.sealContiguousPrepared g.calls GhashWithImpl.aes.fn)
      (Spec.Gcm.sealContiguousPreparedContract AArch64.abi (2640 + 32) .narrow) 0 := by
  have f := Contiguous.backendFacts g.impl GhashWithImpl.aes
  obtain ⟨hic, hd⟩ := select_facts f
  exact scrubbed_prepared (rest := sealRest) (ret := none) (bytes := 32) (preM := sealPreM)
    (leakI := none)
    (leakO := some fun ctx rounds nonce nl aad al _src dst len tag =>
      Spec.Gcm.sealPreparedLeak abi.ptrBits .narrow ctx rounds nonce nl aad al dst len tag)
    (Contiguous.public_verified f) (by decide) (by decide) (by decide) (by decide) hic hd (by decide)
    (by decide) pw_first sealPreM_imp (hextra_of (by decide) (by decide) (by decide) seal_hM) seal_hpre
    seal_hpost seal_hpostOut (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) ⟨_, sealPSat_pre⟩

end VG.Proof.AesGcm.AArch64.PreparedPw
