module

import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Impl.Gcm.X86_64.PrepareFn
public import VerifiedGarbage.Spec.Gcm.Prepared
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Gcm.X86_64.PrepareCT
public import VerifiedGarbage.Proof.Gcm.X86_64.PrepareZ
public import VerifiedGarbage.Proof.Framework.X86_64.Lane0
public import VerifiedGarbage.Proof.Gcm.Poly
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Gcm.PreparedPowers

/-!
# Preparing AES-GCM's key context on x86-64, without secret residue

Each implementation of `vg_aes_gcm_prepare` and `vg_aes_gcm_wipe_prepared`,
followed by the clearing of every register it may write
(`Impl.Gcm.X86_64.Fn`): none has stack. Their postconditions read the memory
on return only within the context (`prepareOut`, `wipePreparedOut`).
-/

@[expose] public section

namespace VG.Proof.Gcm.X86_64.PrepareScrub

open VG.X86_64 VG.X86_64.Scrub

/-! ## Locality -/

section

variable {m₁ m₂ : Mem} {p : Addr} {L : Nat}

theorem agree_le (h : ∀ a, Region.Contains ⟨p, L⟩ a 1 → m₁ a = m₂ a) {n : Nat} (hn : n ≤ L) :
    ∀ i < n, m₂ (p + BitVec.ofNat 64 i) = m₁ (p + BitVec.ofNat 64 i) := by
  intro i hi
  refine (h _ ?_).symm
  by_cases hw : i < 2 ^ 64
  · exact VG.Offset.contains_base _ (by omega_using [hn, hi]) hw
  · simp only [Region.Contains]
    have := (p + BitVec.ofNat 64 i - p).isLt
    omega_using [hn, hi, hw]

theorem bytesAt_of (h : ∀ a, Region.Contains ⟨p, L⟩ a 1 → m₁ a = m₂ a) {d n : Nat} (hn : d + n ≤ L) :
    Spec.Aes.bytesAt m₂ (p + BitVec.ofNat 64 d) n = Spec.Aes.bytesAt m₁ (p + BitVec.ofNat 64 d) n := by
  simp only [Spec.Aes.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  rw [VG.Offset.add_add]
  exact agree_le h hn _ (by omega_using [this])

theorem readW_of (h : ∀ a, Region.Contains ⟨p, L⟩ a 1 → m₁ a = m₂ a) {d w : Nat} (hn : d + w / 8 ≤ L) :
    m₂.readW (p + BitVec.ofNat 64 d) w = m₁.readW (p + BitVec.ofNat 64 d) w :=
  Mem.readW_congr fun i hi => by
    rw [VG.Offset.add_add]
    exact agree_le h hn _ (by omega_using [hi])

theorem ctxH_of (h : ∀ a, Region.Contains ⟨p, L⟩ a 1 → m₁ a = m₂ a) (hn : 256 ≤ L) :
    Spec.Gcm.ctxH m₂ p = Spec.Gcm.ctxH m₁ p := by
  simp only [Spec.Gcm.ctxH, Spec.Gcm.blockAt]
  rw [show (240 : BitVec 64) = BitVec.ofNat 64 240 from rfl, bytesAt_of h (by omega_using [hn])]

theorem powerCount_of (h : ∀ a, Region.Contains ⟨p, L⟩ a 1 → m₁ a = m₂ a) (hn : 1032 ≤ L) :
    Spec.Gcm.powerCount m₂ p = Spec.Gcm.powerCount m₁ p := by
  simp only [powerCount_wide]
  rw [show (1024 : BitVec 64) = BitVec.ofNat 64 1024 from rfl, readW_of h (by omega_using [hn])]

theorem preparedRepr_of (h : ∀ a, Region.Contains ⟨p, L⟩ a 1 → m₁ a = m₂ a) (hn : 1032 ≤ L)
    (hr : Spec.Gcm.PreparedRepr m₁ p) : Spec.Gcm.PreparedRepr m₂ p := by
  obtain ⟨h8, h16, h48, -⟩ := hr
  simp only [Spec.Gcm.PreparedRepr, powerCount_of h hn]
  refine ⟨fun hc k hk => ?_, fun hc k hk => ?_, fun hc k hk => ?_, wide_unfixed⟩
  · rw [readW_of h (by omega_using [hn, hk]), readW_of h (by omega_using [hn, hk]), ctxH_of h (by omega_using [hn])]
    exact h8 hc k hk
  · rw [readW_of h (by omega_using [hn, hk]), readW_of h (by omega_using [hn, hk]), ctxH_of h (by omega_using [hn])]
    exact h16 hc k hk
  · rw [readW_of h (by omega_using [hn, hk]), readW_of h (by omega_using [hn, hk]), ctxH_of h (by omega_using [hn])]
    exact h48 hc k hk

end

/-! ## The postcondition -/

theorem prepareOut (stack : Nat) :
    PostOut (Spec.Gcm.prepareContract X86_64.abi stack) (Spec.Gcm.prepareSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [ctx], _ =>
      simp only [Spec.Gcm.prepareSig, wide_words, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq] at hb
      change Spec.Gcm.preparePost 64 .wide ctx m m₁ r at h
      change Spec.Gcm.preparePost 64 .wide ctx m m₂ r
      obtain ⟨h1, h2, h3, h3', h4⟩ := h
      rw [wide_countAt] at h4
      have hp := powerCount_of hb (by decide)
      have hl : Spec.Gcm.wipePreparedLen m₂ ctx = Spec.Gcm.wipePreparedLen m₁ ctx := by
        simp only [wipePreparedLen_wide, hp]
      have hle : Spec.Gcm.wipePreparedLen m₁ ctx ≤ 1024 := by
        rw [wipePreparedLen_wide]; split
        · decide
        · split
          · decide
          · split <;> decide
      unfold Spec.Gcm.preparePost
      rw [hl, hp, wide_countAt]
      refine ⟨?_, preparedRepr_of hb (by decide) h2, h3, h3', ?_⟩
      · have := bytesAt_of hb (d := 0) (n := 256) (by decide)
        simp only [BitVec.add_zero] at this
        rw [this]
        exact h1
      · rw [bytesAt_of hb (by simp only [Elem.size]; omega_using [hle])]
        exact h4

theorem wipePreparedOut (stack : Nat) :
    PostOut (Spec.Gcm.wipePreparedContract X86_64.abi stack) (Spec.Gcm.wipePreparedSig.retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [ctx], _ =>
      simp only [Spec.Gcm.wipePreparedSig, wide_words, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq] at hb
      change Spec.Gcm.wipePreparedPost 64 .wide ctx m m₁ r at h
      change Spec.Gcm.wipePreparedPost 64 .wide ctx m m₂ r
      obtain ⟨h1, h2⟩ := h
      simp only [Spec.Gcm.wipePreparedPost, wide_words] at h2 ⊢
      have hl : Spec.Gcm.wipePreparedLen m ctx ≤ 1032 := by
        rw [wipePreparedLen_wide]; split
        · decide
        · split
          · decide
          · split <;> decide
      refine ⟨?_, ?_⟩
      · have := bytesAt_of hb (d := 0) (n := Spec.Gcm.wipePreparedLen m ctx) (by simp only [Elem.size]; omega_using [hl])
        simp only [BitVec.add_zero] at this
        rw [this]
        exact h1
      · rw [bytesAt_of hb (by simp only [Elem.size]; omega_using [hl])]
        exact h2

/-! ## The registrations -/

/-- `vg_aes_gcm_prepare_vpclmul_avx512` as emitted (`Impl.Gcm.X86_64.Fn.prepareZ`) meets its contract in
constant time and returns without secret residue. -/
theorem z_scrubbed :
    VerifiedScrubbed target Impl.Gcm.X86_64.Fn.prepareZ (Spec.Gcm.prepareApi.contract X86_64.abi 0) 0 :=
  verifiedScrubbedAll (api := Spec.Gcm.prepareApi) { code := Impl.Gcm.X86_64.Flag.prepareFlagged 48 Impl.Gcm.X86_64.PrepareZ.prepare, verified := Proof.Gcm.X86_64.PrepareZ.prepareFlagged_verified } .avx
    (prepareOut _)

/-- `vg_aes_gcm_prepare_vpclmul_avx512` as emitted writes `rsp` only in its frames and calls. -/
theorem z_spSafeFn : Impl.Gcm.X86_64.Fn.prepareZ.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  scrubKs_spSafe (by lit_decide)

/-- `vg_aes_gcm_prepare` as emitted (`Impl.Gcm.X86_64.Fn.prepareAbsent`) meets its contract in
constant time and returns without secret residue. -/
theorem absent_scrubbed :
    VerifiedScrubbed target Impl.Gcm.X86_64.Fn.prepareAbsent (Spec.Gcm.prepareApi.contract X86_64.abi 0) 0 :=
  verifiedScrubbedAll (api := Spec.Gcm.prepareApi) { code := Impl.Gcm.X86_64.Flag.prepareAbsent, verified := Proof.Gcm.X86_64.Prepare.absent_verified } .sse
    (prepareOut _)

/-- `vg_aes_gcm_prepare` as emitted writes `rsp` only in its frames and calls. -/
theorem absent_spSafeFn : Impl.Gcm.X86_64.Fn.prepareAbsent.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  scrubKs_spSafe (by lit_decide)

/-- `vg_aes_gcm_wipe_prepared` as emitted, with AVX if `avx`
(`Impl.Gcm.X86_64.Fn.wipe`), meets its contract in constant time and returns
without secret residue. -/
theorem wipe_scrubbed (avx : Bool) :
    VerifiedScrubbed target (Impl.Gcm.X86_64.Fn.wipe avx) (Spec.Gcm.wipePreparedApi.contract X86_64.abi 0) 0 :=
  verifiedScrubbedAll (api := Spec.Gcm.wipePreparedApi)
    { code := Impl.Gcm.X86_64.Flag.wipe avx, verified := Proof.Gcm.X86_64.Prepare.wipe_verified avx
      spSafe := by cases avx <;> lit_decide } _ (wipePreparedOut _)
    (hs := by cases avx <;> lit_decide)

/-- `vg_aes_gcm_wipe_prepared` as emitted writes `rsp` only in its frames and calls, with AVX if `avx`. -/
theorem wipe_spSafeFn (avx : Bool) : (Impl.Gcm.X86_64.Fn.wipe avx).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  scrubKs_spSafe (by cases avx <;> lit_decide)

end VG.Proof.Gcm.X86_64.PrepareScrub
