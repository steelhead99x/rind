module

public import VerifiedGarbage.Impl.AesGcm.AArch64
public import VerifiedGarbage.Proof.Aes.AArch64.Variant
public import VerifiedGarbage.Proof.Gcm.AArch64.Ghash
public import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubSide
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Gcm.Stream
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Aes.AArch64.CodeLit
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd

/-!
# AES-GCM on AArch64: the functions called

Untrusted: everything here is checked by Lean. What the AES-GCM functions
need of the implementations of `vg_ghash`, `vg_aes_expand_key_scratch` and
`vg_aes_ctr32` they call (`GhashImpl`, `KeyImpl`, and the existing
`Ctr32Impl`), and each call from its callee's contract (with `WP.call`), with
the regions it is given: what it needs (`GhCall`, `CtrCall`, `KeyCall`) and
what it leaves (`GhPost`, `CtrPost`, `KeyPost`); and that it is constant time
(`gh_rel`, `ctr_rel`, `key_rel`). A call (`bl`) stores nothing in memory.
-/

@[expose] public section

namespace VG.Proof.AesGcm.AArch64

open VG VG.AArch64 VG.Impl.AesGcm.AArch64
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt blocksAt ghashFrom ctr32 aesWith)
open VG.Proof.Aes.AArch64 (Ctr32Impl)

/-- An implementation of `vg_ghash_prepared` on AArch64, which reads the
powers of `H` from a prepared context. -/
structure GhashPreparedImpl where
  fn : Fn
  noFrames : fn.code.noFrames = true
  ok : ∀ s, Proof.Gcm.ghashPreparedAArch64.pre s →
    ∃ t s', Exec isa fn.code s t s' ∧ abiPreserved s s' ∧ Proof.Gcm.ghashPreparedAArch64.post s s'
  ct : ConstantTime isa Proof.Gcm.ghashPreparedAArch64.pre Proof.Gcm.ghashPreparedAArch64.pub fn.code
  keepsV : fn.code.allInstrs keepsV = true

/-- An implementation of `vg_ghash_with_powers` on AArch64. -/
structure GhashWithImpl where
  fn : Fn
  noFrames : fn.code.noFrames = true
  ok : ∀ s, Proof.Gcm.ghashWithAArch64.pre s →
    ∃ t s', Exec isa fn.code s t s' ∧ abiPreserved s s' ∧ Proof.Gcm.ghashWithAArch64.post s s'
  ct : ConstantTime isa Proof.Gcm.ghashWithAArch64.pre Proof.Gcm.ghashWithAArch64.pub fn.code
  keepsV : fn.code.allInstrs keepsV = true
  /-- Its code writes no high half of v8–v15 and not PSTATE.DIT, and calls
  nothing indirectly: what the cleanup of a function of AES-GCM, which clears
  every other register the calling convention does not preserve
  (`Impl.AesGcm.AArch64.Fn.own`), needs of it. -/
  side : AArch64.Scrub.calleeSide fn.code ⟨Impl.Scrub.AArch64.allGprs, Impl.Scrub.AArch64.allVecs, []⟩ = true

/-- An implementation of `vg_ghash` on AArch64. -/
structure GhashImpl where
  fn : Fn
  noFrames : fn.code.noFrames = true
  ok : ∀ s, Proof.Gcm.ghashAArch64.pre s →
    ∃ t s', Exec isa fn.code s t s' ∧ abiPreserved s s' ∧ Proof.Gcm.ghashAArch64.post s s'
  ct : ConstantTime isa Proof.Gcm.ghashAArch64.pre Proof.Gcm.ghashAArch64.pub fn.code
  keepsV : fn.code.allInstrs keepsV = true
  /-- As `GhashWithImpl.side`: its code writes no high half of v8–v15 and not PSTATE.DIT, and calls
  nothing indirectly. -/
  side : AArch64.Scrub.calleeSide fn.code ⟨Impl.Scrub.AArch64.allGprs, Impl.Scrub.AArch64.allVecs, []⟩ = true
  suffix : String
  features : List String
  /-- Whether its CPUs have PMULL, which `seal`'s path for TLS records
  (`Impl/AesGcm/AArch64/Fast.lean`) runs inline. -/
  pmull : Bool := false
  /-- Its `vg_ghash_prepared`, if it has one, which `vg_aes_gcm_seal_prepared`
  calls on the path for TLS records. -/
  prepared : Option GhashPreparedImpl := none
  /-- Its `vg_ghash_with_powers`, if it has one, which the `*_with_powers`
  functions call on the path for TLS records. -/
  withPowers : Option GhashWithImpl := none

/-- An implementation of `vg_aes_expand_key_scratch` on AArch64. -/
structure KeyImpl where
  fn : Fn
  noFrames : fn.code.noFrames = true
  ok : ∀ s, Proof.Aes.expandKeyAArch64.pre s →
    ∃ t s', Exec isa fn.code s t s' ∧ abiPreserved s s' ∧ Proof.Aes.expandKeyAArch64.post s s'
  ct : ConstantTime isa Proof.Aes.expandKeyAArch64.pre Proof.Aes.expandKeyAArch64.pub fn.code
  keepsV : fn.code.allInstrs keepsV = true
  /-- The registers its code writes, of those the calling convention does not
  preserve, which the cleanup of a function that calls it clears (`side`). -/
  clear : Impl.Scrub.AArch64.Clear
  side : AArch64.Scrub.calleeSide fn.code clear = true

namespace KeyImpl

/-- `vg_aes_expand_key_scratch_aes`. -/
def aese : KeyImpl where
  fn := ⟨"vg_aes_expand_key_scratch_aes", Impl.Aes.AArch64.Aese.expandKey⟩
  noFrames := by lit_decide
  ok := Proof.Aes.AArch64.Aese.Key.expandKey_correct
  ct := Proof.Aes.AArch64.Aese.Key.expandKey_ct
  keepsV := by lit_decide
  clear := Impl.Aes.AArch64.ExpandKey.aese.clear
  side := by lit_decide

end KeyImpl

/-! ## Memory -/

theorem bytesAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, (⟨p, n⟩ : Region).Disjoint r) (hn : n ≤ 2 ^ 64) :
    bytesAt m' p n = bytesAt m p n := Proof.Cmac.bytesAt_frame hf hd hn

theorem blockAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr}
    (hd : ∀ r ∈ rs, (⟨p, 16⟩ : Region).Disjoint r) : blockAt m' p = blockAt m p := by
  rw [blockAt, blockAt, bytesAt_frame hf hd (by decide)]

theorem blocksAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, (⟨p, 16 * n⟩ : Region).Disjoint r) (hn : 16 * n ≤ 2 ^ 64) :
    blocksAt m' p n = blocksAt m p n := by
  rw [Proof.Gcm.blocksAt_eq, Proof.Gcm.blocksAt_eq, bytesAt_frame hf hd hn]

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem toNat_rounds {R : Nat} (hR : R = 10 ∨ R = 12 ∨ R = 14) : (BitVec.ofNat 64 R).toNat = R :=
  toNat_ofNat_lt (by omega_using [hR])

theorem callEntry_x0 (s : State) : s.callEntry.gpr .x0 = s.gpr .x0 := s.callEntry_gpr (by decide)
theorem callEntry_x1 (s : State) : s.callEntry.gpr .x1 = s.gpr .x1 := s.callEntry_gpr (by decide)
theorem callEntry_x2 (s : State) : s.callEntry.gpr .x2 = s.gpr .x2 := s.callEntry_gpr (by decide)
theorem callEntry_x3 (s : State) : s.callEntry.gpr .x3 = s.gpr .x3 := s.callEntry_gpr (by decide)
theorem callEntry_x4 (s : State) : s.callEntry.gpr .x4 = s.gpr .x4 := s.callEntry_gpr (by decide)
theorem callEntry_x5 (s : State) : s.callEntry.gpr .x5 = s.gpr .x5 := s.callEntry_gpr (by decide)

/-! ## `vg_ghash` -/

/-- What a call of `vg_ghash` needs: the hash subkey at `H`, the accumulator
at `Y`, `n` blocks at `D` and working space at `S`. -/
structure GhCall (s : State) (H Y D S : Addr) (n : Nat) : Prop where
  x0 : s.gpr .x0 = H
  x1 : s.gpr .x1 = Y
  x2 : s.gpr .x2 = D
  x3 : s.gpr .x3 = BitVec.ofNat 64 n
  x4 : s.gpr .x4 = S
  n_lt : 16 * n < 2 ^ 64
  hy : (⟨H, 16⟩ : Region).Disjoint ⟨Y, 16⟩
  hs : (⟨H, 16⟩ : Region).Disjoint ⟨S, 256⟩
  yd : (⟨Y, 16⟩ : Region).Disjoint ⟨D, 16 * n⟩
  ys : (⟨Y, 16⟩ : Region).Disjoint ⟨S, 256⟩
  ds : (⟨D, 16 * n⟩ : Region).Disjoint ⟨S, 256⟩
  reads : Covers ([⟨H, 16⟩, ⟨D, 16 * n⟩] ++ [⟨Y, 16⟩, ⟨S, 256⟩]) (s.rd ++ s.wr)
  writes : Covers [⟨Y, 16⟩, ⟨S, 256⟩] s.wr

/-- What a call of `vg_ghash` leaves, and of a GHASH that also writes the
regions `ex`. -/
structure GhPost (s : State) (H Y D S : Addr) (n : Nat) (s' : State) (ex : List Region := []) : Prop where
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  saved : ∀ r ∈ preserved, r ≠ .x30 → s'.gpr r = s.gpr r
  frame : Frame (⟨Y, 16⟩ :: ⟨S, 256⟩ :: ex) s.mem s'.mem
  out : blockAt s'.mem Y = ghashFrom (blockAt s.mem H) (blockAt s.mem Y) (blocksAt s.mem D n)

theorem GhCall.pre {s : State} {H Y D S : Addr} {n : Nat} (h : GhCall s H Y D S n) :
    Proof.Gcm.ghashAArch64.pre (s.callEntry.withRegions [⟨H, 16⟩, ⟨D, 16 * n⟩] [⟨Y, 16⟩, ⟨S, 256⟩]) := by
  have hn := toNat_ofNat_lt (show n < 2 ^ 64 by have := h.n_lt; omega_using [this])
  simp only [Proof.Gcm.ghashAArch64, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    callEntry_x0, callEntry_x1, callEntry_x2, callEntry_x3, callEntry_x4, h.x0, h.x1, h.x2, h.x3, h.x4, hn]
  exact ⟨trivial, trivial, h.hy, h.hs, h.yd, h.ys, h.ds⟩

theorem gh_call (g : GhashImpl) {s : State} {H Y D S : Addr} {n : Nat} (h : GhCall s H Y D S n) :
    WP isa (.call g.fn.name g.fn.code) s (GhPost s H Y D S n) := by
  have hn := toNat_ofNat_lt (show n < 2 ^ 64 by have := h.n_lt; omega_using [this])
  refine WP.call (k := Proof.Gcm.ghashAArch64) g.ok (rd := [⟨H, 16⟩, ⟨D, 16 * n⟩])
    (wr := [⟨Y, 16⟩, ⟨S, 256⟩]) h.pre h.reads h.writes ?_ g.noFrames
  intro s' hrd hwr hsp hf hsaved _ hpost
  refine ⟨hrd, hwr, hsp, hsaved, hf, ?_⟩
  simp only [Proof.Gcm.ghashAArch64, State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem,
    callEntry_x0, callEntry_x1, callEntry_x2, callEntry_x3, h.x0, h.x1, h.x2, h.x3, hn] at hpost
  exact hpost

theorem gh_rel (g : GhashImpl) {P : State → State → Prop}
    (h : ∀ s₁ s₂, P s₁ s₂ → ∃ H Y D S : Addr, ∃ n : Nat,
      GhCall s₁ H Y D S n ∧ GhCall s₂ H Y D S n ∧ s₁.sp = s₂.sp) :
    RelCT isa P (.call g.fn.name g.fn.code) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨H, Y, D, S, n, h₁, h₂, hsp⟩ := h s₁ s₂ hp
  refine RelCT.call (P := fun a b => a = s₁ ∧ b = s₂) g.ok g.ct [⟨H, 16⟩, ⟨D, 16 * n⟩] [⟨Y, 16⟩, ⟨S, 256⟩]
    (fun a b hab => ?_) _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂
  obtain ⟨rfl, rfl⟩ := hab
  refine ⟨h₁.pre, h₂.pre, ?_, h₁.reads, h₁.writes, h₂.reads, h₂.writes⟩
  simp only [Proof.Gcm.ghashAArch64, State.withRegions_gpr, State.withRegions_sp, State.callEntry_sp,
    callEntry_x0, callEntry_x1, callEntry_x2, callEntry_x3, callEntry_x4,
    h₁.x0, h₁.x1, h₁.x2, h₁.x3, h₁.x4, h₂.x0, h₂.x1, h₂.x2, h₂.x3, h₂.x4, hsp]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

/-! ## `vg_aes_ctr32` -/

/-- What a call of `vg_aes_ctr32` needs: the key schedule at `K` for `R`
rounds, the counter block at `C`, `n` blocks at `D` and `N` bytes of working
space at `S` (`ctr32AArch64`'s 2048 unless an implementation needs less,
`Ctr32Impl.scratch`). -/
structure CtrCall (s : State) (K C D S : Addr) (R n : Nat) (N : Nat := 2048) : Prop where
  x0 : s.gpr .x0 = K
  x1 : s.gpr .x1 = BitVec.ofNat 64 R
  x2 : s.gpr .x2 = C
  x3 : s.gpr .x3 = D
  x4 : s.gpr .x4 = BitVec.ofNat 64 n
  x5 : s.gpr .x5 = S
  rounds : R = 10 ∨ R = 12 ∨ R = 14
  wrap : D.toNat + 16 * n ≤ 2 ^ 64
  n_lt : n < 2 ^ 64
  kc : (⟨K, 240⟩ : Region).Disjoint ⟨C, 16⟩
  kd : (⟨K, 240⟩ : Region).Disjoint ⟨D, 16 * n⟩
  ks : (⟨K, 240⟩ : Region).Disjoint ⟨S, N⟩
  cd : (⟨C, 16⟩ : Region).Disjoint ⟨D, 16 * n⟩
  cs : (⟨C, 16⟩ : Region).Disjoint ⟨S, N⟩
  ds : (⟨D, 16 * n⟩ : Region).Disjoint ⟨S, N⟩
  reads : Covers ([⟨K, 240⟩] ++ [⟨C, 16⟩, ⟨D, 16 * n⟩, ⟨S, N⟩]) (s.rd ++ s.wr)
  writes : Covers [⟨C, 16⟩, ⟨D, 16 * n⟩, ⟨S, N⟩] s.wr

/-- What a call of `vg_aes_ctr32` leaves. -/
structure CtrPost (s : State) (K C D S : Addr) (R n : Nat) (s' : State) (N : Nat := 2048) : Prop where
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  saved : ∀ r ∈ preserved, r ≠ .x30 → s'.gpr r = s.gpr r
  frame : Frame [⟨C, 16⟩, ⟨D, 16 * n⟩, ⟨S, N⟩] s.mem s'.mem
  out : blocksAt s'.mem D n = ctr32 (aesWith R (bytesAt s.mem K (16 * (R + 1)))) (blockAt s.mem C)
    (blocksAt s.mem D n)
  ctr : blockAt s'.mem C = Nat.repeat Spec.Gcm.inc32 n (blockAt s.mem C)

theorem CtrCall.pre {s : State} {K C D S : Addr} {R n N : Nat} (h : CtrCall s K C D S R n N) :
    (Proof.Aes.ctr32AArch64With N).pre
      (s.callEntry.withRegions [⟨K, 240⟩] [⟨C, 16⟩, ⟨D, 16 * n⟩, ⟨S, N⟩]) := by
  have hR := toNat_rounds h.rounds
  have hn := toNat_ofNat_lt h.n_lt
  simp only [Proof.Aes.ctr32AArch64With, State.withRegions_gpr, State.withRegions_rd,
    State.withRegions_wr, callEntry_x0, callEntry_x1, callEntry_x2, callEntry_x3, callEntry_x4,
    callEntry_x5, h.x0, h.x1, h.x2, h.x3, h.x4, h.x5, hR, hn]
  exact ⟨trivial, trivial, h.kc, h.kd, h.ks, h.cd, h.cs, h.ds, h.wrap, h.rounds⟩

/-- What permits the accesses of a list of regions ending with `⟨S, N⟩`
permits them with a prefix of it, `⟨S, M⟩`. -/
theorem covers_last {xs T : List Region} {S : Addr} {M N : Nat} (h : Covers (xs ++ [⟨S, N⟩]) T)
    (hle : M ≤ N) : Covers (xs ++ [⟨S, M⟩]) T := by
  intro a n ⟨r, hr, hc⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact h a n ⟨r, List.mem_append_left _ hr, hc⟩
  · rw [List.mem_singleton] at hr; subst hr
    refine h a n ⟨⟨S, N⟩, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
    simp only [Region.Contains] at hc ⊢; omega

/-- `CtrCall` with less working space, a prefix of it. -/
theorem CtrCall.shrink {s : State} {K C D S : Addr} {R n M N : Nat} (h : CtrCall s K C D S R n N)
    (hle : M ≤ N) : CtrCall s K C D S R n M :=
  { h with
    ks := h.ks.sub_right (Region.sub_prefix hle)
    cs := h.cs.sub_right (Region.sub_prefix hle)
    ds := h.ds.sub_right (Region.sub_prefix hle)
    reads := covers_last (xs := [⟨K, 240⟩, ⟨C, 16⟩, ⟨D, 16 * n⟩]) h.reads hle
    writes := covers_last (xs := [⟨C, 16⟩, ⟨D, 16 * n⟩]) h.writes hle }

/-- A call of `v`, with the working space it needs (`Ctr32Impl.scratch`). -/
theorem ctr_callW (v : Ctr32Impl) {s : State} {K C D S : Addr} {R n : Nat}
    (h : CtrCall s K C D S R n v.scratch) :
    WP isa (.call v.callee.name v.callee.code) s fun s' => CtrPost s K C D S R n s' v.scratch := by
  have hR := toNat_rounds h.rounds
  have hn := toNat_ofNat_lt h.n_lt
  refine WP.call (k := Proof.Aes.ctr32AArch64With v.scratch) v.okW (rd := [⟨K, 240⟩])
    (wr := [⟨C, 16⟩, ⟨D, 16 * n⟩, ⟨S, v.scratch⟩]) h.pre h.reads h.writes ?_ v.noFrames
  intro s' hrd hwr hsp hf hsaved _ hpost
  obtain ⟨hdata, hctr⟩ := hpost
  simp only [State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem,
    callEntry_x0, callEntry_x1, callEntry_x2, callEntry_x3, callEntry_x4, h.x0, h.x1, h.x2, h.x3, h.x4,
    hR, hn] at hdata hctr
  exact ⟨hrd, hwr, hsp, hsaved, hf, hdata, hctr⟩

/-- A call of `v` with `N` bytes of working space, at least what it needs. -/
theorem ctr_callLe (v : Ctr32Impl) {s : State} {K C D S : Addr} {R n N : Nat} (hle : v.scratch ≤ N)
    (h : CtrCall s K C D S R n N) :
    WP isa (.call v.callee.name v.callee.code) s fun s' => CtrPost s K C D S R n s' N := by
  refine WP.mono (ctr_callW v (h.shrink hle)) fun _ q => ⟨q.rd, q.wr, q.sp, q.saved, ?_, q.out, q.ctr⟩
  refine q.frame.sub fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_self, fun _ h => h⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun _ h => h⟩
  · exact ⟨⟨S, N⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), Region.sub_prefix hle⟩

theorem ctr_call (v : Ctr32Impl) {s : State} {K C D S : Addr} {R n : Nat} (h : CtrCall s K C D S R n) :
    WP isa (.call v.callee.name v.callee.code) s (CtrPost s K C D S R n) := by
  have hR := toNat_rounds h.rounds
  have hn := toNat_ofNat_lt h.n_lt
  refine WP.call (k := Proof.Aes.ctr32AArch64) v.ok (rd := [⟨K, 240⟩])
    (wr := [⟨C, 16⟩, ⟨D, 16 * n⟩, ⟨S, 2048⟩]) h.pre h.reads h.writes ?_ v.noFrames
  intro s' hrd hwr hsp hf hsaved _ hpost
  obtain ⟨hdata, hctr⟩ := hpost
  simp only [State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem,
    callEntry_x0, callEntry_x1, callEntry_x2, callEntry_x3, callEntry_x4, h.x0, h.x1, h.x2, h.x3, h.x4,
    hR, hn] at hdata hctr
  exact ⟨hrd, hwr, hsp, hsaved, hf, hdata, hctr⟩

/-- `ctr_rel` with the working space `v` needs. -/
theorem ctr_relW (v : Ctr32Impl) {P : State → State → Prop}
    (h : ∀ s₁ s₂, P s₁ s₂ → ∃ K C D S : Addr, ∃ R n : Nat,
      CtrCall s₁ K C D S R n v.scratch ∧ CtrCall s₂ K C D S R n v.scratch ∧ s₁.sp = s₂.sp) :
    RelCT isa P (.call v.callee.name v.callee.code) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨K, C, D, S, R, n, h₁, h₂, hsp⟩ := h s₁ s₂ hp
  refine RelCT.call (P := fun a b => a = s₁ ∧ b = s₂) v.okW v.ctW [⟨K, 240⟩]
    [⟨C, 16⟩, ⟨D, 16 * n⟩, ⟨S, v.scratch⟩] (fun a b hab => ?_) _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂
  obtain ⟨rfl, rfl⟩ := hab
  refine ⟨h₁.pre, h₂.pre, ?_, h₁.reads, h₁.writes, h₂.reads, h₂.writes⟩
  simp only [Proof.Aes.ctr32AArch64With, Proof.Aes.ctr32AArch64, State.withRegions_gpr, State.withRegions_sp,
    State.callEntry_sp, callEntry_x0, callEntry_x1, callEntry_x2, callEntry_x3, callEntry_x4, callEntry_x5,
    h₁.x0, h₁.x1, h₁.x2, h₁.x3, h₁.x4, h₁.x5, h₂.x0, h₂.x1, h₂.x2, h₂.x3, h₂.x4, h₂.x5, hsp]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- `ctr_relW` with `N` bytes of working space, at least what `v` needs. -/
theorem ctr_relLe (v : Ctr32Impl) {N : Nat} (hle : v.scratch ≤ N) {P : State → State → Prop}
    (h : ∀ s₁ s₂, P s₁ s₂ → ∃ K C D S : Addr, ∃ R n : Nat,
      CtrCall s₁ K C D S R n N ∧ CtrCall s₂ K C D S R n N ∧ s₁.sp = s₂.sp) :
    RelCT isa P (.call v.callee.name v.callee.code) fun _ _ => True :=
  ctr_relW v fun s₁ s₂ hp => by
    obtain ⟨K, C, D, S, R, n, h₁, h₂, hsp⟩ := h s₁ s₂ hp
    exact ⟨K, C, D, S, R, n, h₁.shrink hle, h₂.shrink hle, hsp⟩

theorem ctr_rel (v : Ctr32Impl) {P : State → State → Prop}
    (h : ∀ s₁ s₂, P s₁ s₂ → ∃ K C D S : Addr, ∃ R n : Nat,
      CtrCall s₁ K C D S R n ∧ CtrCall s₂ K C D S R n ∧ s₁.sp = s₂.sp) :
    RelCT isa P (.call v.callee.name v.callee.code) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨K, C, D, S, R, n, h₁, h₂, hsp⟩ := h s₁ s₂ hp
  refine RelCT.call (P := fun a b => a = s₁ ∧ b = s₂) v.ok v.ct [⟨K, 240⟩]
    [⟨C, 16⟩, ⟨D, 16 * n⟩, ⟨S, 2048⟩] (fun a b hab => ?_) _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂
  obtain ⟨rfl, rfl⟩ := hab
  refine ⟨h₁.pre, h₂.pre, ?_, h₁.reads, h₁.writes, h₂.reads, h₂.writes⟩
  simp only [Proof.Aes.ctr32AArch64, State.withRegions_gpr, State.withRegions_sp, State.callEntry_sp,
    callEntry_x0, callEntry_x1, callEntry_x2, callEntry_x3, callEntry_x4, callEntry_x5,
    h₁.x0, h₁.x1, h₁.x2, h₁.x3, h₁.x4, h₁.x5, h₂.x0, h₂.x1, h₂.x2, h₂.x3, h₂.x4, h₂.x5, hsp]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-! ## `vg_aes_ctr32_to` -/

/-- What a call of `vg_aes_ctr32_to` needs: `CtrCall`'s, with the `n`
blocks read at `D` and written at `O`, which overlap no other buffer. -/
structure CtrToCall (s : State) (K C D O S : Addr) (R n : Nat) (N : Nat := 2048) : Prop where
  x0 : s.gpr .x0 = K
  x1 : s.gpr .x1 = BitVec.ofNat 64 R
  x2 : s.gpr .x2 = C
  x3 : s.gpr .x3 = D
  x4 : s.gpr .x4 = BitVec.ofNat 64 n
  x5 : s.gpr .x5 = S
  x6 : s.gpr .x6 = O
  rounds : R = 10 ∨ R = 12 ∨ R = 14
  wrap : D.toNat + 16 * n ≤ 2 ^ 64
  wrapO : O.toNat + 16 * n ≤ 2 ^ 64
  n_lt : n < 2 ^ 64
  kc : (⟨K, 240⟩ : Region).Disjoint ⟨C, 16⟩
  ko : (⟨K, 240⟩ : Region).Disjoint ⟨O, 16 * n⟩
  ks : (⟨K, 240⟩ : Region).Disjoint ⟨S, N⟩
  cd : (⟨C, 16⟩ : Region).Disjoint ⟨D, 16 * n⟩
  co : (⟨C, 16⟩ : Region).Disjoint ⟨O, 16 * n⟩
  cs : (⟨C, 16⟩ : Region).Disjoint ⟨S, N⟩
  dO : O = D ∨ (⟨D, 16 * n⟩ : Region).Disjoint ⟨O, 16 * n⟩
  ds : (⟨D, 16 * n⟩ : Region).Disjoint ⟨S, N⟩
  os : (⟨O, 16 * n⟩ : Region).Disjoint ⟨S, N⟩
  reads : Covers ([⟨K, 240⟩, ⟨D, 16 * n⟩] ++ [⟨C, 16⟩, ⟨O, 16 * n⟩, ⟨S, N⟩]) (s.rd ++ s.wr)
  writes : Covers [⟨C, 16⟩, ⟨O, 16 * n⟩, ⟨S, N⟩] s.wr

/-- What a call of `vg_aes_ctr32_to` leaves. -/
structure CtrToPost (s : State) (K C D O S : Addr) (R n : Nat) (s' : State) (N : Nat := 2048) : Prop where
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  saved : ∀ r ∈ preserved, r ≠ .x30 → s'.gpr r = s.gpr r
  frame : Frame [⟨C, 16⟩, ⟨O, 16 * n⟩, ⟨S, N⟩] s.mem s'.mem
  out : blocksAt s'.mem O n = ctr32 (aesWith R (bytesAt s.mem K (16 * (R + 1)))) (blockAt s.mem C)
    (blocksAt s.mem D n)
  ctr : blockAt s'.mem C = Nat.repeat Spec.Gcm.inc32 n (blockAt s.mem C)

theorem callEntry_x6 (s : State) : s.callEntry.gpr .x6 = s.gpr .x6 := s.callEntry_gpr (by decide)

theorem CtrToCall.pre {s : State} {K C D O S : Addr} {R n N : Nat} (h : CtrToCall s K C D O S R n N) :
    (Proof.Aes.ctr32ToAArch64With N).pre
      (s.callEntry.withRegions [⟨K, 240⟩, ⟨D, 16 * n⟩] [⟨C, 16⟩, ⟨O, 16 * n⟩, ⟨S, N⟩]) := by
  have hR := toNat_rounds h.rounds
  have hn := toNat_ofNat_lt h.n_lt
  simp only [Proof.Aes.ctr32ToAArch64With, State.withRegions_gpr, State.withRegions_rd,
    State.withRegions_wr, callEntry_x0, callEntry_x1, callEntry_x2, callEntry_x3, callEntry_x4,
    callEntry_x5, callEntry_x6, h.x0, h.x1, h.x2, h.x3, h.x4, h.x5, h.x6, hR, hn]
  exact ⟨trivial, trivial, h.kc, h.ko, h.ks, h.cd, h.co, h.cs, h.dO, h.ds, h.os, h.wrap, h.wrapO, h.rounds⟩

/-- `CtrToCall` with less working space, a prefix of it. -/
theorem CtrToCall.shrink {s : State} {K C D O S : Addr} {R n M N : Nat} (h : CtrToCall s K C D O S R n N)
    (hle : M ≤ N) : CtrToCall s K C D O S R n M :=
  { h with
    ks := h.ks.sub_right (Region.sub_prefix hle)
    cs := h.cs.sub_right (Region.sub_prefix hle)
    ds := h.ds.sub_right (Region.sub_prefix hle)
    os := h.os.sub_right (Region.sub_prefix hle)
    reads := covers_last (xs := [⟨K, 240⟩, ⟨D, 16 * n⟩, ⟨C, 16⟩, ⟨O, 16 * n⟩]) h.reads hle
    writes := covers_last (xs := [⟨C, 16⟩, ⟨O, 16 * n⟩]) h.writes hle }

/-- A call of `v.to` with `N` bytes of working space, at least what it needs. -/
theorem ctrTo_callLe (v : Ctr32Impl) {s : State} {K C D O S : Addr} {R n N : Nat} (hle : v.scratch ≤ N)
    (h : CtrToCall s K C D O S R n N) :
    WP isa (.call v.to.name v.to.code) s fun s' => CtrToPost s K C D O S R n s' N := by
  have h' := h.shrink hle
  have hR := toNat_rounds h.rounds
  have hn := toNat_ofNat_lt h.n_lt
  refine WP.call (k := Proof.Aes.ctr32ToAArch64With v.scratch) v.toOkW (rd := [⟨K, 240⟩, ⟨D, 16 * n⟩])
    (wr := [⟨C, 16⟩, ⟨O, 16 * n⟩, ⟨S, v.scratch⟩]) h'.pre h'.reads h'.writes ?_ v.toNoFrames
  intro s' hrd hwr hsp hf hsaved _ hpost
  obtain ⟨hdata, hctr⟩ := hpost
  simp only [State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem,
    callEntry_x0, callEntry_x1, callEntry_x2, callEntry_x3, callEntry_x4, callEntry_x6, h.x0, h.x1, h.x2,
    h.x3, h.x4, h.x6, hR, hn] at hdata hctr
  refine ⟨hrd, hwr, hsp, hsaved, hf.sub fun r hr => ?_, hdata, hctr⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_self, fun _ h => h⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun _ h => h⟩
  · exact ⟨⟨S, N⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), Region.sub_prefix hle⟩

/-- `ctrTo_rel` with `N` bytes of working space, at least what `v` needs. -/
theorem ctrTo_relLe (v : Ctr32Impl) {N : Nat} (hle : v.scratch ≤ N) {P : State → State → Prop}
    (h : ∀ s₁ s₂, P s₁ s₂ → ∃ K C D O S : Addr, ∃ R n : Nat,
      CtrToCall s₁ K C D O S R n N ∧ CtrToCall s₂ K C D O S R n N ∧ s₁.sp = s₂.sp) :
    RelCT isa P (.call v.to.name v.to.code) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨K, C, D, O, S, R, n, h₁, h₂, hsp⟩ := h s₁ s₂ hp
  have h₁ := h₁.shrink hle
  have h₂ := h₂.shrink hle
  refine RelCT.call (P := fun a b => a = s₁ ∧ b = s₂) v.toOkW v.toCtW [⟨K, 240⟩, ⟨D, 16 * n⟩]
    [⟨C, 16⟩, ⟨O, 16 * n⟩, ⟨S, v.scratch⟩] (fun a b hab => ?_) _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂
  obtain ⟨rfl, rfl⟩ := hab
  refine ⟨h₁.pre, h₂.pre, ?_, h₁.reads, h₁.writes, h₂.reads, h₂.writes⟩
  simp only [Proof.Aes.ctr32ToAArch64With, Proof.Aes.ctr32ToAArch64, State.withRegions_gpr, State.withRegions_sp,
    State.callEntry_sp, callEntry_x0, callEntry_x1, callEntry_x2, callEntry_x3, callEntry_x4, callEntry_x5, callEntry_x6,
    h₁.x0, h₁.x1, h₁.x2, h₁.x3, h₁.x4, h₁.x5, h₁.x6, h₂.x0, h₂.x1, h₂.x2, h₂.x3, h₂.x4, h₂.x5, h₂.x6, hsp]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-! ## `vg_aes_expand_key_scratch` -/

/-- What a call of `vg_aes_expand_key_scratch` needs: the `L`-byte key at `K`, the key
schedule at `C` and working space at `S`. -/
structure KeyCall (s : State) (K C S : Addr) (L : Nat) : Prop where
  x0 : s.gpr .x0 = K
  x1 : s.gpr .x1 = BitVec.ofNat 64 L
  x2 : s.gpr .x2 = C
  x3 : s.gpr .x3 = S
  len : L = 16 ∨ L = 24 ∨ L = 32
  kc : (⟨K, L⟩ : Region).Disjoint ⟨C, 240⟩
  ks : (⟨K, L⟩ : Region).Disjoint ⟨S, 512⟩
  cs : (⟨C, 240⟩ : Region).Disjoint ⟨S, 512⟩
  reads : Covers ([⟨K, L⟩] ++ [⟨C, 240⟩, ⟨S, 512⟩]) (s.rd ++ s.wr)
  writes : Covers [⟨C, 240⟩, ⟨S, 512⟩] s.wr

/-- What a call of `vg_aes_expand_key_scratch` leaves. -/
structure KeyPost (s : State) (K C S : Addr) (L : Nat) (s' : State) : Prop where
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  sp : s'.sp = s.sp
  saved : ∀ r ∈ preserved, r ≠ .x30 → s'.gpr r = s.gpr r
  frame : Frame [⟨C, 240⟩, ⟨S, 512⟩] s.mem s'.mem
  out : bytesAt s'.mem C (16 * (Spec.Aes.rounds (L / 4) + 1)) = Spec.Aes.expandKey (bytesAt s.mem K L)

theorem KeyCall.pre {s : State} {K C S : Addr} {L : Nat} (h : KeyCall s K C S L) :
    Proof.Aes.expandKeyAArch64.pre (s.callEntry.withRegions [⟨K, L⟩] [⟨C, 240⟩, ⟨S, 512⟩]) := by
  have hL := toNat_ofNat_lt (show L < 2 ^ 64 by rcases h.len with rfl | rfl | rfl <;> decide)
  simp only [Proof.Aes.expandKeyAArch64, State.withRegions_gpr, State.withRegions_rd,
    State.withRegions_wr, callEntry_x0, callEntry_x1, callEntry_x2, callEntry_x3, h.x0, h.x1, h.x2,
    h.x3, hL]
  exact ⟨trivial, trivial, h.kc, h.ks, h.cs, h.len⟩

theorem key_call (k : KeyImpl) {s : State} {K C S : Addr} {L : Nat} (h : KeyCall s K C S L) :
    WP isa (.call k.fn.name k.fn.code) s (KeyPost s K C S L) := by
  have hL := toNat_ofNat_lt (show L < 2 ^ 64 by rcases h.len with rfl | rfl | rfl <;> decide)
  refine WP.call (k := Proof.Aes.expandKeyAArch64) k.ok (rd := [⟨K, L⟩]) (wr := [⟨C, 240⟩, ⟨S, 512⟩])
    h.pre h.reads h.writes ?_ k.noFrames
  intro s' hrd hwr hsp hf hsaved _ hpost
  simp only [Proof.Aes.expandKeyAArch64, State.withRegions_gpr, State.withRegions_mem, State.callEntry_mem,
    callEntry_x0, callEntry_x1, callEntry_x2, h.x0, h.x1, h.x2, hL] at hpost
  exact ⟨hrd, hwr, hsp, hsaved, hf, hpost⟩

theorem key_rel (k : KeyImpl) {P : State → State → Prop}
    (h : ∀ s₁ s₂, P s₁ s₂ → ∃ K C S : Addr, ∃ L : Nat,
      KeyCall s₁ K C S L ∧ KeyCall s₂ K C S L ∧ s₁.sp = s₂.sp) :
    RelCT isa P (.call k.fn.name k.fn.code) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨K, C, S, L, h₁, h₂, hsp⟩ := h s₁ s₂ hp
  refine RelCT.call (P := fun a b => a = s₁ ∧ b = s₂) k.ok k.ct [⟨K, L⟩] [⟨C, 240⟩, ⟨S, 512⟩]
    (fun a b hab => ?_) _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂
  obtain ⟨rfl, rfl⟩ := hab
  refine ⟨h₁.pre, h₂.pre, ?_, h₁.reads, h₁.writes, h₂.reads, h₂.writes⟩
  simp only [Proof.Aes.expandKeyAArch64, State.withRegions_gpr, State.withRegions_sp, State.callEntry_sp,
    callEntry_x0, callEntry_x1, callEntry_x2, callEntry_x3,
    h₁.x0, h₁.x1, h₁.x2, h₁.x3, h₂.x0, h₂.x1, h₂.x2, h₂.x3, hsp]
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩

/-! ## The implementations, together -/

/-- What an AES-GCM function calls: an implementation of `vg_aes_ctr32`, the
`vg_aes_expand_key_scratch` for the same CPUs, and one of `vg_ghash`. -/
structure GcmImpl where
  ctr : Ctr32Impl
  key : KeyImpl
  gh : GhashImpl
  /-- Whether `seal` and `open` take the records of TLS with the loops that
  interleave counter mode and GHASH eight blocks at a time
  (`Impl/AesGcm/AArch64/Stitch.lean`), which need PMULL (`gh.pmull`) and
  `FEAT_SHA3` (`eor3`). -/
  stitch : Bool := false

namespace GcmImpl

variable (v : GcmImpl)

def callees : Callees :=
  { ctr := ⟨v.ctr.callee.name, v.ctr.callee.code⟩, key := v.key.fn, gh := v.gh.fn
    ctrTo := ⟨v.ctr.to.name, v.ctr.to.code⟩, chunkLeaf := !v.gh.pmull }

/-- What the names of the AES-GCM functions end with: once if both
implementations have the same suffix (`_aes`, for the one feature they
need), then `_sha3` with the interleaved loops (`stitch`). -/
def suffix : String :=
  (if v.gh.suffix = v.ctr.suffix then v.ctr.suffix else v.ctr.suffix ++ v.gh.suffix) ++
    if v.stitch then "_sha3" else ""


end GcmImpl

/-- The implementations of `vg_ghash`, by name, as the variants of `AesGcm`
choose them (`GcmVariant`). `GhashName.impl`, in `GhashImpls.lean`, gives
their `GhashImpl`s, whose proofs import the algebra of `Proof/Gcm/Poly.lean`,
which the variants then need not import. -/
inductive GhashName where
  | scalar
  | aes
  | neon

/-- A variant of `AesGcm` (see `TCB/Emit.lean`): a `GcmImpl` with its
implementation of `vg_ghash` named (`GhashName`), which `GcmVariant.impl`
(`GhashImpls.lean`) resolves. -/
structure GcmVariant where
  ctr : Ctr32Impl
  key : KeyImpl
  gh : GhashName
  /-- `GcmImpl.stitch`. -/
  stitch : Bool := false

end VG.Proof.AesGcm.AArch64
