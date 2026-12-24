module

public import VerifiedGarbage.Impl.AesGcm.X86_64.Blocks
public import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.SpecP
public import VerifiedGarbage.Proof.Aes.X86_64.Variant
public import VerifiedGarbage.Proof.Gcm.X86_64.Contract
public import VerifiedGarbage.Proof.Framework.TaintBatch
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Gcm.Stream
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Impl.AesGcm.X86_64.Blocks
meta import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.SpecP
meta import VerifiedGarbage.Proof.Aes.X86_64.Variant
meta import VerifiedGarbage.Proof.Gcm.X86_64.Contract
meta import VerifiedGarbage.Proof.Framework.TaintBatch
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Gcm.Stream
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Aes.X86_64.AesNi.ExpandKey
meta import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
meta import VerifiedGarbage.Proof.Aes.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Proof.Aes.X86_64.AesNi.ExpandKey

/-!
# AES-GCM on x86-64: the functions called

Untrusted: everything here is checked by Lean. What the AES-GCM functions
need of the implementations of `vg_ghash`, `vg_aes_expand_key_scratch` and
`vg_aes_ctr32` they call (`GhashImpl`, `KeyImpl`, and the existing
`Ctr32Impl`), and each call from its callee's contract (with `WP.call`), with
the regions it is given: what it needs (`GhCall`, `CtrCall`, `KeyCall`) and
what it leaves (`GhPost`, `CtrPost`, `KeyPost`); and that it is constant time
(`gh_rel`, `ctr_rel`, `key_rel`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64

open VG VG.X86_64 VG.Impl.AesGcm.X86_64
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt blocksAt ghashFrom ctr32 aesWith)
open VG.Proof.Aes.X86_64 (Ctr32Impl)

/-- What an implementation of `vg_ghash` that never touches its scratch
buffer gives: its contract without one (`Proof.Gcm.ghashX86_64F`), so that
its callers need not set aside one. -/
structure GhashFree (code : Prog isa) : Type where
  ok : ∀ s, Proof.Gcm.ghashX86_64F.pre s →
    ∃ t s', Exec isa code s t s' ∧ abiPreserved s s' ∧ Proof.Gcm.ghashX86_64F.post s s'
  ct : ConstantTime isa Proof.Gcm.ghashX86_64F.pre Proof.Gcm.ghashX86_64F.pub code

/-- An implementation of `vg_ghash` on x86-64. -/
structure GhashImpl where
  fn : Fn
  depth : fn.code.depth = 0
  /-- It uses no stack, so that its callers can say how much they use. -/
  noStack : fn.code.x86_64Depth = 0 := by lit_decide
  ok : ∀ s, Proof.Gcm.ghashX86_64.pre s →
    ∃ t s', Exec isa fn.code s t s' ∧ abiPreserved s s' ∧ Proof.Gcm.ghashX86_64.post s s'
  ct : ConstantTime isa Proof.Gcm.ghashX86_64.pre Proof.Gcm.ghashX86_64.pub fn.code
  nosp : NoSp fn.code
  mxcsr : fn.code.allInstrs (fun i => !loadsMxcsr i) = true
  spSafe : fn.code.all (fun i => !isa.writesSp i) = true
  /-- The level of its vector instructions. -/
  level : Impl.Scrub.X86_64.VecLevel
  /-- What the cleanup of a function that calls it needs of its code, at
  that level (`X86_64.Scrub.calleeSide`), evaluated here, once. -/
  side : X86_64.Scrub.calleeSide fn.code level.level 0 = true := by lit_decide
  suffix : String
  features : List String
  /-- Its contract without a scratch buffer, if it never touches one. -/
  free : Option (GhashFree fn.code) := none

/-- What an implementation of `vg_aes_expand_key_scratch` that never touches
its scratch buffer gives: the contract of `vg_aes_expand_key`, which has none
(`AesNi.Key.expandKey3X86_64`), so that its callers need not set aside one. -/
structure KeyFree (code : Prog isa) : Type where
  ok : ∀ s, Proof.Aes.X86_64.AesNi.Key.expandKey3X86_64.pre s →
    ∃ t s', Exec isa code s t s' ∧ abiPreserved s s' ∧ Proof.Aes.X86_64.AesNi.Key.expandKey3X86_64.post s s'
  ct : ConstantTime isa Proof.Aes.X86_64.AesNi.Key.expandKey3X86_64.pre
    Proof.Aes.X86_64.AesNi.Key.expandKey3X86_64.pub code

/-- An implementation of `vg_aes_expand_key_scratch` on x86-64. -/
structure KeyImpl where
  fn : Fn
  depth : fn.code.depth = 0
  /-- It uses no stack, so that its callers can say how much they use. -/
  noStack : fn.code.x86_64Depth = 0 := by lit_decide
  ok : ∀ s, Proof.Aes.expandKeyX86_64.pre s →
    ∃ t s', Exec isa fn.code s t s' ∧ abiPreserved s s' ∧ Proof.Aes.expandKeyX86_64.post s s'
  ct : ConstantTime isa Proof.Aes.expandKeyX86_64.pre Proof.Aes.expandKeyX86_64.pub fn.code
  nosp : NoSp fn.code
  mxcsr : fn.code.allInstrs (fun i => !loadsMxcsr i) = true
  spSafe : fn.code.all (fun i => !isa.writesSp i) = true
  /-- The level of its vector instructions. -/
  level : Impl.Scrub.X86_64.VecLevel := .sse
  /-- What the cleanup of a function that calls it needs of its code, at
  that level (`X86_64.Scrub.calleeSide`), evaluated here, once. -/
  side : X86_64.Scrub.calleeSide fn.code level.level 0 = true := by lit_decide
  features : List String

theorem nosp_of {c : Prog isa} (h : ((instrs c).all fun i => !Taint.clobbers i .rsp) = true) : NoSp c :=
  fun i hi => by simpa using List.all_eq_true.mp h i hi

namespace KeyImpl

/-- `vg_aes_expand_key_scratch_aesni`. -/
def aesni : KeyImpl := by
  refine {
    fn := ⟨"vg_aes_expand_key_scratch_aesni", Impl.Aes.X86_64.AesNi.expandKey⟩
    depth := ?_
    ok s hs := Proof.Aes.X86_64.AesNi.Key.expandKey_correct s
      ⟨hs.1, hs.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩
    ct s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp :=
      Proof.Aes.X86_64.AesNi.Key.expandKey_ct s₁ s₂ t₁ t₂ s₁' s₂'
        ⟨h₁.1, h₁.2.1, h₁.2.2.2.2.2.1, h₁.2.2.2.2.2.2.2⟩ ⟨h₂.1, h₂.2.1, h₂.2.2.2.2.2.1, h₂.2.2.2.2.2.2.2⟩
        ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
    nosp := nosp_of ((Code.allInstrs_eq _ _).symm.trans ?_)
    mxcsr := ?_
    spSafe := Code.all_of_allInstrs ?_
    features := ["aes"] }
  taint_decide_all

/-- `vg_aes_expand_key_scratch_aesni` never touches its scratch buffer. -/
def aesniFree : KeyFree aesni.fn.code :=
  ⟨Proof.Aes.X86_64.AesNi.Key.expandKey3_correct, Proof.Aes.X86_64.AesNi.Key.expandKey3_ct⟩

end KeyImpl

/-! ## Memory -/

theorem bytesAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, (⟨p, n⟩ : Region).Disjoint r) (hn : n ≤ 2 ^ 64) :
    bytesAt m' p n = bytesAt m p n := by
  simp only [bytesAt]
  apply List.map_congr_left
  intro i hi
  exact hf.bytes (R := ⟨p, n⟩) hd hn (List.mem_range.mp hi)

theorem blockAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr}
    (hd : ∀ r ∈ rs, (⟨p, 16⟩ : Region).Disjoint r) : blockAt m' p = blockAt m p := by
  rw [blockAt, blockAt, bytesAt_frame hf hd (by decide)]

theorem blocksAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, (⟨p, 16 * n⟩ : Region).Disjoint r) (hn : 16 * n ≤ 2 ^ 64) :
    blocksAt m' p n = blocksAt m p n := by
  rw [Proof.Gcm.blocksAt_eq, Proof.Gcm.blocksAt_eq, bytesAt_frame hf hd hn]

/-- The return address a call stores. -/
theorem callEntry_frame (s : State) : Frame [below (s.gpr .rsp) 8] s.mem s.callEntry.mem := by
  rw [State.callEntry_mem]
  exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (below_call _ (by decide) (by decide))

theorem disj_below {s : State} {p : Addr} {n : Nat} (h : (below (s.gpr .rsp) 8).Disjoint ⟨p, n⟩) :
    ∀ r ∈ [below (s.gpr .rsp) 8], (⟨p, n⟩ : Region).Disjoint r := by
  intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact h.symm

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-! ## `vg_ghash` -/

/-- What a call of `vg_ghash` needs: the hash subkey at `H`, the accumulator
at `Y`, `n` blocks at `D` and working space at `S`. -/
structure GhCall (s : State) (H Y D S : Addr) (n : Nat) : Prop where
  rdi : s.gpr .rdi = H
  rsi : s.gpr .rsi = Y
  rdx : s.gpr .rdx = D
  rcx : s.gpr .rcx = BitVec.ofNat 64 n
  r8 : s.gpr .r8 = S
  n_lt : 16 * n < 2 ^ 64
  hy : (⟨H, 16⟩ : Region).Disjoint ⟨Y, 16⟩
  hs : (⟨H, 16⟩ : Region).Disjoint ⟨S, 256⟩
  yd : (⟨Y, 16⟩ : Region).Disjoint ⟨D, 16 * n⟩
  ys : (⟨Y, 16⟩ : Region).Disjoint ⟨S, 256⟩
  ds : (⟨D, 16 * n⟩ : Region).Disjoint ⟨S, 256⟩
  stkH : (below (s.gpr .rsp) 8).Disjoint ⟨H, 16⟩
  stkY : (below (s.gpr .rsp) 8).Disjoint ⟨Y, 16⟩
  stkD : (below (s.gpr .rsp) 8).Disjoint ⟨D, 16 * n⟩
  stkS : (below (s.gpr .rsp) 8).Disjoint ⟨S, 256⟩
  reads : Covers ([⟨H, 16⟩, ⟨D, 16 * n⟩] ++ [⟨Y, 16⟩, ⟨S, 256⟩]) (s.rd ++ s.wr)
  writes : Covers [⟨Y, 16⟩, ⟨S, 256⟩] s.wr

/-- What a call of `vg_ghash` leaves. -/
structure GhPost (s : State) (H Y D S : Addr) (n : Nat) (s' : State) : Prop where
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  saved : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r
  frame : Frame [⟨Y, 16⟩, ⟨S, 256⟩, below (s.gpr .rsp) 8] s.mem s'.mem
  out : blockAt s'.mem Y = ghashFrom (blockAt s.mem H) (blockAt s.mem Y) (blocksAt s.mem D n)

theorem GhCall.pre {s : State} {H Y D S : Addr} {n : Nat} (h : GhCall s H Y D S n) :
    Proof.Gcm.ghashX86_64.pre (s.callEntry.withRegions [⟨H, 16⟩, ⟨D, 16 * n⟩] [⟨Y, 16⟩, ⟨S, 256⟩]) := by
  have hn := toNat_ofNat_lt (show n < 2 ^ 64 by have := h.n_lt; omega_using [this])
  simp only [Proof.Gcm.ghashX86_64, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    State.callEntry_rsp, State.callEntry_gpr s (by decide : Reg.rdi ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rsi ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rdx ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rcx ≠ .rsp), State.callEntry_gpr s (by decide : Reg.r8 ≠ .rsp),
    h.rdi, h.rsi, h.rdx, h.rcx, h.r8, hn]
  exact ⟨trivial, trivial, h.hy, h.hs, h.yd, h.ys, h.ds, h.stkY, h.stkS⟩

theorem gh_call (g : GhashImpl) {s : State} {H Y D S : Addr} {n : Nat} (h : GhCall s H Y D S n) :
    WP isa (.call g.fn.name g.fn.code) s (GhPost s H Y D S n) := by
  have hn := toNat_ofNat_lt (show n < 2 ^ 64 by have := h.n_lt; omega_using [this])
  refine WP.call (k := Proof.Gcm.ghashX86_64) g.ok g.nosp (by rw [g.depth]; decide)
    (rd := [⟨H, 16⟩, ⟨D, 16 * n⟩]) (wr := [⟨Y, 16⟩, ⟨S, 256⟩]) h.pre h.reads h.writes ?_
  intro s' hrd hwr hcs hf _ ⟨s₂, hm₂, _, hpost⟩
  rw [g.depth] at hf
  refine ⟨hrd, hwr, hcs, by simpa using hf, ?_⟩
  simp only [Proof.Gcm.ghashX86_64, State.withRegions_gpr, State.withRegions_mem,
    State.callEntry_gpr s (by decide : Reg.rdi ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rsi ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rdx ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rcx ≠ .rsp),
    h.rdi, h.rsi, h.rdx, h.rcx, hn, hm₂] at hpost
  have fE := callEntry_frame s
  rw [hpost, blockAt_frame fE (disj_below h.stkH), blockAt_frame fE (disj_below h.stkY),
    blocksAt_frame fE (disj_below h.stkD) (by have := h.n_lt; omega_using [this])]

theorem gh_rel (g : GhashImpl) {P : State → State → Prop}
    (h : ∀ s₁ s₂, P s₁ s₂ → ∃ H Y D S : Addr, ∃ n : Nat,
      GhCall s₁ H Y D S n ∧ GhCall s₂ H Y D S n ∧ s₁.gpr .rsp = s₂.gpr .rsp) :
    RelCT isa P (.call g.fn.name g.fn.code) fun _ _ => True := by
  refine RelCT.callEx g.ok g.ct fun s₁ s₂ hp => ?_
  obtain ⟨H, Y, D, S, n, h₁, h₂, hsp⟩ := h s₁ s₂ hp
  refine ⟨_, _, _, _, h₁.pre, h₂.pre, ?_, h₁.reads, h₁.writes, h₂.reads, h₂.writes, hsp⟩
  simp only [Proof.Gcm.ghashX86_64, State.withRegions_gpr,
    State.callEntry_gpr _ (by decide : Reg.rdi ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rsi ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.rdx ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rcx ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.r8 ≠ .rsp),
    h₁.rdi, h₁.rsi, h₁.rdx, h₁.rcx, h₁.r8, h₂.rdi, h₂.rsi, h₂.rdx, h₂.rcx, h₂.r8]
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- What a call of `vg_ghash` without a scratch buffer needs: `GhCall`
without the buffer, `r8` any public value. -/
structure GhCallF (s : State) (H Y D S : Addr) (n : Nat) : Prop where
  rdi : s.gpr .rdi = H
  rsi : s.gpr .rsi = Y
  rdx : s.gpr .rdx = D
  rcx : s.gpr .rcx = BitVec.ofNat 64 n
  r8 : s.gpr .r8 = S
  n_lt : 16 * n < 2 ^ 64
  hy : (⟨H, 16⟩ : Region).Disjoint ⟨Y, 16⟩
  yd : (⟨Y, 16⟩ : Region).Disjoint ⟨D, 16 * n⟩
  stkH : (below (s.gpr .rsp) 8).Disjoint ⟨H, 16⟩
  stkY : (below (s.gpr .rsp) 8).Disjoint ⟨Y, 16⟩
  stkD : (below (s.gpr .rsp) 8).Disjoint ⟨D, 16 * n⟩
  reads : Covers ([⟨H, 16⟩, ⟨D, 16 * n⟩] ++ [⟨Y, 16⟩]) (s.rd ++ s.wr)
  writes : Covers [⟨Y, 16⟩] s.wr

/-- What a call of `vg_ghash` without a scratch buffer leaves. -/
structure GhPostF (s : State) (H Y D : Addr) (n : Nat) (s' : State) : Prop where
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  saved : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r
  frame : Frame [⟨Y, 16⟩, below (s.gpr .rsp) 8] s.mem s'.mem
  out : blockAt s'.mem Y = ghashFrom (blockAt s.mem H) (blockAt s.mem Y) (blocksAt s.mem D n)

theorem GhCallF.pre {s : State} {H Y D S : Addr} {n : Nat} (h : GhCallF s H Y D S n) :
    Proof.Gcm.ghashX86_64F.pre (s.callEntry.withRegions [⟨H, 16⟩, ⟨D, 16 * n⟩] [⟨Y, 16⟩]) := by
  have hn := toNat_ofNat_lt (show n < 2 ^ 64 by have := h.n_lt; omega_using [this])
  simp only [Proof.Gcm.ghashX86_64F, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    State.callEntry_rsp, State.callEntry_gpr s (by decide : Reg.rdi ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rsi ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rdx ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rcx ≠ .rsp), h.rdi, h.rsi, h.rdx, h.rcx, hn]
  exact ⟨trivial, trivial, h.hy, h.yd, h.stkY⟩

theorem gh_callF (g : GhashImpl) (f : GhashFree g.fn.code) {s : State} {H Y D S : Addr} {n : Nat}
    (h : GhCallF s H Y D S n) : WP isa (.call g.fn.name g.fn.code) s (GhPostF s H Y D n) := by
  have hn := toNat_ofNat_lt (show n < 2 ^ 64 by have := h.n_lt; omega_using [this])
  refine WP.call (k := Proof.Gcm.ghashX86_64F) f.ok g.nosp (by rw [g.depth]; decide)
    (rd := [⟨H, 16⟩, ⟨D, 16 * n⟩]) (wr := [⟨Y, 16⟩]) h.pre h.reads h.writes ?_
  intro s' hrd hwr hcs hf _ ⟨s₂, hm₂, _, hpost⟩
  rw [g.depth] at hf
  refine ⟨hrd, hwr, hcs, by simpa using hf, ?_⟩
  simp only [Proof.Gcm.ghashX86_64F, Proof.Gcm.ghashX86_64, State.withRegions_gpr, State.withRegions_mem,
    State.callEntry_gpr s (by decide : Reg.rdi ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rsi ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rdx ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rcx ≠ .rsp),
    h.rdi, h.rsi, h.rdx, h.rcx, hn, hm₂] at hpost
  have fE := callEntry_frame s
  rw [hpost, blockAt_frame fE (disj_below h.stkH), blockAt_frame fE (disj_below h.stkY),
    blocksAt_frame fE (disj_below h.stkD) (by have := h.n_lt; omega_using [this])]

theorem gh_relF (g : GhashImpl) (f : GhashFree g.fn.code) {P : State → State → Prop}
    (h : ∀ s₁ s₂, P s₁ s₂ → ∃ H Y D S : Addr, ∃ n : Nat,
      GhCallF s₁ H Y D S n ∧ GhCallF s₂ H Y D S n ∧ s₁.gpr .rsp = s₂.gpr .rsp) :
    RelCT isa P (.call g.fn.name g.fn.code) fun _ _ => True := by
  refine RelCT.callEx f.ok f.ct fun s₁ s₂ hp => ?_
  obtain ⟨H, Y, D, S, n, h₁, h₂, hsp⟩ := h s₁ s₂ hp
  refine ⟨_, _, _, _, h₁.pre, h₂.pre, ?_, h₁.reads, h₁.writes, h₂.reads, h₂.writes, hsp⟩
  simp only [Proof.Gcm.ghashX86_64F, Proof.Gcm.ghashX86_64, State.withRegions_gpr,
    State.callEntry_gpr _ (by decide : Reg.rdi ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rsi ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.rdx ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rcx ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.r8 ≠ .rsp),
    h₁.rdi, h₁.rsi, h₁.rdx, h₁.rcx, h₁.r8, h₂.rdi, h₂.rsi, h₂.rdx, h₂.rcx, h₂.r8]
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩

/-! ## `vg_aes_ctr32` -/

/-- What a call of `vg_aes_ctr32` needs: the key schedule at `K` for `R`
rounds, the counter block at `C`, `n` blocks at `D` and working space at `S`. -/
structure CtrCall (s : State) (K C D S : Addr) (R n : Nat) : Prop where
  rdi : s.gpr .rdi = K
  rsi : s.gpr .rsi = BitVec.ofNat 64 R
  rdx : s.gpr .rdx = C
  rcx : s.gpr .rcx = D
  r8 : s.gpr .r8 = BitVec.ofNat 64 n
  r9 : s.gpr .r9 = S
  rounds : R = 10 ∨ R = 12 ∨ R = 14
  wrap : D.toNat + 16 * n ≤ 2 ^ 64
  kc : (⟨K, 240⟩ : Region).Disjoint ⟨C, 16⟩
  kd : (⟨K, 240⟩ : Region).Disjoint ⟨D, 16 * n⟩
  ks : (⟨K, 240⟩ : Region).Disjoint ⟨S, 2048⟩
  cd : (⟨C, 16⟩ : Region).Disjoint ⟨D, 16 * n⟩
  cs : (⟨C, 16⟩ : Region).Disjoint ⟨S, 2048⟩
  ds : (⟨D, 16 * n⟩ : Region).Disjoint ⟨S, 2048⟩
  stkK : (below (s.gpr .rsp) 8).Disjoint ⟨K, 240⟩
  stkC : (below (s.gpr .rsp) 8).Disjoint ⟨C, 16⟩
  stkD : (below (s.gpr .rsp) 8).Disjoint ⟨D, 16 * n⟩
  stkS : (below (s.gpr .rsp) 8).Disjoint ⟨S, 2048⟩
  reads : Covers ([⟨K, 240⟩] ++ [⟨C, 16⟩, ⟨D, 16 * n⟩, ⟨S, 2048⟩]) (s.rd ++ s.wr)
  writes : Covers [⟨C, 16⟩, ⟨D, 16 * n⟩, ⟨S, 2048⟩] s.wr

/-- What a call of `vg_aes_ctr32` leaves. -/
structure CtrPost (s : State) (K C D S : Addr) (R n : Nat) (s' : State) : Prop where
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  saved : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r
  frame : Frame [⟨C, 16⟩, ⟨D, 16 * n⟩, ⟨S, 2048⟩, below (s.gpr .rsp) 8] s.mem s'.mem
  out : blocksAt s'.mem D n = ctr32 (aesWith R (bytesAt s.mem K (16 * (R + 1)))) (blockAt s.mem C)
    (blocksAt s.mem D n)
  ctr : blockAt s'.mem C = Nat.repeat Spec.Gcm.inc32 n (blockAt s.mem C)

theorem toNat_rounds {R : Nat} (hR : R = 10 ∨ R = 12 ∨ R = 14) : (BitVec.ofNat 64 R).toNat = R :=
  toNat_ofNat_lt (by omega_using [hR])

theorem CtrCall.pre {s : State} {K C D S : Addr} {R n : Nat} (h : CtrCall s K C D S R n) :
    Proof.Aes.ctr32X86_64.pre
      (s.callEntry.withRegions [⟨K, 240⟩] [⟨C, 16⟩, ⟨D, 16 * n⟩, ⟨S, 2048⟩]) := by
  have hR := toNat_rounds h.rounds
  have hn := toNat_ofNat_lt (show n < 2 ^ 64 by have := h.wrap; omega_using [this])
  simp only [Proof.Aes.ctr32X86_64, State.withRegions_gpr, State.withRegions_rd,
    State.withRegions_wr, State.callEntry_rsp, State.callEntry_gpr s (by decide : Reg.rdi ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rsi ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rdx ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rcx ≠ .rsp), State.callEntry_gpr s (by decide : Reg.r8 ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.r9 ≠ .rsp), h.rdi, h.rsi, h.rdx, h.rcx, h.r8, h.r9, hR, hn]
  exact ⟨trivial, trivial, h.kc, h.kd, h.ks, h.cd, h.cs, h.ds, h.stkC, h.stkD, h.stkS, h.wrap,
    h.rounds⟩

theorem ctr_call (v : Ctr32Impl) {s : State} {K C D S : Addr} {R n : Nat} (h : CtrCall s K C D S R n) :
    WP isa (.call v.callee.name v.callee.code) s (CtrPost s K C D S R n) := by
  have hR := toNat_rounds h.rounds
  have hn := toNat_ofNat_lt (show n < 2 ^ 64 by have := h.wrap; omega_using [this])
  refine WP.call (k := Proof.Aes.ctr32X86_64) v.ok v.nosp (by rw [v.depth]; decide)
    (rd := [⟨K, 240⟩]) (wr := [⟨C, 16⟩, ⟨D, 16 * n⟩, ⟨S, 2048⟩]) h.pre h.reads h.writes ?_
  intro s' hrd hwr hcs hf _ ⟨s₂, hm₂, _, hpost⟩
  rw [v.depth] at hf
  obtain ⟨hdata, hctr⟩ := hpost
  simp only [State.withRegions_gpr, State.withRegions_mem,
    State.callEntry_gpr s (by decide : Reg.rdi ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rsi ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rdx ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rcx ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.r8 ≠ .rsp), h.rdi, h.rsi, h.rdx, h.rcx, h.r8, hR, hn,
    hm₂] at hdata hctr
  have fE := callEntry_frame s
  have hRb : 16 * (R + 1) ≤ 240 := by rcases h.rounds with rfl | rfl | rfl <;> decide
  have eK := bytesAt_frame fE (p := K) (n := 16 * (R + 1))
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (h.stkK.sub_right (Region.sub_prefix hRb)).symm) (by omega_using [hRb])
  rw [blockAt_frame fE (disj_below h.stkC), blocksAt_frame fE (disj_below h.stkD) (by have := h.wrap; omega_using [this]),
    eK] at hdata
  rw [blockAt_frame fE (disj_below h.stkC)] at hctr
  exact ⟨hrd, hwr, hcs, by simpa using hf, hdata, hctr⟩

theorem ctr_rel (v : Ctr32Impl) {P : State → State → Prop}
    (h : ∀ s₁ s₂, P s₁ s₂ → ∃ K C D S : Addr, ∃ R n : Nat,
      CtrCall s₁ K C D S R n ∧ CtrCall s₂ K C D S R n ∧ s₁.gpr .rsp = s₂.gpr .rsp) :
    RelCT isa P (.call v.callee.name v.callee.code) fun _ _ => True := by
  refine RelCT.callEx v.ok v.ct fun s₁ s₂ hp => ?_
  obtain ⟨K, C, D, S, R, n, h₁, h₂, hsp⟩ := h s₁ s₂ hp
  refine ⟨_, _, _, _, h₁.pre, h₂.pre, ?_, h₁.reads, h₁.writes, h₂.reads, h₂.writes, hsp⟩
  simp only [Proof.Aes.ctr32X86_64, State.withRegions_gpr, State.callEntry_rsp,
    State.callEntry_gpr _ (by decide : Reg.rdi ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rsi ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.rdx ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rcx ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.r8 ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.r9 ≠ .rsp),
    h₁.rdi, h₁.rsi, h₁.rdx, h₁.rcx, h₁.r8, h₁.r9, h₂.rdi, h₂.rsi, h₂.rdx, h₂.rcx, h₂.r8, h₂.r9, hsp]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-! ## Without a scratch buffer

The calls of the implementations that never touch their scratch buffer
(`Ctr32Free`, `KeyFree`), given none: a caller of these alone needs no
working space for them. -/

/-- What a call of `vg_aes_ctr32` without a scratch buffer needs: `CtrCall`
without the buffer, `r9` any public value. -/
structure CtrCallF (s : State) (K C D S : Addr) (R n : Nat) : Prop where
  rdi : s.gpr .rdi = K
  rsi : s.gpr .rsi = BitVec.ofNat 64 R
  rdx : s.gpr .rdx = C
  rcx : s.gpr .rcx = D
  r8 : s.gpr .r8 = BitVec.ofNat 64 n
  r9 : s.gpr .r9 = S
  rounds : R = 10 ∨ R = 12 ∨ R = 14
  wrap : D.toNat + 16 * n ≤ 2 ^ 64
  kc : (⟨K, 240⟩ : Region).Disjoint ⟨C, 16⟩
  kd : (⟨K, 240⟩ : Region).Disjoint ⟨D, 16 * n⟩
  cd : (⟨C, 16⟩ : Region).Disjoint ⟨D, 16 * n⟩
  stkK : (below (s.gpr .rsp) 8).Disjoint ⟨K, 240⟩
  stkC : (below (s.gpr .rsp) 8).Disjoint ⟨C, 16⟩
  stkD : (below (s.gpr .rsp) 8).Disjoint ⟨D, 16 * n⟩
  reads : Covers ([⟨K, 240⟩] ++ [⟨C, 16⟩, ⟨D, 16 * n⟩]) (s.rd ++ s.wr)
  writes : Covers [⟨C, 16⟩, ⟨D, 16 * n⟩] s.wr

/-- What a call of `vg_aes_ctr32` without a scratch buffer leaves. -/
structure CtrPostF (s : State) (K C D : Addr) (R n : Nat) (s' : State) : Prop where
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  saved : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r
  frame : Frame [⟨C, 16⟩, ⟨D, 16 * n⟩, below (s.gpr .rsp) 8] s.mem s'.mem
  out : blocksAt s'.mem D n = ctr32 (aesWith R (bytesAt s.mem K (16 * (R + 1)))) (blockAt s.mem C)
    (blocksAt s.mem D n)
  ctr : blockAt s'.mem C = Nat.repeat Spec.Gcm.inc32 n (blockAt s.mem C)

theorem CtrCallF.pre {s : State} {K C D S : Addr} {R n : Nat} (h : CtrCallF s K C D S R n) :
    Proof.Aes.X86_64.AesNi.ctr32X86_64F.pre
      (s.callEntry.withRegions [⟨K, 240⟩] [⟨C, 16⟩, ⟨D, 16 * n⟩]) := by
  have hR := toNat_rounds h.rounds
  have hn := toNat_ofNat_lt (show n < 2 ^ 64 by have := h.wrap; omega_using [this])
  simp only [Proof.Aes.X86_64.AesNi.ctr32X86_64F, State.withRegions_gpr, State.withRegions_rd,
    State.withRegions_wr, State.callEntry_rsp, State.callEntry_gpr s (by decide : Reg.rdi ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rsi ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rdx ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rcx ≠ .rsp), State.callEntry_gpr s (by decide : Reg.r8 ≠ .rsp),
    h.rdi, h.rsi, h.rdx, h.rcx, h.r8, hR, hn]
  exact ⟨trivial, trivial, h.kc, h.kd, h.cd, h.stkC, h.stkD, h.wrap, h.rounds⟩

theorem ctr_callF (v : Ctr32Impl) (f : Proof.Aes.X86_64.Ctr32Free v.callee) {s : State} {K C D S : Addr}
    {R n : Nat} (h : CtrCallF s K C D S R n) :
    WP isa (.call v.callee.name v.callee.code) s (CtrPostF s K C D R n) := by
  have hR := toNat_rounds h.rounds
  have hn := toNat_ofNat_lt (show n < 2 ^ 64 by have := h.wrap; omega_using [this])
  refine WP.call (k := Proof.Aes.X86_64.AesNi.ctr32X86_64F) f.ok v.nosp (by rw [v.depth]; decide)
    (rd := [⟨K, 240⟩]) (wr := [⟨C, 16⟩, ⟨D, 16 * n⟩]) h.pre h.reads h.writes ?_
  intro s' hrd hwr hcs hf _ ⟨s₂, hm₂, _, hpost⟩
  rw [v.depth] at hf
  obtain ⟨hdata, hctr⟩ := hpost
  simp only [State.withRegions_gpr, State.withRegions_mem,
    State.callEntry_gpr s (by decide : Reg.rdi ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rsi ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rdx ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rcx ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.r8 ≠ .rsp), h.rdi, h.rsi, h.rdx, h.rcx, h.r8, hR, hn,
    hm₂] at hdata hctr
  have fE := callEntry_frame s
  have hRb : 16 * (R + 1) ≤ 240 := by rcases h.rounds with rfl | rfl | rfl <;> decide
  have eK := bytesAt_frame fE (p := K) (n := 16 * (R + 1))
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (h.stkK.sub_right (Region.sub_prefix hRb)).symm) (by omega_using [hRb])
  rw [blockAt_frame fE (disj_below h.stkC), blocksAt_frame fE (disj_below h.stkD) (by have := h.wrap; omega_using [this]),
    eK] at hdata
  rw [blockAt_frame fE (disj_below h.stkC)] at hctr
  exact ⟨hrd, hwr, hcs, by simpa using hf, hdata, hctr⟩

theorem ctr_relF (v : Ctr32Impl) (f : Proof.Aes.X86_64.Ctr32Free v.callee) {P : State → State → Prop}
    (h : ∀ s₁ s₂, P s₁ s₂ → ∃ K C D S : Addr, ∃ R n : Nat,
      CtrCallF s₁ K C D S R n ∧ CtrCallF s₂ K C D S R n ∧ s₁.gpr .rsp = s₂.gpr .rsp) :
    RelCT isa P (.call v.callee.name v.callee.code) fun _ _ => True := by
  refine RelCT.callEx f.ok f.ct fun s₁ s₂ hp => ?_
  obtain ⟨K, C, D, S, R, n, h₁, h₂, hsp⟩ := h s₁ s₂ hp
  refine ⟨_, _, _, _, h₁.pre, h₂.pre, ?_, h₁.reads, h₁.writes, h₂.reads, h₂.writes, hsp⟩
  simp only [Proof.Aes.X86_64.AesNi.ctr32X86_64F, Proof.Aes.X86_64.AesNi.ctr32X86_64, State.withRegions_gpr,
    State.callEntry_gpr _ (by decide : Reg.rdi ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rsi ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.rdx ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rcx ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.r8 ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.r9 ≠ .rsp),
    h₁.rdi, h₁.rsi, h₁.rdx, h₁.rcx, h₁.r8, h₁.r9, h₂.rdi, h₂.rsi, h₂.rdx, h₂.rcx, h₂.r8, h₂.r9]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

/-! ## `vg_aes_ctr32_to` -/

/-- What a call of `vg_aes_ctr32_to` needs: as `CtrCall`, with the `n` blocks
read at `D` and written to `O` (in `r11`). -/
structure CtrToCall (s : State) (K C D O S : Addr) (R n : Nat) : Prop where
  rdi : s.gpr .rdi = K
  rsi : s.gpr .rsi = BitVec.ofNat 64 R
  rdx : s.gpr .rdx = C
  rcx : s.gpr .rcx = D
  r8 : s.gpr .r8 = BitVec.ofNat 64 n
  r9 : s.gpr .r9 = S
  r11 : s.gpr .r11 = O
  rounds : R = 10 ∨ R = 12 ∨ R = 14
  wrap : D.toNat + 16 * n ≤ 2 ^ 64
  wrapO : O.toNat + 16 * n ≤ 2 ^ 64
  kc : (⟨K, 240⟩ : Region).Disjoint ⟨C, 16⟩
  ko : (⟨K, 240⟩ : Region).Disjoint ⟨O, 16 * n⟩
  ks : (⟨K, 240⟩ : Region).Disjoint ⟨S, 2048⟩
  cd : (⟨C, 16⟩ : Region).Disjoint ⟨D, 16 * n⟩
  co : (⟨C, 16⟩ : Region).Disjoint ⟨O, 16 * n⟩
  cs : (⟨C, 16⟩ : Region).Disjoint ⟨S, 2048⟩
  dO : D = O ∨ (⟨D, 16 * n⟩ : Region).Disjoint ⟨O, 16 * n⟩
  ds : (⟨D, 16 * n⟩ : Region).Disjoint ⟨S, 2048⟩
  os : (⟨O, 16 * n⟩ : Region).Disjoint ⟨S, 2048⟩
  stkK : (below (s.gpr .rsp) 8).Disjoint ⟨K, 240⟩
  stkC : (below (s.gpr .rsp) 8).Disjoint ⟨C, 16⟩
  stkD : (below (s.gpr .rsp) 8).Disjoint ⟨D, 16 * n⟩
  stkO : (below (s.gpr .rsp) 8).Disjoint ⟨O, 16 * n⟩
  stkS : (below (s.gpr .rsp) 8).Disjoint ⟨S, 2048⟩
  reads : Covers ([⟨K, 240⟩, ⟨D, 16 * n⟩] ++ [⟨C, 16⟩, ⟨O, 16 * n⟩, ⟨S, 2048⟩]) (s.rd ++ s.wr)
  writes : Covers [⟨C, 16⟩, ⟨O, 16 * n⟩, ⟨S, 2048⟩] s.wr

/-- What a call of `vg_aes_ctr32_to` leaves. -/
structure CtrToPost (s : State) (K C D O S : Addr) (R n : Nat) (s' : State) : Prop where
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  saved : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r
  frame : Frame [⟨C, 16⟩, ⟨O, 16 * n⟩, ⟨S, 2048⟩, below (s.gpr .rsp) 8] s.mem s'.mem
  out : blocksAt s'.mem O n = ctr32 (aesWith R (bytesAt s.mem K (16 * (R + 1)))) (blockAt s.mem C)
    (blocksAt s.mem D n)
  ctr : blockAt s'.mem C = Nat.repeat Spec.Gcm.inc32 n (blockAt s.mem C)

theorem CtrToCall.pre {s : State} {K C D O S : Addr} {R n : Nat} (h : CtrToCall s K C D O S R n) :
    Proof.Aes.X86_64.AesNi.ctr32ToX86_64.pre
      (s.callEntry.withRegions [⟨K, 240⟩, ⟨D, 16 * n⟩] [⟨C, 16⟩, ⟨O, 16 * n⟩, ⟨S, 2048⟩]) := by
  have hR := toNat_rounds h.rounds
  have hn := toNat_ofNat_lt (show n < 2 ^ 64 by have := h.wrap; omega_using [this])
  simp only [Proof.Aes.X86_64.AesNi.ctr32ToX86_64, State.withRegions_gpr, State.withRegions_rd,
    State.withRegions_wr, State.callEntry_rsp, State.callEntry_gpr s (by decide : Reg.rdi ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rsi ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rdx ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rcx ≠ .rsp), State.callEntry_gpr s (by decide : Reg.r8 ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.r9 ≠ .rsp), State.callEntry_gpr s (by decide : Reg.r11 ≠ .rsp),
    h.rdi, h.rsi, h.rdx, h.rcx, h.r8, h.r9, h.r11, hR, hn]
  exact ⟨trivial, trivial, h.kc, h.ko, h.ks, h.cd, h.co, h.cs, h.dO, h.ds, h.os, h.stkC, h.stkO, h.stkS,
    h.wrap, h.wrapO, h.rounds⟩

theorem ctrTo_call (v : Proof.Aes.X86_64.Ctr32ToImpl) {s : State} {K C D O S : Addr} {R n : Nat}
    (h : CtrToCall s K C D O S R n) :
    WP isa (.call v.callee.name v.callee.code) s (CtrToPost s K C D O S R n) := by
  have hR := toNat_rounds h.rounds
  have hn := toNat_ofNat_lt (show n < 2 ^ 64 by have := h.wrap; omega_using [this])
  refine WP.call (k := Proof.Aes.X86_64.AesNi.ctr32ToX86_64) v.ok v.nosp (by rw [v.depth]; decide)
    (rd := [⟨K, 240⟩, ⟨D, 16 * n⟩]) (wr := [⟨C, 16⟩, ⟨O, 16 * n⟩, ⟨S, 2048⟩]) h.pre h.reads h.writes ?_
  intro s' hrd hwr hcs hf _ ⟨s₂, hm₂, _, hpost⟩
  rw [v.depth] at hf
  obtain ⟨hdata, hctr⟩ := hpost
  simp only [State.withRegions_gpr, State.withRegions_mem,
    State.callEntry_gpr s (by decide : Reg.rdi ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rsi ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rdx ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rcx ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.r8 ≠ .rsp), State.callEntry_gpr s (by decide : Reg.r11 ≠ .rsp),
    h.rdi, h.rsi, h.rdx, h.rcx, h.r8, h.r11, hR, hn, hm₂] at hdata hctr
  have fE := callEntry_frame s
  have hRb : 16 * (R + 1) ≤ 240 := by rcases h.rounds with rfl | rfl | rfl <;> decide
  have eK := bytesAt_frame fE (p := K) (n := 16 * (R + 1))
    (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (h.stkK.sub_right (Region.sub_prefix hRb)).symm) (by omega_using [hRb])
  rw [blockAt_frame fE (disj_below h.stkC), blocksAt_frame fE (disj_below h.stkD) (by have := h.wrap; omega_using [this]),
    eK] at hdata
  rw [blockAt_frame fE (disj_below h.stkC)] at hctr
  exact ⟨hrd, hwr, hcs, by simpa using hf, hdata, hctr⟩

theorem ctrTo_rel (v : Proof.Aes.X86_64.Ctr32ToImpl) {P : State → State → Prop}
    (h : ∀ s₁ s₂, P s₁ s₂ → ∃ K C D O S : Addr, ∃ R n : Nat,
      CtrToCall s₁ K C D O S R n ∧ CtrToCall s₂ K C D O S R n ∧ s₁.gpr .rsp = s₂.gpr .rsp) :
    RelCT isa P (.call v.callee.name v.callee.code) fun _ _ => True := by
  refine RelCT.callEx v.ok v.ct fun s₁ s₂ hp => ?_
  obtain ⟨K, C, D, O, S, R, n, h₁, h₂, hsp⟩ := h s₁ s₂ hp
  refine ⟨_, _, _, _, h₁.pre, h₂.pre, ?_, h₁.reads, h₁.writes, h₂.reads, h₂.writes, hsp⟩
  simp only [Proof.Aes.X86_64.AesNi.ctr32ToX86_64, State.withRegions_gpr,
    State.callEntry_gpr _ (by decide : Reg.rdi ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rsi ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.rdx ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rcx ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.r8 ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.r9 ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.r11 ≠ .rsp),
    h₁.rdi, h₁.rsi, h₁.rdx, h₁.rcx, h₁.r8, h₁.r9, h₁.r11, h₂.rdi, h₂.rsi, h₂.rdx, h₂.rcx, h₂.r8, h₂.r9, h₂.r11]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- Both payload pointers identify the same data on the in-place call. -/
private theorem CtrCall.alias {s : State} {K C D S : Addr} {R n : Nat} (h : CtrCall s K C D S R n) :
    CtrToCall (s.setReg .r11 (s.gpr .rcx)) K C D D S R n := by
  have g : ∀ r, r ≠ .r11 → (s.setReg .r11 (s.gpr .rcx)).gpr r = s.gpr r := fun _ ne =>
    RegUpd.gpr_setReg_of_ne _ _ ne
  refine ⟨(g _ (by decide)).trans h.rdi, (g _ (by decide)).trans h.rsi, (g _ (by decide)).trans h.rdx,
    (g _ (by decide)).trans h.rcx, (g _ (by decide)).trans h.r8, (g _ (by decide)).trans h.r9,
    (RegUpd.gpr_setReg_self ..).trans h.rcx, h.rounds, h.wrap, h.wrap, h.kc, h.kd, h.ks, h.cd, h.cd,
    h.cs, Or.inl rfl, h.ds, h.ds, ?_, ?_, ?_, ?_, ?_, ?_, h.writes⟩
  · exact h.stkK
  · exact h.stkC
  · exact h.stkD
  · exact h.stkD
  · exact h.stkS
  intro x k ⟨r, hr, hc⟩
  refine h.reads x k ⟨r, ?_, hc⟩
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  grind

/-- Set the second pointer and call the layout-independent leaf. The GCM
frame and return contract are those of an in-place CTR call. -/
theorem ctrAlias_call (v : Ctr32Impl) {s : State} {K C D S : Addr} {R n : Nat}
    (h : CtrCall s K C D S R n) :
    WP isa (Impl.AesGcm.X86_64.Blocks.aliasLeaf ⟨v.ctrTo.callee.name, v.ctrTo.callee.code⟩) s
      (CtrPost s K C D S R n) := by
  refine WP.seq (WP.of_runBlock ⟨_, rfl, WP.mono (ctrTo_call v.ctrTo h.alias) fun u g => ?_⟩)
  refine ⟨g.rd, g.wr, fun r hr => (g.saved r hr).trans ?_, g.frame, g.out, g.ctr⟩
  exact RegUpd.gpr_setReg_of_ne _ _ (by intro e; subst e; exact (by decide : Reg.r11 ∉ calleeSaved) hr)

theorem ctrAlias_rel (v : Ctr32Impl) {P : State → State → Prop}
    (h : ∀ a b, P a b → ∃ K C D S : Addr, ∃ R n : Nat,
      CtrCall a K C D S R n ∧ CtrCall b K C D S R n ∧ a.gpr .rsp = b.gpr .rsp) :
    RelCT isa P (Impl.AesGcm.X86_64.Blocks.aliasLeaf ⟨v.ctrTo.callee.name, v.ctrTo.callee.code⟩)
      fun _ _ => True := by
  intro a b ta tb ua ub hp ea eb
  cases ea with | seq ma ca =>
  cases eb with | seq mb cb =>
  obtain ⟨K,C,D,S,R,n,ha,hb,hsp⟩ := h _ _ hp
  have step (x : State) : WP isa (.block [.mov .r11 (.reg .rcx)]) x (· = x.setReg .r11 (x.gpr .rcx)) :=
    WP.of_runBlock ⟨_, rfl, rfl⟩
  obtain ⟨_, _, sa, rfl⟩ := step a; obtain ⟨_, _, sb, rfl⟩ := step b
  obtain ⟨_, rfl⟩ := Exec.det ma sa; obtain ⟨_, rfl⟩ := Exec.det mb sb
  have move := RelCT.taint (M := isa) (A := taint) (Taint.ofRegs []) (P := fun _ _ => True)
    (c := .block [.mov .r11 (.reg .rcx)]) (fun _ _ _ => Taint.agree_ofRegs (fun r hr => by simp at hr))
    (hc := .block []) (by decide)
  obtain ⟨hm, _⟩ := move _ _ _ _ _ _ trivial ma mb
  obtain ⟨hc, _⟩ := ctrTo_rel v.ctrTo (P := fun x y =>
    x = a.setReg .r11 (a.gpr .rcx) ∧ y = b.setReg .r11 (b.gpr .rcx)) (fun x y ⟨ex,ey⟩ => by
      subst x y
      exact ⟨K,C,D,D,S,R,n,ha.alias,hb.alias,hsp⟩)
    _ _ _ _ _ _ ⟨rfl,rfl⟩ ca cb
  exact ⟨by rw [hm, hc], trivial⟩

/-! ## `vg_aes_expand_key_scratch` -/

/-- What a call of `vg_aes_expand_key_scratch` needs: the `L`-byte key at `K`, the key
schedule at `C` and working space at `S`. -/
structure KeyCall (s : State) (K C S : Addr) (L : Nat) : Prop where
  rdi : s.gpr .rdi = K
  rsi : s.gpr .rsi = BitVec.ofNat 64 L
  rdx : s.gpr .rdx = C
  rcx : s.gpr .rcx = S
  len : L = 16 ∨ L = 24 ∨ L = 32
  kc : (⟨K, L⟩ : Region).Disjoint ⟨C, 240⟩
  ks : (⟨K, L⟩ : Region).Disjoint ⟨S, 512⟩
  cs : (⟨C, 240⟩ : Region).Disjoint ⟨S, 512⟩
  stkK : (below (s.gpr .rsp) 8).Disjoint ⟨K, L⟩
  stkC : (below (s.gpr .rsp) 8).Disjoint ⟨C, 240⟩
  stkS : (below (s.gpr .rsp) 8).Disjoint ⟨S, 512⟩
  reads : Covers ([⟨K, L⟩] ++ [⟨C, 240⟩, ⟨S, 512⟩]) (s.rd ++ s.wr)
  writes : Covers [⟨C, 240⟩, ⟨S, 512⟩] s.wr

/-- What a call of `vg_aes_expand_key_scratch` leaves. -/
structure KeyPost (s : State) (K C S : Addr) (L : Nat) (s' : State) : Prop where
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  saved : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r
  frame : Frame [⟨C, 240⟩, ⟨S, 512⟩, below (s.gpr .rsp) 8] s.mem s'.mem
  out : bytesAt s'.mem C (16 * (Spec.Aes.rounds (L / 4) + 1)) = Spec.Aes.expandKey (bytesAt s.mem K L)

theorem KeyCall.pre {s : State} {K C S : Addr} {L : Nat} (h : KeyCall s K C S L) :
    Proof.Aes.expandKeyX86_64.pre (s.callEntry.withRegions [⟨K, L⟩] [⟨C, 240⟩, ⟨S, 512⟩]) := by
  have hL := toNat_ofNat_lt (show L < 2 ^ 64 by rcases h.len with rfl | rfl | rfl <;> decide)
  simp only [Proof.Aes.expandKeyX86_64, State.withRegions_gpr, State.withRegions_rd,
    State.withRegions_wr, State.callEntry_rsp, State.callEntry_gpr s (by decide : Reg.rdi ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rsi ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rdx ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rcx ≠ .rsp), h.rdi, h.rsi, h.rdx, h.rcx, hL]
  exact ⟨trivial, trivial, h.kc, h.ks, h.cs, h.stkC, h.stkS, h.len⟩

theorem key_call (k : KeyImpl) {s : State} {K C S : Addr} {L : Nat} (h : KeyCall s K C S L) :
    WP isa (.call k.fn.name k.fn.code) s (KeyPost s K C S L) := by
  have hL := toNat_ofNat_lt (show L < 2 ^ 64 by rcases h.len with rfl | rfl | rfl <;> decide)
  refine WP.call (k := Proof.Aes.expandKeyX86_64) k.ok k.nosp (by rw [k.depth]; decide)
    (rd := [⟨K, L⟩]) (wr := [⟨C, 240⟩, ⟨S, 512⟩]) h.pre h.reads h.writes ?_
  intro s' hrd hwr hcs hf _ ⟨s₂, hm₂, _, hpost⟩
  rw [k.depth] at hf
  simp only [Proof.Aes.expandKeyX86_64, State.withRegions_gpr, State.withRegions_mem,
    State.callEntry_gpr s (by decide : Reg.rdi ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rsi ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rdx ≠ .rsp), h.rdi, h.rsi, h.rdx, hL, hm₂] at hpost
  refine ⟨hrd, hwr, hcs, by simpa using hf, ?_⟩
  rw [hpost, bytesAt_frame (callEntry_frame s) (disj_below h.stkK)
    (by rcases h.len with rfl | rfl | rfl <;> decide)]

theorem key_rel (k : KeyImpl) {P : State → State → Prop}
    (h : ∀ s₁ s₂, P s₁ s₂ → ∃ K C S : Addr, ∃ L : Nat,
      KeyCall s₁ K C S L ∧ KeyCall s₂ K C S L ∧ s₁.gpr .rsp = s₂.gpr .rsp) :
    RelCT isa P (.call k.fn.name k.fn.code) fun _ _ => True := by
  refine RelCT.callEx k.ok k.ct fun s₁ s₂ hp => ?_
  obtain ⟨K, C, S, L, h₁, h₂, hsp⟩ := h s₁ s₂ hp
  refine ⟨_, _, _, _, h₁.pre, h₂.pre, ?_, h₁.reads, h₁.writes, h₂.reads, h₂.writes, hsp⟩
  simp only [Proof.Aes.expandKeyX86_64, State.withRegions_gpr, State.callEntry_rsp,
    State.callEntry_gpr _ (by decide : Reg.rdi ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rsi ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.rdx ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rcx ≠ .rsp),
    h₁.rdi, h₁.rsi, h₁.rdx, h₁.rcx, h₂.rdi, h₂.rsi, h₂.rdx, h₂.rcx, hsp]
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- What a call of `vg_aes_expand_key_scratch` without a scratch buffer needs:
`KeyCall` without the buffer, `rcx` anything. -/
structure KeyCallF (s : State) (K C : Addr) (L : Nat) : Prop where
  rdi : s.gpr .rdi = K
  rsi : s.gpr .rsi = BitVec.ofNat 64 L
  rdx : s.gpr .rdx = C
  len : L = 16 ∨ L = 24 ∨ L = 32
  kc : (⟨K, L⟩ : Region).Disjoint ⟨C, 240⟩
  stkK : (below (s.gpr .rsp) 8).Disjoint ⟨K, L⟩
  stkC : (below (s.gpr .rsp) 8).Disjoint ⟨C, 240⟩
  reads : Covers ([⟨K, L⟩] ++ [⟨C, 240⟩]) (s.rd ++ s.wr)
  writes : Covers [⟨C, 240⟩] s.wr

/-- What a call of `vg_aes_expand_key_scratch` without a scratch buffer leaves. -/
structure KeyPostF (s : State) (K C : Addr) (L : Nat) (s' : State) : Prop where
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  saved : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r
  frame : Frame [⟨C, 240⟩, below (s.gpr .rsp) 8] s.mem s'.mem
  out : bytesAt s'.mem C (16 * (Spec.Aes.rounds (L / 4) + 1)) = Spec.Aes.expandKey (bytesAt s.mem K L)

theorem KeyCallF.pre {s : State} {K C : Addr} {L : Nat} (h : KeyCallF s K C L) :
    Proof.Aes.X86_64.AesNi.Key.expandKey3X86_64.pre (s.callEntry.withRegions [⟨K, L⟩] [⟨C, 240⟩]) := by
  have hL := toNat_ofNat_lt (show L < 2 ^ 64 by rcases h.len with rfl | rfl | rfl <;> decide)
  simp only [Proof.Aes.X86_64.AesNi.Key.expandKey3X86_64, State.withRegions_gpr, State.withRegions_rd,
    State.withRegions_wr, State.callEntry_rsp, State.callEntry_gpr s (by decide : Reg.rdi ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rsi ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rdx ≠ .rsp),
    h.rdi, h.rsi, h.rdx, hL]
  exact ⟨trivial, trivial, h.stkC, h.len⟩

theorem key_callF (k : KeyImpl) (f : KeyFree k.fn.code) {s : State} {K C : Addr} {L : Nat}
    (h : KeyCallF s K C L) : WP isa (.call k.fn.name k.fn.code) s (KeyPostF s K C L) := by
  have hL := toNat_ofNat_lt (show L < 2 ^ 64 by rcases h.len with rfl | rfl | rfl <;> decide)
  refine WP.call (k := Proof.Aes.X86_64.AesNi.Key.expandKey3X86_64) f.ok k.nosp (by rw [k.depth]; decide)
    (rd := [⟨K, L⟩]) (wr := [⟨C, 240⟩]) h.pre h.reads h.writes ?_
  intro s' hrd hwr hcs hf _ ⟨s₂, hm₂, _, hpost⟩
  rw [k.depth] at hf
  simp only [Proof.Aes.X86_64.AesNi.Key.expandKey3X86_64, Proof.Aes.X86_64.AesNi.expandKeyX86_64,
    State.withRegions_gpr, State.withRegions_mem,
    State.callEntry_gpr s (by decide : Reg.rdi ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rsi ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rdx ≠ .rsp), h.rdi, h.rsi, h.rdx, hL, hm₂] at hpost
  refine ⟨hrd, hwr, hcs, by simpa using hf, ?_⟩
  rw [hpost, bytesAt_frame (callEntry_frame s) (disj_below h.stkK)
    (by rcases h.len with rfl | rfl | rfl <;> decide)]

theorem key_relF (k : KeyImpl) (f : KeyFree k.fn.code) {P : State → State → Prop}
    (h : ∀ s₁ s₂, P s₁ s₂ → ∃ K C : Addr, ∃ L : Nat,
      KeyCallF s₁ K C L ∧ KeyCallF s₂ K C L ∧ s₁.gpr .rsp = s₂.gpr .rsp) :
    RelCT isa P (.call k.fn.name k.fn.code) fun _ _ => True := by
  refine RelCT.callEx f.ok f.ct fun s₁ s₂ hp => ?_
  obtain ⟨K, C, L, h₁, h₂, hsp⟩ := h s₁ s₂ hp
  refine ⟨_, _, _, _, h₁.pre, h₂.pre, ?_, h₁.reads, h₁.writes, h₂.reads, h₂.writes, hsp⟩
  simp only [Proof.Aes.X86_64.AesNi.Key.expandKey3X86_64, State.withRegions_gpr,
    State.callEntry_gpr _ (by decide : Reg.rdi ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rsi ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.rdx ≠ .rsp), h₁.rdi, h₁.rsi, h₁.rdx, h₂.rdi, h₂.rsi, h₂.rdx]
  exact ⟨trivial, trivial, trivial⟩

/-! ## The implementations, together -/

/-- What `Blocks.stitchPart` needs of the loops `code` it runs, besides
their contract: no write of `mxcsr` or `rsp`, no calls, and constant time,
from the registers it keeps public (with `full`, for loops that take all the
blocks). -/
structure Piece (code : Prog isa) (aligned : Bool := false) (full : Bool := false) : Prop where
  mxcsr : code.allInstrs (fun i => !loadsMxcsr i) = true
  spSafe : code.all (fun i => !X86_64.isa.writesSp i) = true
  nosp : code.allInstrs (fun i => !Taint.clobbers i .rsp) = true
  depth : code.depth = 0
  /-- It uses no stack. -/
  xdepth : code.x86_64Depth = 0
  ct : ∃ hc, ((taint.check (Taint.ofRegs [.r11, .rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp])
    (Blocks.stitchPart code aligned full) hc).map fun τ' => (RegSet.ofList [Reg.rsp]).subset τ'.regs &&
      (!false || τ'.flags)) = some true

/-- Loops that interleave counter mode and GHASH on groups of 16 blocks, for
`vg_aes_gcm_encrypt_blocks` and `_decrypt_blocks` (`Gcm.X86_64.Stitch.SPre`).
Their proof is supplied only by the instances that use them (it imports the
algebra of `Proof/Gcm/Poly.lean`). -/
structure StitchImpl where
  /-- What the names of the instances using them end with, after the
  callees' suffixes. -/
  suffix : String
  /-- The CPU features they need beyond the callees'. -/
  features : List String
  enc : Prog isa
  dec : Prog isa
  ok : Gcm.X86_64.Stitch.StitchOk enc dec
  /-- Whether `enc` takes any number of blocks from 16 on (`Blocks.stitchPart`'s
  `full`), and not only multiples of 16. -/
  full : Bool
  okFull : full = true → ∀ s₀, Gcm.X86_64.Stitch.SPre s₀ → WP isa enc s₀ (Gcm.X86_64.Stitch.EPost s₀)
  encP : Piece enc false full
  decP : Piece dec

open Gcm.X86_64.Stitch (CtxMode StitchOkM) in
/-- Loops for a key context of kind `M`, with their proof; with `full`
(`fullD`), the encryption (decryption) loop takes any number of blocks from
16 on, and with `small` (`smallD`), `encS` (`decS`), which `Blocks.fullBody`
runs on fewer than 16 blocks, takes them from 1 on. -/
structure StitchCode (M : CtxMode) (aligned : Bool := false) where
  enc : Prog isa
  dec : Prog isa
  full : Bool
  fullD : Bool
  small : Bool := false
  smallD : Bool := false
  /-- With `small` (`smallD`), whether the loops take fewer than 16 blocks
  only from 5 on, not from 2 (`Blocks.smallMin`), and never a multiple of 4
  to encrypt (`Blocks.skip4`). -/
  small4 : Bool := false
  encS : Prog isa
  decS : Prog isa
  ok : StitchOkM M enc dec (if full then 1 else 16) (if fullD then 1 else 16)
  okS : Gcm.X86_64.Stitch.StitchOkSmall M encS decS (if small then 1 else 16) (if smallD then 1 else 16)
  encP : Piece enc aligned full
  decP : Piece dec aligned fullD
  encPS : Piece encS aligned full
  decPS : Piece decS aligned fullD

/-- Whether the encryption loop of `st`, if any, takes all the blocks. -/
def encFull {M : Gcm.X86_64.Stitch.CtxMode} {aligned : Bool} (st : Option (StitchCode M aligned)) : Bool :=
  st.any (·.full)

/-- Whether the decryption loop of `st`, if any, takes all the blocks. -/
def decFull {M : Gcm.X86_64.Stitch.CtxMode} {aligned : Bool} (st : Option (StitchCode M aligned)) : Bool :=
  st.any (·.fullD)

/-- Whether the encryption loop of `st`, if any, takes fewer blocks than a
group too. -/
def encSmall {M : Gcm.X86_64.Stitch.CtxMode} {aligned : Bool} (st : Option (StitchCode M aligned)) : Bool :=
  st.any (·.small)

/-- Whether the decryption loop of `st`, if any, takes fewer blocks than a
group too. -/
def decSmall {M : Gcm.X86_64.Stitch.CtxMode} {aligned : Bool} (st : Option (StitchCode M aligned)) : Bool :=
  st.any (·.smallD)

/-- Whether the encryption loop of `st`, if any, takes fewer than 16 blocks
only from 4 on. -/
def encSmall4 {M : Gcm.X86_64.Stitch.CtxMode} {aligned : Bool} (st : Option (StitchCode M aligned)) : Bool :=
  st.any (·.small4)

/-- Whether the decryption loop of `st`, if any, takes fewer than 16 blocks
only from 4 on. -/
def decSmall4 {M : Gcm.X86_64.Stitch.CtxMode} {aligned : Bool} (st : Option (StitchCode M aligned)) : Bool :=
  st.any (·.small4)

open Gcm.X86_64.Stitch (CtxMode StitchOkM) in
/-- The loops `st` meet their contracts for a key context of kind `M`. -/
theorem StitchImpl.okM (st : StitchImpl) (M : CtxMode) :
    StitchOkM M st.enc st.dec (if st.full then 1 else 16) := by
  by_cases h : st.full = true
  · rw [ite_eq_left h]
    exact ⟨fun s₀ hp _ => st.okFull h s₀ hp.base, (st.ok.toM M).2⟩
  · rw [ite_eq_right h]
    exact st.ok.toM M

open Gcm.X86_64.Stitch (CtxMode) in
/-- The loops `st`, for a key context of kind `M` (they read only its first
256 bytes). -/
def StitchImpl.code (st : StitchImpl) (M : CtxMode) : StitchCode M :=
  ⟨st.enc, st.dec, st.full, false, false, false, false, st.enc, st.dec, st.okM M,
    Gcm.X86_64.Stitch.StitchOkSmall.of16 M st.enc st.dec, st.encP, st.decP, st.encP, st.decP⟩

namespace StitchImpl

theorem encFull_code (st : Option StitchImpl) (M : Gcm.X86_64.Stitch.CtxMode) :
    encFull (st.map (·.code M)) = st.any (·.full) := by cases st <;> rfl

theorem decFull_code (st : Option StitchImpl) (M : Gcm.X86_64.Stitch.CtxMode) :
    decFull (st.map (·.code M)) = false := by cases st <;> rfl

theorem encSmall_code (st : Option StitchImpl) (M : Gcm.X86_64.Stitch.CtxMode) :
    encSmall (st.map (·.code M)) = false := by cases st <;> rfl

theorem decSmall_code (st : Option StitchImpl) (M : Gcm.X86_64.Stitch.CtxMode) :
    decSmall (st.map (·.code M)) = false := by cases st <;> rfl

/-- A property of `Blocks.blocks` for the loops of `st`, from its three
shapes: no loops, loops taking the first `16 ⌊n / 16⌋` blocks, and loops
taking all of them (from 2 on, if `h`). -/
theorem blocks_cases {α : Type} {dec : Bool} (st : Option α) (f fs : α → Prog isa) (g h k : α → Bool) (aligned : Bool)
    (first second : Prog isa) (P : Prog isa → Prop)
    (hnone : P (Blocks.blocks none first second aligned (dec := dec)))
    (hpart : ∀ i b c, g i = false → P (Blocks.blocks (some (f i)) first second aligned false b c (some (fs i)) dec))
    (hfull : ∀ i b c, g i = true → P (Blocks.blocks (some (f i)) first second aligned true b c (some (fs i)) dec)) :
    P (Blocks.blocks (st.map f) first second aligned (st.any g) (st.any h) (st.any k) (st.map fs) dec) := by
  rcases st with _ | i
  · exact hnone
  · cases e : g i
    · simpa [Option.map, Option.any, e] using hpart i (h i) (k i) e
    · simpa [Option.map, Option.any, e] using hfull i (h i) (k i) e

end StitchImpl

/-- A loop that takes `seal_split`'s whole groups at `src` and at `dst` in one
pass (`SealSplit.prefixN`), inline: on 256-bit registers (`StitchR.encN`) or
512-bit ones (`StitchZHTo.encN`). -/
inductive OnePassName where
  | r
  | z
  deriving DecidableEq

/-- What an AES-GCM function calls: an implementation of `vg_aes_ctr32`, the
`vg_aes_expand_key_scratch` for the same CPUs, and one of `vg_ghash`. -/
structure GcmImpl where
  ctr : Ctr32Impl
  key : KeyImpl
  gh : GhashImpl
  /-- The loops with which `vg_aes_gcm_encrypt_blocks` and `_decrypt_blocks`
  interleave counter mode and GHASH, if any. -/
  stitch : Option StitchImpl := none
  /-- The loops for a key context of `vg_aes_gcm_init_precomputed`, if any. -/
  stitchP : Option (StitchCode Gcm.X86_64.Stitch.CtxMode.powers) := none
  /-- Whether `seal` and `open` take the short path for short inputs
  (`Impl/AesGcm/X86_64/Short.lean`), which needs the CPU features of the
  loops on 512-bit registers. -/
  short : Bool := false
  /-- Whether `seal` (when not `short`) ends without calls
  (`Impl/AesGcm/X86_64/SealFin.lean`), which needs AES-NI, PCLMULQDQ and
  AVX. -/
  fin : Bool := false
  /-- The loop with which `seal_split`'s path for TLS records takes the whole
  groups at `src` and at `dst` in one pass (`SealSplit.prefixN`), if any. -/
  onePass : Option OnePassName := none

namespace GcmImpl

variable (v : GcmImpl)

/-- What the names of the functions calling `vg_ghash` end with. -/
def suffix : String := v.ctr.suffix ++ v.gh.suffix ++ (v.stitch.map (·.suffix)).getD ""

def encryptBase (v : GcmImpl) (st : Option StitchImpl) : Prog isa :=
  match st with
  | none => Blocks.encryptSeparate ⟨v.ctr.ctrTo.callee.name, v.ctr.ctrTo.callee.code⟩ v.gh.fn
  | some p => Blocks.encrypt ⟨v.ctr.callee.name, v.ctr.callee.code⟩ v.gh.fn (some p.enc) false p.full

def callees : Callees :=
  ⟨⟨v.ctr.callee.name, v.ctr.callee.code⟩, v.key.fn, v.gh.fn,
    ⟨"vg_aes_gcm_encrypt_blocks" ++ v.suffix,
      v.encryptBase v.stitch⟩,
    ⟨"vg_aes_gcm_decrypt_blocks" ++ v.suffix,
      Impl.AesGcm.X86_64.Blocks.decrypt ⟨v.ctr.callee.name, v.ctr.callee.code⟩ v.gh.fn (v.stitch.map (·.dec))⟩⟩

end GcmImpl

/-- The implementations of `vg_ghash`, by name, as the variants of `AesGcm`
choose them (`GcmVariant`, `Variant.lean`). `GhashName.impl`, in `GhashImpls.lean`, gives
their `GhashImpl`s, whose proofs import the algebra of `Proof/Gcm/Poly.lean`,
which the variants then need not import. -/
inductive GhashName where
  | scalar
  | pclmul
  | vpclmul

end VG.Proof.AesGcm.X86_64
