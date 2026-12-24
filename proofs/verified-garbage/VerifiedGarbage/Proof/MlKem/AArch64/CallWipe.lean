module

public import VerifiedGarbage.Impl.MlKem.AArch64.Wipe
public import VerifiedGarbage.Impl.MlKem.AArch64.Fn
public import VerifiedGarbage.Proof.Framework.AArch64.CallWipeConsts
public import VerifiedGarbage.Proof.Sha3.AArch64.EntryS
public import VerifiedGarbage.Proof.Framework.AArch64.Depth
public import VerifiedGarbage.Proof.Sha3.AArch64.Variant
public import VerifiedGarbage.Proof.MlKem.AArch64.KemCommon
public import VerifiedGarbage.Proof.MlKem.AArch64.Encaps
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.Encrypt
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.KemMatrixTiming
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.TableApart
public import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Cover
public import VerifiedGarbage.Proof.MlKem.Scrubbed
public import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Top
import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Readonly
public import VerifiedGarbage.Proof.MlKem.AArch64.Dot.Table
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Call
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.Proof.MlKem.EncapsHSat
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Hole
public import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Prf
import VerifiedGarbage.Proof.MlKem.AArch64.PrimCall
import VerifiedGarbage.Proof.Framework.AArch64.DepthFill
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Zeroize.AArch64Wide
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.SigEval
meta import VerifiedGarbage.Proof.Framework.Sig
public meta import Lean.Elab.Tactic.ElabTerm
public import VerifiedGarbage.Impl.MlKem.AArch64.Kem
public import VerifiedGarbage.Impl.MlKem1024.AArch64.KeyGen
public import VerifiedGarbage.Impl.MlKem.AArch64.Kem16P
public import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Verified
import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.ShapesCorrect
meta import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Prf
meta import VerifiedGarbage.Impl.MlKem.AArch64.Kem16P
meta import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Hole
meta import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Verified
meta import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.ShapesCorrect
meta import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Top
meta import VerifiedGarbage.Proof.Framework.AArch64.DepthFill
meta import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.MatrixTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.EncapsTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.PairTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.BeginTiming
import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
import VerifiedGarbage.Proof.Framework.AArch64.Syms
public import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Interface
public import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Correct
public import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Matrix
import Mathlib.Data.Nat.Cast.Order.Ring
import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.Encrypt
meta import VerifiedGarbage.Proof.MlKem.AArch64.Encaps
import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.TableApart
public import VerifiedGarbage.Impl.MlKem.AArch64.Hybrid
public import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Layout
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.PrfUsing
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.Tables
public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.Matrix
import VerifiedGarbage.Impl.MlKem.AArch64.Kem16
public import VerifiedGarbage.Impl.MlKem.AArch64.Lay
public import VerifiedGarbage.Proof.MlKem.AArch64.Lay
public import VerifiedGarbage.TCB.Artifact
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.MatrixTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.EncapsTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.PairTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.BeginTiming
meta import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
meta import VerifiedGarbage.Proof.Framework.AArch64.Syms
meta import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Interface
meta import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Correct
meta import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Matrix
meta import Mathlib.Data.Nat.Cast.Order.Ring
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.Encrypt
meta import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.TableApart
meta import VerifiedGarbage.Impl.MlKem.AArch64.Hybrid
meta import VerifiedGarbage.Proof.MlKem.AArch64.Noise.Layout
meta import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.PrfUsing
meta import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.Tables
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.Matrix
meta import VerifiedGarbage.Impl.MlKem.AArch64.Kem16
meta import VerifiedGarbage.Impl.MlKem.AArch64.Lay
meta import VerifiedGarbage.Proof.MlKem.AArch64.Dot.Table
meta import VerifiedGarbage.Proof.MlKem.AArch64.KemCommon
meta import VerifiedGarbage.Proof.MlKem.AArch64.Lay
meta import VerifiedGarbage.TCB.Artifact

/-! ### `MlKem.AArch64.Kem16P.EncapsFinal`, which only this module used -/

section

/-! ### `MlKem.AArch64.Kem16P.EncapsTop`, which only this module used -/

section

/-! ### `MlKem.AArch64.Kem16P.Encaps`, which this module and modules that import it used -/

section

/-! ### `MlKem.AArch64.Kem16.Encaps`, which this module and modules that import it used -/

section

/-! # The 16-bit hashing encapsulation's postcondition

`DoneW` and `post_ofW`: what the noise, `u`, `v` and the epilogue leave, and
the encapsulation's postcondition from it (for `Kem16P/Encaps.lean`). -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Encaps
open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Kem
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem
variable {P : KemLay}

/-- What the function leaves, with `Â` stored with 16 bits. -/
structure DoneW (P : KemLay) (s₀ : State) (mB : Mem) (v : BitVec 64) (s : State) : Prop where
  abi : abiPreserved s₀ s
  x0 : s.gpr .x0 = v
  key : bytesAt s.mem (kA s₀ 2) 32 = (gE P s₀).1
  ct : bytesAt s.mem (kA s₀ 3) P.ctLen = KPke.ct P.params (aMW true P (enL P) s₀ mB) (ekE P s₀) (mE s₀) (gE P s₀).2

theorem post_ofW {s₀ sB s' : State} {mA : Mem} (hB : BInvW true P (enL P) s₀ mA (rhoE P s₀) (P.k * P.k) sB)
    (hD : DoneW P s₀ sB.mem (sB.gpr .x24) s') : (encapsAArch64 P).post s₀ s' := by
  show Outcome (fun iters => encapsInternal P.params iters (bytesAt s₀.mem (s₀.gpr .x0) P.ekLen)
    (bytesAt s₀.mem (s₀.gpr .x1) 32)) ((s'.gpr .x0).setWidth 32)
    (bytesAt s'.mem (s₀.gpr .x2) 32, bytesAt s'.mem (s₀.gpr .x3) P.ctLen)
  have key : bytesAt s'.mem (s₀.gpr .x2) 32 = (gE P s₀).1 := hD.key
  have ct : bytesAt s'.mem (s₀.gpr .x3) P.ctLen =
      KPke.ct P.params (aMW true P (enL P) s₀ sB.mem) (ekE P s₀) (mE s₀) (gE P s₀).2 := hD.ct
  rw [key, ct, hD.x0]
  rcases hB.outcome with ⟨h1, hs⟩ | ⟨h0, i, hi, j, hj, hn⟩
  · rw [h1]
    refine .inl ⟨rfl, 280, ?_⟩
    show encapsInternal P.params 280 (ekE P s₀) (mE s₀) = _
    rw [KPke.encapsInternal_eq, KPke.kpkeEncrypt_some (p := P.params) ⟨rfl, rfl⟩
      (a := aMW true P (enL P) s₀ sB.mem) fun i hi j hj => hs i hi j hj]
    rfl
  · rw [h0]
    refine .inr ⟨rfl, ?_⟩
    show encapsInternal P.params 280 (ekE P s₀) (mE s₀) = none
    rw [KPke.encapsInternal_eq, KPke.kpkeEncrypt_none (p := P.params) hi hj hn]
    rfl

end VG.Proof.MlKem.AArch64.Encaps

end

end

/-! # The encapsulation computing PRF outputs in the matrix is correct

`using_correctP`: `Kem16P.encaps`: the pairs hashing `ek`, `G`, the pairs and
the singleton computing PRF outputs (`matrixP_ok`), then the noise from their
buffers, `u` and `v` (`encrypt_restP`). -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem16P
variable {sha3 : Bool}

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Kem
open VG.Proof.MlKem.AArch64.Encaps
open VG.Proof.MlKem.AArch64.Hybrid (Stk128 MT3 HashOk HInvW AfterTN tailHN_ok mb_bW3 ekM SrcOk
  ekM_ok ekM_base TStk WP.tables128 startH_ok)
open VG.Proof.MlKem.AArch64.Optimized
open VG.Spec.Sha3 (stateAt bytesAt)
open VG.Spec.MlKem
open VG.Proof.MlKem

variable {P : KemLay} {prf : Nat→Nat→Prog isa}

/-- What `G` leaves: the key, `r` and `m`. -/
def GOk (P : KemLay) (s₀ : State) (m : Mem) : Prop :=
  bytesAt m (kA s₀ 2) 32 = (gE P s₀).1 ∧ bytesAt m (sA (enL P) s₀ RB) 32 = (gE P s₀).2 ∧
  bytesAt m (sA (enL P) s₀ MB) 32 = mE s₀

/-- The key is apart from `scratch`. -/
theorem key_scr {s₀ : State} (hp : Pre P (enL P) s₀) {o l : Nat} (f : o + l ≤ (enL P).len 4) :
    Region.Disjoint ⟨kA s₀ 2, 32⟩ (R (kA s₀) 4 o l) :=
  (hp.args.disj 2 (by enk) 4 (by enk) (by decide) (.inl (by enk))).sub_right (R.sub f)

/-- The key, `r` and `m` are apart from what the matrix writes after `G`. -/
theorem gok_frame {s₀ : State} (hp : Pre P (enL P) s₀) (hk : Stk128 P (enL P) s₀) {m m' : Mem}
    (h : GOk P s₀ m) (hf : Frame (bWP P (enL P) s₀) m m') : GOk P s₀ m' := by
  have hw := hp.wf
  refine ⟨?_, ?_, ?_⟩
  · rw [bytesAt_frame hf (fun r hr => ?_) (by decide)]; exact h.1
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact key_far hp (.inl hr)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact key_scr hp (hp.fs (by lom))
        · exact ((hk.args 2 (by enk)).symm.sub_left (fun _ h => h))
    · rw [List.mem_singleton.mp hr]; exact key_scr hp (hp.fs (by lom))
  · rw [bytesAt_frame hf (r_far hp hk) (by decide)]; exact h.2.1
  · rw [bytesAt_frame hf (fun r hr => ?_) (by decide)]; exact h.2.2
    rcases List.mem_append.mp hr with hr | hr
    · exact mb_bW3 hp hk r hr
    · rw [List.mem_singleton.mp hr]; exact sdisj hp (by lom) (by lom) (by lom)

/-- **`G`** after the pairs hashing `ek`: the key, `r` and `m`, and the paired
matrix's invariant from the memory `G` leaves. -/
theorem gStep_ok (hash : FixedHash.HashFn) {nm : String}
    (hG : FixedHash.HashCorrect hash nm .x28 KEM.ST KEM.WK 72 6 [⟨.x28,KEM.MB,32⟩,⟨.x28,KEM.HB,32⟩]
      [⟨.x26,0,32⟩,⟨.x28,KEM.RB,32⟩]) {s₀ u : State} (hp : Pre P (enL P) s₀) (hk : Stk128 P (enL P) s₀)
    (ho : HashOk P (Impl.MlKem.AArch64.Hybrid.ekSrc P)) (tables : Tables s₀) {mA : Mem} {ρ : List Byte}
    (hmA : bytesAt mA (sA (enL P) s₀ MB) 32 = mE s₀)
    (hu : HInvW true P (enL P) (ekM P) s₀ mA ρ (ekE P s₀)
      (2 * Impl.MlKem.AArch64.Hybrid.hashPairs (ekM P).S) (Impl.MlKem.AArch64.Hybrid.hashPairs (ekM P).S) u)
    (mu : MT3 P (enL P) s₀ u) (su : u.syms = s₀.syms) (hd : Proof.Sha3.AArch64.D8 nm s₀) :
    WP isa (Impl.MlKem.AArch64.Kem16P.gAt hash) u fun v => GOk P s₀ v.mem ∧
      PInvW true P (enL P) s₀ v.mem ρ (2 * Impl.MlKem.AArch64.Hybrid.hashPairs (ekM P).S) 0 v ∧
      MT3 P (enL P) s₀ v := by
  have hw := hp.wf
  have hm : bytesAt u.mem (sA (enL P) s₀ MB) 32 = mE s₀ := by
    rw [bytesAt_frame hu.fr (mb_bW3 hp hk) (by decide)]; exact hmA
  have hst := hu.hash
  rw [Hybrid.hstate_done (by
    have h3 : (P.ekLen / 136 + 1) % 3 = 0 := ho.three
    have : (ekE P s₀).length = P.ekLen := bytesAt_length _ _ _
    simp only [Impl.MlKem.AArch64.Hybrid.hashPairs, Impl.MlKem.AArch64.Hybrid.blocks, ekM,
      Impl.MlKem.AArch64.Hybrid.ekSrc]
    omega_using [h3, this])] at hst
  refine WP.mono_syms (tailHN_ok hash hG hp (by
      have := ho.pairs
      simp only [ekM]; omega_using [this]) hu.b hm hst (hd.of hu.b.kb.vcs su)) fun v ⟨hv, fv⟩ sv => ?_
  -- The rejection table is apart from what `G` writes.
  have key : (Region.mk (u.syms "VG_MLKEM_REJ_SHUFFLE") 4096).Disjoint
      ⟨kA s₀ ((enL P).slot 1) + BitVec.ofNat 64 0, 32⟩ := by
    rw [su]
    refine apart_of_covers tables.shuffleApart ?_
    have c := cov_w hp hu.b.kb (b := 2) (o := 0) (l := 32) ⟨by enk, by enk⟩ (by enk)
    rw [hu.b.kb.wr] at c
    exact c
  have art : Rej8.TableArtifact v.mem (u.syms "VG_MLKEM_REJ_SHUFFLE") :=
    mu.t.artifact.frame fv fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · rw [List.mem_singleton.mp hr]
        exact mu.t.apart.sub_right (scratch_sub hp (o := HB) (l := 32) (by lom))
      · rcases mem5 hr with rfl | rfl | rfl | rfl | rfl
        · exact mu.t.apart.sub_right (scratch_sub hp (o := KEM.ST) (l := 200) (by lom))
        · exact mu.t.apart.sub_right (scratch_sub hp (o := WK) (l := 640) (by lom))
        · exact mu.stk.sub_right (below_sub (by decide) (by decide))
        · exact key
        · exact mu.t.apart.sub_right (scratch_sub hp (o := RB) (l := 32) (by lom))
  exact ⟨⟨hv.key, hv.r, hv.m⟩, ⟨hv.b, Frame.refl _ _, fun N hN => absurd hN (Nat.not_lt_zero _)⟩,
    ⟨by rw [sv]; exact art, by rw [sv, hv.b.kb.rd, hv.b.kb.wr, ← hu.b.kb.rd, ← hu.b.kb.wr]; exact mu.t.readable,
      by rw [sv]; exact mu.t.apart⟩, by rw [sv]; exact mu.stk⟩

/-- **The encapsulation computing PRF outputs in the matrix is correct.** -/
theorem using_correctP (hash : FixedHash.HashFn) {nm : String} (valid : PrfValidW P (enL P) prf nm)
    (hG : FixedHash.HashCorrect hash nm .x28 KEM.ST KEM.WK 72 6 [⟨.x28,KEM.MB,32⟩,⟨.x28,KEM.HB,32⟩]
      [⟨.x26,0,32⟩,⟨.x28,KEM.RB,32⟩]) {s₀ : State} (hp : Pre P (enL P) s₀) (hk : Stk128 P (enL P) s₀)
    (hs : SrcOk (Impl.MlKem.AArch64.Hybrid.ekSrc P))
    (ho : HashOk P (Impl.MlKem.AArch64.Hybrid.ekSrc P)) (hr : Noise.Room P) (hc : Calls P) (tables : Tables s₀)
    (ts : TStk s₀)
    (hpl : 2 * P.k ≤ Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Hybrid.ekSrc P)))
    (hfin : finalCount P (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Hybrid.ekSrc P)) =
      Impl.MlKem.AArch64.Kem16P.placed P
        (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Hybrid.ekSrc P)))
    (depthM : (Impl.MlKem.AArch64.Kem16P.matrixP sha3 P (Impl.MlKem.AArch64.Hybrid.ekSrc P)
      (Impl.MlKem.AArch64.Kem16P.gAt hash)).aarch64Depth ≤ 8) (h8d : Proof.Sha3.AArch64.D8 nm s₀) :
    WP isa (Impl.MlKem.AArch64.Kem16P.encaps sha3 hash prf P) s₀ fun t =>
      abiPreserved s₀ t ∧ (encapsAArch64 P).post s₀ t := by
  have hw := hp.wf
  refine WP.seq (WP.mono_syms (WP.tablesDepth (startH_ok hp) tables
    (by unfold Impl.MlKem.AArch64.Hybrid.startH; exact Nat.zero_le _)) fun uA ⟨hA, ta⟩ syA => ?_)
  have tsA : TStk uA := ts.of syA (by rw [hA.kb.sp])
  have mt : MT3 P (enL P) s₀ uA := ⟨matrix_table_of_kb hp hA.kb ta, by rw [← hA.kb.sp]; exact tsA.shuffle⟩
  have h0 : HInvW true P (enL P) (ekM P) s₀ uA.mem (rhoE P s₀) (ekE P s₀) 0 0 uA :=
    ⟨BInvW.zero hA.kb hA.x24 hA.rho, Frame.refl _ _, by rw [Hybrid.hstate_zero]; exact hA.zero,
      by rw [ekM_base]; exact hA.kb.ro 0 (show 0 < 2 by decide)⟩
  -- The matrix, with `G` after the pairs hashing `ek`.
  refine WP.seq (WP.mono_syms (WP.tables128 (matrixP_ok (sha3 := sha3) (M := ekM P) hp hk (ekM_ok hp hk hs) ho h0 mt
    fun u hu mu su => gStep_ok hash hG hp hk ho tables hA.m hu mu (su.trans syA) h8d)
    ta tsA depthM) fun uB ⟨⟨mG, gG, hB, _⟩, tb⟩ syB => ?_)
  -- The noise, `u`, `v` and the epilogue.
  have gB : GOk P s₀ uB.mem := gok_frame hp hk gG hB.fr
  have e0 : EInvW true P (enL P) s₀ 2 0 uB.mem uB.mem (uB.gpr .x24) (gE P s₀).2 (mE s₀) 0 0 uB :=
    ⟨hB.b.kb, rfl, gB.2.1, gB.2.2, fun i hi j hj => ⟨hB.b.reduced hi hj, rfl⟩,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩
  have hprf : ∀ N < min (Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Hybrid.ekSrc P))) (Impl.MlKem.AArch64.Kem16P.prfs P),
      PrfAt P (enL P) s₀ uB.mem uB.mem N := fun N hN => by
    have pr := hB.prf N (by simp only [ekM] at hfin ⊢; rw [hfin]; omega_using [hN])
    show Noise.Rate128 _ _ _
    rw [seed_mA hp hk hB.fr]
    exact pr
  refine WP.seq (WP.mono (encrypt_rest_call valid hp hr hc encArgs hpl (T := ekT (ekE P s₀)) (ekT_eq s₀)
    tb.transforms e0 tb.gamma tb.gammaRead tb.gammaApart tb.gammaStack hprf
    (h8d.of hB.b.kb.vcs (syB.trans syA)))
    fun s₁ e₁ => ?_)
  refine WP.mono (epilogue_ok hp e₁.kb) fun s' ⟨abi, x0, hm⟩ => ⟨abi, post_ofW hB.b ⟨abi, by rw [x0, e₁.x24], ?_, ?_⟩⟩
  · rw [hm, bytesAt_frame e₁.fr (fun r hh => ?_) (by decide)]
    · exact gB.1
    have hw := hp.wf
    rcases List.mem_cons.mp hh with rfl | hh
    · exact key_scr hp (rest_fits hp hr)
    rcases List.mem_append.mp hh with hr' | hh
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl
      · exact key_scr hp (hp.fs (by lom))
      · exact key_scr hp (hp.fs (by lom))
      · refine key_scr hp ?_
        show _ ≤ P.scl
        have := Noise.noise_fits (P := P) hr (i := P.k - 1) (by have := hw.facts; omega_using [this])
        simp only [Impl.MlKem.AArch64.Noise.noiseOff] at this ⊢; have := hw.facts; omega_arith
    · exact key_far hp (.inr hh)
  · rw [hm]
    exact ct_at (U := fun i => compressEncode P.du (KPke.encU P.params (aMW true P (enL P) s₀ uB.mem) (gE P s₀).2 i))
      (fun i hi => by have := e₁.u i hi; rwa [Nat.zero_add] at this) (by have := e₁.v; rwa [Nat.zero_add] at this)

end VG.Proof.MlKem.AArch64.Kem16P

end

end

/-! # The encapsulation computing PRF outputs in the matrix is constant time

`encapsP_ct`: `Kem16P.encaps` is constant time: the first phase, `G` and the
rest by the taint analyses, the matrix around `G` by `matrixP_relCT`. -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem16P
variable {sha3 : Bool}

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KEM VG.Proof.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Kem
open VG.Proof.MlKem.AArch64.Encaps (enL ekE rhoE mE)
open VG.Proof.MlKem.AArch64.Hybrid (Stk128 MT3 HInvW HashOk SrcOk Same ekM ekM_ok ekM_base TStk
  encapsAArch64S entryContractS preS entryS_tables entryS_symbols startH_ok)
open VG.Proof.MlKem.AArch64.Optimized
open VG.Proof.MlKem
open VG.Spec.Sha3 (bytesAt)

variable {P : KemLay}

/-- The first phase, with what the matrix and `G` need. -/
theorem prefixP {s₀ : State} (hp : Pre P (enL P) s₀) (tables : Tables s₀) (ts : TStk s₀) :
    WP isa (Impl.MlKem.AArch64.Hybrid.startH P) s₀ fun t =>
      HInvW true P (enL P) (ekM P) s₀ t.mem (rhoE P s₀) (ekE P s₀) 0 0 t ∧ MT3 P (enL P) s₀ t ∧
      bytesAt t.mem (sA (enL P) s₀ MB) 32 = mE s₀ := by
  refine WP.mono_syms (WP.tablesDepth (startH_ok hp) tables
    (by unfold Impl.MlKem.AArch64.Hybrid.startH; exact Nat.zero_le _)) fun t ⟨hA, ta⟩ sy => ?_
  have tsA : TStk t := ts.of sy (by rw [hA.kb.sp])
  exact ⟨⟨BInvW.zero hA.kb hA.x24 hA.rho, Frame.refl _ _, by rw [Hybrid.hstate_zero]; exact hA.zero,
      by rw [ekM_base]; exact hA.kb.ro 0 (show 0 < 2 by decide)⟩,
    ⟨matrix_table_of_kb hp hA.kb ta, by rw [← hA.kb.sp]; exact tsA.shuffle⟩, hA.m⟩

/-- **The encapsulation computing PRF outputs in the matrix is constant time.** -/
theorem encapsP_ct (hash : FixedHash.HashFn) (prf : Nat → Nat → Prog isa) (hw : P.Wf) {nm : String}
    (hG : FixedHash.HashCorrect hash nm .x28 KEM.ST KEM.WK 72 6 [⟨.x28,KEM.MB,32⟩,⟨.x28,KEM.HB,32⟩]
      [⟨.x26,0,32⟩,⟨.x28,KEM.RB,32⟩])
    (hsrc : SrcOk (Impl.MlKem.AArch64.Hybrid.ekSrc P)) (ho : HashOk P (Impl.MlKem.AArch64.Hybrid.ekSrc P))
    (habs : ∀ blk, 136 * blk < (Impl.MlKem.AArch64.Hybrid.ekSrc P).len → ∃ h,
      (taint.check (Taint.ofRegs [(Impl.MlKem.AArch64.Hybrid.ekSrc P).r, .x28])
        (.block (Impl.MlKem.AArch64.Hybrid.absorbBlock (Impl.MlKem.AArch64.Hybrid.ekSrc P) blk)) h).isSome = true)
    (ha : ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x0,.x1,.x2,.x3,.x4])
      (Impl.MlKem.AArch64.Hybrid.startH P) h).isSome = true)
    (qg : Code.IcallsP (· = nm) (Impl.MlKem.AArch64.Kem16P.gAt hash))
    (qc : Code.IcallsP (· = nm) (.seq (Impl.MlKem.AArch64.Kem16P.encryptRestCall prf P
          (Impl.MlKem.AArch64.Kem16P.placed P (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Hybrid.ekSrc P)))
          .x25 0 .x27 0) (.block P.kemEpilogue)))
    (hg : ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x25,.x26,.x27,.x28])
      (Code.eraseI (Impl.MlKem.AArch64.Kem16P.gAt hash)) h).isSome = true)
    (hc : ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x25,.x26,.x27,.x28])
      (Code.eraseI (.seq (Impl.MlKem.AArch64.Kem16P.encryptRestCall prf P
        (Impl.MlKem.AArch64.Kem16P.placed P (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Hybrid.ekSrc P)))
        .x25 0 .x27 0) (.block P.kemEpilogue))) h).isSome = true) :
    ConstantTime isa (Proof.Sha3.AArch64.Contract.d8 nm (entryContractS (encapsAArch64S P))).pre
      (Proof.Sha3.AArch64.Contract.d8 nm (entryContractS (encapsAArch64S P))).pub
      (Impl.MlKem.AArch64.Kem16P.encaps sha3 hash prf P) := by
  intro s u tr ur t v ⟨hs, ds⟩ ⟨hu, du⟩ ⟨hpub, called⟩ et eu
  have ss := preS hs.1
  have su := preS hu.1
  have ps := kem_unstrip (Encaps.pre_of hw ss.1)
  have pu := kem_unstrip (Encaps.pre_of hw su.1)
  have rs : ∀ r ∈ [Reg.x0,.x1,.x2,.x3,.x4], s.gpr r = u.gpr r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hpub.1.1
    · exact hpub.1.2.1
    · exact hpub.1.2.2.1
    · exact hpub.1.2.2.2.1
    · exact hpub.1.2.2.2.2.1
  have ptr : ∀ i < 4, kA s ((enL P).slot i) = kA u ((enL P).slot i) := by
    intro i hi
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      exact rs _ (by simp [enL, argReg])
  have sp : s.sp = u.sp := hpub.1.2.2.2.2.2.1
  have rho : rhoE P s = rhoE P u := map_toNat_inj hpub.1.2.2.2.2.2.2
  have sym := entryS_symbols hpub
  have sm : Same (enL P) (ekM P) s u := ⟨ptr 3 (by decide), by rw [ekM_base, ekM_base]; exact ptr 0 (by decide), sp⟩
  have ts := entryS_tables hs
  have tu := entryS_tables hu
  have ks : Stk128 P (enL P) s := ⟨ss.2.sp, ss.2.args⟩
  have ku : Stk128 P (enL P) u := ⟨su.2.sp, su.2.args⟩
  have ac := VectorTaint.relRegs [.x0,.x1,.x2,.x3,.x4]
    (P := fun a b => a = s ∧ b = u) (fun a b ⟨ha, hb⟩ => by subst a; subst b; exact ⟨sp, rs⟩) ha.choose_spec
  -- Pointers both runs agree on.
  have regs : ∀ {a b : State}, KB P (enL P) s a → KB P (enL P) u b →
      ∀ r ∈ [Reg.x25,.x26,.x27,.x28], a.gpr r = b.gpr r := by
    intro a b ha hb r hr
    rcases mem4 hr with rfl | rfl | rfl | rfl
    · rw [ha.x25, hb.x25, ptr 0 (by decide)]
    · rw [ha.x26, hb.x26, ptr 1 (by decide)]
    · rw [ha.x27, hb.x27, ptr 2 (by decide)]
    · rw [ha.x28, hb.x28, ptr 3 (by decide)]
  -- The first phase.
  obtain ⟨sA, ta, tb, rfl, ea, eb⟩ := Paired.seq_parts et
  obtain ⟨uA, ua, ub, rfl, fa, fb⟩ := Paired.seq_parts eu
  have aeq := (ac _ _ _ _ _ _ ⟨rfl, rfl⟩ ea fa).1
  have hsA := Paired.exec_post (prefixP ps ts.1 ts.2) ea
  have huA := Paired.exec_post (prefixP pu tu.1 tu.2) fa
  rw [← rho] at huA
  -- `G`, between the pairs hashing `ek` and those computing PRF outputs.
  have between : RelCT isa (fun a b => Hybrid.HRel true P (enL P) (ekM P) s u sA.mem uA.mem (rhoE P s)
      (ekE P s) (ekE P u) (2 * Impl.MlKem.AArch64.Hybrid.hashPairs (ekM P).S)
      (Impl.MlKem.AArch64.Hybrid.hashPairs (ekM P).S) a b ∧ a.syms = sA.syms ∧ b.syms = uA.syms)
      (Impl.MlKem.AArch64.Kem16P.gAt hash)
      (PRel P (enL P) s u (rhoE P s) (2 * Impl.MlKem.AArch64.Hybrid.hashPairs (ekM P).S) 0) := by
    intro a b tr' ur' a' b' h ea' eb'
    have ga := Paired.exec_post (gStep_ok hash hG ps ks ho ts.1 hsA.2.2 h.1.1 h.1.2.2.1
      (h.2.1.trans (Exec.syms ea)) ds) ea'
    have gb := Paired.exec_post (gStep_ok hash hG pu ku ho tu.1 huA.2.2 h.1.2.1 h.1.2.2.2.1
      (h.2.2.trans (Exec.syms fa)) du) eb'
    refine ⟨symbol_taintI [.x25,.x26,.x27,.x28] (Q := (· = nm)) (by rw [h.1.1.b.kb.sp, h.1.2.1.b.kb.sp, sm.sp])
      (regs h.1.1.b.kb h.1.2.1.b.kb)
      (fun name hn => by rw [h.2.1, h.2.2, Exec.syms ea, Exec.syms fa]; exact sym.2 name hn)
      (fun n hn => by subst hn; rw [h.2.1, h.2.2, Exec.syms ea, Exec.syms fa]; exact called) qg hg ea' eb',
      ⟨_, ga.2.1⟩, ⟨_, gb.2.1⟩, ga.2.2, gb.2.2, ?_⟩
    rw [Exec.syms ea', Exec.syms eb']; exact h.1.2.2.2.2
  -- The matrix.
  obtain ⟨sB, tc, td, rfl, ec, ed⟩ := Paired.seq_parts eb
  obtain ⟨uB, uc, ud, rfl, fc, fd⟩ := Paired.seq_parts fb
  have bm := matrixP_relCT (sha3 := sha3) ps pu ks ku (ekM_ok ps ks hsrc) (ekM_ok pu ku hsrc) sm ho habs between
    _ _ _ _ _ _ ⟨⟨hsA.1, huA.1, hsA.2.1, huA.2.1, by rw [Exec.syms ea, Exec.syms fa]; exact sym.1⟩, rfl, rfl⟩ ec fc
  obtain ⟨⟨_, bs⟩, ⟨_, bu⟩, _⟩ := bm.2
  -- The rest.
  have ceq := symbol_taintI [.x25,.x26,.x27,.x28] (Q := (· = nm)) (by rw [bs.b.kb.sp, bu.b.kb.sp, sm.sp])
    (regs bs.b.kb bu.b.kb)
    (fun name hn => by rw [Exec.syms ec, Exec.syms fc, Exec.syms ea, Exec.syms fa]; exact sym.2 name hn)
    (fun n hn => by subst hn; rw [Exec.syms ec, Exec.syms fc, Exec.syms ea, Exec.syms fa]; exact called) qc hc ed fd
  exact by rw [aeq, bm.1, ceq]

end VG.Proof.MlKem.AArch64.Kem16P

end

end

/-!
# `vg_mlkem768_encaps` and `vg_mlkem1024_encaps` computing PRF outputs in the matrix

The instances of `using_correctP` and `encapsP_ct` for ML-KEM-768 and
ML-KEM-1024, with the taint analyses of `G` and of the rest of the code
decided on each, and their contract (`Hybrid/Final.lean`).
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem16P
variable {sha3 : Bool}

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Proof.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Kem
open VG.Proof.MlKem.AArch64.Optimized
open VG.Proof.MlKem.AArch64.Hybrid (encapsAArch64S entryContractS preS entryS_tables srcOk768 srcOk1024 hashOk768 hashOk1024 habs768 habs1024 startH768_taint startH1024_taint encapsH768Contract encapsH768_entry encapsH768_post encapsH768_pub encapsH768_baseSat encapsH768Base)
open VG.Proof.MlKem.AArch64.FixedHash (fixedHash hole prfW prfW_valid enG768_correct enG1024_correct symSums)
open VG.Proof.MlKem

theorem g_taint (c : Impl.Sha3.AArch64.Callee)
    (hS : Taint.AllOk (VectorSymbols.analysis restSymbols) (Proof.Sha3.AArch64.Callers.sums c)) :
    ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x25,.x26,.x27,.x28])
      (Code.eraseI (Impl.MlKem.AArch64.Kem16P.gAt (fixedHash c))) h).isSome = true := by
  taint_decide_generic c := hole using hS

theorem g_icalls (c : Impl.Sha3.AArch64.Callee) :
    Code.IcallsP (· = c.name) (Impl.MlKem.AArch64.Kem16P.gAt (fixedHash c)) := by
  rw [show Impl.MlKem.AArch64.Kem16P.gAt (fixedHash c) =
    Code.fillHoles c.name c.code (Impl.MlKem.AArch64.Kem16P.gAt (fixedHash hole)) by kernel_rfl]
  exact Code.icallsP_fillHoles (by decide +kernel)

theorem restP768_taint (c : Impl.Sha3.AArch64.Callee)
    (hS : Taint.AllOk (VectorSymbols.analysis restSymbols) (Proof.Sha3.AArch64.Callers.sums c)) :
    ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x25,.x26,.x27,.x28])
      (Code.eraseI (.seq (Impl.MlKem.AArch64.Kem16P.encryptRestCall (prfW c) lay768
        (Impl.MlKem.AArch64.Kem16P.placed lay768 (Impl.MlKem.AArch64.Hybrid.hashPairs
          (Impl.MlKem.AArch64.Hybrid.ekSrc lay768))) .x25 0 .x27 0)
        (.block lay768.kemEpilogue))) h).isSome = true := by
  taint_decide_generic c := hole using hS

theorem restP768_icalls (c : Impl.Sha3.AArch64.Callee) : Code.IcallsP (· = c.name)
    (.seq (Impl.MlKem.AArch64.Kem16P.encryptRestCall (prfW c) lay768
        (Impl.MlKem.AArch64.Kem16P.placed lay768 (Impl.MlKem.AArch64.Hybrid.hashPairs
          (Impl.MlKem.AArch64.Hybrid.ekSrc lay768))) .x25 0 .x27 0)
        (.block lay768.kemEpilogue)) := by
  rw [show ((.seq (Impl.MlKem.AArch64.Kem16P.encryptRestCall (prfW c) lay768
        (Impl.MlKem.AArch64.Kem16P.placed lay768 (Impl.MlKem.AArch64.Hybrid.hashPairs
          (Impl.MlKem.AArch64.Hybrid.ekSrc lay768))) .x25 0 .x27 0)
        (.block lay768.kemEpilogue)) : Prog isa) =
    Code.fillHoles c.name c.code (.seq (Impl.MlKem.AArch64.Kem16P.encryptRestCall (prfW hole) lay768
        (Impl.MlKem.AArch64.Kem16P.placed lay768 (Impl.MlKem.AArch64.Hybrid.hashPairs
          (Impl.MlKem.AArch64.Hybrid.ekSrc lay768))) .x25 0 .x27 0)
        (.block lay768.kemEpilogue)) by kernel_rfl]
  exact Code.icallsP_fillHoles (by decide +kernel)

theorem restP1024_taint (c : Impl.Sha3.AArch64.Callee)
    (hS : Taint.AllOk (VectorSymbols.analysis restSymbols) (Proof.Sha3.AArch64.Callers.sums c)) :
    ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x25,.x26,.x27,.x28])
      (Code.eraseI (.seq (Impl.MlKem.AArch64.Kem16P.encryptRestCall (prfW c) Impl.MlKem1024.AArch64.lay1024
        (Impl.MlKem.AArch64.Kem16P.placed Impl.MlKem1024.AArch64.lay1024 (Impl.MlKem.AArch64.Hybrid.hashPairs
          (Impl.MlKem.AArch64.Hybrid.ekSrc Impl.MlKem1024.AArch64.lay1024))) .x25 0 .x27 0)
        (.block Impl.MlKem1024.AArch64.lay1024.kemEpilogue))) h).isSome = true := by
  taint_decide_generic c := hole using hS

theorem restP1024_icalls (c : Impl.Sha3.AArch64.Callee) : Code.IcallsP (· = c.name)
    (.seq (Impl.MlKem.AArch64.Kem16P.encryptRestCall (prfW c) Impl.MlKem1024.AArch64.lay1024
        (Impl.MlKem.AArch64.Kem16P.placed Impl.MlKem1024.AArch64.lay1024 (Impl.MlKem.AArch64.Hybrid.hashPairs
          (Impl.MlKem.AArch64.Hybrid.ekSrc Impl.MlKem1024.AArch64.lay1024))) .x25 0 .x27 0)
        (.block Impl.MlKem1024.AArch64.lay1024.kemEpilogue)) := by
  rw [show ((.seq (Impl.MlKem.AArch64.Kem16P.encryptRestCall (prfW c) Impl.MlKem1024.AArch64.lay1024
        (Impl.MlKem.AArch64.Kem16P.placed Impl.MlKem1024.AArch64.lay1024 (Impl.MlKem.AArch64.Hybrid.hashPairs
          (Impl.MlKem.AArch64.Hybrid.ekSrc Impl.MlKem1024.AArch64.lay1024))) .x25 0 .x27 0)
        (.block Impl.MlKem1024.AArch64.lay1024.kemEpilogue)) : Prog isa) =
    Code.fillHoles c.name c.code (.seq (Impl.MlKem.AArch64.Kem16P.encryptRestCall (prfW hole) Impl.MlKem1024.AArch64.lay1024
        (Impl.MlKem.AArch64.Kem16P.placed Impl.MlKem1024.AArch64.lay1024 (Impl.MlKem.AArch64.Hybrid.hashPairs
          (Impl.MlKem.AArch64.Hybrid.ekSrc Impl.MlKem1024.AArch64.lay1024))) .x25 0 .x27 0)
        (.block Impl.MlKem1024.AArch64.lay1024.kemEpilogue)) by kernel_rfl]
  exact Code.icallsP_fillHoles (by decide +kernel)

theorem matrixP768_depth (v : Proof.Sha3.AArch64.Permutation) :
    (Impl.MlKem.AArch64.Kem16P.matrixP sha3 lay768 (Impl.MlKem.AArch64.Hybrid.ekSrc lay768)
      (Impl.MlKem.AArch64.Kem16P.gAt (fixedHash v.callee))).aarch64Depth ≤ 8 := by
  cases sha3
  · exact Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.matrixP false lay768 (Impl.MlKem.AArch64.Hybrid.ekSrc lay768)
          (Impl.MlKem.AArch64.Kem16P.gAt (fixedHash hole)))
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel)
  · exact Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.matrixP true lay768 (Impl.MlKem.AArch64.Hybrid.ekSrc lay768)
          (Impl.MlKem.AArch64.Kem16P.gAt (fixedHash hole)))
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel)

theorem matrixP1024_depth (v : Proof.Sha3.AArch64.Permutation) :
    (Impl.MlKem.AArch64.Kem16P.matrixP sha3 Impl.MlKem1024.AArch64.lay1024
      (Impl.MlKem.AArch64.Hybrid.ekSrc Impl.MlKem1024.AArch64.lay1024)
      (Impl.MlKem.AArch64.Kem16P.gAt (fixedHash v.callee))).aarch64Depth ≤ 8 := by
  cases sha3
  · exact Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.matrixP false Impl.MlKem1024.AArch64.lay1024
          (Impl.MlKem.AArch64.Hybrid.ekSrc Impl.MlKem1024.AArch64.lay1024)
          (Impl.MlKem.AArch64.Kem16P.gAt (fixedHash hole)))
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel)
  · exact Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.matrixP true Impl.MlKem1024.AArch64.lay1024
          (Impl.MlKem.AArch64.Hybrid.ekSrc Impl.MlKem1024.AArch64.lay1024)
          (Impl.MlKem.AArch64.Kem16P.gAt (fixedHash hole)))
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel)

/-! ## ML-KEM-768 -/

theorem encapsP768_ct (v : Proof.Sha3.AArch64.Permutation) :
    ConstantTime isa (Proof.Sha3.AArch64.Contract.d8 v.callee.name (entryContractS (encapsAArch64S lay768))).pre
      (Proof.Sha3.AArch64.Contract.d8 v.callee.name (entryContractS (encapsAArch64S lay768))).pub
      (Impl.MlKem.AArch64.Kem16P.encaps sha3 (fixedHash v.callee) (prfW v.callee) lay768) :=
  encapsP_ct (sha3 := sha3) (fixedHash v.callee) (prfW v.callee) VG.Proof.MlKem.AArch64.KeyGen.wf768 (enG768_correct v)
    srcOk768 hashOk768 habs768 startH768_taint (g_icalls v.callee) (restP768_icalls v.callee)
    (g_taint v.callee (symSums v)) (restP768_taint v.callee (symSums v))

/-- The correctness of `Kem16P.encaps` for ML-KEM-768, of its internal contract. -/
theorem encapsP768_correct (v : Proof.Sha3.AArch64.Permutation) :
    ∀ s, (Proof.Sha3.AArch64.Contract.d8 v.callee.name (entryContractS (encapsAArch64S lay768))).pre s →
      ∃ t s', Exec isa (Impl.MlKem.AArch64.Kem16P.encaps sha3 (fixedHash v.callee) (prfW v.callee) lay768) s t s' ∧
        abiPreserved s s' ∧ (Proof.Sha3.AArch64.Contract.d8 v.callee.name (entryContractS (encapsAArch64S lay768))).post s s' := by
  intro s ⟨h, d⟩
  have ss := preS h.1
  have ts := entryS_tables h
  exact using_correctP (sha3 := sha3) (fixedHash v.callee) (prfW_valid v) (enG768_correct v)
    (kem_unstrip (Encaps.pre_of VG.Proof.MlKem.AArch64.KeyGen.wf768 ss.1)) ⟨ss.2.sp, ss.2.args⟩ srcOk768
    hashOk768 Noise.room768 VG.Proof.MlKem.AArch64.Encaps.calls768 ts.1 ts.2 (by decide) (by decide)
    (matrixP768_depth (sha3 := sha3) v) d

theorem encapsP768_verified (v : Proof.Sha3.AArch64.Permutation) : Verified AArch64.target
    (Impl.MlKem.AArch64.Kem16P.encaps sha3 (fixedHash v.callee) (prfW v.callee) lay768)
    (encapsH768Contract v.callee.name) := by
  refine Verified.of_correct (T := AArch64.target)
    (k := (Proof.Sha3.AArch64.Contract.d8 v.callee.name (entryContractS (encapsAArch64S lay768)))) ?_
    (encapsP768_ct (sha3 := sha3) v) ?_
  · exact encapsP768_correct (sha3 := sha3) v
  · exact ⟨fun _ h => ⟨encapsH768_entry h.1, h.2⟩, fun _ _ h hp => encapsH768_post h.1 hp,
      fun _ _ hs ht hp => ⟨encapsH768_pub hs.1 ht.1 hp.1, hp.2⟩,
      Proof.Sha3.AArch64.Contract.d8_sat (s := addTables VG.Proof.MlKem.AArch64.Encaps.sat)
        (show encapsH768Base.pre ((addTables VG.Proof.MlKem.AArch64.Encaps.sat).setV .v8 _) from encapsH768_baseSat)⟩

/-! ## ML-KEM-1024 -/

theorem encapsP1024_ct (v : Proof.Sha3.AArch64.Permutation) :
    ConstantTime isa (Proof.Sha3.AArch64.Contract.d8 v.callee.name (entryContractS (encapsAArch64S Impl.MlKem1024.AArch64.lay1024))).pre
      (Proof.Sha3.AArch64.Contract.d8 v.callee.name (entryContractS (encapsAArch64S Impl.MlKem1024.AArch64.lay1024))).pub
      (Impl.MlKem.AArch64.Kem16P.encaps sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem1024.AArch64.lay1024) :=
  encapsP_ct (sha3 := sha3) (fixedHash v.callee) (prfW v.callee) VG.Proof.MlKem1024.AArch64.KeyGen.wf1024 (enG1024_correct v)
    srcOk1024 hashOk1024 habs1024 startH1024_taint (g_icalls v.callee) (restP1024_icalls v.callee)
    (g_taint v.callee (symSums v)) (restP1024_taint v.callee (symSums v))

end VG.Proof.MlKem.AArch64.Kem16P

end

end

/-! ### `MlKem.AArch64.EncapsH`, which only this module used -/

section

/-!
# ML-KEM on AArch64: `vg_mlkem768_encaps_h` and `vg_mlkem1024_encaps_h`

`encaps_h` is `encaps` after `hArgs`, which moves its arguments after `ek` to
`encaps`'s registers and ignores `h`: the contract lets it, since `h` is
`H(ek)`, which `encaps` computes. So its proofs are `encaps`'s, of the state
after the moves (`shiftH`): `prefix_correct` and `prefix_ct` put a block that
leaks nothing before a correctness proof and a constant-time proof, of any
contract `k` of the state the block leaves (`afterH k`); `encaps_h`'s
contract implies `afterH` of `encaps`'s internal contract (`impliesH`).
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.EncapsH
variable {sha3 : Bool}

open VG VG.AArch64 VG.Impl.MlKem.AArch64

/-! ## A block before a proof -/

section
variable {M : ISA} {b : List M.Instr} {c : Prog M} {f : M.State → M.State}

theorem prefix_exec (hb : ∀ s, execBlock M b s = some (f s, [])) {s : M.State} {t : List Leak} {s' : M.State}
    (h : Exec M c (f s) t s') : Exec M (.seq (.block b) c) s t s' := by
  have e := Exec.seq (Exec.block (hb s)) h
  rwa [List.nil_append] at e

theorem prefix_ct (hb : ∀ s, execBlock M b s = some (f s, [])) {P : M.State → Prop} {Pub : M.State → M.State → Prop}
    (hct : ConstantTime M P Pub c) :
    ConstantTime M (fun s => P (f s)) (fun s t => Pub (f s) (f t)) (.seq (.block b) c) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂
  cases e₁ with
  | seq a₁ b₁ =>
    cases e₂ with
    | seq a₂ b₂ =>
      rw [Exec.block_iff, hb] at a₁ a₂
      cases a₁; cases a₂
      rw [List.nil_append, List.nil_append]
      exact hct _ _ _ _ _ _ h₁ h₂ hp b₁ b₂

end

/-- The contract `k` of the state after the block whose result `f` gives. -/
def afterH {M : ISA} (f : M.State → M.State) (k : Contract M) : Contract M where
  pre s := k.pre (f s)
  post s s' := k.post (f s) s'
  pub s t := k.pub (f s) (f t)

/-! ## The moves -/

/-- The state after `hArgs`: `x2`–`x5` in `x1`–`x4`. -/
def shiftH (s : State) : State :=
  { s with gpr := fun r => match r with
    | .x1 => s.gpr .x2 | .x2 => s.gpr .x3 | .x3 => s.gpr .x4 | .x4 => s.gpr .x5 | r => s.gpr r }

theorem hArgs_run (s : State) : execBlock isa hArgs s = some (shiftH s, []) := by
  simp [hArgs, mov, execBlock, isa, exec_addImm_x, addrs, State.write, State.read, shiftH]
  funext r
  cases r <;> rfl

/-! The argument shuffle can precede the entry's frame, so the two
encapsulation entry points can call the same core without another frame. -/

private theorem shiftH_callEntry (s : State) :
    shiftH s.callEntry = (shiftH s).callEntry := by
  simp only [shiftH, State.callEntry, State.mk.injEq, and_true]
  funext r
  cases r <;> rfl

private theorem shiftH_putStep (i : Nat) (m : String) (w : State) :
    shiftH (Proof.Sha3.AArch64.putStep i m w) = Proof.Sha3.AArch64.putStep i m (shiftH w) := by
  simp only [Proof.Sha3.AArch64.putStep, shiftH, State.write, State.mk.injEq, and_true]
  funext r
  cases r <;> rfl

private theorem shiftH_putS : ∀ (L : List String) (i : Nat) (w : State),
    shiftH (Proof.Sha3.AArch64.putS i L w) = Proof.Sha3.AArch64.putS i L (shiftH w)
  | [], _, _ => rfl
  | m :: L, i, w => by
    simp only [Proof.Sha3.AArch64.putS, shiftH_putS L, shiftH_putStep]

private theorem shiftH_regStep (o i : Nat) (n : String) (v : VReg) (w : State) :
    shiftH (Proof.Sha3.AArch64.regStep o i n v w) = Proof.Sha3.AArch64.regStep o i n v (shiftH w) := by
  simp only [Proof.Sha3.AArch64.regStep, shiftH, State.write, State.setV, laneOf, State.mk.injEq, and_true]
  funext r
  cases r <;> rfl

private theorem shiftH_sRegs (o : Nat) : ∀ (L : List (String × VReg)) (i : Nat) (w : State),
    shiftH (Proof.Sha3.AArch64.sRegs o i L w) = Proof.Sha3.AArch64.sRegs o i L (shiftH w)
  | [], _, _ => rfl
  | (n, v) :: L, i, w => by
    simp only [Proof.Sha3.AArch64.sRegs, shiftH_sRegs o L, shiftH_regStep]

private theorem shiftH_fSave (S : List String) (R : List (String × VReg)) (s : State) :
    shiftH (Proof.Sha3.AArch64.fSave S R s) = Proof.Sha3.AArch64.fSave S R (shiftH s) := by
  simp only [Proof.Sha3.AArch64.fSave, Proof.Sha3.AArch64.fSave₂, shiftH_putS, shiftH_sRegs]
  rfl

private theorem ret_shiftH (s t : State) : isa.ret (shiftH s) t = isa.ret s t := rfl

private theorem prefix_exec_iff {c : Prog isa} {s u : State} {tr : List Leak} :
    Exec isa (.seq (.block hArgs) c) s tr u ↔ Exec isa c (shiftH s) tr u := by
  constructor
  · intro h
    cases h with
    | seq hp he =>
      rw [Exec.block_iff, hArgs_run] at hp
      cases hp
      simpa only [List.nil_append] using he
  · exact prefix_exec hArgs_run

private theorem call_prefix_exec_iff (oldName name : String) (c : Prog isa)
    (s u : State) (tr : List Leak) :
    Exec isa (.call oldName (.seq (.block hArgs) c)) s tr u ↔
      Exec isa (.call name c) (shiftH s) tr u := by
  constructor
  · intro h
    cases h with
    | call hc hb hr =>
      rw [call_callEntry] at hc
      cases hc
      rw [prefix_exec_iff, shiftH_callEntry] at hb
      have hr' := hr
      rw [← ret_shiftH, shiftH_callEntry] at hr'
      simpa only [isa, List.nil_append, List.append_nil] using
        (Exec.call (call_callEntry (shiftH s)) hb hr' : Exec isa (.call name c) _ _ _)
  · intro h
    cases h with
    | call hc hb hr =>
      rw [call_callEntry] at hc
      cases hc
      rw [← shiftH_callEntry] at hb
      have hr' := hr
      rw [← shiftH_callEntry, ret_shiftH] at hr'
      simpa only [isa, List.nil_append, List.append_nil] using
        (Exec.call (call_callEntry s) (prefix_exec hArgs_run hb) hr' :
          Exec isa (.call oldName (.seq (.block hArgs) c)) _ _ _)

open VG.Impl.Sha3.AArch64 (entryS enterS leaveDS frameDS saveOff) in
open VG.Proof.Sha3.AArch64 (fSave fslot putTrace regsTrace enterS_run frameDS_pos frameDS_mod16) in
private theorem entry_exec_iff {L : List String} {R : List (String × VReg)}
    (hF : frameDS L.length R.length < 4096) (name : String) (body : Prog isa)
    (s t : State) (tr : List Leak) :
    Exec isa (entryS L R name body) s tr t ↔
      frameDS L.length R.length ≤ s.sp.toNat ∧ ∃ u v tc tl,
        Exec isa (.call name body) (fSave L R s) tc u ∧
        execBlock isa (leaveDS R L.length) u = some (v, tl) ∧
        isa.pop (.free (frameDS L.length R.length)) (allocated (frameDS L.length R.length) s) v = some t ∧
        tr = (.addr (fslot (frameDS L.length R.length) s (saveOff L.length)) ::
          (regsTrace (saveOff L.length) (s.sp - BitVec.ofNat 64 (frameDS L.length R.length)) 0 R ++
            putTrace (s.sp - BitVec.ofNat 64 (frameDS L.length R.length)) 0 L) : List Leak) ++ tc ++ tl := by
  have hp : ∀ {s₁}, isa.push (.alloc (frameDS L.length R.length)) s = some s₁ ↔
      frameDS L.length R.length ≤ s.sp.toNat ∧ allocated (frameDS L.length R.length) s = s₁ := fun {s₁} => by
    simp only [isa, push, frameDS_pos, hF, frameDS_mod16, true_and]
    change (if frameDS L.length R.length ≤ s.sp.toNat then some (allocated (frameDS L.length R.length) s) else none) = _ ↔ _
    split <;> simp [*]
  have hr := enterS_run hF s
  constructor
  · intro h
    unfold entryS at h
    cases h with
    | frame h₁ hb hq =>
      obtain ⟨hs, rfl⟩ := hp.mp h₁
      cases hb with
      | seq he hb =>
        rw [Exec.block_iff, hr] at he
        cases he
        cases hb with
        | seq hc hl =>
          exact ⟨hs, _, _, _, _, hc, Exec.block_iff.mp hl, hq, by
            simp only [addrs, List.map_nil, List.nil_append, List.append_nil, List.append_assoc]⟩
  · rintro ⟨hs, u, v, tc, tl, hc, hl, hq, rfl⟩
    have he := Exec.frame (hp.mpr ⟨hs, rfl⟩) (Exec.seq (Exec.block hr) (Exec.seq hc (Exec.block hl))) hq
    simpa only [entryS, isa, addrs, List.map_nil, List.nil_append, List.append_nil, List.append_assoc] using he

private theorem entry_hArgs_exec_iff {L : List String} {R : List (String × VReg)}
    (hF : Impl.Sha3.AArch64.frameDS L.length R.length < 4096) (oldName name : String) (body : Prog isa) (s t : State) (tr : List Leak) :
    Exec isa (Impl.Sha3.AArch64.entryS L R oldName (.seq (.block hArgs) body)) s tr t ↔
      Exec isa (.seq (.block hArgs) (Impl.Sha3.AArch64.entryS L R name body)) s tr t := by
  rw [prefix_exec_iff, entry_exec_iff hF, entry_exec_iff hF]
  simp only [call_prefix_exec_iff oldName name, shiftH_fSave]
  rfl

private def SameExec (a b : Prog isa) : Prop :=
  ∀ s tr t, Exec isa a s tr t ↔ Exec isa b s tr t

private theorem same_refl (a : Prog isa) : SameExec a a := fun _ _ _ => Iff.rfl

private theorem same_seq {a a' b b' : Prog isa} (ha : SameExec a a') (hb : SameExec b b') :
    SameExec (.seq a b) (.seq a' b') := by
  intro s tr t
  constructor
  · intro h
    cases h with
    | seq h₁ h₂ => exact Exec.seq ((ha ..).mp h₁) ((hb ..).mp h₂)
  · intro h
    cases h with
    | seq h₁ h₂ => exact Exec.seq ((ha ..).mpr h₁) ((hb ..).mpr h₂)

private theorem same_call {a b : Prog isa} (h : SameExec a b) (name : String) :
    SameExec (.call name a) (.call name b) := by
  intro s tr t
  constructor
  · intro e
    cases e with
    | call hc hb hr => exact Exec.call hc ((h ..).mp hb) hr
  · intro e
    cases e with
    | call hc hb hr => exact Exec.call hc ((h ..).mpr hb) hr

private theorem same_frame {a b : Prog isa} (h : SameExec a b) (i j : Instr) :
    SameExec (.frame i a j) (.frame i b j) := by
  intro s tr t
  constructor
  · intro e
    cases e with
    | frame hp hb hq => exact Exec.frame hp ((h ..).mp hb) hq
  · intro e
    cases e with
    | frame hp hb hq => exact Exec.frame hp ((h ..).mpr hb) hq

private theorem same_callWipe {a b : Prog isa} (h : SameExec a b)
    (r : Reg) (n : Nat) (name zname : String) (zcode : Prog isa) :
    SameExec (Impl.CallWipe.AArch64.callWipe r n name a zname zcode)
      (Impl.CallWipe.AArch64.callWipe r n name b zname zcode) := by
  unfold Impl.CallWipe.AArch64.callWipe
  exact same_frame (same_seq (same_refl _) (same_seq (same_call h _) (same_refl _))) _ _

private theorem wipedH_same (n : Nat) (fn sfx p : String) {L : List String}
    (hF : Impl.Sha3.AArch64.frameDS L.length 1 < 4096) (body : Prog isa) :
    SameExec (Impl.MlKem.AArch64.Wipe.wiped .x5 n (fn ++ "_h") sfx p L body)
      (Impl.MlKem.AArch64.Wipe.wipedH n fn sfx p L body) := by
  cases body with
  | seq head tail =>
    cases head with
    | block is =>
      by_cases h : is = hArgs
      · subst is
        simp only [Impl.MlKem.AArch64.Wipe.wipedH, ite_true]
        unfold Impl.MlKem.AArch64.Wipe.wiped
        apply same_callWipe
        intro s tr t
        exact entry_hArgs_exec_iff (R := [(p, .v8)]) hF _ _ _ s t tr
      · simp only [Impl.MlKem.AArch64.Wipe.wipedH, h, ite_false]
        exact same_refl _
    | _ => exact same_refl _
  | _ => exact same_refl _

private theorem verified_same {a b : Prog isa} {k : Contract isa}
    (he : SameExec a b) (h : Verified target a k) : Verified target b k := by
  obtain ⟨hok, hct, hsat⟩ := h
  refine ⟨?_, ?_, hsat⟩
  · intro s hs
    obtain ⟨tr, t, hex, habi, hp⟩ := hok s hs
    exact ⟨tr, t, (he ..).mp hex, habi, hp⟩
  · intro s₁ s₂ t₁ t₂ u₁ u₂ h₁ h₂ hp e₁ e₂
    exact hct _ _ _ _ _ _ h₁ h₂ hp ((he ..).mpr e₁) ((he ..).mpr e₂)

private theorem verified_wipedH (n : Nat) (fn sfx p : String) {L : List String}
    (hF : Impl.Sha3.AArch64.frameDS L.length 1 < 4096) {body : Prog isa} {k : Contract isa}
    (h : Verified target (Impl.MlKem.AArch64.Wipe.wiped .x5 n (fn ++ "_h") sfx p L body) k) :
    Verified target (Impl.MlKem.AArch64.Wipe.wipedH n fn sfx p L body) k :=
  verified_same (wipedH_same n fn sfx p hF body) h

theorem shiftH_abi {s s' : State} (h : abiPreserved (shiftH s) s') : abiPreserved s s' := by
  obtain ⟨g, sp, v⟩ := h
  refine ⟨fun r hr => (g r hr).trans ?_, sp, v⟩
  simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `k`'s correctness, from the entry state of `encaps_h`. -/
theorem correctH {c : Prog isa} {k : Contract isa}
    (hc : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s') :
    ∀ s, (afterH shiftH k).pre s →
      ∃ t s', Exec isa (.seq (.block hArgs) c) s t s' ∧ abiPreserved s s' ∧ (afterH shiftH k).post s s' :=
  fun s h => by
    obtain ⟨t, s', e, a, p⟩ := hc _ h
    exact ⟨t, s', prefix_exec hArgs_run e, shiftH_abi a, p⟩

theorem ctH {c : Prog isa} {k : Contract isa} (hct : ConstantTime isa k.pre k.pub c) :
    ConstantTime isa (afterH shiftH k).pre (afterH shiftH k).pub (.seq (.block hArgs) c) := by
  show ConstantTime isa (fun s => k.pre (shiftH s)) (fun s t => k.pub (shiftH s) (shiftH t)) _
  exact @prefix_ct isa hArgs c shiftH hArgs_run _ _ hct

/-- `afterH` of a contract calling `n` by the address in `d8`: `hArgs` keeps `d8`. -/
theorem impliesD8 {k k' : Contract isa} (n : String) (h : (afterH shiftH k).Implies k')
    (sat : ∃ s, (Proof.Sha3.AArch64.Contract.d8 n k').pre s) :
    (afterH shiftH (Proof.Sha3.AArch64.Contract.d8 n k)).Implies (Proof.Sha3.AArch64.Contract.d8 n k') where
  pre s hs := ⟨h.pre s hs.1, hs.2⟩
  post s s' hs hp := h.post s s' hs.1 hp
  pub s₁ s₂ h₁ h₂ hp := ⟨h.pub s₁ s₂ h₁.1 h₂.1 hp.1, hp.2⟩
  sat := sat


/-! ## ML-KEM-768, one Keccak state at a time -/

/-- A state satisfying `encaps_h`'s precondition, with `H(ek)` at `h` (`hMem`). -/
def satH (ekLen ctLen scr : Nat) : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 0x2000 | .x2 => 0x3000 | .x3 => 0x4000 | .x4 => 0x5000 | .x5 => 0x10000 | _ => 0
  sp := 0x100000
  mem := VG.Proof.MlKem.hMem ekLen
  rd := [⟨0x1000, ekLen⟩, ⟨0x2000, 32⟩, ⟨0x3000, 32⟩]
  wr := [⟨0x4000, 32⟩, ⟨0x5000, ctLen⟩, ⟨0x10000, scr⟩]


/-! ## ML-KEM-768, the paired instances -/

open VG.Proof.MlKem.AArch64.Hybrid (encapsAArch64S entryContractS)
open VG.Proof.MlKem.AArch64.Optimized (constants)

theorem baseS768 {s : State} (h : (Proof.MlKem.Scrubbed.encapsHBodyContract AArch64.abi 128).pre s) :
    (encapsAArch64S lay768).pre (shiftH s) := by
  sig_pre [Proof.MlKem.Scrubbed.encapsHBodyContract, Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, AArch64.abi,
    AArch64.argRegs] at h
  obtain ⟨h0, rd, wr, d03, d04, d05, -, -, -, d23, d24, d25, d34, d35, d45, b0, -, b2, b3, b4, b5,
    -, -, -, -, -, -, -⟩ := h
  exact ⟨by show _ ∈ s.rd; rw [rd]; exact .head _, by show _ ∈ s.rd; rw [rd]; exact .tail _ (.tail _ (.head _)),
    wr, d03, d04, d05, d23, d24, d25, d34, d35, d45, h0, b0, b2, b3, b4, b5⟩


/-- `hMem n` below `0x2020`, and the tables (`tableMem`) above: memory satisfying the precondition of the
paired instances. -/
def tabMemH (n : Nat) : Mem := fun a =>
  if a.toNat < 0x2020 then VG.Proof.MlKem.hMem n a else Optimized.tableMem a

theorem tabMemH_low {n : Nat} : ∀ a : Addr, a.toNat < 0x2020 → tabMemH n a = VG.Proof.MlKem.hMem n a :=
  fun _ h => by simp only [tabMemH, h, ite_true]

theorem tab_high {b : Addr} (hb : 0x200000 ≤ b.toNat ∧ b.toNat ≤ 0x240000) {i j : Nat} (hi : i < 512)
    (hj : j < 8) : ¬ (b + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j).toNat < 0x2020 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [hb, hi, hj]

theorem tabMemH_held (n : Nat) : Abi.constsHeld (tabMemH n) Optimized.tableSyms constants := by
  intro c hc i hi
  rw [← Optimized.tableMem_held c hc i hi]
  have hs : 0x200000 ≤ (Optimized.tableSyms c.1).toNat ∧ (Optimized.tableSyms c.1).toNat ≤ 0x240000 := by
    simp only [Optimized.tableSyms]
    split
    · decide
    split
    · decide
    split
    · decide
    · decide
  have hl : i < 512 := by
    simp only [constants, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [Rej8.tableWords_length, Ntt16.Readonly.gamma_length, Ntt16.inv_length, Ntt16.fwd_length] at hi <;> omega_using [hi]
  refine Mem.readW_congr fun j hj => ?_
  simp only [tabMemH, tab_high hs hl (by omega), ite_false]

/-- The regions `satHT` reads: `satH`'s and the tables. -/
def rdT (ekLen : Nat) : List Region := [⟨0x1000, ekLen⟩, ⟨0x2000, 32⟩, ⟨0x3000, 32⟩] ++
  Abi.constRegions Optimized.tableSyms constants

/-- A state satisfying the precondition of the paired instances. -/
def satHT (ekLen ctLen scr : Nat) : State :=
  { satH ekLen ctLen scr with mem := tabMemH ekLen, syms := Optimized.tableSyms, rd := rdT ekLen }

theorem strip_satHT (ekLen ctLen scr : Nat) : stripConsts constants (satHT ekLen ctLen scr) =
    { (satH ekLen ctLen scr) with mem := tabMemH ekLen, syms := Optimized.tableSyms } := by
  have hl : (Abi.constRegions Optimized.tableSyms constants).length = constants.length := by
    simp only [Abi.constRegions, List.length_map]
  simp only [stripConsts, satHT, rdT, satH, State.withRegions, List.length_append, hl, Nat.add_sub_cancel,
    List.take_left]

theorem satP768 : (Proof.MlKem.Scrubbed.encapsHBodyContract (AArch64.abi.withConsts constants) 128).pre (satHT 1184 1088 32768) := by
  unfold Proof.MlKem.Scrubbed.encapsHBodyContract constants
  apply pre_consts.mpr
  constructor
  · change (Proof.MlKem.Scrubbed.encapsHBodyContract AArch64.abi 128).pre (stripConsts constants (satHT 1184 1088 32768))
    rw [strip_satHT]
    sig_pre [Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, AArch64.abi, AArch64.argRegs]
    and_intros
    all_goals first
      | exact VG.Proof.MlKem.hMem_h_of (n := 1184) (by decide) tabMemH_low
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk constants 128 (satHT 1184 1088 32768)
    refine ⟨?_, tabMemH_held 1184, ?_, ?_⟩
    · rfl
    · intro r hr
      rw [Optimized.constants_regions] at hr
      rcases hr with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | h⟩⟩⟩⟩
      all_goals first
        | contradiction
        | (refine ⟨by decide, ?_, ?_⟩
           · intro q hq
             change q ∈ (satH 1184 1088 32768).wr at hq
             simp only [satH, List.mem_cons, List.not_mem_nil, or_false] at hq
             rcases hq with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
           · intro q hq
             change q ∈ [below (0x100000 : Addr) 128] at hq
             rw [List.mem_singleton.mp hq]
             exact Region.disjoint_of_sep (by decide))
    · intro r hr
      rw [Optimized.constants_regions] at hr
      rcases hr with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | h⟩⟩⟩⟩
      all_goals first | contradiction | decide

theorem impliesP768 : (afterH shiftH (entryContractS (encapsAArch64S lay768))).Implies
    (Proof.MlKem.Scrubbed.encapsHBodyContract (AArch64.abi.withConsts constants) 128) where
  pre s h := by
    unfold Proof.MlKem.Scrubbed.encapsHBodyContract constants at h
    have hp := pre_consts.mp h
    exact ⟨baseS768 hp.1, hp.2⟩
  post s t h hp := by
    unfold Proof.MlKem.Scrubbed.encapsHBodyContract constants at h ⊢
    show (Proof.MlKem.Scrubbed.encapsHBodyContract AArch64.abi 128).post (stripConsts constants s) t
    sig_post [Proof.MlKem.Scrubbed.encapsHBodyContract, Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, AArch64.abi,
      AArch64.argRegs]
    exact hp
  pub s₁ s₂ h₁ h₂ hp := by
    unfold Proof.MlKem.Scrubbed.encapsHBodyContract constants at h₁ h₂ hp
    have hpp := pub_consts.mp hp
    have hb := hpp.1
    sig_pub [Proof.MlKem.Scrubbed.encapsHBodyContract, Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, AArch64.abi,
      AArch64.argRegs] at hb
    obtain ⟨hsp, hl, g0, -, g2, g3, g4, g5⟩ := hb
    exact ⟨⟨g0, g2, g3, g4, g5, hsp, hl⟩, hpp.2⟩
  sat := ⟨_, satP768⟩

theorem encapsHP768_verified (v : Proof.Sha3.AArch64.Permutation) :
    Verified AArch64.target
      (Impl.MlKem.AArch64.Kem16P.encapsH sha3 (FixedHash.fixedHash v.callee) (FixedHash.prfW v.callee) lay768)
      (Proof.Sha3.AArch64.Contract.d8 v.callee.name
        (Proof.MlKem.Scrubbed.encapsHBodyContract (AArch64.abi.withConsts constants) 128)) :=
  Verified.of_correct (correctH (Kem16P.encapsP768_correct (sha3 := sha3) v))
    (ctH (Kem16P.encapsP768_ct (sha3 := sha3) v))
    (impliesD8 _ impliesP768 (Proof.Sha3.AArch64.Contract.d8_sat (s := satHT 1184 1088 32768)
      (show (Proof.MlKem.Scrubbed.encapsHBodyContract (AArch64.abi.withConsts constants) 128).pre
        ((satHT 1184 1088 32768).setV .v8 _) from satP768)))


/-! ## ML-KEM-1024, the paired instances -/

theorem baseS1024 {s : State} (h : (Proof.MlKem.Scrubbed.encapsH1024BodyContract AArch64.abi 128).pre s) :
    (encapsAArch64S Impl.MlKem1024.AArch64.lay1024).pre (shiftH s) := by
  sig_pre [Proof.MlKem.Scrubbed.encapsH1024BodyContract, Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, AArch64.abi,
    AArch64.argRegs] at h
  obtain ⟨h0, rd, wr, d03, d04, d05, -, -, -, d23, d24, d25, d34, d35, d45, b0, -, b2, b3, b4, b5,
    -, -, -, -, -, -, -⟩ := h
  exact ⟨by show _ ∈ s.rd; rw [rd]; exact .head _, by show _ ∈ s.rd; rw [rd]; exact .tail _ (.tail _ (.head _)),
    wr, d03, d04, d05, d23, d24, d25, d34, d35, d45, h0, b0, b2, b3, b4, b5⟩


theorem satP1024 : (Proof.MlKem.Scrubbed.encapsH1024BodyContract (AArch64.abi.withConsts constants) 128).pre (satHT 1568 1568 49152) := by
  unfold Proof.MlKem.Scrubbed.encapsH1024BodyContract constants
  apply pre_consts.mpr
  constructor
  · change (Proof.MlKem.Scrubbed.encapsH1024BodyContract AArch64.abi 128).pre (stripConsts constants (satHT 1568 1568 49152))
    rw [strip_satHT]
    sig_pre [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, AArch64.abi, AArch64.argRegs]
    and_intros
    all_goals first
      | exact VG.Proof.MlKem.hMem_h_of (n := 1568) (by decide) tabMemH_low
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk constants 128 (satHT 1568 1568 49152)
    refine ⟨?_, tabMemH_held 1568, ?_, ?_⟩
    · rfl
    · intro r hr
      rw [Optimized.constants_regions] at hr
      rcases hr with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | h⟩⟩⟩⟩
      all_goals first
        | contradiction
        | (refine ⟨by decide, ?_, ?_⟩
           · intro q hq
             change q ∈ (satH 1568 1568 49152).wr at hq
             simp only [satH, List.mem_cons, List.not_mem_nil, or_false] at hq
             rcases hq with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)
           · intro q hq
             change q ∈ [below (0x100000 : Addr) 128] at hq
             rw [List.mem_singleton.mp hq]
             exact Region.disjoint_of_sep (by decide))
    · intro r hr
      rw [Optimized.constants_regions] at hr
      rcases hr with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | h⟩⟩⟩⟩
      all_goals first | contradiction | decide

theorem impliesP1024 : (afterH shiftH (entryContractS (encapsAArch64S Impl.MlKem1024.AArch64.lay1024))).Implies
    (Proof.MlKem.Scrubbed.encapsH1024BodyContract (AArch64.abi.withConsts constants) 128) where
  pre s h := by
    unfold Proof.MlKem.Scrubbed.encapsH1024BodyContract constants at h
    have hp := pre_consts.mp h
    exact ⟨baseS1024 hp.1, hp.2⟩
  post s t h hp := by
    unfold Proof.MlKem.Scrubbed.encapsH1024BodyContract constants at h ⊢
    show (Proof.MlKem.Scrubbed.encapsH1024BodyContract AArch64.abi 128).post (stripConsts constants s) t
    sig_post [Proof.MlKem.Scrubbed.encapsH1024BodyContract, Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, AArch64.abi,
      AArch64.argRegs]
    exact hp
  pub s₁ s₂ h₁ h₂ hp := by
    unfold Proof.MlKem.Scrubbed.encapsH1024BodyContract constants at h₁ h₂ hp
    have hpp := pub_consts.mp hp
    have hb := hpp.1
    sig_pub [Proof.MlKem.Scrubbed.encapsH1024BodyContract, Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, AArch64.abi,
      AArch64.argRegs] at hb
    obtain ⟨hsp, hl, g0, -, g2, g3, g4, g5⟩ := hb
    exact ⟨⟨g0, g2, g3, g4, g5, hsp, hl⟩, hpp.2⟩
  sat := ⟨_, satP1024⟩

end VG.Proof.MlKem.AArch64.EncapsH

end

end


/-!
# ML-KEM on AArch64: the functions that wipe their working space

Each of ML-KEM-768's and ML-KEM-1024's functions taking `scratch` is
`callWipe` (`Impl/CallWipe/AArch64.lean`) of its code, which zeroes all of
`scratch` with `vg_zeroize` once that code returns, and is verified against
the same contract with 32 more bytes of stack and `scratch` left wiped
(`*_scrubbed`, the contracts of `Proof/MlKem/Scrubbed.lean`), since every
byte of it is zero (`Scrubbed.keyGen_wiped`, …): `Verified.callWipe'` for
the instances over the sponge functions, under `abi`, and
`Verified.callWipeC'` for the paired instances, under
`abi.withConsts constants`.
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Wipe
variable {sha3 : Bool}

open VG VG.AArch64
open VG.Impl.Sha3.AArch64 (frameDS)
open VG.Proof.Sha3.AArch64 (Code.okI Code.viaSAt via_viaSAt Verified.via coreS f_bodyPreK frameDS_mod16 frameDS_pos okI_fill okI_of_sideAll)
open VG.Impl.MlKem.AArch64.Fn (perms)
open VG.Proof.MlKem.AArch64.FixedHash (fixedHash prfW hole)

/-! ## `callWipe` of `vg_zeroize` -/

/-- Under the calling convention `A`, `callWipe` of code verified against a
contract, with `vg_zeroize`, is verified against the contract whose
postcondition `post'` follows from the code's and the zeroed bytes, with 32
more bytes of stack, given `Verified.callWipe'`'s hypotheses. -/
def CallWipeOk (A : Abi isa) : Prop :=
  ∀ {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post post' : sig.Post A.ptrBits}
    {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    {name : String} {body : Prog isa} {ps₁ ps₂ : List (String × Param)} {nm : String} {e : Elem}
    {k n i : Nat},
    Verified target body (sig.contract A pre post wa stack leak) →
    (sig.words A.ptrBits).length ≤ 8 → Sig.noLists sig.params = true →
    sig.params = ps₁ ++ (nm, .array true e k) :: ps₂ → i = (ps₁.flatMap fun p => p.2.words 64).length →
    n ≤ k * e.size → n < 2 ^ 16 → 16 * body.aarch64Depth ≤ stack →
    (∀ vs m₁ m₂, vs.length = (sig.words A.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) pre vs m₁ → Curry.apply (sig.words A.ptrBits) pre vs m₂) →
    (∀ vs m₁ m₂ m' x, vs.length = (sig.words A.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words A.ptrBits) post vs m₂ m' x) →
    (∀ vs m m₁ m₂ x, vs.length = (sig.words A.ptrBits).length →
      (Sig.bufs sig.params vs).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) →
      (∀ b ∈ Sig.bufs sig.params vs, b.1.Disjoint ⟨vs.getD i 0, k * e.size⟩ →
        ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) post vs m m₁ x →
        Curry.apply (sig.words A.ptrBits) post vs m m₂ x) →
    (∀ vs m m' x, vs.length = (sig.words A.ptrBits).length →
      Curry.apply (sig.words A.ptrBits) post vs m m' x →
      Spec.Zeroize.bytesAt m' (vs.getD i 0) n = Spec.Zeroize.zeros n →
        Curry.apply (sig.words A.ptrBits) post' vs m m' x) →
    (∃ s, (sig.contract A pre post' wa (stack + 32) leak).pre s) →
    Sig.LeakLocal A.ptrBits sig leak →
    Verified target (Impl.CallWipe.AArch64.callWipe (argRegs.getD i .x0) n name body "vg_zeroize"
      Impl.Zeroize.AArch64.zeroizeWide) (sig.contract A pre post' wa (stack + 32) leak)

theorem zeroize_depth : 16 * Impl.Zeroize.AArch64.zeroizeWide.aarch64Depth ≤ 0 := by
  rw [Proof.Sha3.AArch64.fdepth_of_noFrames (by decide)]

/-- Under the calling convention `A`, `callWipe` of `entryS L [(p, .v8)]` of code
verified against `Contract.d8 p` of a contract, made to call the functions `L`
by their addresses, with `vg_zeroize`, is verified against the contract under
`A.withFns (p :: L)` whose postcondition `post'` follows from the code's and
the zeroed bytes, with 32 more bytes of stack than the entry's frame of `F`, given
`Verified.callWipe'`'s hypotheses. -/
def CallWipeSOk (A : Abi isa) (p : String) (L : List String) (F : Nat) : Prop :=
  ∀ {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post post' : sig.Post A.ptrBits}
    {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    {name ename : String} {body : Prog isa} {ps₁ ps₂ : List (String × Param)} {nm : String} {e : Elem}
    {k n i : Nat},
    Verified target body (Proof.Sha3.AArch64.Contract.d8 p (sig.contract A pre post wa stack leak)) →
    Code.okI body = true ∧ 16 * body.aarch64Depth + 8 * L.length ≤ 32768 →
    (sig.words A.ptrBits).length ≤ 8 → Sig.noLists sig.params = true →
    sig.params = ps₁ ++ (nm, .array true e k) :: ps₂ → i = (ps₁.flatMap fun p => p.2.words 64).length →
    n ≤ k * e.size → n < 2 ^ 16 → 16 * body.aarch64Depth ≤ stack →
    (∀ vs m₁ m₂, vs.length = (sig.words A.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) pre vs m₁ → Curry.apply (sig.words A.ptrBits) pre vs m₂) →
    (∀ vs m₁ m₂ m' x, vs.length = (sig.words A.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) post vs m₁ m' x →
        Curry.apply (sig.words A.ptrBits) post vs m₂ m' x) →
    (∀ vs m m₁ m₂ x, vs.length = (sig.words A.ptrBits).length →
      (Sig.bufs sig.params vs).Pairwise (fun a b => (a.2 || b.2) → a.1.Disjoint b.1) →
      (∀ b ∈ Sig.bufs sig.params vs, b.1.Disjoint ⟨vs.getD i 0, k * e.size⟩ →
        ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) post vs m m₁ x →
        Curry.apply (sig.words A.ptrBits) post vs m m₂ x) →
    (∀ vs m m' x, vs.length = (sig.words A.ptrBits).length →
      Curry.apply (sig.words A.ptrBits) post vs m m' x →
      Spec.Zeroize.bytesAt m' (vs.getD i 0) n = Spec.Zeroize.zeros n →
        Curry.apply (sig.words A.ptrBits) post' vs m m' x) →
    (∃ s, (sig.contract (A.withFns (p :: L)) pre post wa (stack + F) leak).pre s) →
    (∃ s, (sig.contract (A.withFns (p :: L)) pre post' wa (stack + F + 32) leak).pre s) →
    Sig.LeakLocal A.ptrBits sig leak →
    Verified target (Impl.CallWipe.AArch64.callWipe (argRegs.getD i .x0) n ename
      (Impl.Sha3.AArch64.entryS L [(p, .v8)] name (Code.viaSAt L 0 body)) "vg_zeroize" Impl.Zeroize.AArch64.zeroizeWide)
      (sig.contract (A.withFns (p :: L)) pre post' wa (stack + F + 32) leak)

/-- `Verified.via`, `Verified.entryS`, then `Verified.callWipeFns`, under `abi.withConsts`. -/
private theorem callWipeSOk_consts' {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    {p : String} {L : List String} (hF : frameDS L.length [(p, VReg.v8)].length < 4096) :
    CallWipeSOk (abi.withConsts (c₀ :: cs)) p L (frameDS L.length [(p, VReg.v8)].length) :=
  fun {sig pre post post' wa stack leak name ename body _ _ _ _ _ _ _} h ho hk hl hps hi hn hn16 hd hpre hpost hpostOut hwiped hsatE hsat hleak =>
    have hg := frameDS_mod16 L.length 1
    have hp := frameDS_pos L.length 1
    have hR : ([(p, VReg.v8)].map (·.2)).Nodup := by simp
    have hv : Verified target (Code.viaSAt L 0 body) (coreS L [(p, .v8)]
        (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak)) :=
      Verified.via (Proof.Sha3.AArch64.Verified.dL_of_d8 h) (via_viaSAt L body 0) ho.1 ho.2
        (let ⟨s, hs⟩ := hsatE; ⟨_, f_bodyPreK hR hk hl hF hpre (s := s) hs⟩)
    Proof.Sha3.AArch64.Verified.callWipeFns
      (Proof.Sha3.AArch64.Verified.entryS rfl hR hv hk hl hF (by rw [(via_viaSAt L body 0).depth]; exact hd) hpre hpost
        (fun vs m m₁ m₂ x hlen hpw hag hq => hpostOut vs m m₁ m₂ x hlen hpw (fun b hb _ => hag b hb) hq)
        hsatE hleak)
      Proof.Zeroize.AArch64.wideVerified hk hl hps hi hn hn16
      (by
        show 16 * (max 0 (max (Code.viaSAt L 0 body).aarch64Depth 0) + frameDS L.length [(p, VReg.v8)].length / 16) ≤ _
        rw [(via_viaSAt L body 0).depth, Nat.zero_max, Nat.max_zero]
        omega_using [hd, hg]) Proof.Zeroize.AArch64.wide_noDit zeroize_depth
      (Nat.zero_le _) hpre hpost hpostOut hwiped hsat hleak

/-- `callWipeSOk_consts'` with the size of the frame given. -/
theorem callWipeSOk_consts {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    {p : String} {L : List String} {F : Nat} (hFe : frameDS L.length 1 = F) (hF : F < 4096) :
    CallWipeSOk (abi.withConsts (c₀ :: cs)) p L F :=
  have h : frameDS L.length [(p, VReg.v8)].length = F := hFe
  h ▸ callWipeSOk_consts' (h ▸ hF)

/-! ## What the contracts read of the memory -/

/-- Memories agreeing on the region of `k` bytes at `p` agree on the `n`
bytes at offset `o` within it. -/
theorem bytesAt_agree {m₁ m₂ : Mem} {p : Addr} {k : Nat}
    (h : ∀ a, Region.Contains ⟨p, k⟩ a 1 → m₁ a = m₂ a) (hk : k < 2 ^ 64) {o n : Nat} (hn : o + n ≤ k) :
    Spec.Sha3.bytesAt m₁ (p + BitVec.ofNat 64 o) n = Spec.Sha3.bytesAt m₂ (p + BitVec.ofNat 64 o) n := by
  simp only [Spec.Sha3.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  simp only [List.mem_range] at hi
  rw [Offset.add_add]
  exact h _ (Offset.contains_base _ (by omega_using [hn, hi]) (by omega_using [hk, hn, hi]))

/-- `bytesAt_agree` at offset 0. -/
theorem bytesAt_agree0 {m₁ m₂ : Mem} {p : Addr} {k : Nat}
    (h : ∀ a, Region.Contains ⟨p, k⟩ a 1 → m₁ a = m₂ a) (hk : k < 2 ^ 64) {n : Nat} (hn : n ≤ k) :
    Spec.Sha3.bytesAt m₁ p n = Spec.Sha3.bytesAt m₂ p n := by
  have := bytesAt_agree h hk (o := 0) (n := n) (by omega_using [hn])
  rwa [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p] at this

theorem vs4 {vs : List (BitVec 64)} (h : vs.length = 4) : ∃ a b c d, vs = [a, b, c, d] :=
  match vs, h with | [a, b, c, d], _ => ⟨a, b, c, d, rfl⟩

theorem vs5 {vs : List (BitVec 64)} (h : vs.length = 5) : ∃ a b c d e, vs = [a, b, c, d, e] :=
  match vs, h with | [a, b, c, d, e], _ => ⟨a, b, c, d, e, rfl⟩

theorem vs6 {vs : List (BitVec 64)} (h : vs.length = 6) : ∃ a b c d e f, vs = [a, b, c, d, e, f] :=
  match vs, h with | [a, b, c, d, e, f], _ => ⟨a, b, c, d, e, f, rfl⟩

/-- Two buffers of a contract, one of them writable, lie apart. -/
theorem pw_disj {l : List (Region × Bool)} (h : l.Pairwise (fun a b => (a.2 || b.2) = true → a.1.Disjoint b.1))
    {i j : Nat} (hij : i < j) (hj : j < l.length) (hw : (l[i].2 || l[j].2) = true) : l[i].1.Disjoint l[j].1 :=
  List.pairwise_iff_getElem.mp h i j (by omega_using [hij, hj]) hj hij hw

/-! ## The functions, under a calling convention for which `callWipe` is verified -/

/-- `vg_mlkem768_keygen`. -/
theorem keyGen_wipe {A : Abi isa} {p : String} {L : List String} {F : Nat} (hA : CallWipeSOk A p L F) (sfx : String) {body : Prog isa}
    {st : Nat} (h : Verified target body (Proof.Sha3.AArch64.Contract.d8 p (Proof.MlKem.Scrubbed.keyGenBodyContract A st)))
    (ho : Code.okI body = true ∧ 16 * body.aarch64Depth + 8 * L.length ≤ 32768) (hd : 16 * body.aarch64Depth ≤ st)
    (hsatE : ∃ s, (Proof.MlKem.Scrubbed.keyGenBodyContract (A.withFns (p :: L)) (st + F)).pre s)
    (hsat : ∃ s, (Proof.MlKem.Scrubbed.keyGenBodyContract (A.withFns (p :: L)) (st + F + 32)).pre s) :
    Verified target (Impl.MlKem.AArch64.Wipe.keyGen sfx p L (Code.viaSAt L 0 body)) (Scrubbed.keyGenContract (A.withFns (p :: L)) (st + F + 32)) :=
  hA (ps₁ := Spec.MlKem.keyGenSig.params.dropLast) (ps₂ := []) (i := 3) h ho (Nat.le_of_ble_eq_true rfl) (by decide) rfl rfl
    (by decide) (by decide) hd
    (by
      intro vs m₁ m₂ _ _ h
      erw [Curry.apply_const] at h ⊢; exact h)
    (by
      intro vs m₁ m₂ m' x hlen hb h
      obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
      simp only [Spec.MlKem.keyGenSig, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ m' x at h
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₂ m' x
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [← bytesAt_agree0 hb.1 (by decide) (n := 32) (by decide),
        show a + 32 = a + BitVec.ofNat 64 32 from rfl,
        ← bytesAt_agree hb.1 (by decide) (o := 32) (n := 32) (by decide)]
      exact h)
    (by
      intro vs m m₁ m₂ x hlen hpw hb h
      obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
      simp only [Spec.MlKem.keyGenSig, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul, List.getD_cons_succ, List.getD_cons_zero] at hb
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ x at h
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ x
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [← bytesAt_agree0 (hb.2.1 (pw_disj hpw (i := 1) (j := 3) (by decide) (Nat.lt_succ_self _) rfl)) (by decide)
          (n := 1184) (by decide),
        ← bytesAt_agree0 (hb.2.2.1 (pw_disj hpw (i := 2) (j := 3) (by decide) (Nat.lt_succ_self _) rfl)) (by decide)
          (n := 2400) (by decide)]
      exact h)
    (Scrubbed.keyGen_wiped _)
    hsatE hsat
    (by
      intro vs m₁ m₂ hlen hb
      obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
      simp only [Spec.MlKem.keyGenSig, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ _ m₁ = Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw]
      rw [bytesAt_agree0 hb.1 (by decide) (n := 32) (by decide)])

/-- `vg_mlkem768_encaps_h`. -/
theorem encapsH_wipe {A : Abi isa} {p : String} {L : List String} {F : Nat}
    (hF : frameDS L.length 1 < 4096) (hA : CallWipeSOk A p L F) (sfx : String) {body : Prog isa}
    {st : Nat} (h : Verified target body (Proof.Sha3.AArch64.Contract.d8 p (Proof.MlKem.Scrubbed.encapsHBodyContract A st)))
    (ho : Code.okI body = true ∧ 16 * body.aarch64Depth + 8 * L.length ≤ 32768) (hd : 16 * body.aarch64Depth ≤ st)
    (hsatE : ∃ s, (Proof.MlKem.Scrubbed.encapsHBodyContract (A.withFns (p :: L)) (st + F)).pre s)
    (hsat : ∃ s, (Proof.MlKem.Scrubbed.encapsHBodyContract (A.withFns (p :: L)) (st + F + 32)).pre s) :
    Verified target (Impl.MlKem.AArch64.Wipe.encapsH sfx p L (Code.viaSAt L 0 body)) (Scrubbed.encapsHContract (A.withFns (p :: L)) (st + F + 32)) :=
  EncapsH.verified_wipedH 32768 "vg_mlkem768_encaps" sfx p hF <|
  hA (ps₁ := Spec.MlKem.encapsHSig.params.dropLast) (ps₂ := []) (i := 5) h ho (Nat.le_of_ble_eq_true rfl) (by decide) rfl rfl
    (by decide) (by decide) hd
    (by
      intro vs m₁ m₂ hlen hb h
      obtain ⟨a, b, c, d, e, f, rfl⟩ := vs6 hlen
      simp only [Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m₁ at h
      change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [← bytesAt_agree0 hb.2.1 (by decide) (n := 32) (by decide),
        ← bytesAt_agree0 hb.1 (by decide) (n := 1184) (by decide)]
      exact h)
    (by
      intro vs m₁ m₂ m' x hlen hb h
      obtain ⟨a, b, c, d, e, f, rfl⟩ := vs6 hlen
      simp only [Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m₁ m' x at h
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m₂ m' x
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [← bytesAt_agree0 hb.1 (by decide) (n := 1184) (by decide),
        ← bytesAt_agree0 hb.2.2.1 (by decide) (n := 32) (by decide)]
      exact h)
    (by
      intro vs m m₁ m₂ x hlen hpw hb h
      obtain ⟨a, b, c, d, e, f, rfl⟩ := vs6 hlen
      simp only [Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul, List.getD_cons_succ, List.getD_cons_zero] at hb
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m m₁ x at h
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m m₂ x
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [← bytesAt_agree0 (hb.2.2.2.1 (pw_disj hpw (i := 3) (j := 5) (by decide) (Nat.lt_succ_self _) rfl)) (by decide)
          (n := 32) (by decide),
        ← bytesAt_agree0 (hb.2.2.2.2.1 (pw_disj hpw (i := 4) (j := 5) (by decide) (Nat.lt_succ_self _) rfl)) (by decide)
          (n := 1088) (by decide)]
      exact h)
    (Scrubbed.encapsH_wiped _)
    hsatE hsat
    (by
      intro vs m₁ m₂ hlen hb
      obtain ⟨a, b, c, d, e, f, rfl⟩ := vs6 hlen
      simp only [Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m₁ = Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw]
      rw [bytesAt_agree0 hb.1 (by decide) (n := 1184) (by decide)])

/-- `vg_mlkem768_encaps`. -/
theorem encaps_wipe {A : Abi isa} {p : String} {L : List String} {F : Nat} (hA : CallWipeSOk A p L F) (sfx : String) {body : Prog isa}
    {st : Nat} (h : Verified target body (Proof.Sha3.AArch64.Contract.d8 p (Proof.MlKem.Scrubbed.encapsBodyContract A st)))
    (ho : Code.okI body = true ∧ 16 * body.aarch64Depth + 8 * L.length ≤ 32768) (hd : 16 * body.aarch64Depth ≤ st)
    (hsatE : ∃ s, (Proof.MlKem.Scrubbed.encapsBodyContract (A.withFns (p :: L)) (st + F)).pre s)
    (hsat : ∃ s, (Proof.MlKem.Scrubbed.encapsBodyContract (A.withFns (p :: L)) (st + F + 32)).pre s) :
    Verified target (Impl.MlKem.AArch64.Wipe.encaps sfx p L (Code.viaSAt L 0 body)) (Scrubbed.encapsContract (A.withFns (p :: L)) (st + F + 32)) :=
  hA (ps₁ := Spec.MlKem.encapsSig.params.dropLast) (ps₂ := []) (i := 4) h ho (Nat.le_of_ble_eq_true rfl) (by decide) rfl rfl
    (by decide) (by decide) hd
    (by
      intro vs m₁ m₂ _ _ h
      erw [Curry.apply_const] at h ⊢; exact h)
    (by
      intro vs m₁ m₂ m' x hlen hb h
      obtain ⟨a, b, c, d, e, rfl⟩ := vs5 hlen
      simp only [Spec.MlKem.encapsSig, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr] _ _ m₁ m' x at h
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr] _ _ m₂ m' x
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [← bytesAt_agree0 hb.1 (by decide) (n := 1184) (by decide),
        ← bytesAt_agree0 hb.2.1 (by decide) (n := 32) (by decide)]
      exact h)
    (by
      intro vs m m₁ m₂ x hlen hpw hb h
      obtain ⟨a, b, c, d, e, rfl⟩ := vs5 hlen
      simp only [Spec.MlKem.encapsSig, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul, List.getD_cons_succ, List.getD_cons_zero] at hb
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr] _ _ m m₁ x at h
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr] _ _ m m₂ x
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [← bytesAt_agree0 (hb.2.2.1 (pw_disj hpw (i := 2) (j := 4) (by decide) (Nat.lt_succ_self _) rfl)) (by decide)
          (n := 32) (by decide),
        ← bytesAt_agree0 (hb.2.2.2.1 (pw_disj hpw (i := 3) (j := 4) (by decide) (Nat.lt_succ_self _) rfl)) (by decide)
          (n := 1088) (by decide)]
      exact h)
    (Scrubbed.encaps_wiped _)
    hsatE hsat
    (by
      intro vs m₁ m₂ hlen hb
      obtain ⟨a, b, c, d, e, rfl⟩ := vs5 hlen
      simp only [Spec.MlKem.encapsSig, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr, .addr] _ _ m₁ = Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw]
      rw [bytesAt_agree0 hb.1 (by decide) (n := 1184) (by decide)])

/-- `vg_mlkem768_decaps`. -/
theorem decaps_wipe {A : Abi isa} {p : String} {L : List String} {F : Nat} (hA : CallWipeSOk A p L F) (sfx : String) {body : Prog isa}
    {st : Nat} (h : Verified target body (Proof.Sha3.AArch64.Contract.d8 p (Proof.MlKem.Scrubbed.decapsBodyContract A st)))
    (ho : Code.okI body = true ∧ 16 * body.aarch64Depth + 8 * L.length ≤ 32768) (hd : 16 * body.aarch64Depth ≤ st)
    (hsatE : ∃ s, (Proof.MlKem.Scrubbed.decapsBodyContract (A.withFns (p :: L)) (st + F)).pre s)
    (hsat : ∃ s, (Proof.MlKem.Scrubbed.decapsBodyContract (A.withFns (p :: L)) (st + F + 32)).pre s) :
    Verified target (Impl.MlKem.AArch64.Wipe.decaps sfx p L (Code.viaSAt L 0 body)) (Scrubbed.decapsContract (A.withFns (p :: L)) (st + F + 32)) :=
  hA (ps₁ := Spec.MlKem.decapsSig.params.dropLast) (ps₂ := []) (i := 3) h ho (Nat.le_of_ble_eq_true rfl) (by decide) rfl rfl
    (by decide) (by decide) hd
    (by
      intro vs m₁ m₂ _ _ h
      erw [Curry.apply_const] at h ⊢; exact h)
    (by
      intro vs m₁ m₂ m' x hlen hb h
      obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
      simp only [Spec.MlKem.decapsSig, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₁ m' x at h
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m₂ m' x
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [← bytesAt_agree0 hb.1 (by decide) (n := 2400) (by decide),
        ← bytesAt_agree0 hb.2.1 (by decide) (n := 1088) (by decide)]
      exact h)
    (by
      intro vs m m₁ m₂ x hlen hpw hb h
      obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
      simp only [Spec.MlKem.decapsSig, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul, List.getD_cons_succ, List.getD_cons_zero] at hb
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₁ x at h
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr] _ _ m m₂ x
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [← bytesAt_agree0 (hb.2.2.1 (pw_disj hpw (i := 2) (j := 3) (by decide) (Nat.lt_succ_self _) rfl)) (by decide)
          (n := 32) (by decide)]
      exact h)
    (Scrubbed.decaps_wiped _)
    hsatE hsat
    (by
      intro vs m₁ m₂ hlen hb
      obtain ⟨a, b, c, d, rfl⟩ := vs4 hlen
      simp only [Spec.MlKem.decapsSig, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ _ m₁ = Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw]
      rw [bytesAt_agree0 hb.1 (by decide) (n := 2400) (by decide)])

/-- `vg_mlkem1024_encaps_h`. -/
theorem encapsH1024_wipe {A : Abi isa} {p : String} {L : List String} {F : Nat}
    (hF : frameDS L.length 1 < 4096) (hA : CallWipeSOk A p L F) (sfx : String) {body : Prog isa}
    {st : Nat} (h : Verified target body (Proof.Sha3.AArch64.Contract.d8 p (Proof.MlKem.Scrubbed.encapsH1024BodyContract A st)))
    (ho : Code.okI body = true ∧ 16 * body.aarch64Depth + 8 * L.length ≤ 32768) (hd : 16 * body.aarch64Depth ≤ st)
    (hsatE : ∃ s, (Proof.MlKem.Scrubbed.encapsH1024BodyContract (A.withFns (p :: L)) (st + F)).pre s)
    (hsat : ∃ s, (Proof.MlKem.Scrubbed.encapsH1024BodyContract (A.withFns (p :: L)) (st + F + 32)).pre s) :
    Verified target (Impl.MlKem.AArch64.Wipe.encapsH1024 sfx p L (Code.viaSAt L 0 body)) (Scrubbed.encapsH1024Contract (A.withFns (p :: L)) (st + F + 32)) :=
  EncapsH.verified_wipedH 49152 "vg_mlkem1024_encaps" sfx p hF <|
  hA (ps₁ := Spec.MlKem1024.encapsHSig.params.dropLast) (ps₂ := []) (i := 5) h ho (Nat.le_of_ble_eq_true rfl) (by decide) rfl rfl
    (by decide) (by decide) hd
    (by
      intro vs m₁ m₂ hlen hb h
      obtain ⟨a, b, c, d, e, f, rfl⟩ := vs6 hlen
      simp only [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m₁ at h
      change Curry.apply (α := Mem → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [← bytesAt_agree0 hb.2.1 (by decide) (n := 32) (by decide),
        ← bytesAt_agree0 hb.1 (by decide) (n := 1568) (by decide)]
      exact h)
    (by
      intro vs m₁ m₂ m' x hlen hb h
      obtain ⟨a, b, c, d, e, f, rfl⟩ := vs6 hlen
      simp only [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m₁ m' x at h
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m₂ m' x
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [← bytesAt_agree0 hb.1 (by decide) (n := 1568) (by decide),
        ← bytesAt_agree0 hb.2.2.1 (by decide) (n := 32) (by decide)]
      exact h)
    (by
      intro vs m m₁ m₂ x hlen hpw hb h
      obtain ⟨a, b, c, d, e, f, rfl⟩ := vs6 hlen
      simp only [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul, List.getD_cons_succ, List.getD_cons_zero] at hb
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m m₁ x at h
      change Curry.apply (α := Mem → Mem → BitVec 32 → Prop) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m m₂ x
      dsimp only [Curry.apply, ArgWord.ofRaw] at h ⊢
      rw [← bytesAt_agree0 (hb.2.2.2.1 (pw_disj hpw (i := 3) (j := 5) (by decide) (Nat.lt_succ_self _) rfl)) (by decide)
          (n := 32) (by decide),
        ← bytesAt_agree0 (hb.2.2.2.2.1 (pw_disj hpw (i := 4) (j := 5) (by decide) (Nat.lt_succ_self _) rfl)) (by decide)
          (n := 1568) (by decide)]
      exact h)
    (Scrubbed.encapsH1024_wiped _)
    hsatE hsat
    (by
      intro vs m₁ m₂ hlen hb
      obtain ⟨a, b, c, d, e, f, rfl⟩ := vs6 hlen
      simp only [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, Sig.bufs_array, Sig.bufs_nil, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Elem.size, Nat.reduceMul] at hb
      change Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m₁ = Curry.apply (α := Mem → List Nat) [.addr, .addr, .addr, .addr, .addr, .addr] _ _ m₂
      dsimp only [Curry.apply, ArgWord.ofRaw]
      rw [bytesAt_agree0 hb.1 (by decide) (n := 1568) (by decide)])

/-- At most eight units of stack: `16 * depth ≤ 128`. -/
theorem depth128 {c : Prog isa} (h : c.aarch64Depth ≤ 8) : 16 * c.aarch64Depth ≤ 128 := by
  omega_using [h]

section
variable (v : Proof.Sha3.AArch64.Permutation)

/-! The paired instances use at most 128 bytes of stack: their code with the
permutation's calls erased (`hole`) has that depth, and the permutation no
frames. -/


theorem keyGenP768_depth :
    16 * (Impl.MlKem.AArch64.Kem16P.keyGen sha3 (fixedHash v.callee) v.callee Impl.MlKem.AArch64.lay768).aarch64Depth ≤ 128 := by
  cases sha3
  · exact depth128 (Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.keyGen false (fixedHash hole) hole Impl.MlKem.AArch64.lay768)
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel))
  · exact depth128 (Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.keyGen true (fixedHash hole) hole Impl.MlKem.AArch64.lay768)
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel))

theorem encapsP768_depth :
    16 * (Impl.MlKem.AArch64.Kem16P.encaps sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem.AArch64.lay768).aarch64Depth ≤ 128 := by
  cases sha3
  · exact depth128 (Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.encaps false (fixedHash hole) (prfW hole) Impl.MlKem.AArch64.lay768)
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel))
  · exact depth128 (Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.encaps true (fixedHash hole) (prfW hole) Impl.MlKem.AArch64.lay768)
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel))

theorem encapsHP768_depth :
    16 * (Impl.MlKem.AArch64.Kem16P.encapsH sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem.AArch64.lay768).aarch64Depth ≤ 128 := by
  cases sha3
  · exact depth128 (Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.encapsH false (fixedHash hole) (prfW hole) Impl.MlKem.AArch64.lay768)
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel))
  · exact depth128 (Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.encapsH true (fixedHash hole) (prfW hole) Impl.MlKem.AArch64.lay768)
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel))

theorem decapsP768_depth :
    16 * (Impl.MlKem.AArch64.Kem16P.decaps sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem.AArch64.lay768).aarch64Depth ≤ 128 := by
  cases sha3
  · exact depth128 (Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.decaps false (fixedHash hole) (prfW hole) Impl.MlKem.AArch64.lay768)
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel))
  · exact depth128 (Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.decaps true (fixedHash hole) (prfW hole) Impl.MlKem.AArch64.lay768)
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel))

theorem keyGenP1024_depth :
    16 * (Impl.MlKem.AArch64.Kem16P.keyGen sha3 (fixedHash v.callee) v.callee Impl.MlKem1024.AArch64.lay1024).aarch64Depth ≤ 128 := by
  cases sha3
  · exact depth128 (Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.keyGen false (fixedHash hole) hole Impl.MlKem1024.AArch64.lay1024)
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel))
  · exact depth128 (Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.keyGen true (fixedHash hole) hole Impl.MlKem1024.AArch64.lay1024)
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel))

theorem encapsP1024_depth :
    16 * (Impl.MlKem.AArch64.Kem16P.encaps sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem1024.AArch64.lay1024).aarch64Depth ≤ 128 := by
  cases sha3
  · exact depth128 (Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.encaps false (fixedHash hole) (prfW hole) Impl.MlKem1024.AArch64.lay1024)
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel))
  · exact depth128 (Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.encaps true (fixedHash hole) (prfW hole) Impl.MlKem1024.AArch64.lay1024)
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel))

theorem encapsHP1024_depth :
    16 * (Impl.MlKem.AArch64.Kem16P.encapsH sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem1024.AArch64.lay1024).aarch64Depth ≤ 128 := by
  cases sha3
  · exact depth128 (Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.encapsH false (fixedHash hole) (prfW hole) Impl.MlKem1024.AArch64.lay1024)
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel))
  · exact depth128 (Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.encapsH true (fixedHash hole) (prfW hole) Impl.MlKem1024.AArch64.lay1024)
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel))

theorem decapsP1024_depth :
    16 * (Impl.MlKem.AArch64.Kem16P.decaps sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem1024.AArch64.lay1024).aarch64Depth ≤ 128 := by
  cases sha3
  · exact depth128 (Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.decaps false (fixedHash hole) (prfW hole) Impl.MlKem1024.AArch64.lay1024)
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel))
  · exact depth128 (Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
        (e := Impl.MlKem.AArch64.Kem16P.decaps true (fixedHash hole) (prfW hole) Impl.MlKem1024.AArch64.lay1024)
        (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel))

/-! Each indirect call the paired instances make is of one function. -/

theorem okI_of_hole {c e : Prog isa} (hc : c = Code.fillCallsI v.callee.name v.callee.code e)
    (he : Code.okI e = true) : Code.okI c = true := by
  rw [hc]
  exact okI_fill (okI_of_sideAll (AArch64.Scrub.sideAll_noDit_of_calleeSide v.scrub)) he

theorem fits {d : Nat} (h : 16 * d ≤ 128) : 16 * d + 8 * (perms sha3).length ≤ 32768 := by
  have : (perms sha3).length = 2 := rfl
  omega_using [h, this]

theorem frame_eq (sha3 : Bool) : frameDS (perms sha3).length 1 = 32 := by cases sha3 <;> decide

theorem keyGenP768_okI :
    Code.okI (Impl.MlKem.AArch64.Kem16P.keyGen sha3 (fixedHash v.callee) v.callee Impl.MlKem.AArch64.lay768) = true := by
  cases sha3
  · exact okI_of_hole v (e := Impl.MlKem.AArch64.Kem16P.keyGen false (fixedHash hole) hole Impl.MlKem.AArch64.lay768)
      (by kernel_rfl) (by kernel_rfl)
  · exact okI_of_hole v (e := Impl.MlKem.AArch64.Kem16P.keyGen true (fixedHash hole) hole Impl.MlKem.AArch64.lay768)
      (by kernel_rfl) (by kernel_rfl)

theorem encapsP768_okI :
    Code.okI (Impl.MlKem.AArch64.Kem16P.encaps sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem.AArch64.lay768) = true := by
  cases sha3
  · exact okI_of_hole v (e := Impl.MlKem.AArch64.Kem16P.encaps false (fixedHash hole) (prfW hole) Impl.MlKem.AArch64.lay768)
      (by kernel_rfl) (by kernel_rfl)
  · exact okI_of_hole v (e := Impl.MlKem.AArch64.Kem16P.encaps true (fixedHash hole) (prfW hole) Impl.MlKem.AArch64.lay768)
      (by kernel_rfl) (by kernel_rfl)

theorem encapsHP768_okI :
    Code.okI (Impl.MlKem.AArch64.Kem16P.encapsH sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem.AArch64.lay768) = true := by
  cases sha3
  · exact okI_of_hole v (e := Impl.MlKem.AArch64.Kem16P.encapsH false (fixedHash hole) (prfW hole) Impl.MlKem.AArch64.lay768)
      (by kernel_rfl) (by kernel_rfl)
  · exact okI_of_hole v (e := Impl.MlKem.AArch64.Kem16P.encapsH true (fixedHash hole) (prfW hole) Impl.MlKem.AArch64.lay768)
      (by kernel_rfl) (by kernel_rfl)

theorem decapsP768_okI :
    Code.okI (Impl.MlKem.AArch64.Kem16P.decaps sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem.AArch64.lay768) = true := by
  cases sha3
  · exact okI_of_hole v (e := Impl.MlKem.AArch64.Kem16P.decaps false (fixedHash hole) (prfW hole) Impl.MlKem.AArch64.lay768)
      (by kernel_rfl) (by kernel_rfl)
  · exact okI_of_hole v (e := Impl.MlKem.AArch64.Kem16P.decaps true (fixedHash hole) (prfW hole) Impl.MlKem.AArch64.lay768)
      (by kernel_rfl) (by kernel_rfl)

theorem keyGenP1024_okI :
    Code.okI (Impl.MlKem.AArch64.Kem16P.keyGen sha3 (fixedHash v.callee) v.callee Impl.MlKem1024.AArch64.lay1024) = true := by
  cases sha3
  · exact okI_of_hole v (e := Impl.MlKem.AArch64.Kem16P.keyGen false (fixedHash hole) hole Impl.MlKem1024.AArch64.lay1024)
      (by kernel_rfl) (by kernel_rfl)
  · exact okI_of_hole v (e := Impl.MlKem.AArch64.Kem16P.keyGen true (fixedHash hole) hole Impl.MlKem1024.AArch64.lay1024)
      (by kernel_rfl) (by kernel_rfl)

theorem encapsP1024_okI :
    Code.okI (Impl.MlKem.AArch64.Kem16P.encaps sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem1024.AArch64.lay1024) = true := by
  cases sha3
  · exact okI_of_hole v (e := Impl.MlKem.AArch64.Kem16P.encaps false (fixedHash hole) (prfW hole) Impl.MlKem1024.AArch64.lay1024)
      (by kernel_rfl) (by kernel_rfl)
  · exact okI_of_hole v (e := Impl.MlKem.AArch64.Kem16P.encaps true (fixedHash hole) (prfW hole) Impl.MlKem1024.AArch64.lay1024)
      (by kernel_rfl) (by kernel_rfl)

theorem encapsHP1024_okI :
    Code.okI (Impl.MlKem.AArch64.Kem16P.encapsH sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem1024.AArch64.lay1024) = true := by
  cases sha3
  · exact okI_of_hole v (e := Impl.MlKem.AArch64.Kem16P.encapsH false (fixedHash hole) (prfW hole) Impl.MlKem1024.AArch64.lay1024)
      (by kernel_rfl) (by kernel_rfl)
  · exact okI_of_hole v (e := Impl.MlKem.AArch64.Kem16P.encapsH true (fixedHash hole) (prfW hole) Impl.MlKem1024.AArch64.lay1024)
      (by kernel_rfl) (by kernel_rfl)

theorem decapsP1024_okI :
    Code.okI (Impl.MlKem.AArch64.Kem16P.decaps sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem1024.AArch64.lay1024) = true := by
  cases sha3
  · exact okI_of_hole v (e := Impl.MlKem.AArch64.Kem16P.decaps false (fixedHash hole) (prfW hole) Impl.MlKem1024.AArch64.lay1024)
      (by kernel_rfl) (by kernel_rfl)
  · exact okI_of_hole v (e := Impl.MlKem.AArch64.Kem16P.decaps true (fixedHash hole) (prfW hole) Impl.MlKem1024.AArch64.lay1024)
      (by kernel_rfl) (by kernel_rfl)

/-! The paired instances calling by the addresses in the frame, as they are generated, are those
calling by name with those calls so (`Code.viaSAt`). -/

theorem keyGenP768_via :
    Impl.MlKem.AArch64.Kem16P.keyGen (via := true) sha3 (fixedHash v.callee) v.callee Impl.MlKem.AArch64.lay768 =
      Code.viaSAt (perms sha3) 0 (Impl.MlKem.AArch64.Kem16P.keyGen sha3 (fixedHash v.callee) v.callee Impl.MlKem.AArch64.lay768) := by
  cases sha3 <;> kernel_rfl

theorem encapsP768_via :
    Impl.MlKem.AArch64.Kem16P.encaps (via := true) sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem.AArch64.lay768 =
      Code.viaSAt (perms sha3) 0 (Impl.MlKem.AArch64.Kem16P.encaps sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem.AArch64.lay768) := by
  cases sha3 <;> kernel_rfl

theorem encapsHP768_via :
    Impl.MlKem.AArch64.Kem16P.encapsH (via := true) sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem.AArch64.lay768 =
      Code.viaSAt (perms sha3) 0 (Impl.MlKem.AArch64.Kem16P.encapsH sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem.AArch64.lay768) := by
  cases sha3 <;> kernel_rfl

theorem decapsP768_via :
    Impl.MlKem.AArch64.Kem16P.decaps (via := true) sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem.AArch64.lay768 =
      Code.viaSAt (perms sha3) 0 (Impl.MlKem.AArch64.Kem16P.decaps sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem.AArch64.lay768) := by
  cases sha3 <;> kernel_rfl

theorem keyGenP1024_via :
    Impl.MlKem.AArch64.Kem16P.keyGen (via := true) sha3 (fixedHash v.callee) v.callee Impl.MlKem1024.AArch64.lay1024 =
      Code.viaSAt (perms sha3) 0 (Impl.MlKem.AArch64.Kem16P.keyGen sha3 (fixedHash v.callee) v.callee Impl.MlKem1024.AArch64.lay1024) := by
  cases sha3 <;> kernel_rfl

theorem encapsP1024_via :
    Impl.MlKem.AArch64.Kem16P.encaps (via := true) sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem1024.AArch64.lay1024 =
      Code.viaSAt (perms sha3) 0 (Impl.MlKem.AArch64.Kem16P.encaps sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem1024.AArch64.lay1024) := by
  cases sha3 <;> kernel_rfl

theorem encapsHP1024_via :
    Impl.MlKem.AArch64.Kem16P.encapsH (via := true) sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem1024.AArch64.lay1024 =
      Code.viaSAt (perms sha3) 0 (Impl.MlKem.AArch64.Kem16P.encapsH sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem1024.AArch64.lay1024) := by
  cases sha3 <;> kernel_rfl

theorem decapsP1024_via :
    Impl.MlKem.AArch64.Kem16P.decaps (via := true) sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem1024.AArch64.lay1024 =
      Code.viaSAt (perms sha3) 0 (Impl.MlKem.AArch64.Kem16P.decaps sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem1024.AArch64.lay1024) := by
  cases sha3 <;> kernel_rfl

end

/-! ## The states satisfying the preconditions, with the frame's 32 more bytes of stack -/

/-- The precondition of a contract under `abi`, built with `Sig.contract`, of
a concrete state (`sig_pre`). -/
macro "wipe_pre " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (sig_pre [$ls,*]
   and_intros
   all_goals first | rfl | decide | exact Region.disjoint_of_sep (by decide)))

/-- A region apart from each of the concrete regions `l`, by evaluation. -/
theorem disjoint_of_seps {t : Region} {l : List Region} (h : l.all (fun q => Region.sep t q) = true) :
    ∀ q ∈ l, t.Disjoint q :=
  fun q hq => Region.disjoint_of_sep (List.all_eq_true.mp h q hq)

/-- What `abi.withConsts constants` says of the tables, in a state whose
writable regions are `wr` and whose memory holds the tables by `h`, for 160
bytes of stack below `0x100000`. -/
macro "wipe_consts " wr:term " held " h:term " at " st:term : tactic => `(tactic|
  (refine ⟨?_, $h, ?_, ?_⟩
   · rfl
   · intro r hr
     rw [Optimized.constants_regions] at hr
     rcases hr with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | h⟩⟩⟩⟩
     all_goals first
       | contradiction
       | (refine ⟨by decide, disjoint_of_seps (l := $wr) (by decide), ?_⟩
          intro q hq
          change q ∈ [below (0x100000 : Addr) $st] at hq
          rw [List.mem_singleton.mp hq]
          exact Region.disjoint_of_sep (by decide))
   · intro r hr
     rw [Optimized.constants_regions] at hr
     rcases hr with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | h⟩⟩⟩⟩
     all_goals first | contradiction | decide))

theorem keyGenP768_sat160 : ∃ s, (Proof.MlKem.Scrubbed.keyGenBodyContract (abi.withConsts Optimized.constants) 160).pre s := by
  refine ⟨Optimized.addTables Proof.MlKem.AArch64.KeyGen.sat, ?_⟩
  unfold Proof.MlKem.Scrubbed.keyGenBodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Proof.MlKem.Scrubbed.keyGenBodyContract abi 160).pre (stripConsts Optimized.constants (Optimized.addTables Proof.MlKem.AArch64.KeyGen.sat))
    rw [Optimized.strip_addTables]
    wipe_pre [Spec.MlKem.keyGenSig, abi, argRegs]
  · change ConstsOk Optimized.constants 160 (Optimized.addTables Proof.MlKem.AArch64.KeyGen.sat)
    wipe_consts (Proof.MlKem.AArch64.KeyGen.sat).wr held Optimized.tableMem_held at 160

theorem keyGenP768_sat192 : ∃ s, (Proof.MlKem.Scrubbed.keyGenBodyContract (abi.withConsts Optimized.constants) 192).pre s := by
  refine ⟨Optimized.addTables Proof.MlKem.AArch64.KeyGen.sat, ?_⟩
  unfold Proof.MlKem.Scrubbed.keyGenBodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Proof.MlKem.Scrubbed.keyGenBodyContract abi 192).pre (stripConsts Optimized.constants (Optimized.addTables Proof.MlKem.AArch64.KeyGen.sat))
    rw [Optimized.strip_addTables]
    wipe_pre [Spec.MlKem.keyGenSig, abi, argRegs]
  · change ConstsOk Optimized.constants 192 (Optimized.addTables Proof.MlKem.AArch64.KeyGen.sat)
    wipe_consts (Proof.MlKem.AArch64.KeyGen.sat).wr held Optimized.tableMem_held at 192

theorem encapsP768_sat160 : ∃ s, (Proof.MlKem.Scrubbed.encapsBodyContract (abi.withConsts Optimized.constants) 160).pre s := by
  refine ⟨Optimized.addTables Proof.MlKem.AArch64.Encaps.sat, ?_⟩
  unfold Proof.MlKem.Scrubbed.encapsBodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Proof.MlKem.Scrubbed.encapsBodyContract abi 160).pre (stripConsts Optimized.constants (Optimized.addTables Proof.MlKem.AArch64.Encaps.sat))
    rw [Optimized.strip_addTables]
    wipe_pre [Spec.MlKem.encapsSig, abi, argRegs]
  · change ConstsOk Optimized.constants 160 (Optimized.addTables Proof.MlKem.AArch64.Encaps.sat)
    wipe_consts (Proof.MlKem.AArch64.Encaps.sat).wr held Optimized.tableMem_held at 160

theorem encapsP768_sat192 : ∃ s, (Proof.MlKem.Scrubbed.encapsBodyContract (abi.withConsts Optimized.constants) 192).pre s := by
  refine ⟨Optimized.addTables Proof.MlKem.AArch64.Encaps.sat, ?_⟩
  unfold Proof.MlKem.Scrubbed.encapsBodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Proof.MlKem.Scrubbed.encapsBodyContract abi 192).pre (stripConsts Optimized.constants (Optimized.addTables Proof.MlKem.AArch64.Encaps.sat))
    rw [Optimized.strip_addTables]
    wipe_pre [Spec.MlKem.encapsSig, abi, argRegs]
  · change ConstsOk Optimized.constants 192 (Optimized.addTables Proof.MlKem.AArch64.Encaps.sat)
    wipe_consts (Proof.MlKem.AArch64.Encaps.sat).wr held Optimized.tableMem_held at 192

theorem encapsHP768_sat160 : ∃ s, (Proof.MlKem.Scrubbed.encapsHBodyContract (abi.withConsts Optimized.constants) 160).pre s := by
  refine ⟨Proof.MlKem.AArch64.EncapsH.satHT 1184 1088 32768, ?_⟩
  unfold Proof.MlKem.Scrubbed.encapsHBodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Proof.MlKem.Scrubbed.encapsHBodyContract abi 160).pre
      (stripConsts Optimized.constants (Proof.MlKem.AArch64.EncapsH.satHT 1184 1088 32768))
    rw [Proof.MlKem.AArch64.EncapsH.strip_satHT]
    sig_pre [Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, AArch64.abi, AArch64.argRegs]
    and_intros
    all_goals first
      | exact VG.Proof.MlKem.hMem_h_of (n := 1184) (by decide) Proof.MlKem.AArch64.EncapsH.tabMemH_low
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 160 (Proof.MlKem.AArch64.EncapsH.satHT 1184 1088 32768)
    wipe_consts (Proof.MlKem.AArch64.EncapsH.satH 1184 1088 32768).wr held Proof.MlKem.AArch64.EncapsH.tabMemH_held 1184 at 160

theorem encapsHP768_sat192 : ∃ s, (Proof.MlKem.Scrubbed.encapsHBodyContract (abi.withConsts Optimized.constants) 192).pre s := by
  refine ⟨Proof.MlKem.AArch64.EncapsH.satHT 1184 1088 32768, ?_⟩
  unfold Proof.MlKem.Scrubbed.encapsHBodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Proof.MlKem.Scrubbed.encapsHBodyContract abi 192).pre
      (stripConsts Optimized.constants (Proof.MlKem.AArch64.EncapsH.satHT 1184 1088 32768))
    rw [Proof.MlKem.AArch64.EncapsH.strip_satHT]
    sig_pre [Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, AArch64.abi, AArch64.argRegs]
    and_intros
    all_goals first
      | exact VG.Proof.MlKem.hMem_h_of (n := 1184) (by decide) Proof.MlKem.AArch64.EncapsH.tabMemH_low
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 192 (Proof.MlKem.AArch64.EncapsH.satHT 1184 1088 32768)
    wipe_consts (Proof.MlKem.AArch64.EncapsH.satH 1184 1088 32768).wr held Proof.MlKem.AArch64.EncapsH.tabMemH_held 1184 at 192

theorem encapsHP1024_sat160 : ∃ s, (Proof.MlKem.Scrubbed.encapsH1024BodyContract (abi.withConsts Optimized.constants) 160).pre s := by
  refine ⟨Proof.MlKem.AArch64.EncapsH.satHT 1568 1568 49152, ?_⟩
  unfold Proof.MlKem.Scrubbed.encapsH1024BodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Proof.MlKem.Scrubbed.encapsH1024BodyContract abi 160).pre
      (stripConsts Optimized.constants (Proof.MlKem.AArch64.EncapsH.satHT 1568 1568 49152))
    rw [Proof.MlKem.AArch64.EncapsH.strip_satHT]
    sig_pre [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, AArch64.abi, AArch64.argRegs]
    and_intros
    all_goals first
      | exact VG.Proof.MlKem.hMem_h_of (n := 1568) (by decide) Proof.MlKem.AArch64.EncapsH.tabMemH_low
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 160 (Proof.MlKem.AArch64.EncapsH.satHT 1568 1568 49152)
    wipe_consts (Proof.MlKem.AArch64.EncapsH.satH 1568 1568 49152).wr held Proof.MlKem.AArch64.EncapsH.tabMemH_held 1568 at 160

theorem encapsHP1024_sat192 : ∃ s, (Proof.MlKem.Scrubbed.encapsH1024BodyContract (abi.withConsts Optimized.constants) 192).pre s := by
  refine ⟨Proof.MlKem.AArch64.EncapsH.satHT 1568 1568 49152, ?_⟩
  unfold Proof.MlKem.Scrubbed.encapsH1024BodyContract Optimized.constants
  apply pre_consts.mpr
  constructor
  · change (Proof.MlKem.Scrubbed.encapsH1024BodyContract abi 192).pre
      (stripConsts Optimized.constants (Proof.MlKem.AArch64.EncapsH.satHT 1568 1568 49152))
    rw [Proof.MlKem.AArch64.EncapsH.strip_satHT]
    sig_pre [Spec.MlKem1024.encapsHSig, Spec.MlKem.encapsHSigOf, AArch64.abi, AArch64.argRegs]
    and_intros
    all_goals first
      | exact VG.Proof.MlKem.hMem_h_of (n := 1568) (by decide) Proof.MlKem.AArch64.EncapsH.tabMemH_low
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)
  · change ConstsOk Optimized.constants 192 (Proof.MlKem.AArch64.EncapsH.satHT 1568 1568 49152)
    wipe_consts (Proof.MlKem.AArch64.EncapsH.satH 1568 1568 49152).wr held Proof.MlKem.AArch64.EncapsH.tabMemH_held 1568 at 192

/-! ## The instances -/

section
variable (v : Proof.Sha3.AArch64.Permutation)

/-! The paired instances, named `sfx`, their bodies `xsfx`, with 192 bytes of stack. -/

theorem encapsHP768_scrubbed (sfx : String) :
    Verified target (Impl.MlKem.AArch64.Wipe.encapsH sfx v.callee.name (perms sha3) (Impl.MlKem.AArch64.Kem16P.encapsH (via := true) sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem.AArch64.lay768))
      (Scrubbed.encapsHContract ((abi.withConsts Optimized.constants).withFns (v.callee.name :: perms sha3)) 192) := by
  rw [encapsHP768_via v]
  exact encapsH_wipe (Nat.lt_of_le_of_lt (Nat.le_of_eq (frame_eq sha3)) (by decide)) (callWipeSOk_consts (frame_eq sha3) (by decide)) sfx (Proof.MlKem.AArch64.EncapsH.encapsHP768_verified (sha3 := sha3) v) ⟨encapsHP768_okI (sha3 := sha3) v, fits (encapsHP768_depth (sha3 := sha3) v)⟩ (encapsHP768_depth (sha3 := sha3) v) encapsHP768_sat160 encapsHP768_sat192

theorem encapsP768_scrubbed (sfx : String) :
    Verified target (Impl.MlKem.AArch64.Wipe.encaps sfx v.callee.name (perms sha3) (Impl.MlKem.AArch64.Kem16P.encaps (via := true) sha3 (fixedHash v.callee) (prfW v.callee) Impl.MlKem.AArch64.lay768))
      (Scrubbed.encapsContract ((abi.withConsts Optimized.constants).withFns (v.callee.name :: perms sha3)) 192) := by
  rw [encapsP768_via v]
  exact encaps_wipe (callWipeSOk_consts (frame_eq sha3) (by decide)) sfx (Proof.MlKem.AArch64.Kem16P.encapsP768_verified (sha3 := sha3) v) ⟨encapsP768_okI (sha3 := sha3) v, fits (encapsP768_depth (sha3 := sha3) v)⟩ (encapsP768_depth (sha3 := sha3) v) encapsP768_sat160 encapsP768_sat192

end

end VG.Proof.MlKem.AArch64.Wipe
