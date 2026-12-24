module

public import VerifiedGarbage.Proof.Bignum.AArch64.ProductEightCtSetup
import VerifiedGarbage.Proof.Bignum.AArch64.FastFinishCT
meta import VerifiedGarbage.Proof.Bignum.AArch64.ProductEightCtSetup
import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Bignum.AArch64.BlockedRedcSave
meta import VerifiedGarbage.Proof.Bignum.AArch64.BlockedRedcSave
import VerifiedGarbage.Proof.Bignum.AArch64.BlockedRedcCtSpill
import VerifiedGarbage.Proof.Bignum.AArch64.BlockedRedcLayout
import VerifiedGarbage.Proof.Bignum.AArch64.BlockedRedcCtLoop
import VerifiedGarbage.Proof.Bignum.AArch64.MulAdd

@[expose] public section
namespace VG.Proof.Bignum.AArch64.ProductEight
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Proof.Bignum
open VG.Proof.Bignum.AArch64
open VG.Proof.Bignum.AArch64.BlockedRedc (FastW blocks RedcPreCtx)

theorem pins_fast : Pins FastW [.x0] := fun L s t hs ht => pins_goodW L s t hs.1 ht.1

theorem pins_setup (a : Nat) : Pins (SetupFast a) [.x0, .x8, .x12, .x7] := by
  intro L s t hs ht r hr
  exact Square.pins_setup a L s t hs.1 ht.1 r
    ((show ∀ r ∈ [.x0, .x8, .x12, .x7], r ∈ [.x0, .x8, .x9, .x10, .x12, .x7] by decide) r hr)

theorem pins_final (a b : Nat) : Pins (fun L s => LoopCtx a b L (blocks L) s) [.x0] :=
  fun L s t hs ht => pins_goodW L s t hs.fast.1 ht.fast.1

theorem spill_ctx {o : Nat} (ho : o < 8) (L : Ws) (s : State) (h : RedcPreCtx L s) :
    WP isa (.block (VG.Impl.Bignum.AArch64.BlockedRedc.saves o)) s (RedcPreCtx L) := by
  obtain ⟨mi, hg, hz⟩ := h.fast.1
  refine WP.mono (BlockedRedc.saves_ok hg.scr hg.x0 hg.hdr hz ho h.fast.2.1)
    fun t ⟨_, hout, kt⟩ => ?_
  exact ⟨⟨⟨mi, ⟨hg.scr.congr kt.wr, (kt.gpr .x0 (by decide)).trans hg.x0,
    (BlockedRedc.spill_arrays h.fast.2.1 hout).hdr hg.hdr⟩, hz⟩, h.fast.2⟩,
    (kt.gpr .x8 (by decide)).trans h.ptr, (kt.gpr .x12 (by decide)).trans h.count,
    (kt.gpr .x7 (by decide)).trans h.zero⟩

end VG.Proof.Bignum.AArch64.ProductEight
