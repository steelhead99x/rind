module

public import VerifiedGarbage.Proof.Gcm.X86_64.StitchR.SetupFin
public import VerifiedGarbage.Proof.Gcm.Ctr
public import VerifiedGarbage.Proof.Gcm.X86_64.Cached.PhaseOne
import VerifiedGarbage.Proof.Framework.X86_64.HighKeep
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Gcm.X86_64.Cached.Loop48To
import VerifiedGarbage.Proof.Gcm.X86_64.Cached.Loop48
public import VerifiedGarbage.Proof.Gcm.X86_64.StitchZ.Loop
import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.RegionsSub

/-!
# The 512-bit loop in one pass over a source and then in place

Untrusted: everything here is checked by Lean. `StitchZHTo.encN` runs the
out-of-place loops over the `nb` blocks at `src` (`phase1`, from a state `s₀`
meeting `SPreTo`), then the in-place loop (`StitchZH.body`) over the blocks
at `dst` after them, `N` in all, as `StitchR.encN` does on 256-bit registers:
the in-place loop goes on from `nState s₀ N` (`StitchR.nState`) after the
group the out-of-place loops encrypted last (`switchZ_ok`), and what it
leaves is the contract `StitchR.NPost` (`StitchR.NPost.of_ePost`).

What `phase1` leaves (`PhaseOne`) needs the field's algebra for the powers
the setup stores and for the 48-block loop's: it is proved where that
algebra is imported (`StitchZHTo.phase1_ok`, `StitchZ/OkP.lean`) and passed
to the proofs of `encN`, which so need not import it. `phase1G_ok` proves it
of any setup and 48-block loop that keep `EInvTo` and the cached keys.
-/

@[expose] public section

namespace VG.Proof.Gcm.X86_64.StitchZHTo

open VG VG.X86_64
open VG.Proof.Gcm.X86_64.Stitch (SPre SPreTo EPost CtxMode sp op oR nb nr kp cp yp pp cb ciph sch hk y₀ dp
  dR pR bAddr blk ctb)
open VG.Proof.Gcm.X86_64.StitchZ (EInv AInv FinOk)
open VG.Proof.Gcm.X86_64.StitchZTo (EInvTo AInvTo ReadyTo dst ctbT oAddr)
open VG.Proof.Gcm.X86_64.Pclmul (toNat_ofNat_lt)
open VG.Spec.Gcm (Block blockAt)

/-- `phase1` after its setup, for any 48-block loop `bigC` that keeps `EInvTo`
and the cached keys. -/
theorem phase1G_ok {M : CtxMode} {s₀ : State} (hp : SPreTo M s₀) (hm : nb s₀ % 16 = 0) {P : Nat → Nat → Block}
    (hf : FinOk (hk s₀) P) {bigC : Prog isa} {i : BitVec 32} (t : Nat) (hi : BitVec.signExtend 64 i = BitVec.ofNat 64 t)
    (ht : t < 2 ^ 64) (hbig : ∀ s, t ≤ nb s₀ → EInvTo s₀ P 1 s → VG.Proof.Aes.X86_64.VaesZH.Keys (nr s₀) (sch s₀) s →
      WP isa bigC s fun s' => ∃ e, EInvTo s₀ P e s' ∧ VG.Proof.Aes.X86_64.VaesZH.Keys (nr s₀) (sch s₀) s')
    {s : State} (hR : ReadyTo s₀ P s) (hCache : VG.Proof.Aes.X86_64.VaesZH.Keys (nr s₀) (sch s₀) s) :
    WP isa (.seq Impl.Gcm.X86_64.StitchZHTo.firstTo (.seq (.block [.alu .cmp .r9 (.imm i)])
      (.seq (.ite .b (.block []) bigC) (.seq (.block [.alu .cmp .r9 (.imm 32)])
        (.ite .b (.block []) (.loop Impl.Gcm.X86_64.StitchZHTo.bodyTo .ae)))))) s fun s' =>
      ∃ e, nb s₀ = 16 * e ∧ EInvTo s₀ P e s' ∧ VG.Proof.Aes.X86_64.VaesZH.Keys (nr s₀) (sch s₀) s' := by
  have hn : nb s₀ < 2 ^ 64 := (s₀.gpr .r9).isLt
  refine WP.seq (WP.mono (firstTo_ok hp hR hCache) fun s₂ ⟨hI₂, hCache₂⟩ => ?_)
  refine WP.seq (WP.mono (WP.hkeep rfl (StitchZ.cmp_ok s₂ i t hi)) fun s₃ ⟨⟨hcf, g, l, m, rd, wr⟩, hh⟩ => ?_)
  have hI₃ := hI₂.of_eq g l m rd wr
  have hCache₃ := hCache₂.keep hh (hI₃.a.keys hp)
  rw [hI₂.r9, toNat_ofNat_lt (by omega_using [hn]), toNat_ofNat_lt ht] at hcf
  refine WP.seq (WP.mono (WP.ite (Q := fun s' => ∃ e, EInvTo s₀ P e s' ∧ VG.Proof.Aes.X86_64.VaesZH.Keys (nr s₀) (sch s₀) s')
    (decide (nb s₀ - 16 * (1 - 1) < t)) (by simp only [eval, hcf]) (fun _ => WP.block_nil ⟨1, hI₃, hCache₃⟩)
    (fun h => hbig _ (by simp at h; omega_using [h]) hI₃ hCache₃)) fun s₄ ⟨e, hI₄, hCache₄⟩ => ?_)
  refine WP.seq (WP.mono (WP.hkeep (by decide) (StitchZTo.cmpE_ok hI₄)) fun s₅ ⟨⟨hI₅, hcf₅⟩, hh₅⟩ => ?_)
  exact WP.mono (loopERTo_ok hp hf hI₅ hcf₅ (hCache₄.keep hh₅ (hI₅.a.keys hp))) fun s₆ ⟨e', hlt, hI₆, hK₆⟩ =>
    ⟨e', by have := hI₆.a.le; have := hI₆.one; omega_arith, hI₆, hK₆⟩

end VG.Proof.Gcm.X86_64.StitchZHTo
