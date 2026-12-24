module

public import VerifiedGarbage.Proof.AesGcm.X86_64.Split.CT
public import VerifiedGarbage.Proof.AesGcm.X86_64.OpenSplit.Seal
public import VerifiedGarbage.Proof.AesGcm.X86_64.AbsorbCT
public import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.CT
public import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
public import VerifiedGarbage.Proof.AesGcm.ScratchPrepared16
import VerifiedGarbage.Proof.Framework.X86_64.Spill
import VerifiedGarbage.Proof.Cmac.Dbl
import VerifiedGarbage.Proof.Cmac.Mem
public import VerifiedGarbage.Proof.AesGcm.X86_64.ScrubStub

public import VerifiedGarbage.Proof.Gcm.PrecomputedContract
public import VerifiedGarbage.Proof.AesGcm.X86_64.Flag
public import VerifiedGarbage.Proof.Gcm.PreparedPowers
public import VerifiedGarbage.Proof.AesGcm.Rounds
public import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.BlkCall
public import VerifiedGarbage.Proof.Gcm.X86_64.Prepared.Context
import Mathlib.Data.List.Basic
public import Aesop.BuiltinRules
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.AesGcm.X86_64.VerifiedP
public import VerifiedGarbage.Proof.AesGcm.X86_64.Variant
public import VerifiedGarbage.Proof.AesGcm.X86_64.GhashImpls
public import VerifiedGarbage.Proof.AesGcm.X86_64.Prepared.Short
public import VerifiedGarbage.Proof.Gcm.X86_64.Pclmul.Ghash
import VerifiedGarbage.Proof.Gcm.X86_64.StitchZ.Pow
public import VerifiedGarbage.Proof.Gcm.X86_64.StitchR.Ok
meta import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksTo.Piece
meta import VerifiedGarbage.Impl.Gcm.X86_64.StitchR
meta import VerifiedGarbage.Impl.Gcm.X86_64.StitchAvx8
meta import VerifiedGarbage.Impl.Gcm.X86_64.StitchZHTo
meta import VerifiedGarbage.Proof.AesGcm.X86_64.OpenSplit.Seal
public import VerifiedGarbage.Proof.AesGcm.X86_64.Short.Tab
public import VerifiedGarbage.Proof.Gcm.Poly
import VerifiedGarbage.Proof.AesGcm.X86_64.Short.Bcast
import VerifiedGarbage.Proof.Gcm.Powers
import VerifiedGarbage.Proof.Gcm.X86_64.StitchZ.Loop
import VerifiedGarbage.Proof.AesGcm.X86_64.Fn
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Gcm.Stream
import VerifiedGarbage.Proof.Gcm.Split
import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.Framework.TaintBatch
public import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Verified
import VerifiedGarbage.Proof.AesGcm.X86_64.Short.SealFin
public import VerifiedGarbage.Proof.Gcm.X86_64.StitchAvx8.Ok
import VerifiedGarbage.Proof.Gcm.X86_64.StitchAvx8.Ct
import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.Ok
public import VerifiedGarbage.Proof.AesGcm.X86_64.Prepared.Verified
public import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
public import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
public import VerifiedGarbage.Proof.AesGcm.X86_64.Prepared.BlocksVerified
public import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksVerifiedP
public import VerifiedGarbage.Impl.StackScratch.X86_64
import VerifiedGarbage.Proof.AesGcm.ScratchPrepared16
import VerifiedGarbage.Proof.AesGcm.Scratch
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.CT
public import VerifiedGarbage.Proof.AesGcm.X86_64.OpenSplit.Prefix
public import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksTo.Contract
public import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksTo.Piece
public import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.Call
import VerifiedGarbage.Proof.Framework.X86_64.WidenArray

/-! ### `AesGcm.X86_64.Prepared.StreamCallee`, which only this module used -/

section

/-! # Prepared-context StreamCallee contracts -/

@[expose] public section

set_option linter.unusedSimpArgs false
namespace VG.Proof.AesGcm.X86_64.StreamTo
open VG VG.X86_64 VG.Impl.AesGcm.X86_64
open Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm (arg args rounds)

theorem encSpecPrepared_pre {s : State} (h : encCallPre CtxMode.prepared s) :
    (Proof.AesGcm.streamEncryptPreparedRoundsContract X86_64.abi 2608).pre s := by
  sig_split h
  rename_i a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ a₁₇ a₁₈ a₁₉ a₂₀ a₂₁
  have a₂₂ := h
  clear h
  sig_pre [Proof.AesGcm.streamEncryptPreparedRoundsContract, Proof.Gcm.streamCryptPrecomputedSig, Proof.Gcm.streamCryptPrecomputedSig,
    Proof.Gcm.streamCryptPowersPre, X86_64.abi, X86_64.argRegs, List.range, List.range.loop]
  sig_reduce [Proof.AesGcm.streamEncryptPreparedRoundsContract, Proof.Gcm.streamCryptPrecomputedSig, Proof.Gcm.streamCryptPrecomputedSig,
    Proof.Gcm.streamCryptPowersPre, X86_64.abi, X86_64.argRegs, Proof.AesGcm.arg, Proof.AesGcm.args,
    Proof.AesGcm.ret, X86_64.stackArg, X86_64.stackArgAddr, List.getD, List.range, List.range.loop,
    VG.X86_64.below]
  simp only [Proof.AesGcm.arg, Proof.AesGcm.args, Proof.AesGcm.ret, X86_64.stackArg, X86_64.stackArgAddr,
    VG.X86_64.below, Nat.mul_one, Proof.AesGcm.rounds, CtxMode.prepared, CtxMode.preparedN, VG.Proof.Gcm.X86_64.Stitch.PowersN, Spec.Gcm.PreparedPowersRepr] at *
  sig_and_intros
  all_goals with_reducible assumption

theorem encSpecPrepared_post {s s' : State} (hR : Proof.AesGcm.rounds s)
    (h : (Proof.AesGcm.streamEncryptPreparedRoundsContract X86_64.abi 2608).post s s') :
    Proof.AesGcm.streamEncryptX86_64.post s s' := by
  sig_post [Proof.AesGcm.streamEncryptPreparedRoundsContract, Proof.Gcm.streamCryptPrecomputedSig, Proof.Gcm.streamCryptPrecomputedSig,
    Proof.Gcm.streamCryptPowersPre, X86_64.abi, X86_64.argRegs, Proof.AesGcm.streamEncryptRoundsPost] at h
  sig_reduce [Proof.AesGcm.streamEncryptPreparedRoundsContract, Proof.Gcm.streamCryptPrecomputedSig, Proof.Gcm.streamCryptPrecomputedSig, X86_64.abi,
    X86_64.argRegs, X86_64.stackArg, X86_64.stackArgAddr, List.range, List.range.loop] at h
  exact h hR

theorem encSpecPrepared_pub {s₁ s₂ : State} (h : encCallPub s₁ s₂) :
    (Proof.AesGcm.streamEncryptPreparedRoundsContract X86_64.abi 2608).pub s₁ s₂ := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, aMd⟩ := h
  sig_pub [Proof.AesGcm.streamEncryptPreparedRoundsContract, Proof.Gcm.streamCryptPrecomputedSig, Proof.Gcm.streamCryptPrecomputedSig, X86_64.abi,
    X86_64.argRegs]
  sig_reduce [Proof.AesGcm.streamEncryptPreparedRoundsContract, Proof.Gcm.streamCryptPrecomputedSig, Proof.Gcm.streamCryptPrecomputedSig, X86_64.abi,
    X86_64.argRegs, X86_64.stackArg, X86_64.stackArgAddr, List.range, List.range.loop, Proof.AesGcm.arg]
  simp only [Proof.AesGcm.arg, X86_64.stackArg, X86_64.stackArgAddr] at a₈
  sig_and_intros
  all_goals first | with_reducible assumption | trivial

def EncFn.ofPrepared (f : Fn)
    (hv : Verified X86_64.target f.code (Proof.AesGcm.streamEncryptPreparedRoundsContract X86_64.abi 2608))
    (sp : f.code.all (fun i => !X86_64.isa.writesSp i) = true) (xd : f.code.x86_64Depth ≤ 2608)
    (mx : f.code.allInstrs (fun i => !loadsMxcsr i) = true) : EncFn CtxMode.prepared where
  fn := f
  ok s h := by
    obtain ⟨t, s', he, ha, hp⟩ := hv.1 s (encSpecPrepared_pre h)
    exact ⟨t, s', he, ha, encSpecPrepared_post h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp⟩
  ct s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hq e₁ e₂ := hv.2.1 s₁ s₂ t₁ t₂ s₁' s₂' (encSpecPrepared_pre h₁) (encSpecPrepared_pre h₂)
    (encSpecPrepared_pub hq) e₁ e₂
  sp := SpSafe.of_all sp
  xd := xd
  mx := mx
  spAll := sp

end VG.Proof.AesGcm.X86_64.StreamTo

end

end

/-! ### `AesGcm.X86_64.Prepared.GatherCallee`, which only this module used -/

section

/-! ### `AesGcm.X86_64.Short.Pow`, which only this module used -/

section

/-!
# AES-GCM's short path on x86-64: the powers of the hash subkey

Untrusted: everything here is checked by Lean, and computes in the field
(`Proof/Gcm/Poly.lean`). `powers` stores the table of powers that `ghash`
reads (`TabF`: group `j`, lane `l` is `Tₖ` with `x · Tₖ = Hᵏ`,
`k = 4 j + 4 - l`, which is `TabOk`, `tabOk_of_F`): `H'`–`H'⁴` in SSE
(`vg_ghash_pclmul`'s `hInv` and `pows`, `powSse_ok`), as group 0
(`pow4_ok`), then each further group from one below it times a power
(`StitchZ.powLoad_ok`, `powMore_ok`), as far as `m'` (in `rax`) needs. The
registers the first block leaves: `powHead_ok`. For the end of a long
`seal`, `finPow` leaves `H'` and `H'²` (`finPow_ok`), which multiply as one
and two steps of `GHASH` (`step1'`, `step2`, `finPow_facts`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Short

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.Short VG.WriteBytes
open VG.Proof.AesGcm.X86_64 VG.Proof.Gcm.Poly
open VG.Proof.Gcm.X86_64 (revMask)
open VG.Proof.Gcm.X86_64.Pclmul (Prod reduceB prod Only const_ok ldrev_ok hInv_ok pows_ok)
open VG.Impl.Gcm.X86_64.Pclmul (poly)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt)

/-- The table at `T` holds `n` groups of powers of `H`, in the field: lane
`l` of group `j` is `Tₖ` with `x · Tₖ = Hᵏ`, `k = 4 j + 4 - l`. -/
def TabF (m : Mem) (T : Addr) (H : Block) (n : Nat) : Prop :=
  ∀ j < n, ∀ l < 4, x * φ (m.readW (T + BitVec.ofNat 64 (64 * j + 16 * l)) 128) = φ H ^ (4 * j + 4 - l)

theorem x_φ_hInvF_hpow (H : Block) (k : Nat) :
    x * φ (VG.Proof.Gcm.X86_64.StitchZP.hInvF (Spec.Gcm.hpow H k)) = φ H ^ k := by
  rw [VG.Proof.Gcm.X86_64.StitchZP.hInvF, VG.Proof.Gcm.X86_64.Pclmul.x_φ_hInv, φ_hpow]

/-- `x` has an inverse. -/
theorem x_inv : ∃ y, x * y = 1 := ⟨_, by rw [VG.Proof.Gcm.X86_64.Pclmul.x_φ_hInv, φ_one]⟩

theorem tabOk_of_F {m : Mem} {T : Addr} {H : Block} {n : Nat} (h : TabF m T H n) : TabOk m T H n :=
  fun j hj l hl => φ_inj (by
    obtain ⟨y, hy⟩ := x_inv
    have e := (h j hj l hl).trans (x_φ_hInvF_hpow H (4 * j + 4 - l)).symm
    calc _ = y * (x * φ (m.readW (T + BitVec.ofNat 64 (64 * j + 16 * l)) 128)) := by
          rw [← mul_assoc, mul_comm y x, hy, one_mul]
      _ = _ := by rw [e, ← mul_assoc, mul_comm y x, hy, one_mul])

theorem F_of_tabOk {m : Mem} {T : Addr} {H : Block} {n : Nat} (h : TabOk m T H n) : TabF m T H n :=
  fun j hj l hl => by rw [h j hj l hl, x_φ_hInvF_hpow]

/-- `H'`–`H'⁴` in `xmm3`–`xmm6`, from the hash subkey at `r13 + 240`, and the
mask and the reduction constant in `xmm0` and `xmm1`. -/
theorem powSse_ok (s : State) (hin : InRegions (s.rd ++ s.wr) (s.gpr .r13 + BitVec.ofInt 64 ((240 : Nat) : Int)) 16) :
    WP isa (.block powSse) s fun t =>
      t.xmm .xmm0 = revMask ∧ t.xmm .xmm1 = poly ∧
      x * φ (t.xmm .xmm3) = φ (blockAt s.mem (s.gpr .r13 + BitVec.ofInt 64 ((240 : Nat) : Int))) ∧
      x * φ (t.xmm .xmm4) = φ (blockAt s.mem (s.gpr .r13 + BitVec.ofInt 64 ((240 : Nat) : Int))) ^ 2 ∧
      x * φ (t.xmm .xmm5) = φ (blockAt s.mem (s.gpr .r13 + BitVec.ofInt 64 ((240 : Nat) : Int))) ^ 3 ∧
      x * φ (t.xmm .xmm6) = φ (blockAt s.mem (s.gpr .r13 + BitVec.ofInt 64 ((240 : Nat) : Int))) ^ 4 ∧
      (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  simp only [powSse, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (const_ok .xmm0 _ s (by decide)) fun s₁ ⟨c₁, o₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (const_ok .xmm1 _ s₁ (by decide)) fun s₂ ⟨c₂, o₂⟩ => ?_
  have o₁₂ := o₁.trans o₂
  rw [WP.block_append_iff]
  refine WP.mono (ldrev_ok .xmm7 .r13 240 s₂ (by decide) (by rw [o₂.xmm _ (by decide), c₁, VG.Proof.Gcm.X86_64.Pclmul.rev_eq])
    (by rw [o₁₂.rd, o₁₂.wr, o₁₂.gpr _ (by decide)]; exact hin)) fun s₃ ⟨l₃, o₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (hInv_ok s₃) fun s₄ ⟨t₄, o₄⟩ => ?_
  have x1 : s₄.xmm .xmm1 = poly := by rw [o₄.xmm _ (by decide), o₃.xmm _ (by decide), c₂]
  refine WP.mono (pows_ok (H := blockAt s.mem (s.gpr .r13 + BitVec.ofInt 64 ((240 : Nat) : Int))) s₄ x1
    (by rw [t₄, l₃, o₁₂.mem, o₁₂.gpr _ (by decide)]))
    fun t ⟨H2, H3, H4, o⟩ => ?_
  have O := o₁₂.trans (o₃.trans (o₄.trans o))
  refine ⟨by rw [o.xmm _ (by decide), o₄.xmm _ (by decide), o₃.xmm _ (by decide), o₂.xmm _ (by decide), c₁,
    VG.Proof.Gcm.X86_64.Pclmul.rev_eq],
    by rw [o.xmm _ (by decide), x1], by rw [o.xmm _ (by decide), t₄, l₃, o₁₂.mem, o₁₂.gpr _ (by decide)],
    H2, H3, H4, O.gpr, O.mem, O.rd, O.wr⟩

/-- The register of `H'⁴⁻ˡ`, lane `l` of group 0. -/
def pr4 : Nat → XReg
  | 0 => .xmm6 | 1 => .xmm5 | 2 => .xmm4 | _ => .xmm3

/-- `H'⁴`, `H'³`, `H'²`, `H'` into the lanes of `zmm8`. -/
theorem pow4a_ok (s : State) :
    WP isa (.block [.vop (.vinserti128 .xmm8 .xmm6 .xmm5 1), .vop (.vinserti128 .xmm9 .xmm4 .xmm3 1),
        .zop (.vshufi32x4 .xmm8 .xmm8 .xmm9 0x44)]) s fun t =>
      (∀ l < 4, t.zlane .xmm8 l = s.xmm (pr4 l)) ∧ ZFrame [.xmm8, .xmm9] s t := by
  refine WP.mono (WP.zframe (rs := [.xmm8, .xmm9]) (by decide)
    (Q := fun t => ∀ l < 4, t.zlane .xmm8 l = s.xmm (pr4 l)) ?_) fun t h => h
  rw [WP.block_cons_iff]; refine ⟨_, rfl, ?_⟩
  rw [WP.block_cons_iff]; refine ⟨_, rfl, ?_⟩
  rw [WP.block_cons_iff]; refine ⟨_, rfl, WP.block_nil fun l hl => ?_⟩
  simp only [VOp.exec]
  rcases (by omega_arith : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
  all_goals simp (disch := decide) only [zlane_vshufi32x4, VG.Proof.Gcm.X86_64.StitchZ.shuf44_0, VG.Proof.Gcm.X86_64.StitchZ.shuf44_1,
    VG.Proof.Gcm.X86_64.StitchZ.shuf44_2, VG.Proof.Gcm.X86_64.StitchZ.shuf44_3, VG.Proof.Gcm.X86_64.StitchZ.State.zlane_setV256, State.zlane_setV_ne,
    reduceCtorEq, ↓reduceIte, Nat.one_ne_zero, BitVec.getLsbD_ofNat]
  all_goals simp [State.lane, State.zlane, State.setV, pr4]

/-- Group `j` of the table at `T` holds its powers of `H`. -/
def GrpOk (m : Mem) (T : Addr) (H : Block) (j : Nat) : Prop :=
  ∀ l < 4, x * φ (m.readW (T + BitVec.ofNat 64 (64 * j + 16 * l)) 128) = φ H ^ (4 * j + 4 - l)

/-- A group outside a 64-byte write is kept. -/
theorem GrpOk.keep {m m' : Mem} {T : Addr} {H : Block} {i j : Nat} (h : GrpOk m T H j)
    (f : Frame [⟨T + BitVec.ofNat 64 (64 * i), 64⟩] m m') (hij : i ≠ j) (hi : i < 8) (hj : j < 8) :
    GrpOk m' T H j := fun l hl => by
  rw [f.readW (r := ⟨T + BitVec.ofNat 64 (64 * j + 16 * l), 16⟩) (Region.contains_self _ _) (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint T (by omega_arith) (by omega_arith) (by omega_arith)) (by decide)]
  exact h l hl

/-- `powLoad d k`: group `k + d / 64` from group `k`, times `zmm12`, whose
lanes are `Tₑ`. -/
theorem powLoadG_ok {T : Addr} {H : Block} {d k e : Nat} (hd : d = 64 * (e / 4)) (he : e % 4 = 0)
    (hk : k + d / 64 < 8) (s : State) (hr11 : s.gpr .r11 = T)
    (h1 : ∀ l < 4, s.zlane .xmm1 l = poly) (hB : ∀ l < 4, x * φ (s.zlane .xmm12 l) = φ H ^ e)
    (hG : GrpOk s.mem T H k) (hin : InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 (64 * k)) 64)
    (hout : InRegions s.wr (T + BitVec.ofNat 64 (d + 64 * k)) 64) :
    WP isa (.block (VG.Impl.Gcm.X86_64.StitchZ.powLoad d k)) s fun t =>
      GrpOk t.mem T H (k + d / 64) ∧ Frame [⟨T + BitVec.ofNat 64 (64 * (k + d / 64)), 64⟩] s.mem t.mem ∧
      t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ r, r ≠ .xmm7 → r ≠ .xmm8 → r ≠ .xmm9 → r ≠ .xmm10 → r ≠ .xmm11 → ∀ l < 4, t.zlane r l = s.zlane r l) := by
  have ea : ∀ n : Nat, s.gpr .r11 + BitVec.ofInt 64 ((n : Nat) : Int) = T + BitVec.ofNat 64 n := fun n => by
    rw [hr11, BitVec.ofInt_natCast]
  have hdk : d + 64 * k = 64 * (k + d / 64) := by omega_arith
  refine WP.mono (VG.Proof.Gcm.X86_64.StitchZ.powLoad_ok d k s h1 (by rw [ea]; exact hin) (by rw [ea]; exact hout))
    fun t ⟨⟨v, mt, hv⟩, gt, rdt, wrt, zt⟩ => ⟨fun l hl => ?_, ?_, gt, rdt, wrt, zt⟩
  · have ha : T + BitVec.ofNat 64 (64 * (k + d / 64) + 16 * l) =
        T + BitVec.ofNat 64 (d + 64 * k) + BitVec.ofNat 64 (16 * l) := by
      rw [add_ofNat_ofNat, show d + 64 * k + 16 * l = 64 * (k + d / 64) + 16 * l by omega_arith]
    rw [mt, ea, ha]
    have e := readW_writeW_inside s.mem (T + BitVec.ofNat 64 (d + 64 * k)) v (k := 16 * l) (n := 16)
      (by omega_arith) (by decide)
    rw [show 8 * 16 = 128 from rfl, show 8 * (16 * l) = 128 * l by omega_arith] at e
    rw [e, hv l hl, ea, add_ofNat_ofNat, VG.Proof.Gcm.X86_64.StitchZ.φ_lanemul (hG l hl) (hB l hl)]
    congr 1; omega_arith
  · rw [mt, ea, hdk]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) v (Region.contains_self _ _)

/-- While `powMore` runs: `n` groups of the table at `T`, written only in
the table, and the registers it does not write. -/
structure PI (s₀ : State) (T : Addr) (H : Block) (n : Nat) (t : State) : Prop where
  tab : TabF t.mem T H n
  frame : Frame [⟨T, 512⟩] s₀.mem t.mem
  gpr : t.gpr = s₀.gpr
  rd : t.rd = s₀.rd
  wr : t.wr = s₀.wr
  z0 : ∀ l < 4, t.zlane .xmm0 l = s₀.zlane .xmm0 l
  z1 : ∀ l < 4, t.zlane .xmm1 l = s₀.zlane .xmm1 l

/-- Group `n` from group `k` (`powLoad d k`, `n = k + d / 64`). -/
theorem powLoadT_ok {s₀ : State} {T : Addr} {H : Block} {d k e n : Nat} (hd : d = 64 * (e / 4)) (he : e % 4 = 0)
    (hkn : k < n) (hn : n = k + d / 64) (hn8 : n < 8) (t : State) (hI : PI s₀ T H n t)
    (hr11 : t.gpr .r11 = T) (hB : ∀ l < 4, x * φ (t.zlane .xmm12 l) = φ H ^ e)
    (h1 : ∀ l < 4, s₀.zlane .xmm1 l = poly) (hw : Covers [⟨T, 512⟩] s₀.wr) :
    WP isa (.block (VG.Impl.Gcm.X86_64.StitchZ.powLoad d k)) t fun t' =>
      PI s₀ T H (n + 1) t' ∧ ∀ l < 4, t'.zlane .xmm12 l = t.zlane .xmm12 l := by
  have hwt : Covers [⟨T, 512⟩] t.wr := by rw [hI.wr]; exact hw
  refine WP.mono (powLoadG_ok hd he (by omega_arith) t hr11 (fun l hl => by rw [hI.z1 l hl, h1 l hl]) hB
    (hI.tab k hkn) (in_left (in_off hwt (by omega_arith) (by decide)))
    (in_off hwt (by omega_arith) (by decide))) fun t' ⟨g', f', gp', rd', wr', z'⟩ => ⟨⟨fun j hj => ?_, ?_,
      by rw [gp', hI.gpr], by rw [rd', hI.rd], by rw [wr', hI.wr], fun l hl => by rw [z' _ (by decide) (by decide)
      (by decide) (by decide) (by decide) l hl, hI.z0 l hl], fun l hl => by rw [z' _ (by decide) (by decide)
      (by decide) (by decide) (by decide) l hl, hI.z1 l hl]⟩,
    fun l hl => z' _ (by decide) (by decide) (by decide) (by decide) (by decide) l hl⟩
  · by_cases hjn : j = n
    · subst hjn; rw [hn]; exact g'
    · exact GrpOk.keep (hI.tab j (by omega_arith)) (i := n) (by rw [hn]; exact f') (by omega_arith) (by omega_arith) (by omega_arith)
  · exact hI.frame.trans (f'.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub_base T (by omega_arith)⟩)

/-- The broadcast of a power from the table into `zmm12`. -/
theorem bcastT_ok {s₀ : State} {T : Addr} {H : Block} {n j : Nat} (hj : j < n) (t : State)
    (hI : PI s₀ T H n t) (hr11 : t.gpr .r11 = T) (hw : Covers [⟨T, 512⟩] s₀.wr) (hj8 : j < 8) :
    WP isa (.block [.vbroadcasti32x4 .xmm12 (at_ .r11 (64 * j))]) t fun t' =>
      PI s₀ T H n t' ∧ (∀ l < 4, x * φ (t'.zlane .xmm12 l) = φ H ^ (4 * j + 4)) := by
  have hin : InRegions (t.rd ++ t.wr) (t.gpr .r11 + BitVec.ofNat 64 (64 * j)) 16 := by
    rw [hr11, hI.rd, hI.wr]; exact in_left (in_off hw (by omega_arith) (by decide))
  rw [WP.block_cons_iff]
  refine ⟨_, VG.Proof.Gcm.X86_64.StitchZ.bcast_exec .xmm12 .r11 (64 * j) t hin, WP.block_nil ⟨?_, fun l hl => ?_⟩⟩
  · exact ⟨hI.tab, hI.frame, hI.gpr, hI.rd, hI.wr,
      fun l hl => by rw [State.zlane_setZ_ne _ (by decide) _ _ _ _ hl, hI.z0 l hl],
      fun l hl => by rw [State.zlane_setZ_ne _ (by decide) _ _ _ _ hl, hI.z1 l hl]⟩
  · rw [VG.Proof.Gcm.X86_64.StitchZ.zlane_bcast _ _ _ hl, hr11]
    have := hI.tab j hj 0 (by decide)
    rwa [Nat.mul_zero, Nat.add_zero, Nat.sub_zero] at this

theorem PI.mono {s₀ : State} {T : Addr} {H : Block} {n m : Nat} {t : State} (h : PI s₀ T H n t) (hm : m ≤ n) :
    PI s₀ T H m t :=
  ⟨fun j hj => h.tab j (by omega_arith), h.frame, h.gpr, h.rd, h.wr, h.z0, h.z1⟩

/-- `cmp rax, k` in `powMore`. -/
theorem cmpRax_ok {s₀ : State} {T : Addr} {H : Block} {n g k : Nat} (t : State) (hI : PI s₀ T H n t)
    (hrax : t.gpr .rax = BitVec.ofNat 64 (4 * g)) (hg : g ≤ 8) (hk : k < 2 ^ 31) :
    WP isa (.block [.alu .cmp .rax (imm k)]) t fun t' =>
      t'.cf = some (decide (4 * g < k)) ∧ PI s₀ T H n t' ∧ (∀ l < 4, t'.zlane .xmm12 l = t.zlane .xmm12 l) := by
  apply WP.of_runBlock
  refine ⟨_, by simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc, imm]; rfl,
    ?_, ?_, ?_⟩
  · rw [cf_arithFlags, hrax, imm_eq hk, toNat_ofNat_of_lt (by omega_arith), toNat_ofNat_of_lt (by omega_arith)]
  · exact ⟨hI.tab, hI.frame, hI.gpr, hI.rd, hI.wr, hI.z0, hI.z1⟩
  · exact fun _ _ => rfl

/-- The groups of powers after the first, as far as `m' = 4 g` needs. -/
theorem powMore_ok {s₀ : State} {T : Addr} {H : Block} {g : Nat} (hg1 : 1 ≤ g) (hg : g ≤ 8) (t : State)
    (hI : PI s₀ T H 1 t) (hr11 : t.gpr .r11 = T) (hrax : t.gpr .rax = BitVec.ofNat 64 (4 * g))
    (h1 : ∀ l < 4, s₀.zlane .xmm1 l = poly) (hw : Covers [⟨T, 512⟩] s₀.wr) :
    WP isa powMore t (PI s₀ T H g) := by
  have r11 : ∀ {n} {t' : State}, PI s₀ T H n t' → t'.gpr .r11 = T := fun h => by rw [h.gpr, ← hI.gpr, hr11]
  have rax : ∀ {n} {t' : State}, PI s₀ T H n t' → t'.gpr .rax = BitVec.ofNat 64 (4 * g) := fun h => by
    rw [h.gpr, ← hI.gpr, hrax]
  refine WP.seq (WP.mono (cmpRax_ok t hI hrax hg (by decide)) fun t₁ ⟨c₁, I₁, _⟩ => ?_)
  refine WP.ite (decide (4 * g < 5)) (by simp only [eval, c₁]) (fun h => WP.block_nil (I₁.mono ?_)) fun h => ?_
  · have := of_decide_eq_true h; omega_arith
  have h₁ : 2 ≤ g := by have := of_decide_eq_false h; omega_arith
  -- `H'⁸`–`H'⁵`.
  rw [show ([.vbroadcasti32x4 .xmm12 (at_ .r11 0)] ++ VG.Impl.Gcm.X86_64.StitchZ.powLoad 64 0 ++
      [.alu .cmp .rax (imm 9)] : List Instr) = [.vbroadcasti32x4 .xmm12 (at_ .r11 (64 * 0))] ++
      (VG.Impl.Gcm.X86_64.StitchZ.powLoad 64 0 ++ [.alu .cmp .rax (imm 9)]) from rfl]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (bcastT_ok (by decide) t₁ I₁ (r11 I₁) hw (by decide)) fun t₂ ⟨I₂, b₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (powLoadT_ok (e := 4) rfl rfl (by decide) rfl (by decide) t₂ I₂ (r11 I₂) b₂ h1 hw)
    fun t₃ ⟨I₃, _⟩ => ?_
  refine WP.mono (cmpRax_ok t₃ I₃ (rax I₃) hg (by decide)) fun t₄ ⟨c₄, I₄, _⟩ => ?_
  refine WP.ite (decide (4 * g < 9)) (by simp only [eval, c₄]) (fun h => WP.block_nil (I₄.mono ?_)) fun h => ?_
  · have := of_decide_eq_true h; omega_arith
  have h₂ : 3 ≤ g := by have := of_decide_eq_false h; omega_arith
  -- `H'¹⁶`–`H'⁹`.
  rw [show ([.vbroadcasti32x4 .xmm12 (at_ .r11 64)] ++
      (List.range 2).flatMap (VG.Impl.Gcm.X86_64.StitchZ.powLoad 128) ++ [.alu .cmp .rax (imm 17)] : List Instr) =
      [.vbroadcasti32x4 .xmm12 (at_ .r11 (64 * 1))] ++ (VG.Impl.Gcm.X86_64.StitchZ.powLoad 128 0 ++
      (VG.Impl.Gcm.X86_64.StitchZ.powLoad 128 1 ++ [.alu .cmp .rax (imm 17)])) from rfl]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (bcastT_ok (by decide) t₄ I₄ (r11 I₄) hw (by decide)) fun t₅ ⟨I₅, b₅⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (powLoadT_ok (e := 8) rfl rfl (by decide) rfl (by decide) t₅ I₅ (r11 I₅) b₅ h1 hw)
    fun t₆ ⟨I₆, z₆⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (powLoadT_ok (e := 8) rfl rfl (by decide) rfl (by decide) t₆ I₆ (r11 I₆)
    (fun l hl => by rw [z₆ l hl]; exact b₅ l hl) h1 hw) fun t₇ ⟨I₇, _⟩ => ?_
  refine WP.mono (cmpRax_ok t₇ I₇ (rax I₇) hg (by decide)) fun t₈ ⟨c₈, I₈, _⟩ => ?_
  refine WP.ite (decide (4 * g < 17)) (by simp only [eval, c₈]) (fun h => WP.block_nil (I₈.mono ?_)) fun h => ?_
  · have := of_decide_eq_true h; omega_arith
  -- `H'³²`–`H'¹⁷`.
  rw [show (.vbroadcasti32x4 .xmm12 (at_ .r11 192) ::
      (List.range 4).flatMap (VG.Impl.Gcm.X86_64.StitchZ.powLoad 256) : List Instr) =
      [.vbroadcasti32x4 .xmm12 (at_ .r11 (64 * 3))] ++ (VG.Impl.Gcm.X86_64.StitchZ.powLoad 256 0 ++
      (VG.Impl.Gcm.X86_64.StitchZ.powLoad 256 1 ++ (VG.Impl.Gcm.X86_64.StitchZ.powLoad 256 2 ++
      VG.Impl.Gcm.X86_64.StitchZ.powLoad 256 3))) from rfl]
  rw [WP.block_append_iff]
  refine WP.mono (bcastT_ok (by decide) t₈ I₈ (r11 I₈) hw (by decide)) fun u₁ ⟨J₁, b₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (powLoadT_ok (e := 16) rfl rfl (by decide) rfl (by decide) u₁ J₁ (r11 J₁) b₁ h1 hw)
    fun u₂ ⟨J₂, z₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (powLoadT_ok (e := 16) rfl rfl (by decide) rfl (by decide) u₂ J₂ (r11 J₂)
    (fun l hl => by rw [z₂ l hl]; exact b₁ l hl) h1 hw) fun u₃ ⟨J₃, z₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (powLoadT_ok (e := 16) rfl rfl (by decide) rfl (by decide) u₃ J₃ (r11 J₃)
    (fun l hl => by rw [z₃ l hl, z₂ l hl]; exact b₁ l hl) h1 hw) fun u₄ ⟨J₄, z₄⟩ => ?_
  refine WP.mono (powLoadT_ok (e := 16) rfl rfl (by decide) rfl (by decide) u₄ J₄ (r11 J₄)
    (fun l hl => by rw [z₄ l hl, z₃ l hl, z₂ l hl]; exact b₁ l hl) h1 hw) fun u₅ ⟨J₅, _⟩ => J₅.mono hg

/-- Group 0 stored. -/
theorem store8_ok (t : State) {T : Addr} (hr11 : t.gpr .r11 = T) (hw : InRegions t.wr T 64) :
    WP isa (.block [.vmovdqu32Store (at_ .r11 0) .xmm8]) t fun t' =>
      t'.mem = t.mem.writeW T (t.zmm .xmm8) ∧ t'.gpr = t.gpr ∧ t'.rd = t.rd ∧ t'.wr = t.wr ∧
      ∀ r l, t'.zlane r l = t.zlane r l := by
  have e : t.gpr .r11 + BitVec.ofInt 64 ((0 : Nat) : Int) = T := by rw [hr11, BitVec.ofInt_natCast, BitVec.add_zero]
  rw [WP.block_cons_iff]
  refine ⟨_, by simp only [isa, exec, State.store512_eq, State.ea, at_, e, hw, ite_true]; rfl, WP.block_nil ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- The table of powers of the hash subkey, `m' = 4 g` of them at least, at
`W + 1536`. -/
theorem powers_ok {Ctx W SP : Addr} {g : Nat} (s : State) (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s)
    (hmp : s.mem.readW (W + BitVec.ofNat 64 288) 64 = BitVec.ofNat 64 (4 * g)) (hg1 : 1 ≤ g) (hg : g ≤ 8) :
    WP isa powers s fun t =>
      TabOk t.mem (W + BitVec.ofNat 64 1536) (Spec.Gcm.ctxH s.mem Ctx) g ∧
      Frame [⟨W + BitVec.ofNat 64 1536, 512⟩] s.mem t.mem ∧
      (∀ l < 4, t.zlane .xmm0 l = revMask) ∧ (∀ l < 4, t.zlane .xmm1 l = poly) ∧
      (∀ r, r ≠ .rax → r ≠ .r11 → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have hT : Covers [⟨W + BitVec.ofNat 64 1536, 512⟩] s.wr := he.perm.wC (by decide)
  have e240 : s.gpr .r13 + BitVec.ofInt 64 ((240 : Nat) : Int) = Ctx + BitVec.ofNat 64 240 := by
    rw [he.r13, BitVec.ofInt_natCast]
  rw [powers, show powSse ++ ptr .r11 .r15 tbO ++ pow4 ++ [.mov .rax (.mem (at_ .r15 mpO))] =
    powSse ++ (ptr .r11 .r15 tbO ++ ([.vop (.vinserti128 .xmm8 .xmm6 .xmm5 1), .vop (.vinserti128 .xmm9 .xmm4 .xmm3 1),
      .zop (.vshufi32x4 .xmm8 .xmm8 .xmm9 0x44)] ++ ([.vmovdqu32Store (at_ .r11 0) .xmm8] ++
      (([.vop (.vinserti128 .xmm0 .xmm0 .xmm0 1), .zop (.vshufi32x4 .xmm0 .xmm0 .xmm0 0x44)] ++
        [.vop (.vinserti128 .xmm1 .xmm1 .xmm1 1), .zop (.vshufi32x4 .xmm1 .xmm1 .xmm1 0x44)]) ++
      [.mov .rax (.mem (at_ .r15 mpO))])))) from rfl]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (powSse_ok s (by rw [e240]; exact he.perm.ctxR (by decide)))
    fun s₁ ⟨x0, x1, H1, H2, H3, H4, g₁, m₁, rd₁, wr₁⟩ => ?_
  rw [e240, ← VG.Proof.AesGcm.X86_64.ctxH_eq] at H1 H2 H3 H4
  rw [WP.block_append_iff]
  obtain ⟨s₂, run₂, r11₂, g₂, m₂, rd₂, wr₂, x₂⟩ : ∃ s₂, runBlock isa (ptr .r11 .r15 tbO) s₁ = some s₂ ∧
      s₂.gpr .r11 = W + BitVec.ofNat 64 1536 ∧ (∀ r, r ≠ .r11 → s₂.gpr r = s₁.gpr r) ∧ s₂.mem = s₁.mem ∧
      s₂.rd = s₁.rd ∧ s₂.wr = s₁.wr ∧ ∀ r l, s₂.zlane r l = s₁.zlane r l := by
    refine ⟨_, by xrun [tbO], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [gpr_setReg, gpr_arithFlags, g₁ _ (by decide : Reg.r15 ≠ .rax), he.r15]
    · intro r hr; simp [gpr_setReg, gpr_arithFlags, hr]
    all_goals first | rfl | exact fun _ _ => rfl
  refine WP.of_runBlock ⟨s₂, run₂, ?_⟩
  rw [WP.block_append_iff]
  refine WP.mono (pow4a_ok s₂) fun s₃ ⟨z8, f₃⟩ => ?_
  rw [WP.block_append_iff]
  have hT₃ : InRegions s₃.wr (W + BitVec.ofNat 64 1536) 64 := by
    rw [f₃.wr, wr₂, wr₁]; exact he.perm.wW (by decide)
  refine WP.mono (store8_ok s₃ (by rw [f₃.gpr, r11₂]) hT₃) fun s₄ ⟨m₄, g₄, rd₄, wr₄, z₄⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (pow4c_ok s₄) fun s₅ ⟨c0, c1, f₅⟩ => ?_
  obtain ⟨s₆, run₆, rax₆, g₆, m₆, rd₆, wr₆, z₆⟩ : ∃ s₆, runBlock isa [.mov .rax (.mem (at_ .r15 mpO))] s₅ = some s₆ ∧
      s₆.gpr .rax = BitVec.ofNat 64 (4 * g) ∧ (∀ r, r ≠ .rax → s₆.gpr r = s₅.gpr r) ∧ s₆.mem = s₅.mem ∧
      s₆.rd = s₅.rd ∧ s₆.wr = s₅.wr ∧ ∀ r l, s₆.zlane r l = s₅.zlane r l := by
    have r15₅ : s₅.gpr .r15 = W := by
      rw [f₅.gpr, g₄, f₃.gpr, g₂ _ (by decide), g₁ _ (by decide), he.r15]
    have mm : s₅.mem.readW (W + BitVec.ofNat 64 288) 64 = BitVec.ofNat 64 (4 * g) := by
      rw [f₅.mem, m₄, ((Frame.refl _ _).writeW (List.mem_singleton_self _) (s₃.zmm .xmm8)
        (Region.contains_self _ _)).readW (r := ⟨W + BitVec.ofNat 64 288, 8⟩) (Region.contains_self _ _)
        (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.disjoint W (.inl (by decide)) (by decide) (by decide)) (by decide),
        f₃.mem, m₂, m₁, hmp]
    have r288 : InRegions (s₅.rd ++ s₅.wr) (W + BitVec.ofNat 64 288) 8 := by
      rw [f₅.rd, f₅.wr, rd₄, wr₄, f₃.rd, f₃.wr, rd₂, wr₂, rd₁, wr₁]; exact he.perm.wR (by decide)
    refine ⟨_, by xrun [r15₅, mm, r288, mpO], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [gpr_setReg]
    · intro r hr; simp [gpr_setReg, hr]
    all_goals first | rfl | exact fun _ _ => rfl
  refine WP.of_runBlock ⟨s₆, run₆, ?_⟩
  -- Group 0 of the table, and what `powMore` keeps.
  have hw₆ : Covers [⟨W + BitVec.ofNat 64 1536, 512⟩] s₆.wr := by
    rw [wr₆, f₅.wr, wr₄, f₃.wr, wr₂, wr₁]; exact hT
  have x2 : ∀ r, s₂.xmm r = s₁.xmm r := fun r => x₂ r 0
  have I₆ : PI s₆ (W + BitVec.ofNat 64 1536) (Spec.Gcm.ctxH s.mem Ctx) 1 s₆ := by
    refine ⟨fun j hj l hl => ?_, Frame.refl _ _, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    have hj0 : j = 0 := by omega_arith
    subst hj0
    have e := readW_writeW_inside s₃.mem (W + BitVec.ofNat 64 1536) (s₃.zmm .xmm8) (k := 16 * l) (n := 16)
      (by omega_arith) (by decide)
    rw [show 8 * 16 = 128 from rfl, show 8 * (16 * l) = 128 * l by omega_arith] at e
    rw [m₆, f₅.mem, m₄, Nat.mul_zero, Nat.zero_add, e, VG.Proof.Aes.X86_64.VaesZ.zmm_lane _ _ hl, z8 l hl, x2]
    rcases (by omega_arith : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
    · exact H4
    · exact H3
    · exact H2
    · rw [show 4 * 0 + 4 - 3 = 1 from rfl, pow_one]; exact H1
  have xs : ∀ r, r ≠ .xmm8 → r ≠ .xmm9 → s₄.xmm r = s₁.xmm r := fun r h8 h9 => by
    rw [show s₄.xmm r = s₄.zlane r 0 from rfl, z₄, f₃.zlane r (by simp [h8, h9]) 0 (by decide)]
    exact x2 r
  refine WP.mono (powMore_ok hg1 hg s₆ I₆
    (by rw [g₆ _ (by decide), f₅.gpr, g₄, f₃.gpr, r11₂]) rax₆
    (fun l hl => by rw [z₆, c1 l hl, xs _ (by decide) (by decide), x1]) hw₆)
    fun t I => ⟨tabOk_of_F I.tab, ?_, fun l hl => ?_, fun l hl => ?_, fun r ha hb => ?_, ?_, ?_⟩
  · have f₄ : Frame [⟨W + BitVec.ofNat 64 1536, 512⟩] s.mem s₆.mem := by
      rw [m₆, f₅.mem, m₄, ← m₁, ← m₂, ← f₃.mem]
      exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) (s₃.zmm .xmm8)
        (Region.contains_self _ _)).sub fun r hr => ⟨_, List.mem_singleton_self _, by
          simp only [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by decide)⟩
    exact f₄.trans I.frame
  · rw [I.z0 l hl, z₆, c0 l hl, xs _ (by decide) (by decide), x0]
  · rw [I.z1 l hl, z₆, c1 l hl, xs _ (by decide) (by decide), x1]
  · rw [I.gpr, g₆ r ha, f₅.gpr, g₄, f₃.gpr, g₂ r hb, g₁ r ha]
  · rw [I.rd, rd₆, f₅.rd, rd₄, f₃.rd, rd₂, rd₁]
  · rw [I.wr, wr₆, f₅.wr, wr₄, f₃.wr, wr₂, wr₁]

/-- `powers`' first block: `r11` at the table and `rax` the powers needed. -/
theorem powHead_ok {Ctx W SP : Addr} {g : Nat} (s : State) (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s)
    (hmp : s.mem.readW (W + BitVec.ofNat 64 288) 64 = BitVec.ofNat 64 (4 * g)) :
    WP isa (.block (powSse ++ ptr .r11 .r15 tbO ++ pow4 ++ ([.mov .rax (.mem (at_ .r15 mpO))] : List Instr))) s
      fun t =>
      t.gpr .rax = BitVec.ofNat 64 (4 * g) ∧ t.gpr .r11 = W + BitVec.ofNat 64 1536 := by
  have e240 : s.gpr .r13 + BitVec.ofInt 64 ((240 : Nat) : Int) = Ctx + BitVec.ofNat 64 240 := by
    rw [he.r13, BitVec.ofInt_natCast]
  rw [show powSse ++ ptr .r11 .r15 tbO ++ pow4 ++ [.mov .rax (.mem (at_ .r15 mpO))] =
    powSse ++ (ptr .r11 .r15 tbO ++ ([.vop (.vinserti128 .xmm8 .xmm6 .xmm5 1), .vop (.vinserti128 .xmm9 .xmm4 .xmm3 1),
      .zop (.vshufi32x4 .xmm8 .xmm8 .xmm9 0x44)] ++ ([.vmovdqu32Store (at_ .r11 0) .xmm8] ++
      (([.vop (.vinserti128 .xmm0 .xmm0 .xmm0 1), .zop (.vshufi32x4 .xmm0 .xmm0 .xmm0 0x44)] ++
        [.vop (.vinserti128 .xmm1 .xmm1 .xmm1 1), .zop (.vshufi32x4 .xmm1 .xmm1 .xmm1 0x44)]) ++
      [.mov .rax (.mem (at_ .r15 mpO))])))) from rfl]
  rw [WP.block_append_iff]
  refine WP.mono (powSse_ok s (by rw [e240]; exact he.perm.ctxR (by decide)))
    fun s₁ ⟨_, _, _, _, _, _, g₁, m₁, rd₁, wr₁⟩ => ?_
  rw [WP.block_append_iff]
  obtain ⟨s₂, run₂, r11₂, g₂, m₂, rd₂, wr₂⟩ : ∃ s₂, runBlock isa (ptr .r11 .r15 tbO) s₁ = some s₂ ∧
      s₂.gpr .r11 = W + BitVec.ofNat 64 1536 ∧ (∀ r, r ≠ .r11 → s₂.gpr r = s₁.gpr r) ∧ s₂.mem = s₁.mem ∧
      s₂.rd = s₁.rd ∧ s₂.wr = s₁.wr := by
    refine ⟨_, by xrun [tbO], ?_, ?_, ?_, ?_, ?_⟩
    · simp [gpr_setReg, gpr_arithFlags, g₁ _ (by decide : Reg.r15 ≠ .rax), he.r15]
    · intro r hr; simp [gpr_setReg, gpr_arithFlags, hr]
    all_goals rfl
  refine WP.of_runBlock ⟨s₂, run₂, ?_⟩
  rw [WP.block_append_iff]
  refine WP.mono (pow4a_ok s₂) fun s₃ ⟨_, f₃⟩ => ?_
  rw [WP.block_append_iff]
  have hT₃ : InRegions s₃.wr (W + BitVec.ofNat 64 1536) 64 := by
    rw [f₃.wr, wr₂, wr₁]; exact he.perm.wW (by decide)
  refine WP.mono (store8_ok s₃ (by rw [f₃.gpr, r11₂]) hT₃) fun s₄ ⟨m₄, g₄, rd₄, wr₄, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (pow4c_ok s₄) fun s₅ ⟨_, _, f₅⟩ => ?_
  have r15₅ : s₅.gpr .r15 = W := by
    rw [f₅.gpr, g₄, f₃.gpr, g₂ _ (by decide), g₁ _ (by decide), he.r15]
  have mm : s₅.mem.readW (W + BitVec.ofNat 64 288) 64 = BitVec.ofNat 64 (4 * g) := by
    rw [f₅.mem, m₄, ((Frame.refl _ _).writeW (List.mem_singleton_self _) (s₃.zmm .xmm8)
      (Region.contains_self _ _)).readW (r := ⟨W + BitVec.ofNat 64 288, 8⟩) (Region.contains_self _ _)
      (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint W (.inl (by decide)) (by decide) (by decide)) (by decide),
      f₃.mem, m₂, m₁, hmp]
  have r288 : InRegions (s₅.rd ++ s₅.wr) (W + BitVec.ofNat 64 288) 8 := by
    rw [f₅.rd, f₅.wr, rd₄, wr₄, f₃.rd, f₃.wr, rd₂, wr₂, rd₁, wr₁]; exact he.perm.wR (by decide)
  refine WP.of_runBlock ⟨_, by xrun [r15₅, mm, r288, mpO], ?_, ?_⟩
  · simp [gpr_setReg]
  · simp [gpr_setReg, f₅.gpr, g₄, f₃.gpr, r11₂]

/-! ## `H'` and `H'²` for the end of a long `seal` -/

section
open VG.Proof.Gcm.X86_64.Pclmul (const_ok ldrev_ok hInv_ok mul_ok Only)
open VG.Spec.Gcm (Block blockAt)

/-- `H'` in `xmm3` and `H'²` in `xmm6`, from the hash subkey at `r13 + 240`,
and the mask and the reduction constant in `xmm0` and `xmm1`. -/
theorem finPow_ok (s : State) (hin : InRegions (s.rd ++ s.wr) (s.gpr .r13 + BitVec.ofInt 64 ((240 : Nat) : Int)) 16) :
    WP isa (.block finPow) s fun t =>
      t.xmm .xmm0 = revMask ∧ t.xmm .xmm1 = poly ∧
      x * φ (t.xmm .xmm3) = φ (blockAt s.mem (s.gpr .r13 + BitVec.ofInt 64 ((240 : Nat) : Int))) ∧
      x * φ (t.xmm .xmm6) = φ (blockAt s.mem (s.gpr .r13 + BitVec.ofInt 64 ((240 : Nat) : Int))) ^ 2 ∧
      Only [.xmm0, .xmm1, .xmm3, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14] s t := by
  simp only [finPow, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (const_ok .xmm0 _ s (by decide)) fun s₁ ⟨c₁, o₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (const_ok .xmm1 _ s₁ (by decide)) fun s₂ ⟨c₂, o₂⟩ => ?_
  have o₁₂ := o₁.trans o₂
  rw [WP.block_append_iff]
  refine WP.mono (ldrev_ok .xmm7 .r13 240 s₂ (by decide) (by rw [o₂.xmm _ (by decide), c₁, VG.Proof.Gcm.X86_64.Pclmul.rev_eq])
    (by rw [o₁₂.rd, o₁₂.wr, o₁₂.gpr _ (by decide)]; exact hin)) fun s₃ ⟨l₃, o₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (hInv_ok s₃) fun s₄ ⟨t₄, o₄⟩ => ?_
  have x1 : s₄.xmm .xmm1 = poly := by rw [o₄.xmm _ (by decide), o₃.xmm _ (by decide), c₂]
  refine WP.mono (mul_ok .xmm6 .xmm3 .xmm3 s₄ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) x1)
    fun t ⟨m, o⟩ => ?_
  have hH : x * φ (s₄.xmm .xmm3) = φ (blockAt s.mem (s.gpr .r13 + BitVec.ofInt 64 ((240 : Nat) : Int))) := by
    rw [t₄, l₃, o₁₂.mem, o₁₂.gpr _ (by decide)]
  have O := o₁₂.trans (o₃.trans (o₄.trans o))
  refine ⟨by rw [o.xmm _ (by decide), o₄.xmm _ (by decide), o₃.xmm _ (by decide), o₂.xmm _ (by decide), c₁,
    VG.Proof.Gcm.X86_64.Pclmul.rev_eq],
    by rw [o.xmm _ (by decide), x1], by rw [o.xmm _ (by decide)]; exact hH, ?_, O.weaken fun r hr => ?_⟩
  · rw [m, show ∀ a : VG.Proof.Gcm.Poly.Q, x * (x * a * a) = (x * a) * (x * a) from fun a => by ring, hH]; ring
  · revert hr; cases r <;> decide

/-- Two blocks, the first with `Y`, in one product: `GHASH` over them from `Y`. -/
theorem step2 (H Y X₁ X₂ T₁ T₂ : Block) (h₁ : x * φ T₁ = φ H) (h₂ : x * φ T₂ = φ H ^ 2) :
    VG.Proof.Gcm.X86_64.Pclmul.reduce ((VG.Proof.Gcm.X86_64.Pclmul.Prod.zero.acc (Y ^^^ X₁) T₂).acc X₂ T₁) =
      Spec.Gcm.ghashFrom H Y [X₁, X₂] := by
  apply φ_inj
  simp only [Spec.Gcm.ghashFrom, List.foldl_cons, List.foldl_nil, VG.Proof.Gcm.X86_64.Pclmul.φ_reduce,
    VG.Proof.Gcm.X86_64.Pclmul.Prod.val_acc, VG.Proof.Gcm.X86_64.Pclmul.Prod.val_zero, φ_mul, φ_xor]
  linear_combination (φ Y + φ X₁) * h₂ + φ X₂ * h₁

/-- Three blocks, `Y` added to the first: `GHASH` over them from `Y`. -/
theorem step3 (H Y X₁ X₂ X₃ T₁ T₂ T₃ : Block) (h₁ : x * φ T₁ = φ H) (h₂ : x * φ T₂ = φ H ^ 2)
    (h₃ : x * φ T₃ = φ H ^ 3) :
    VG.Proof.Gcm.X86_64.Pclmul.reduce
      (((VG.Proof.Gcm.X86_64.Pclmul.Prod.zero.acc (Y ^^^ X₁) T₃).acc X₂ T₂).acc X₃ T₁) =
      Spec.Gcm.ghashFrom H Y [X₁, X₂, X₃] := by
  apply φ_inj
  simp only [Spec.Gcm.ghashFrom, List.foldl_cons, List.foldl_nil, VG.Proof.Gcm.X86_64.Pclmul.φ_reduce,
    VG.Proof.Gcm.X86_64.Pclmul.Prod.val_acc, VG.Proof.Gcm.X86_64.Pclmul.Prod.val_zero, φ_mul, φ_xor]
  linear_combination (φ Y + φ X₁) * h₃ + φ X₂ * h₂ + φ X₃ * h₁

/-- One block, with `Y`: `GHASH` over it from `Y`. -/
theorem step1' (H Y X₁ T₁ : Block) (h₁ : x * φ T₁ = φ H) :
    VG.Proof.Gcm.X86_64.Pclmul.reduce (VG.Proof.Gcm.X86_64.Pclmul.Prod.zero.acc (Y ^^^ X₁) T₁) =
      Spec.Gcm.ghashFrom H Y [X₁] := by
  rw [VG.Proof.Gcm.X86_64.Pclmul.step1 H Y X₁ T₁ h₁]; rfl

/-- `finPow`, as `ShortFacts` states it. -/
theorem finPow_facts (s : State)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr .r13 + BitVec.ofInt 64 ((240 : Nat) : Int)) 16) :
    WP isa (.block finPow) s fun t =>
      t.xmm .xmm0 = revMask ∧ t.xmm .xmm1 = poly ∧
      IsH1 (blockAt s.mem (s.gpr .r13 + BitVec.ofInt 64 ((240 : Nat) : Int))) (t.xmm .xmm3) ∧
      IsH2 (blockAt s.mem (s.gpr .r13 + BitVec.ofInt 64 ((240 : Nat) : Int))) (t.xmm .xmm3) (t.xmm .xmm6) ∧
      Only [.xmm0, .xmm1, .xmm3, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14] s t :=
  WP.mono (finPow_ok s hin) fun _ ⟨x0, x1, h1, h2, o⟩ =>
    ⟨x0, x1, fun _ _ => step1' _ _ _ _ h1, fun _ _ _ => step2 _ _ _ _ _ _ h1 h2, o⟩

end

end VG.Proof.AesGcm.X86_64.Short

end

end

/-!
# AES-GCM's short path on x86-64: GHASH of the buffer, in the field

Untrusted: everything here is checked by Lean. With the table of powers
(`TabOk`), the four lanes' sums that `ghash_ok` reduces and adds are `GHASH`
over the `4 g` blocks of the buffer (`gacc_ghash`): lane `l` of group `j` of
the buffer is multiplied by `H⁴ᵍ⁻⁴ʲ⁻ˡ`, which is what `GHASH` from 0 does
with block `4 j + l` of `4 g`. With `Pow.lean`, this is all the short path
needs from the field (`shortFacts`), which the other modules take as an
argument so as not to import its algebra.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Short

open VG VG.X86_64 VG.Proof.Gcm.Poly
open VG.Proof.Gcm.X86_64.Pclmul (Prod reduceB φ_reduceB)
open VG.Spec.Gcm (Block blockAt blocksAt ghashFrom mul)
open VG.Proof.Gcm (ghashFrom_append ghashFrom_nil blocksAt_add)

theorem φ_ghashFrom4 (H y a b c d : Block) :
    φ (ghashFrom H y [a, b, c, d]) =
      φ y * φ H ^ 4 + φ a * φ H ^ 4 + φ b * φ H ^ 3 + φ c * φ H ^ 2 + φ d * φ H := by
  simp only [ghashFrom, List.foldl_cons, List.foldl_nil, φ_mul, φ_xor]
  ring

/-- After `n` groups, the four lanes' sums are `GHASH` over the first `4 n`
blocks, times the powers of `H` the other groups bring. -/
theorem gacc_field {m : Mem} {G T : Addr} {H : Block} {g : Nat} (hT : TabOk m T H g) :
    ∀ n, n ≤ g → (gacc m G T g 0 n).val + (gacc m G T g 2 n).val + ((gacc m G T g 1 n).val + (gacc m G T g 3 n).val) =
      φ (ghashFrom H 0 (blocksAt m G (4 * n))) * φ H ^ (4 * (g - n))
  | 0, _ => by
    simp only [gacc, List.range_zero, List.foldl_nil, Prod.val_zero, Nat.mul_zero, blocksAt, List.map_nil,
      ghashFrom_nil, φ_zero, zero_mul, add_zero]
  | n + 1, h => by
    have ih := gacc_field (G := G) hT n (by omega_using [h])
    obtain ⟨k, rfl⟩ : ∃ k, g = n + 1 + k := ⟨g - (n + 1), by omega_using [h]⟩
    have t := F_of_tabOk hT k (by omega_using [])
    simp only [gacc_succ, Prod.val_acc]
    rw [show n + 1 + k - 1 - n = k by omega_using [], show 4 * (n + 1) = 4 * n + 4 by omega_using [], blocksAt_add,
      ghashFrom_append, show n + 1 + k - (n + 1) = k by omega_using []]
    rw [show n + 1 + k - n = k + 1 by omega_using []] at ih
    have hb : blocksAt m (G + BitVec.ofNat 64 (16 * (4 * n))) 4 =
        [blockAt m (G + BitVec.ofNat 64 (64 * n + 16 * 0)), blockAt m (G + BitVec.ofNat 64 (64 * n + 16 * 1)),
         blockAt m (G + BitVec.ofNat 64 (64 * n + 16 * 2)), blockAt m (G + BitVec.ofNat 64 (64 * n + 16 * 3))] := by
      simp only [blocksAt, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
        List.map_nil, add_ofNat_ofNat]
      refine List.cons_eq_cons.mpr ⟨by congr 3; omega_using [], List.cons_eq_cons.mpr ⟨by congr 3; omega_using [],
        List.cons_eq_cons.mpr ⟨by congr 3; omega_using [], List.cons_eq_cons.mpr ⟨by congr 3; omega_using [], rfl⟩⟩⟩⟩
    rw [hb, φ_ghashFrom4]
    have t0 := t 0 (by decide)
    have t1 := t 1 (by decide)
    have t2 := t 2 (by decide)
    have t3 := t 3 (by decide)
    rw [show 4 * k + 4 - 0 = 4 * k + 4 by omega_using []] at t0
    rw [show 4 * k + 4 - 1 = 4 * k + 3 by omega_using []] at t1
    rw [show 4 * k + 4 - 2 = 4 * k + 2 by omega_using []] at t2
    rw [show 4 * k + 4 - 3 = 4 * k + 1 by omega_using []] at t3
    linear_combination ih + φ (blockAt m (G + BitVec.ofNat 64 (64 * n + 16 * 0))) * t0 +
      φ (blockAt m (G + BitVec.ofNat 64 (64 * n + 16 * 1))) * t1 +
      φ (blockAt m (G + BitVec.ofNat 64 (64 * n + 16 * 2))) * t2 +
      φ (blockAt m (G + BitVec.ofNat 64 (64 * n + 16 * 3))) * t3

/-- The four lanes' sums, reduced and added, are `GHASH` over the `4 g`
blocks of the buffer. -/
theorem gacc_ghash {m : Mem} {G T : Addr} {H : Block} {g : Nat} (hT : TabOk m T H g) :
    (reduceB (gacc m G T g 0 g) ^^^ reduceB (gacc m G T g 2 g)) ^^^
      (reduceB (gacc m G T g 1 g) ^^^ reduceB (gacc m G T g 3 g)) = ghashFrom H 0 (blocksAt m G (4 * g)) := by
  apply φ_inj
  rw [φ_xor, φ_xor, φ_xor, φ_reduceB, φ_reduceB, φ_reduceB, φ_reduceB, gacc_field hT g (Nat.le_refl _),
    Nat.sub_self, Nat.mul_zero, pow_zero, mul_one]

/-- What the short path's proofs need from the algebra of the field. -/
theorem shortFacts : ShortFacts :=
  ⟨powers_ok, powHead_ok, gacc_ghash, finPow_facts,
    fun H _ _ => step1' _ _ _ _ (by rw [x_φ_hInvF_hpow, pow_one]),
    fun H _ _ _ => step2 _ _ _ _ _ _ (by rw [x_φ_hInvF_hpow, pow_one]) (x_φ_hInvF_hpow H 2),
    fun H _ _ _ _ => step3 _ _ _ _ _ _ _ _ (by rw [x_φ_hInvF_hpow, pow_one]) (x_φ_hInvF_hpow H 2)
      (x_φ_hInvF_hpow H 3),
    fun np hpn => VG.Proof.Gcm.X86_64.StitchR.setupFinN np hpn hpn.1, VG.Proof.Gcm.X86_64.StitchZHTo.phase1_ok⟩

end VG.Proof.AesGcm.X86_64.Short

end

end

/-! ### `AesGcm.X86_64.Prepared16.StreamCallee`, which only this module used -/

section

/-! # Sixteen prepared powers: Prepared-context StreamCallee contracts -/

@[expose] public section

set_option linter.unusedSimpArgs false
namespace VG.Proof.AesGcm.X86_64.StreamTo
open VG VG.X86_64 VG.Impl.AesGcm.X86_64
open Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm (arg args rounds)

theorem encSpecPrepared16_pre {s : State} (h : encCallPre CtxMode.prepared16 s) :
    (Proof.AesGcm.streamEncryptPrepared16RoundsContract X86_64.abi 2608).pre s := by
  sig_split h
  rename_i a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ a₁₅ a₁₆ a₁₇ a₁₈ a₁₉ a₂₀ a₂₁
  have a₂₂ := h
  clear h
  sig_pre [Proof.AesGcm.streamEncryptPrepared16RoundsContract, Proof.Gcm.streamCryptPrecomputedSig, Proof.Gcm.streamCryptPrecomputedSig,
    Proof.Gcm.streamCryptPrepared16Pre, X86_64.abi, X86_64.argRegs, List.range, List.range.loop]
  sig_reduce [Proof.AesGcm.streamEncryptPrepared16RoundsContract, Proof.Gcm.streamCryptPrecomputedSig, Proof.Gcm.streamCryptPrecomputedSig,
    Proof.Gcm.streamCryptPrepared16Pre, X86_64.abi, X86_64.argRegs, Proof.AesGcm.arg, Proof.AesGcm.args,
    Proof.AesGcm.ret, X86_64.stackArg, X86_64.stackArgAddr, List.getD, List.range, List.range.loop,
    VG.X86_64.below]
  simp only [Proof.AesGcm.arg, Proof.AesGcm.args, Proof.AesGcm.ret, X86_64.stackArg, X86_64.stackArgAddr,
    VG.X86_64.below, Nat.mul_one, Proof.AesGcm.rounds, CtxMode.prepared16, CtxMode.preparedN, VG.Proof.Gcm.X86_64.Stitch.PowersN, Spec.Gcm.PreparedPowers16Repr] at *
  sig_and_intros
  all_goals with_reducible assumption

theorem encSpecPrepared16_post {s s' : State} (hR : Proof.AesGcm.rounds s)
    (h : (Proof.AesGcm.streamEncryptPrepared16RoundsContract X86_64.abi 2608).post s s') :
    Proof.AesGcm.streamEncryptX86_64.post s s' := by
  sig_post [Proof.AesGcm.streamEncryptPrepared16RoundsContract, Proof.Gcm.streamCryptPrecomputedSig, Proof.Gcm.streamCryptPrecomputedSig,
    Proof.Gcm.streamCryptPrepared16Pre, X86_64.abi, X86_64.argRegs, Proof.AesGcm.streamEncryptRoundsPost] at h
  sig_reduce [Proof.AesGcm.streamEncryptPrepared16RoundsContract, Proof.Gcm.streamCryptPrecomputedSig, Proof.Gcm.streamCryptPrecomputedSig, X86_64.abi,
    X86_64.argRegs, X86_64.stackArg, X86_64.stackArgAddr, List.range, List.range.loop] at h
  exact h hR

theorem encSpecPrepared16_pub {s₁ s₂ : State} (h : encCallPub s₁ s₂) :
    (Proof.AesGcm.streamEncryptPrepared16RoundsContract X86_64.abi 2608).pub s₁ s₂ := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, aMd⟩ := h
  sig_pub [Proof.AesGcm.streamEncryptPrepared16RoundsContract, Proof.Gcm.streamCryptPrecomputedSig, Proof.Gcm.streamCryptPrecomputedSig, X86_64.abi,
    X86_64.argRegs]
  sig_reduce [Proof.AesGcm.streamEncryptPrepared16RoundsContract, Proof.Gcm.streamCryptPrecomputedSig, Proof.Gcm.streamCryptPrecomputedSig, X86_64.abi,
    X86_64.argRegs, X86_64.stackArg, X86_64.stackArgAddr, List.range, List.range.loop, Proof.AesGcm.arg]
  simp only [Proof.AesGcm.arg, X86_64.stackArg, X86_64.stackArgAddr] at a₈
  sig_and_intros
  all_goals first | with_reducible assumption | trivial

def EncFn.ofPrepared16 (f : Fn)
    (hv : Verified X86_64.target f.code (Proof.AesGcm.streamEncryptPrepared16RoundsContract X86_64.abi 2608))
    (sp : f.code.all (fun i => !X86_64.isa.writesSp i) = true) (xd : f.code.x86_64Depth ≤ 2608)
    (mx : f.code.allInstrs (fun i => !loadsMxcsr i) = true) : EncFn CtxMode.prepared16 where
  fn := f
  ok s h := by
    obtain ⟨t, s', he, ha, hp⟩ := hv.1 s (encSpecPrepared16_pre h)
    exact ⟨t, s', he, ha, encSpecPrepared16_post h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp⟩
  ct s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hq e₁ e₂ := hv.2.1 s₁ s₂ t₁ t₂ s₁' s₂' (encSpecPrepared16_pre h₁) (encSpecPrepared16_pre h₂)
    (encSpecPrepared16_pub hq) e₁ e₂
  sp := SpSafe.of_all sp
  xd := xd
  mx := mx
  spAll := sp

end VG.Proof.AesGcm.X86_64.StreamTo

end

end

/-! ### `AesGcm.X86_64.Prepared16.GatherCallee`, which only this module used -/

section

/-! ### `AesGcm.ScratchSplit16`, which only this module used -/

@[expose] public section

set_option linter.unusedSimpArgs false
namespace VG.Proof.AesGcm.X86_64.Split

open VG VG.X86_64 VG.Impl.AesGcm.X86_64
open Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm.X86_64.StreamTo (BlkToFn)
open VG.Proof.AesGcm.X86_64.Short (ShortFacts)

section
variable (v : GcmImpl) (B : BlkFn CtxMode.prepared16) (T : BlkToFn CtxMode.prepared16)

end

end VG.Proof.AesGcm.X86_64.Split

end

end

/-! ### `AesGcm.X86_64.Prepared16.StreamTo`, which only this module used -/

@[expose] public section

namespace VG.Proof.AesGcm.X86_64

/-- The loops named `n` interleave counter mode and GHASH correctly. -/
theorem StitchName.ok : (n : StitchName) → Proof.Gcm.X86_64.Stitch.StitchOk n.enc n.dec
  | .vaes => Proof.Gcm.X86_64.Stitch.stitch_ok
  | .vaesAvx512 => Proof.Gcm.X86_64.StitchZ.stitch_ok
  | .aesniAvx => Proof.Gcm.X86_64.StitchAvx8.stitch_ok

/-- The encryption loop named `n`, if it takes all the blocks, meets its
contract for any number of them from 16 on. -/
theorem StitchName.okFull : (n : StitchName) → n.full = true → ∀ s₀, Proof.Gcm.X86_64.Stitch.SPre s₀ →
    WP X86_64.isa n.enc s₀ (Proof.Gcm.X86_64.Stitch.EPost s₀)
  | .aesniAvx, _ => fun _ hp => Proof.Gcm.X86_64.StitchAvx8.enc_ok hp
  | .vaes, h => absurd h (by decide)
  | .vaesAvx512, h => absurd h (by decide)

/-- The loops `p` names, with their proof. -/
def StitchPart.impl (p : StitchPart) : StitchImpl :=
  ⟨p.suffix, p.features, p.name.enc, p.name.dec, p.name.ok, p.name.full, p.name.okFull, p.encP, p.decP⟩

/-- The loops named `n` for a key context of `vg_aes_gcm_init_precomputed`
interleave counter mode and GHASH correctly. -/
theorem StitchName.okP : (n : StitchName) →
    Proof.Gcm.X86_64.Stitch.StitchOkM Proof.Gcm.X86_64.Stitch.CtxMode.powers n.encP n.decP
  | .vaes => Proof.Gcm.X86_64.Stitch.stitch_ok.toM _
  | .vaesAvx512 => Proof.Gcm.X86_64.StitchZP.stitchP_ok.toM
  | .aesniAvx => Proof.Gcm.X86_64.StitchAvx8.stitch_ok.toM _

/-- The loops `p` names for a key context of `vg_aes_gcm_init_precomputed`,
with their proof, if they read the powers of the hash subkey from it. -/
def StitchPart.implP (p : StitchPart) : Option (StitchCode Proof.Gcm.X86_64.Stitch.CtxMode.powers) :=
  p.pieceP.map fun q => ⟨p.name.encP, p.name.decP, false, false, false, false, false, p.name.encP, p.name.decP,
    p.name.okP, Proof.Gcm.X86_64.Stitch.StitchOkSmall.of16 _ _ _, q.enc, q.dec, q.enc, q.dec⟩

/-- The out-of-place loops named `n` interleave counter mode and GHASH
correctly. -/
theorem StitchToName.ok : (n : StitchToName) → (M : Proof.Gcm.X86_64.Stitch.CtxMode) →
    Proof.Gcm.X86_64.Stitch.StitchToOkM M n.enc (if n.full then 1 else 16)
  | .vaes, M => Proof.Gcm.X86_64.StitchTo.stitchTo_ok M
  | .vaesAvx512, M => Proof.Gcm.X86_64.StitchZTo.stitchTo_ok M
  | .aesniAvx, M => Proof.Gcm.X86_64.StitchAvx8.stitchTo_ok M

/-- The out-of-place loops named `n` for a key context of
`vg_aes_gcm_init_precomputed` interleave counter mode and GHASH correctly. -/
theorem StitchToName.okP : (n : StitchToName) →
    Proof.Gcm.X86_64.Stitch.StitchToOkM Proof.Gcm.X86_64.Stitch.CtxMode.powers n.encP
  | .vaes => Proof.Gcm.X86_64.StitchTo.stitchTo_ok _
  | .vaesAvx512 => Proof.Gcm.X86_64.StitchZTo.stitchToP_ok
  | .aesniAvx => fun s₀ hp _ => Proof.Gcm.X86_64.StitchAvx8.stitchTo_ok _ s₀ hp (Nat.mod_one _)

/-- The out-of-place loops a variant names, with their proof. -/
def GcmVariant.stitchTo (v : GcmVariant) : Option (StitchToCode Proof.Gcm.X86_64.Stitch.CtxMode.base) :=
  (v.stitch.bind (·.toPart)).map fun p => ⟨p.name.enc, p.name.full, p.name.ok _, p.piece⟩

/-- The implementations a variant calls. -/
def GcmVariant.impl (v : GcmVariant) : GcmImpl :=
  ⟨v.ctr, v.key, v.gh.impl, v.stitch.map StitchPart.impl, v.stitch.bind StitchPart.implP,
    v.stitch.any (·.name.short), v.stitch.any (·.name.fin), v.stitch.bind (·.name.onePass)⟩

/-- The implementations of AES's CTR mode and of GHASH that the variants `vs`
call, each pair once (by their suffixes), in their order: those AES-GCM's
streaming functions, which call no interleaved loops, are emitted with. -/
def streamPairs (vs : List GcmVariant) : List (Proof.Aes.X86_64.Ctr32Impl × GhashName) :=
  vs.foldl (init := []) fun acc v =>
    if acc.any fun (c, n) => c.suffix ++ n.impl.suffix == v.ctr.suffix ++ v.gh.impl.suffix then acc
    else acc ++ [(v.ctr, v.gh)]

/-- Prepared-context versions of each named interleaved loop (encrypting any
number of blocks from 16 on if `fullR`). -/
theorem StitchName.okR : (n : StitchName) →
    Proof.Gcm.X86_64.Stitch.StitchOkM Proof.Gcm.X86_64.Stitch.CtxMode.prepared n.encR n.decR
      (if n.fullR then 1 else 16) (if n.fullDR then 1 else 16)
  | .vaes => Proof.Gcm.X86_64.StitchR.stitchR_ok.weaken (by decide) (by decide)
  | .vaesAvx512 => Proof.Gcm.X86_64.StitchZH.stitchR_ok.weaken (by decide) (by decide)
  | .aesniAvx => Proof.Gcm.X86_64.StitchAvx8.stitchR_ok

/-- The loops `fullBody` runs on fewer than 16 blocks (from 1 on if
`smallR`). -/
theorem StitchName.okRS : (n : StitchName) →
    Proof.Gcm.X86_64.Stitch.StitchOkSmall Proof.Gcm.X86_64.Stitch.CtxMode.prepared n.encRS n.decRS
      (if n.smallR then 1 else 16) (if n.smallR then 1 else 16)
  | .vaes => Proof.Gcm.X86_64.StitchR.stitchR_ok.small
  | .vaesAvx512 => Proof.Gcm.X86_64.StitchZH.stitchR_ok.small
  | .aesniAvx => Proof.Gcm.X86_64.StitchAvx8.stitchRS_ok

/-- The static and constant-time facts of `encRS` and `decRS`: `encR`'s and
`decR`'s, but for the AES-NI loops'. -/
theorem StitchName.pieceRS : (n : StitchName) → PieceR n →
    Piece n.encRS true n.fullR ∧ Piece n.decRS true n.fullDR
  | .vaes, q => ⟨q.enc, q.dec⟩
  | .vaesAvx512, q => ⟨q.enc, q.dec⟩
  | .aesniAvx, _ => ⟨Proof.Gcm.X86_64.StitchAvx8.encRS_piece, Proof.Gcm.X86_64.StitchAvx8.decRS_piece⟩

def GcmVariant.stitchR (v : GcmVariant) : Option (StitchCode Proof.Gcm.X86_64.Stitch.CtxMode.prepared true) :=
  v.stitch.bind fun p => p.pieceR.map fun q =>
    ⟨p.name.encR, p.name.decR, p.name.fullR, p.name.fullDR, p.name.smallR, p.name.smallR, p.name.small4R,
      p.name.encRS, p.name.decRS, p.name.okR, p.name.okRS, q.enc, q.dec, (p.name.pieceRS q).1, (p.name.pieceRS q).2⟩

theorem StitchToName.okR : (n : StitchToName) →
    Proof.Gcm.X86_64.Stitch.StitchToOkM Proof.Gcm.X86_64.Stitch.CtxMode.prepared n.encR
      (if n.fullR then 1 else 16)
  | .vaes => Proof.Gcm.X86_64.StitchR.stitchTo_ok
  | .vaesAvx512 => Proof.Gcm.X86_64.StitchZHTo.stitchToR_ok
  | .aesniAvx => Proof.Gcm.X86_64.StitchAvx8.stitchToR_ok

def GcmVariant.stitchToR (v : GcmVariant) : Option (StitchToCode Proof.Gcm.X86_64.Stitch.CtxMode.prepared true) :=
  (v.stitch.bind (·.toPart)).bind fun p => p.pieceR.map fun q => ⟨p.name.encR, p.name.fullR, p.name.okR, q.enc⟩

/-- Below how many bytes `vg_aes_gcm_seal_gather` takes its short path
(copying the text to the output and calling `vg_aes_gcm_seal`, or, from a
first slice holding all the whole blocks, `vg_aes_gcm_seal_split`), rather
than the streaming functions, by the out-of-place interleaved loops a variant
has (`GcmVariant.stitchTo`), as measured on a VAES and AVX-512 Xeon: on
512-bit registers, below 48 blocks, where the streaming functions' calls
cost more than the copy saves; on 256-bit registers, below 16 KiB, where a
slice ending within a block, which the streaming functions buffer, costs
more than the copy saves; and on 128-bit registers (AES-NI and AVX), below
3 KiB, as measured on an AMD EPYC 7763 and a Xeon, where a text of two
slices, the first ending within a block, gains from the streaming functions
from about 3 KiB on. Without them, the streaming path copies the blocks too,
so all texts but those of 2 GiB or more (where the cost of its calls is
negligible) take the copy. -/
def copyBelow (v : GcmVariant) : Nat :=
  match ((v.stitch.bind (·.toPart)).map (·.name) : Option StitchToName) with
  | some .vaesAvx512 => 768
  | some .vaes => 16384
  | some .aesniAvx => 3072
  | none => 2 ^ 31 - 1

theorem copyBelow_lt (v : GcmVariant) : copyBelow v < 2 ^ 31 := by
  unfold copyBelow; split <;> decide

/-- From how many bytes a first slice holding all the whole blocks of a text
on `vg_aes_gcm_seal_gather`'s short path is sealed where it is by
`vg_aes_gcm_seal_split`, rather than copied with the rest and sealed by
`vg_aes_gcm_seal`: without out-of-place interleaved loops, never (their
`vg_aes_gcm_encrypt_blocks_to` copies the blocks and calls
`vg_aes_gcm_encrypt_blocks` anyway); with them, from as many bytes as their
loop needs to beat the copy and `vg_aes_gcm_seal`'s fewer calls, measured by
the Benchmarks workflow on AMD and Intel runners. A 600-byte TLS record's
text was sealed no faster from where it is with VAES or AVX-512, and a
1350-byte one faster; with AES-NI and AVX both were faster. With AVX-512 that
leaves the texts the gathering would otherwise stream (`copyBelow` less a
block). -/
def splitFrom (v : GcmVariant) : Nat :=
  match ((v.stitch.bind (·.toPart)).map (·.name) : Option StitchToName) with
  | some .vaesAvx512 => 752
  | some .vaes => 1024
  | some .aesniAvx => 384
  | none => 2 ^ 31 - 17

theorem splitFrom_pos (v : GcmVariant) : 1 ≤ splitFrom v := by
  unfold splitFrom; split <;> decide

theorem splitFrom_le (v : GcmVariant) : splitFrom v + 16 ≤ copyBelow v := by
  unfold splitFrom copyBelow; split <;> simp_all <;> decide

/-- Whether `vg_aes_gcm_seal_gather_prepared` seals a TLS record's text from
its first slice by `vg_aes_gcm_seal_split_prepared` only when that slice
holds 256 bytes or more (`frontTest`'s `long`): on 512-bit registers, whose
short path of the gathering is faster for less. Elsewhere it does from a
first slice of any length (the path for TLS records is faster than the
others' at every length), but for a text of 256 bytes or more whose first
slice is shorter: the gathering's path for TLS records, which takes it
whole, seals it faster (a 256-byte TLS record, of a 255-byte payload: 22%
faster on Zen 3, with AES-NI and AVX). -/
def tlsLong (v : GcmVariant) : Bool :=
  match ((v.stitch.bind (·.toPart)).map (·.name) : Option StitchToName) with
  | some .vaesAvx512 => true
  | _ => false

/-- Prepared whole-block implementations, propagated through all callers. -/
def blkR (v : GcmVariant) : BlkFn Proof.Gcm.X86_64.Stitch.CtxMode.prepared :=
  v.impl.blkM v.stitchR ("vg_aes_gcm_encrypt_blocks_prepared" ++ v.impl.suffix)
    ("vg_aes_gcm_decrypt_blocks_prepared" ++ v.impl.suffix)

/-- Direct counter mode for short prepared encryptions, with a fused loop for the rest. -/
abbrev FusedShortOk (M : Proof.Gcm.X86_64.Stitch.CtxMode) :=
  (∀ t, Proof.Gcm.X86_64.Stitch.SPreTo M t 2 → WP VG.X86_64.isa
    Impl.Gcm.X86_64.StitchR.encToFromTwo t (Proof.Gcm.X86_64.Stitch.EPostTo t)) ∧
  (∀ t, Proof.Gcm.X86_64.Stitch.SPreTo M t 5 → WP VG.X86_64.isa
    Impl.Gcm.X86_64.StitchAvx8.encBuffers t (Proof.Gcm.X86_64.Stitch.EPostTo t))

theorem vaesShortPiece : PieceTo Impl.Gcm.X86_64.StitchR.encToFromTwo true true 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  taint_decide_all

theorem aesniShortPiece : PieceTo Impl.Gcm.X86_64.StitchAvx8.encBuffers true true 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  taint_decide_all

def GcmVariant.shortBackend (v : GcmVariant) : Option StitchToName :=
  (v.stitch.bind (·.toPart)).map (·.name)

def StreamTo.BlkToFn.ofFull {M : Proof.Gcm.X86_64.Stitch.CtxMode} {p : Prog VG.X86_64.isa}
    (name : String) (g : GhashImpl) (v : Proof.Aes.X86_64.Ctr32ToImpl)
    {minimum : Nat} (cut : (minimum = 2 ∨ minimum = 5) ∨ minimum = 16)
    (ok : ∀ t, Proof.Gcm.X86_64.Stitch.SPreTo M t minimum → WP VG.X86_64.isa p t (Proof.Gcm.X86_64.Stitch.EPostTo t))
    (pc : PieceTo p true true minimum) : StreamTo.BlkToFn M := by
  let code := Impl.AesGcm.X86_64.BlocksToDec.encryptPrepared ⟨v.callee.name,v.callee.code⟩ g.fn p true minimum
  have sp : code.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
    simp only [code, Impl.AesGcm.X86_64.BlocksToDec.encryptPrepared, Impl.AesGcm.X86_64.BlocksToDec.encryptShort,
      Impl.AesGcm.X86_64.BlocksTo.stitchPart, Code.all, pc.spSafe, v.spSafe, g.spSafe]; rcases cut with (rfl | rfl) | rfl <;> decide +kernel
  have mx : code.allInstrs (fun i => !VG.X86_64.loadsMxcsr i) = true := by
    simp only [code, Impl.AesGcm.X86_64.BlocksToDec.encryptPrepared, Impl.AesGcm.X86_64.BlocksToDec.encryptShort,
      Impl.AesGcm.X86_64.BlocksTo.stitchPart, Code.allInstrs, pc.mxcsr, v.mxcsr, g.mxcsr]; rcases cut with (rfl | rfl) | rfl <;> decide +kernel
  refine ⟨⟨name,code⟩, fun s h => ?_, BlocksToDec.encryptPrepared_ct cut ok pc g v, VG.X86_64.SpSafe.of_all sp, ?_, mx, sp⟩
  · obtain ⟨t,s',he,hg,hp⟩ := BlocksToDec.encryptPrepared_wp (BlocksTo.BT.ofM h) cut ok g v
    exact ⟨t,s',he,VG.X86_64.abiPreserved_of_exec mx he hg,hp⟩
  · simp only [code, Impl.AesGcm.X86_64.BlocksToDec.encryptPrepared, Impl.AesGcm.X86_64.BlocksToDec.encryptShort,
      Impl.AesGcm.X86_64.BlocksTo.stitchPart, Code.x86_64Depth, pc.xdepth, v.noStack, g.noStack]; rcases cut with (rfl | rfl) | rfl <;> decide +kernel

open VG.Impl.Scrub.X86_64 (VecLevel)

/-- The level of the vector instructions of the loops named `n`. -/
def StitchName.lv : StitchName → VecLevel
  | .vaes => .avx
  | .vaesAvx512 => .evex
  | .aesniAvx => .avx

/-- The level of the vector instructions of `v`'s own code: its loops'. -/
def GcmVariant.own (v : GcmVariant) : VecLevel :=
  match v.stitch with
  | none => .sse
  | some p => p.name.lv

/-- The level of the cleanup of `v`'s functions. -/
def GcmVariant.lv (v : GcmVariant) : VecLevel := v.impl.lv v.own

/-- The level of the vector instructions of the out-of-place loops named `n`. -/
def StitchToName.lv : StitchToName → VecLevel
  | .vaes => .avx
  | .vaesAvx512 => .evex
  | .aesniAvx => .avx

/-- The level of `v`'s out-of-place loops, if any. -/
def GcmVariant.toLv (v : GcmVariant) : VecLevel :=
  match v.stitch with
  | some p => (p.toPart.map (·.name.lv)).getD .sse
  | none => .sse

/-- The out-of-place counter mode `vg_aes_gcm_open_to` of a variant decrypts
with on the key context, in one pass and with no copy: that of its
`vg_aes_ctr32` (`Ctr32Impl.ctrTo`). A variant with interleaved loops runs it
only where its prepared key context holds fewer powers than they read,
which the `vg_aes_gcm_prepare` its CPU runs never leaves. -/
def GcmVariant.ctrTo (v : GcmVariant) : Proof.Aes.X86_64.Ctr32ToImpl := v.ctr.ctrTo

/-- The level of the cleanup of `v`'s `seal_gather` on the key context:
`lv`'s and its out-of-place loops'. -/
def GcmVariant.lvG (v : GcmVariant) : VecLevel := (v.lv.join v.ctrTo.level).join v.toLv

abbrev WideSealOk (M : Proof.Gcm.X86_64.Stitch.CtxMode) :=
  ∀ t, Proof.Gcm.X86_64.Stitch.SPreTo M t 16 → WP VG.X86_64.isa
    Impl.Gcm.X86_64.StitchZHTo.encR t (Proof.Gcm.X86_64.Stitch.EPostTo t)

theorem wideSealPiece : PieceTo Impl.Gcm.X86_64.StitchZHTo.encR true true 16 := by
  refine ⟨?_,?_,?_,?_,?_,⟨?_,?_⟩⟩
  taint_decide_all

theorem vaesSealTaint : BlocksTo.SealPieceCT Impl.Gcm.X86_64.StitchR.encToFromTwo := by
  exact ⟨_, by taint_decide⟩

theorem aesniSealTaint : BlocksTo.SealPieceCT Impl.Gcm.X86_64.StitchAvx8.encBuffers := by
  exact ⟨_, by taint_decide⟩

theorem wideSealTaint : BlocksTo.SealPieceCT Impl.Gcm.X86_64.StitchZHTo.encR := by
  exact ⟨_, by taint_decide⟩

def selectSealLeaf {M : Proof.Gcm.X86_64.Stitch.CtxMode} (v : GcmVariant) (name : String)
    (supported : Bool) (short : FusedShortOk M) (wide : Option (PLift (WideSealOk M))) : Option (BlocksTo.SealFn M) :=
  if supported then match v.shortBackend with
  | some .vaes => some (.ofFull name v.gh.impl v.ctr.ctrTo (.inl (.inl rfl)) short.1 vaesShortPiece vaesSealTaint)
  | some .aesniAvx => some (.ofFull name v.gh.impl v.ctr.ctrTo (.inl (.inr rfl)) short.2 aesniShortPiece aesniSealTaint)
  | some .vaesAvx512 => wide.map fun ok => .ofFull name v.gh.impl v.ctr.ctrTo (.inr rfl) ok.down wideSealPiece wideSealTaint
  | none => none
  else none

def sealLeafR (v : GcmVariant) : Option (BlocksTo.SealFn Proof.Gcm.X86_64.Stitch.CtxMode.prepared) :=
  selectSealLeaf v ("vg_aes_gcm_seal_blocks_prepared" ++ v.impl.suffix) v.stitchToR.isSome
    ⟨fun _ h => Proof.Gcm.X86_64.StitchR.encToFromTwo_ok 24 (by decide) h,
     fun _ h => Proof.Gcm.X86_64.StitchAvx8.encBuffers_ok 24 (by decide) h⟩
    (some ⟨fun t h => Proof.Gcm.X86_64.StitchZHTo.stitchToR_ok t h (Nat.mod_one _)⟩)

section Prepared16

open Gcm.X86_64.Stitch (CtxMode)

open Gcm.X86_64.Stitch (CtxMode)

/-- Whether a variant's interleaved loops read only the first 16 prepared
powers: the 256-bit and the 128-bit ones. -/
def StitchName.reads16 : StitchName → Bool
  | .vaes => true
  | .vaesAvx512 => false
  | .aesniAvx => true

/-- The loops that read only the first 16 powers, for a key context holding
them. -/
theorem StitchName.okR16 : (n : StitchName) → n.reads16 = true →
    Proof.Gcm.X86_64.Stitch.StitchOkM CtxMode.prepared16 n.encR n.decR
      (if n.fullR then 1 else 16) (if n.fullDR then 1 else 16)
  | .vaes, _ => (Proof.Gcm.X86_64.StitchR.stitchR_okN 8).weaken (by decide) (by decide)
  | .vaesAvx512, h => by cases h
  | .aesniAvx, _ => Proof.Gcm.X86_64.StitchAvx8.stitchR_okN 8

/-- `okR16`'s loops on fewer than 16 blocks. -/
theorem StitchName.okRS16 : (n : StitchName) → n.reads16 = true →
    Proof.Gcm.X86_64.Stitch.StitchOkSmall CtxMode.prepared16 n.encRS n.decRS
      (if n.smallR then 1 else 16) (if n.smallR then 1 else 16)
  | .vaes, _ => (Proof.Gcm.X86_64.StitchR.stitchR_okN 8).small
  | .vaesAvx512, h => by cases h
  | .aesniAvx, _ => Proof.Gcm.X86_64.StitchAvx8.stitchRS_okN 8

/-- The loops of a variant naming ones that read only the first 16 powers,
for a key context of `vg_aes_gcm_prepare16`. -/
def GcmVariant.stitchR16 (v : GcmVariant) : Option (StitchCode CtxMode.prepared16 true) :=
  v.stitch.bind fun p => if h : p.name.reads16 = true then p.pieceR.map fun q =>
      ⟨p.name.encR, p.name.decR, p.name.fullR, p.name.fullDR, p.name.smallR, p.name.smallR, p.name.small4R,
        p.name.encRS, p.name.decRS, p.name.okR16 h, p.name.okRS16 h, q.enc, q.dec,
        (p.name.pieceRS q).1, (p.name.pieceRS q).2⟩
    else none

/-- Whether an out-of-place loop reads only the first 16 prepared powers. -/
def StitchToName.reads16 : StitchToName → Bool
  | .vaes => true
  | .vaesAvx512 => false
  | .aesniAvx => true

/-- The out-of-place loops that read only the first 16 powers, for a key
context holding them. -/
theorem StitchToName.okR16 : (n : StitchToName) → n.reads16 = true →
    Proof.Gcm.X86_64.Stitch.StitchToOkM CtxMode.prepared16 n.encR (if n.fullR then 1 else 16)
  | .vaes, _ => Proof.Gcm.X86_64.StitchR.stitchTo_okN 8
  | .vaesAvx512, h => by cases h
  | .aesniAvx, _ => Proof.Gcm.X86_64.StitchAvx8.stitchToR_okN 8

def GcmVariant.stitchToR16 (v : GcmVariant) : Option (StitchToCode CtxMode.prepared16 true) :=
  (v.stitch.bind (·.toPart)).bind fun p => if h : p.name.reads16 = true then
      p.pieceR.map fun q => ⟨p.name.encR, p.name.fullR, p.name.okR16 h, q.enc⟩
    else none

/-- What the `_prepared16` instances of a variant need besides loops that
read only the first 16 powers: no short path, whose table of powers is copied from all 48, and no
one-pass loop that reads more than 16 (`StitchZHTo.encN`). -/
structure R16 (v : GcmVariant) : Prop where
  short : v.impl.short = false
  onePass : ∀ n, v.impl.onePass = some n → n ≠ .z

/-- Whether a variant's prepared instances read only the first 16 powers:
its loops read no other (`stitchR16`), and `R16` holds. -/
def GcmVariant.r16 (v : GcmVariant) : Option (PLift (R16 v)) :=
  if h : v.stitchR16.isSome = true ∧ v.impl.short = false ∧ v.impl.onePass ≠ some .z then
    some ⟨⟨h.2.1, fun _ hn hz => h.2.2 (hz ▸ hn)⟩⟩
  else none

/-- Whole-block implementations for a key context of `vg_aes_gcm_prepare16`. -/
def blkR16 (v : GcmVariant) : BlkFn Proof.Gcm.X86_64.Stitch.CtxMode.prepared16 :=
  v.impl.blkM v.stitchR16 ("vg_aes_gcm_encrypt_blocks_prepared16" ++ v.impl.suffix)
    ("vg_aes_gcm_decrypt_blocks_prepared16" ++ v.impl.suffix)

def sealLeafR16 (v : GcmVariant) : Option (BlocksTo.SealFn Proof.Gcm.X86_64.Stitch.CtxMode.prepared16) :=
  selectSealLeaf v ("vg_aes_gcm_seal_blocks_prepared16" ++ v.impl.suffix) v.stitchToR16.isSome
    ⟨fun _ h => Proof.Gcm.X86_64.StitchR.encToFromTwo_ok 8 (by decide) h,
     fun _ h => Proof.Gcm.X86_64.StitchAvx8.encBuffers_ok 8 (by decide) h⟩
    none

end Prepared16

/-! ## The instances `vg_aes_gcm_open_to` calls -/

/-- How many bytes at a time `vg_aes_gcm_open_to` of the implementations `v`
copies: 32, with AVX's `vmovdqu`, if their CPUs have AVX, else 16 with SSE2's
`movdqu`. -/
def GcmImpl.copyW (v : GcmImpl) : Impl.ChaCha20Poly1305.X86_64.SealGather.Width :=
  if v.features.contains "avx" then .y32 else .x16

theorem openCode_xdepth (v : GcmImpl) {M : Proof.Gcm.X86_64.Stitch.CtxMode} (B : BlkFn M) :
    (v.openCode (v.withBlk B)).x86_64Depth ≤ 24 := by
  unfold GcmImpl.openCode; split
  · exact Short.openM_xdepth v B
  · exact openM_xdepth v B

theorem openCode_mx (v : GcmImpl) {M : Proof.Gcm.X86_64.Stitch.CtxMode} (B : BlkFn M) :
    (v.openCode (v.withBlk B)).allInstrs (fun i => !VG.X86_64.loadsMxcsr i) = true := by
  unfold GcmImpl.openCode; split
  · exact Short.openM_mx v B
  · exact openM_mx v B

theorem openCodeP_xdepth (v : GcmImpl) {M : Proof.Gcm.X86_64.Stitch.CtxMode} (B : BlkFn M) :
    (v.openCodeP (v.withBlk B)).x86_64Depth ≤ 24 := by
  unfold GcmImpl.openCodeP; split
  · exact Short.openMP_xdepth v B
  · exact Short.openFinP_xdepth v B

theorem openCodeP_mx (v : GcmImpl) {M : Proof.Gcm.X86_64.Stitch.CtxMode} (B : BlkFn M) :
    (v.openCodeP (v.withBlk B)).allInstrs (fun i => !VG.X86_64.loadsMxcsr i) = true := by
  unfold GcmImpl.openCodeP; split
  · exact Short.openMP_mx v B
  · exact Short.openFinP_mx v B

/-- The instance of `vg_aes_gcm_decrypt_blocks_to` of a variant, for a key
context of `vg_aes_gcm_init`: `vg_ghash` on the blocks at `src`, then `c`
(`vg_aes_ctr32_to`) from `src` to `dst`. -/
def blkToDecB (v : GcmVariant) (c : Proof.Aes.X86_64.Ctr32ToImpl) :
    BlkToDecFn Proof.Gcm.X86_64.Stitch.CtxMode.base :=
  .ofTo ("vg_aes_gcm_decrypt_blocks_to" ++ v.impl.suffix) v.impl.gh c

/-- The stack `openToCode` uses. -/
def openToStack (_ : GcmVariant) : Nat := 2776

theorem openPrepared_of_base {c : Prog X86_64.isa}
    (h : Verified X86_64.target c (Proof.AesGcm.openRoundsContract X86_64.abi 2632)) :
    Verified X86_64.target c (Proof.AesGcm.openPreparedRoundsContract X86_64.abi 2632) :=
  VG.X86_64.Verified.widenFirstArray (n := 32) (n' := 128) (by decide) h
    (fun _ _ _ _ _ _ _ _ _ _ _ h => h.1) openFrameSatPrepared_pre

open Gcm.X86_64.Stitch (SPreM SPreTo StitchOkM StitchOkSmall StitchToOkM StitchToDecOkM) in
section

theorem inRegions_1024 {rs : List Region} {a : Addr} (h : InRegions rs a 1032) : InRegions rs a 1024 := by
  obtain ⟨r, hr, hc⟩ := h
  exact ⟨r, hr, by unfold Region.Contains at hc ⊢; omega_using [hc]⟩

theorem sub_1024 (a : Addr) : Region.Sub ⟨a, 1024⟩ ⟨a, 1032⟩ := Region.sub_prefix (by decide)

theorem sPreM_ofFlagged {s₀ : VG.X86_64.State} {lo : Nat} (h : SPreM Proof.Gcm.X86_64.Stitch.CtxMode.flagged s₀ lo) : SPreM Proof.Gcm.X86_64.Stitch.CtxMode.prepared s₀ lo where
  base := h.base
  k_in := inRegions_1024 h.k_in
  wrap_k := by have := h.wrap_k; change _ + 1032 ≤ _ at this; change _ + 1024 ≤ _; omega_using [this]
  d_k := h.d_k.sub_right (sub_1024 _)
  p_k := h.p_k.sub_right (sub_1024 _)
  ok := h.ok.2.2.2 h.ok.1
  c_k := h.c_k.sub_right (sub_1024 _)
  y_k := h.y_k.sub_right (sub_1024 _)

theorem sPreTo_ofFlagged {s₀ : VG.X86_64.State} {lo : Nat} (h : SPreTo Proof.Gcm.X86_64.Stitch.CtxMode.flagged s₀ lo) : SPreTo Proof.Gcm.X86_64.Stitch.CtxMode.prepared s₀ lo :=
  { h with
    k_in := inRegions_1024 h.k_in
    k_c := h.k_c.sub_left (sub_1024 _)
    k_y := h.k_y.sub_left (sub_1024 _)
    k_o := h.k_o.sub_left (sub_1024 _)
    k_p := h.k_p.sub_left (sub_1024 _)
    wrap_k := by have := h.wrap_k; change _ + 1032 ≤ _ at this; change _ + 1024 ≤ _; omega_using [this]
    ok := h.ok.2.2.2 h.ok.1 }

/-- Loops on the prepared powers, on a context whose powers are present. -/
def StitchCode.flagged {al : Bool} (c : StitchCode Proof.Gcm.X86_64.Stitch.CtxMode.prepared al) : StitchCode Proof.Gcm.X86_64.Stitch.CtxMode.flagged al :=
  { c with
    ok := ⟨fun s hp hn => c.ok.1 s (sPreM_ofFlagged hp) hn, fun s hp hn => c.ok.2 s (sPreM_ofFlagged hp) hn⟩
    okS := ⟨fun s hp hn => c.okS.1 s (sPreM_ofFlagged hp) hn, fun s hp hn => c.okS.2 s (sPreM_ofFlagged hp) hn⟩ }

def StitchToDecCode.flagged {al : Bool} (c : StitchToDecCode Proof.Gcm.X86_64.Stitch.CtxMode.prepared al) :
    StitchToDecCode Proof.Gcm.X86_64.Stitch.CtxMode.flagged al :=
  { c with ok := fun s hp hn => c.ok s (sPreTo_ofFlagged hp) hn }

end

/-- The blocks functions of a variant, on a context whose powers are present:
those of `blkR`. -/
def blkF (v : GcmVariant) : BlkFn Proof.Gcm.X86_64.Stitch.CtxMode.flagged :=
  v.impl.blkM (v.stitchR.map StitchCode.flagged) ("vg_aes_gcm_encrypt_blocks_prepared" ++ v.impl.suffix)
    ("vg_aes_gcm_decrypt_blocks_prepared" ++ v.impl.suffix)

/-- `vg_aes_gcm_open_prepared` of a variant whose loops read the 48 powers:
by the flag, its code on the powers or its code on the key context. -/
def openCodeF (v : GcmVariant) : Prog VG.X86_64.isa :=
  Impl.Gcm.X86_64.Flag.onFlag 48
    (Impl.StackScratch.X86_64.withStackArgScratch 2608 4 (v.impl.openCodeP (v.impl.withBlk (blkR v))))
    (Impl.StackScratch.X86_64.withStackArgScratch 2608 4 (v.impl.openCode v.impl.callees))

theorem openCodeF_verified (v : GcmVariant) :
    Verified X86_64.target (openCodeF v) (VG.Proof.AesGcm.Flag.openRoundsContractB 48 X86_64.abi 2632) :=
  Flag.open_onFlagB (openSelPrepared_framed v.impl (blkR v) Short.shortFacts) (openSel_framed v.impl Short.shortFacts)

theorem openCodeF_spAll (v : GcmVariant) :
    (openCodeF v).all (fun i => !X86_64.isa.writesSp i) = true :=
  VG.X86_64.onFlag_spSafe (X86_64.withStackArgScratch_spSafe (openCodeP_spSafe v.impl (blkR v)))
    (X86_64.withStackArgScratch_spSafe (openCode_spSafe v.impl v.impl.blkB))

open Gcm.X86_64.Stitch (SPreTo) in
/-- Out-of-place loops on the prepared powers, on a context whose powers are
present. -/
def StitchToCode.flagged {al : Bool} (c : StitchToCode Proof.Gcm.X86_64.Stitch.CtxMode.prepared al) :
    StitchToCode Proof.Gcm.X86_64.Stitch.CtxMode.flagged al :=
  { c with ok := fun s hp hn => c.ok s (sPreTo_ofFlagged hp) hn }

def sealLeafF (v : GcmVariant) : Option (BlocksTo.SealFn Proof.Gcm.X86_64.Stitch.CtxMode.flagged) :=
  selectSealLeaf v ("vg_aes_gcm_seal_blocks_prepared" ++ v.impl.suffix) v.stitchToR.isSome
    ⟨fun _ h => Proof.Gcm.X86_64.StitchR.encToFromTwo_ok 24 (by decide) (sPreTo_ofFlagged h),
     fun _ h => Proof.Gcm.X86_64.StitchAvx8.encBuffers_ok 24 (by decide) (sPreTo_ofFlagged h)⟩
    (some ⟨fun t h => Proof.Gcm.X86_64.StitchZHTo.stitchToR_ok t (sPreTo_ofFlagged h) (Nat.mod_one _)⟩)

/-- `vg_aes_gcm_stream_encrypt_prepared` of a variant whose loops read the 48
powers: by the flag, its code on the powers or its code on the key context. -/
def streamEncryptCodeF (v : GcmVariant) : Prog VG.X86_64.isa :=
  Impl.Gcm.X86_64.Flag.onFlag 48
    (Impl.StackScratch.X86_64.withStackArgScratch 2584 1 (Impl.AesGcm.X86_64.streamEncrypt (v.impl.withBlk (blkR v))))
    (Impl.StackScratch.X86_64.withStackArgScratch 2584 1 (Impl.AesGcm.X86_64.streamEncrypt v.impl.callees))

theorem streamEncryptCodeF_spAll (v : GcmVariant) :
    (streamEncryptCodeF v).all (fun i => !X86_64.isa.writesSp i) = true :=
  VG.X86_64.onFlag_spSafe (X86_64.withStackArgScratch_spSafe (streamEncryptM_spSafe v.impl (blkR v)))
    (X86_64.withStackArgScratch_spSafe (streamEncrypt_spSafe v.impl))

open Gcm.X86_64.Stitch (SPreM SPreTo) in
section

theorem sPreM_ofFlagged16 {s₀ : VG.X86_64.State} {lo : Nat}
    (h : SPreM (Proof.Gcm.X86_64.Stitch.CtxMode.flaggedT 16) s₀ lo) :
    SPreM Proof.Gcm.X86_64.Stitch.CtxMode.prepared16 s₀ lo where
  base := h.base
  k_in := inRegions_1024 h.k_in
  wrap_k := by have := h.wrap_k; change _ + 1032 ≤ _ at this; change _ + 1024 ≤ _; omega_using [this]
  d_k := h.d_k.sub_right (sub_1024 _)
  p_k := h.p_k.sub_right (sub_1024 _)
  ok := h.ok.2.2.1 h.ok.1
  c_k := h.c_k.sub_right (sub_1024 _)
  y_k := h.y_k.sub_right (sub_1024 _)

theorem sPreTo_ofFlagged16 {s₀ : VG.X86_64.State} {lo : Nat} (h : SPreTo (Proof.Gcm.X86_64.Stitch.CtxMode.flaggedT 16) s₀ lo) :
    SPreTo Proof.Gcm.X86_64.Stitch.CtxMode.prepared16 s₀ lo :=
  { h with
    k_in := inRegions_1024 h.k_in
    k_c := h.k_c.sub_left (sub_1024 _)
    k_y := h.k_y.sub_left (sub_1024 _)
    k_o := h.k_o.sub_left (sub_1024 _)
    k_p := h.k_p.sub_left (sub_1024 _)
    wrap_k := by have := h.wrap_k; change _ + 1032 ≤ _ at this; change _ + 1024 ≤ _; omega_using [this]
    ok := h.ok.2.2.1 h.ok.1 }

/-- Loops on the first 16 prepared powers, on a context whose count is at
least 16. -/
def StitchCode.flagged16 {al : Bool} (c : StitchCode Proof.Gcm.X86_64.Stitch.CtxMode.prepared16 al) :
    StitchCode (Proof.Gcm.X86_64.Stitch.CtxMode.flaggedT 16) al :=
  { c with
    ok := ⟨fun s hp hn => c.ok.1 s (sPreM_ofFlagged16 hp) hn, fun s hp hn => c.ok.2 s (sPreM_ofFlagged16 hp) hn⟩
    okS := ⟨fun s hp hn => c.okS.1 s (sPreM_ofFlagged16 hp) hn, fun s hp hn => c.okS.2 s (sPreM_ofFlagged16 hp) hn⟩ }

def StitchToDecCode.flagged16 {al : Bool} (c : StitchToDecCode Proof.Gcm.X86_64.Stitch.CtxMode.prepared16 al) :
    StitchToDecCode (Proof.Gcm.X86_64.Stitch.CtxMode.flaggedT 16) al :=
  { c with ok := fun s hp hn => c.ok s (sPreTo_ofFlagged16 hp) hn }

def StitchToCode.flagged16 {al : Bool} (c : StitchToCode Proof.Gcm.X86_64.Stitch.CtxMode.prepared16 al) :
    StitchToCode (Proof.Gcm.X86_64.Stitch.CtxMode.flaggedT 16) al :=
  { c with ok := fun s hp hn => c.ok s (sPreTo_ofFlagged16 hp) hn }

end

/-- The blocks functions of a variant whose loops read 16 powers, on a context
whose count is at least 16: those of `blkR16`. -/
def blkF16 (v : GcmVariant) : BlkFn (Proof.Gcm.X86_64.Stitch.CtxMode.flaggedT 16) :=
  v.impl.blkM (v.stitchR16.map StitchCode.flagged16) ("vg_aes_gcm_encrypt_blocks_prepared16" ++ v.impl.suffix)
    ("vg_aes_gcm_decrypt_blocks_prepared16" ++ v.impl.suffix)

def sealLeafF16 (v : GcmVariant) : Option (BlocksTo.SealFn (Proof.Gcm.X86_64.Stitch.CtxMode.flaggedT 16)) :=
  selectSealLeaf v ("vg_aes_gcm_seal_blocks_prepared16" ++ v.impl.suffix) v.stitchToR16.isSome
    ⟨fun _ h => Proof.Gcm.X86_64.StitchR.encToFromTwo_ok 8 (by decide) (sPreTo_ofFlagged16 h),
     fun _ h => Proof.Gcm.X86_64.StitchAvx8.encBuffers_ok 8 (by decide) (sPreTo_ofFlagged16 h)⟩
    none

/-- `vg_aes_gcm_open_prepared` of a variant whose loops read 16 powers: by the
count, its code on them or its code on the key context. -/
def openCodeF16 (v : GcmVariant) : Prog VG.X86_64.isa :=
  Impl.Gcm.X86_64.Flag.onFlag 16
    (Impl.StackScratch.X86_64.withStackArgScratch 2608 4 (v.impl.openCodeP (v.impl.withBlk (blkR16 v))))
    (Impl.StackScratch.X86_64.withStackArgScratch 2608 4 (v.impl.openCode v.impl.callees))

theorem openCodeF16_spAll (v : GcmVariant) :
    (openCodeF16 v).all (fun i => !X86_64.isa.writesSp i) = true :=
  VG.X86_64.onFlag_spSafe (X86_64.withStackArgScratch_spSafe (openCodeP_spSafe v.impl (blkR16 v)))
    (X86_64.withStackArgScratch_spSafe (openCode_spSafe v.impl v.impl.blkB))

/-- `vg_aes_gcm_stream_encrypt_prepared` of a variant whose loops read 16
powers: by the count, its code on them or its code on the key context. -/
def streamEncryptCodeF16 (v : GcmVariant) : Prog VG.X86_64.isa :=
  Impl.Gcm.X86_64.Flag.onFlag 16
    (Impl.StackScratch.X86_64.withStackArgScratch 2584 1 (Impl.AesGcm.X86_64.streamEncrypt (v.impl.withBlk (blkR16 v))))
    (Impl.StackScratch.X86_64.withStackArgScratch 2584 1 (Impl.AesGcm.X86_64.streamEncrypt v.impl.callees))

theorem streamEncryptCodeF16_spAll (v : GcmVariant) :
    (streamEncryptCodeF16 v).all (fun i => !X86_64.isa.writesSp i) = true :=
  VG.X86_64.onFlag_spSafe (X86_64.withStackArgScratch_spSafe (streamEncryptM_spSafe v.impl (blkR16 v)))
    (X86_64.withStackArgScratch_spSafe (streamEncrypt_spSafe v.impl))

/-- Whether `vg_aes_gcm_stream_encrypt_prepared` of a variant whose loops read
16 powers clears the registers only on the paths that call
(`streamEncryptClr`), as the variant on VAES and VPCLMULQDQ on 256-bit
registers does, whose callees never touch the stack. -/
def GcmVariant.streamF16Clr (v : GcmVariant) : Bool :=
  v.stitch.any fun p => match p.name with
    | .vaes => true
    | _ => false

/-- Whether `vg_aes_gcm_stream_encrypt_prepared` of a variant whose loops read
16 powers calls whole-blocks functions that zero their working space before
they return (`BlkFn.wipeW`), and clears only the scratch registers on return,
as the variant on AES-NI and PCLMULQDQ in `VEX.128` does, whose loops leave
the powers and the keystream there. -/
def GcmVariant.streamF16Wipe (v : GcmVariant) : Bool :=
  v.stitch.any fun p => match p.name with
    | .aesniAvx => true
    | _ => false

end VG.Proof.AesGcm.X86_64
