module

public import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.CT
public import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.Pre
import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.Ok
import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Seal
import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Pad
import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Run
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Run
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.CT
import VerifiedGarbage.Proof.AesGcm.AArch64.PieceCT
import VerifiedGarbage.Proof.AesGcm.AArch64.Rel
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.Pre
meta import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.Ok
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Seal
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Pad
meta import VerifiedGarbage.Proof.AesGcm.AArch64.PieceCT
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Rel
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Front
import VerifiedGarbage.Proof.AesGcm.AArch64.Seal
import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.Tbl
public import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.Tables
public import VerifiedGarbage.Proof.AesGcm.AArch64.Seal
import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.Steps
public import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.ShortSeal
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Front
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.Tbl
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.Tables
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Seal
meta import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.Steps
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.ShortSeal

/-!
# AES-GCM on AArch64, interleaved: `sealWithS` is constant time

Untrusted: everything here is checked by Lean. As `Fast/CT.lean` does for
`runWithP`: `front` and the code between the calls by the taint analysis, the
calls by `cryptAl_rel`, the hash's call and `rel_ctr`, with the interleaved
loop and its table (`stitched_rel`, for a `tb` that leaks the same in two runs)
in between; the correctness lemmas give both runs' states.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.AArch64.Fast

open VG VG.AArch64 VG.AArch64.RegUpd VG.AArch64.Taint VG.Impl.AesGcm.AArch64
open VG.Proof.AesGcm.AArch64
open VG.Proof.Gcm.AArch64.Pmull
open VG.Impl.Gcm.AArch64.Pmull (LO MID HI A T C Y tReg sReg poly)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt)
open VG.Proof.Gcm.AArch64.Stitch (Gh8Ok)

/-- The registers of the interleaved loop's arguments. -/
abbrev stRegs : List Reg := [.x9, .x19, .x20, .x21, .x22, .x23, .x26]

/-- `stitched [] tb k` in two runs that agree on the arguments, given `tb`
then `k` in two runs that agree on them and on `x9`, from states that differ
from the runs' only in `x9`. -/
theorem stitched_rel {tb : List Instr} {k : Prog isa} {u₁ u₂ : State} {n : Nat} (hsp : u₁.sp = u₂.sp)
    (hr : ∀ r ∈ stRegs, r ≠ .x9 → u₁.gpr r = u₂.gpr r)
    (h26₁ : u₁.gpr .x26 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hk : ∀ v₁ v₂ : State, v₁.sp = v₂.sp → (∀ r ∈ stRegs, v₁.gpr r = v₂.gpr r) →
      (∀ r, r ≠ .x9 → v₁.gpr r = u₁.gpr r) → v₁.mem = u₁.mem → v₁.rd = u₁.rd → v₁.wr = u₁.wr →
      v₁.sp = u₁.sp →
      (∀ r, r ≠ .x9 → v₂.gpr r = u₂.gpr r) → v₂.mem = u₂.mem → v₂.rd = u₂.rd → v₂.wr = u₂.wr →
      v₂.sp = u₂.sp →
      RelCT isa (Eq2 v₁ v₂) (.seq (.block tb) k) TT) :
    RelCT isa (Eq2 u₁ u₂) (Impl.AesGcm.AArch64.Stitch.stitched [] tb k) TT := by
  obtain h26₂ : u₂.gpr .x26 = BitVec.ofNat 64 n := by rw [← hr .x26 (by simp) (by decide), h26₁]
  unfold Impl.AesGcm.AArch64.Stitch.stitched
  refine rel_seq (rel_taint [.x26] hsp (by agree_tac [h26₁, h26₂]) ⟨_, by taint_decide⟩)
    (F₁ := fun v => v = u₁.write .x .x9 (u₁.read .x .x26 >>> 7))
    (F₂ := fun v => v = u₂.write .x .x9 (u₂.read .x .x26 >>> 7))
    (WP.block_cons_iff.mpr ⟨_, exec_lsr_x (sh := 7) (by decide), WP.block_nil rfl⟩)
    (WP.block_cons_iff.mpr ⟨_, exec_lsr_x (sh := 7) (by decide), WP.block_nil rfl⟩) fun v₁ v₂ e₁ e₂ => ?_
  subst e₁ e₂
  obtain e9 : ∀ {u : State}, u.gpr .x26 = BitVec.ofNat 64 n →
      (u.write .x .x9 (u.read .x .x26 >>> 7)).gpr .x9 = BitVec.ofNat 64 (n / 128) := fun h => by
    rw [RegUpd.gpr_write_self]
    simp only [State.read, BitVec.setWidth_eq, Size.bits, h]
    exact Gcm.AArch64.Stitch.ushr7 hn
  refine rel_ite (Proof.Aes.AArch64.Aese.eval_zero (e9 h26₁) (by omega_using [hn]))
    (Proof.Aes.AArch64.Aese.eval_zero (e9 h26₂) (by omega_using [hn]))
    (fun _ => by exact rel_taint [] (by simp only [RegUpd.sp_write, hsp]) (by agree_tac []) ⟨_, by taint_decide⟩)
    fun _ => ?_
  rw [List.nil_append]
  refine hk _ _ (by simp only [RegUpd.sp_write, hsp]) (fun r hr' => ?_) (fun r h => RegUpd.gpr_write_of_ne _ _ _ h)
    (RegUpd.mem_write _ _ _ _) (RegUpd.rd_write _ _ _ _) (RegUpd.wr_write _ _ _ _) (RegUpd.sp_write _ _ _ _)
    (fun r h => RegUpd.gpr_write_of_ne _ _ _ h) (RegUpd.mem_write _ _ _ _) (RegUpd.rd_write _ _ _ _) (RegUpd.wr_write _ _ _ _)
    (RegUpd.sp_write _ _ _ _)
  by_cases h9 : r = .x9
  · subst h9; rw [e9 h26₁, e9 h26₂]
  · rw [RegUpd.gpr_write_of_ne _ _ _ h9, RegUpd.gpr_write_of_ne _ _ _ h9]; exact hr r hr' h9

section
variable {Wn : Nat} {Ctx W SP : Addr} (L : Lay Wn Ctx (W + BitVec.ofNat 64 16) W)
include L

/-- `Mid.absorbX`, for the whole blocks of part `⟨D₂, n₂⟩` of the text. -/
theorem Mid.absorbXS {to : Bool} {H : Block} {R n n₂ : Nat} {D D₂ Tg X : Addr} {ρ s s' : State} {x : List Byte}
    {j : Nat} {ex : List Region} (h : MidG Wn to Ctx W SP H R n D Tg X ρ s)
    (o : AbsMid Wn Ctx (W + BitVec.ofNat 64 16) W SP s.gpr 16 H x D₂ n₂ 0 s.mem j s' ex)
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hexK : ∀ r ∈ ex, (keyR W).Disjoint r) :
    MidG Wn to Ctx W SP H R n D Tg X s' s' := by
  refine ⟨o.env, by rw [o.kept .x22 (by decide), h.x22], h.rounds, by rw [o.kept .x26 (by decide), h.x26],
    by rw [o.kept .x27 (by decide), h.x27], by rw [o.kept .x28 (by decide), h.x28], o.hH,
    h.key.frame o.frame fun r hr => ?_, data_of_eq h.data hrd hwr, Frame.refl _ _, rfl, rfl⟩
  simp only [List.mem_cons] at hr
  rcases hr with rfl | rfl | rfl | hr
  · exact (L.st_w (a := 16) (n := 16) (by decide) (.inr ⟨by decide, by decide⟩)).symm
  · exact (L.st_w (a := 32) (n := 16) (by decide) (.inr ⟨by decide, by decide⟩)).symm
  · exact Offset.disjoint W (.inl (by decide)) (by decide) (by decide)
  · exact hexK r hr

/-- `ctE_ok`, for the whole blocks of part `⟨D₂, n₂⟩` of the text. -/
theorem ctE'_ok (hMK : MulKey) {o : Nat} (ho : o = 0 ∨ o = 112) {to : Bool} {H : Block} {R n n₂ : Nat}
    {D D₂ Tg X : Addr} {ρ s₄ s₇ : State} {x : List Byte} {j : Nat} {ex : List Region}
    (h : MidG Wn to Ctx W SP H R n D Tg X ρ s₇)
    (hm : AbsMid Wn Ctx (W + BitVec.ofNat 64 16) W SP s₄.gpr 16 H x D₂ n₂ 0 s₄.mem j s₇ ex)
    (hlt : n₂ - j < 16) (hD₂ : D₂ = D + BitVec.ofNat 64 (n - n₂)) (hn₂ : n₂ ≤ n) :
    WP isa (.seq (.block (Impl.AesGcm.AArch64.Fast.hReload ++ Impl.Gcm.AArch64.Pmull.loadRev Y .x20 16 ++
        [mov .x13 .x24, mov .x12 .x23])) (.seq Impl.AesGcm.AArch64.Fast.padMulT (.block (Impl.AesGcm.AArch64.Fast.lensTagAt o)))) s₇
      fun s => ∃ k Yv J m, Tag1 Wn Ctx (W + BitVec.ofNat 64 16) W SP k o R Yv J m s ∧ k .x28 = Tg := by
  have he₇ := h.env
  have hjn := hm.le
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (reload_ok (H := H) (by rw [he₇.x19]; exact he₇.perm.wR (by decide))
    (by rw [he₇.x19]; exact he₇.perm.wR (by decide)) (by rw [he₇.x19]) (by rw [he₇.x19]; exact h.key.2)
    h.key.1) fun s₈ ⟨hk₈, g₈, v₈, m₈, rd₈, wr₈, sp₈⟩ => ?_
  obtain he₈ : Env Wn Ctx (W + BitVec.ofNat 64 16) W SP s₈ := he₇.keep (fun r hr => g₈ r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide)) sp₈ rd₈ wr₈
  refine WP.mono (loadRev_ok Y .x20 16 s₈ (by decide) (by decide) (by rw [he₈.x20]; exact he₈.perm.stR (by decide)))
    fun s₉ ⟨l₉, o₉⟩ => ?_
  obtain he₉ : Env Wn Ctx (W + BitVec.ofNat 64 16) W SP s₉ := he₈.keep (fun r _ => by rw [o₉.gpr]) o₉.sp o₉.rd o₉.wr
  obtain ⟨s₁₀, run₁₀, x13₁₀, x12₁₀, r₁₀, v₁₀⟩ : ∃ s₁₀, runBlock isa [mov .x13 .x24, mov .x12 .x23] s₉ = some s₁₀ ∧
      s₁₀.gpr .x13 = BitVec.ofNat 64 (n₂ - j) ∧ s₁₀.gpr .x12 = D₂ + BitVec.ofNat 64 j ∧
      Regs [.x13, .x12] s₉ s₁₀ ∧ s₁₀.v = s₉.v := by
    refine ⟨_, by arun [], ?_⟩
    refine ⟨?_, ?_, ⟨by others_tac, rfl, rfl, rfl, rfl⟩, rfl⟩
    · simp [gpr_write, o₉.gpr, g₈ .x24 (by decide), hm.x24]
    · simp [gpr_write, o₉.gpr, g₈ .x23 (by decide), hm.x23]
  refine WP.of_runBlock ⟨s₁₀, run₁₀, ?_⟩
  obtain he₁₀ := he₉.of_regs r₁₀
  obtain hk₁₀ : HKey H s₁₀ :=
    hk₈.of_v (by rw [v₁₀, o₉.v C (by decide)]) (by rw [v₁₀, o₉.v _ (by decide)]) (by rw [v₁₀, o₉.v _ (by decide)])
  obtain hdj : DataOk Wn (W + BitVec.ofNat 64 16) W s₁₀ (D₂ + BitVec.ofNat 64 j) (n₂ - j) :=
    (hm.data.drop hjn).of_eq (by rw [r₁₀.rd, o₉.rd, rd₈]) (by rw [r₁₀.wr, o₉.wr, wr₈])
  obtain x26₁₀ : s₁₀.gpr .x26 = BitVec.ofNat 64 n := by
    rw [r₁₀.others _ (by decide), o₉.gpr, g₈ _ (by decide), h.x26]
  refine WP.seq (WP.mono (WP.with_rdwr (padMulT_ok hMK (y := blockAt s₈.mem (s₈.gpr .x20 + BitVec.ofNat 64 16)) he₁₀ hk₁₀
    (by rw [v₁₀, l₉, rev64b_read]) x12₁₀ x13₁₀ (by omega_using [hlt]) hdj.rd
    (hdj.w.sub_right (Lay.wSub (by have := L.hWn; omega))) x26₁₀ (dataOk_of h.data).lt
    (pad_big ((dataOk_of h.data).of_eq (by rw [r₁₀.rd, o₉.rd, rd₈]) (by rw [r₁₀.wr, o₉.wr, wr₈])).rd
      (dataOk_of h.data).lt
      (by rw [hD₂, Offset.add_add]; congr 2; omega_using [hn₂, hjn]) (by omega_using [hlt]))))
    fun s₁₁ ⟨⟨y₁₁, hk₁₁, he₁₁, og₁₁, f₁₁, v₁₁⟩, rd₁₁, wr₁₁⟩ => ?_)
  unfold Impl.AesGcm.AArch64.Fast.lensTagAt
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  obtain w₁ := he₁₁.perm.wW (show 96 + 8 ≤ 512 by decide)
  obtain w₂ := he₁₁.perm.wW (show 104 + 8 ≤ 512 by decide)
  obtain q₁ := he₁₁.perm.wR (show 224 + 8 ≤ 512 by decide)
  obtain ⟨s₁₂, run₁₂, og₁₂, sp₁₂, rd₁₂, wr₁₂, v₁₂⟩ : ∃ s₁₂, runBlock isa
      [.ldr .x .x10 .x19 alenO, .lsl .x .x9 .x10 3, .rev .x9 .x9, .str .x .x9 .x19 tO, .lsl .x .x9 .x26 3,
        .rev .x9 .x9, .str .x .x9 .x19 (tO + 8)] s₁₁ = some s₁₂ ∧
      Others [.x9, .x10] s₁₁ s₁₂ ∧ s₁₂.sp = s₁₁.sp ∧ s₁₂.rd = s₁₁.rd ∧ s₁₂.wr = s₁₁.wr ∧ s₁₂.v = s₁₁.v := by
    refine ⟨_, by arun [he₁₁.x19, q₁, w₁, w₂], ?_⟩
    exact ⟨by others_tac, rfl, rfl, rfl, rfl⟩
  refine WP.of_runBlock ⟨s₁₂, run₁₂, ?_⟩
  obtain he₁₂ : Env Wn Ctx (W + BitVec.ofNat 64 16) W SP s₁₂ := he₁₁.keep (fun r hr => og₁₂ r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide)) sp₁₂ rd₁₂ wr₁₂
  obtain hk₁₂ : HKey H s₁₂ := hk₁₁.of_v (by rw [v₁₂]) (by rw [v₁₂]) (by rw [v₁₂])
  rw [WP.block_append_iff]
  refine WP.mono (mulT_ok hMK (y := padStep H (blockAt s₈.mem (s₈.gpr .x20 + BitVec.ofNat 64 16))
      (bytesAt s₁₀.mem (D₂ + BitVec.ofNat 64 j) (n₂ - j))) hk₁₂ (by rw [v₁₂]; exact y₁₁)
      (by rw [he₁₂.x19]; exact he₁₂.perm.wR (by decide)))
    fun s₁₃ ⟨y₁₃, _, o₁₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (storeY_ok y₁₃ (by rw [o₁₃.gpr, o₁₃.wr, he₁₂.x20]; exact he₁₂.perm.stW (by decide)))
    fun s₁₄ ⟨_, _, o₁₄⟩ => ?_
  obtain g₁₄ : s₁₄.gpr = s₁₂.gpr := by rw [o₁₄.gpr]; exact o₁₃.gpr
  obtain he₁₄ : Env Wn Ctx (W + BitVec.ofNat 64 16) W SP s₁₄ :=
    he₁₂.keep (fun r _ => by rw [g₁₄]) (by rw [o₁₄.sp, o₁₃.sp]) (by rw [o₁₄.rd, o₁₃.rd]) (by rw [o₁₄.wr, o₁₃.wr])
  obtain x22₁₄ : s₁₄.gpr .x22 = BitVec.ofNat 64 R := by
    rw [g₁₄, og₁₂ _ (by decide), og₁₁ _ (by decide), r₁₀.others _ (by decide), o₉.gpr, g₈ _ (by decide), h.x22]
  obtain x28₁₄ : s₁₄.gpr .x28 = Tg := by
    rw [g₁₄, og₁₂ _ (by decide), og₁₁ _ (by decide), r₁₀.others _ (by decide), o₉.gpr, g₈ _ (by decide), h.x28]
  exact WP.mono (tagSeg_ok L (o := o) ho he₁₄ (fun _ _ => rfl : Kept s₁₄.gpr s₁₄) x22₁₄ h.rounds)
    fun s' h' => ⟨_, _, _, _, h', x28₁₄⟩

omit L in
/-- The front's frame is in the working space. -/
theorem frontFrame'_work (W : Addr) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) (hWs : 1024 ≤ Wn := by first | with_reducible assumption | decide | omega) :
    ∀ r ∈ frontFrame' (W + BitVec.ofNat 64 16) W, Region.Sub r (workR Wn W) := by
  intro r hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl) | rfl <;> exact Lay.wSub (by have : Impl.AesGcm.AArch64.Fast.hO = 288 := rfl; have : Impl.AesGcm.AArch64.Stitch.cbO = 320 := rfl; have : Impl.AesGcm.AArch64.Stitch.b1O = 768 := rfl; have : Impl.AesGcm.AArch64.Stitch.b2O = 896 := rfl; omega)

end

end VG.Proof.AesGcm.AArch64.Fast
