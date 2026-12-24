module

import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Spec.Gcm.Precomputed
meta import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
meta import VerifiedGarbage.Proof.Framework.Scratch
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.TCB.X86_64.Isa
meta import VerifiedGarbage.TCB.X86_64.State
meta import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Impl.ChaCha20Poly1305.X86_64.SealGather
public import VerifiedGarbage.Proof.AesGcm.X86_64.Short.Copy
import VerifiedGarbage.Proof.Gcm.SealGather
import VerifiedGarbage.Proof.AesGcm.X86_64.Run
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.Env
import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.ResidueTaintSound
import VerifiedGarbage.Proof.Framework.X86_64.Syms
public import VerifiedGarbage.Proof.Framework.X86_64.Frame
meta import VerifiedGarbage.Impl.ChaCha20Poly1305.X86_64.SealGather
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Short.Copy
meta import VerifiedGarbage.Proof.Gcm.SealGather
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Run
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Env
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueTaintSound
meta import VerifiedGarbage.Proof.Framework.X86_64.Syms
meta import VerifiedGarbage.Proof.Framework.X86_64.Frame

/-! ### `ChaCha20Poly1305.X86_64.Gather.Loop`, which this module and modules that import it used -/

section

/-!
# ChaCha20-Poly1305 encryption out of place, from a list of slices, x86-64: gathering the slices

Untrusted: everything here is checked by Lean. `gather` copies the `cnt`
slices that the descriptors at `r11` list, one after the other, to `rdi`
(`gather_wp`): with `i` of them copied (`GInv`), `r11` is at descriptor `i`,
`r9` holds `cnt - i`, `rdi` is `gatheredLen` of the first `i` past `dst`,
and the memory is the one on entry with their concatenation (`gathered`)
written at `dst`. The descriptors and the slices are apart from `dst`, so
they are what they were on entry. Descriptor `i` is at `Src + 16i`: the
slice's address (`sb`), then its length (`sl`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.ChaCha20Poly1305.X86_64.Gather

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Impl.ChaCha20Poly1305.X86_64.SealGather (Width copyBytes next advance gatherLoop gather)
open VG.Proof.AesGcm.X86_64 (ofNat_add_ofNat ofNat_sub sub_beq length_bytesAt bytesAt_frame imm_eq offset_nat)
open VG.Proof.AesGcm.X86_64.Short (CopyPre)
open VG.Spec.Aes (bytesAt)

/-- The registers the gathering writes. -/
abbrev gatherRegs : List Reg := [.rax, .rcx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- What the gathering keeps: the other registers and the permissions. -/
structure GKeeps (s t : State) : Prop where
  gpr : ∀ r, r ∉ gatherRegs → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr

theorem GKeeps.refl (s : State) : GKeeps s s := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem GKeeps.trans {s t u : State} (h₁ : GKeeps s t) (h₂ : GKeeps t u) : GKeeps s u :=
  ⟨fun r hr => (h₂.gpr r hr).trans (h₁.gpr r hr), h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr⟩

section
variable (m : Mem) (Src : Addr)

/-- Slice `i`: its address and its length. -/
abbrev sb (i : Nat) : Addr := m.readW (Src + BitVec.ofNat 64 (16 * i)) 64
abbrev sl (i : Nat) : Nat := (m.readW (Src + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8) 64).toNat

end

theorem desc_off (i : Nat) : i * (2 * (64 / 8)) = 16 * i := by omega_using []

/-- Slice `i` is listed. -/
theorem slice_mem (m : Mem) (Src : Addr) {i cnt : Nat} (hi : i < cnt) :
    (⟨sb m Src i, sl m Src i⟩ : Region) ∈ Sig.listed 64 m .u8 Src cnt := by
  simp only [Sig.listed, List.mem_map, List.mem_range]
  refine ⟨i, hi, ?_⟩
  simp only [desc_off, BitVec.setWidth_eq, Elem.size, Nat.mul_one]

theorem next_ok (u : State) {A : Addr} (h11 : u.gpr .r11 = A) (r₁ : InRegions (u.rd ++ u.wr) A 8)
    (r₂ : InRegions (u.rd ++ u.wr) (A + BitVec.ofNat 64 8) 8) :
    WP isa (.block next) u fun u' => u'.gpr .rsi = u.mem.readW A 64 ∧
      u'.gpr .rcx = u.mem.readW (A + BitVec.ofNat 64 8) 64 ∧ u'.gpr .r11 = A + BitVec.ofNat 64 16 ∧
      (∀ r, r ≠ .rsi → r ≠ .rcx → r ≠ .r11 → u'.gpr r = u.gpr r) ∧ u'.mem = u.mem ∧
      u'.rd = u.rd ∧ u'.wr = u.wr := by
  have r₀ : InRegions (u.rd ++ u.wr) (A + BitVec.ofNat 64 0) 8 := by rw [BitVec.add_zero]; exact r₁
  have i16 := imm_eq (n := 16) (by decide)
  apply WP.of_runBlock
  refine ⟨_, by xrun [next, h11, r₀, r₂, i16], ?_⟩
  refine ⟨by simp [gpr_setReg], by simp [gpr_setReg], by simp [gpr_setReg, gpr_arithFlags],
    fun r a b c => by simp [gpr_setReg, gpr_arithFlags, a, b, c], by simp [mem_setReg, mem_arithFlags],
    by simp [rd_setReg, rd_arithFlags], by simp [wr_setReg, wr_arithFlags]⟩

theorem ofNat_beq_zero {a : Nat} (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a == 0) = decide (a = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  rfl

theorem advance_ok (u : State) {D : Addr} {n k : Nat} (hdi : u.gpr .rdi = D) (hcx : u.gpr .rcx = BitVec.ofNat 64 n)
    (h9 : u.gpr .r9 = BitVec.ofNat 64 k) (hk : 1 ≤ k) (hk' : k < 2 ^ 64) :
    WP isa (.block advance) u fun u' => u'.gpr .rdi = D + BitVec.ofNat 64 n ∧
      u'.gpr .r9 = BitVec.ofNat 64 (k - 1) ∧ u'.zf = some (decide (k - 1 = 0)) ∧
      (∀ r, r ≠ .rdi → r ≠ .r9 → u'.gpr r = u.gpr r) ∧ u'.mem = u.mem ∧ u'.rd = u.rd ∧ u'.wr = u.wr := by
  have i1 := imm_eq (n := 1) (by decide)
  have e : BitVec.ofNat 64 k - BitVec.ofNat 64 1 = BitVec.ofNat 64 (k - 1) := ofNat_sub hk hk'
  apply WP.of_runBlock
  refine ⟨_, by xrun [advance, hdi, hcx, h9, i1, e], ?_⟩
  refine ⟨by simp [gpr_setReg, gpr_arithFlags], by simp [gpr_setReg, gpr_arithFlags], ?_,
    fun r a b => by simp [gpr_setReg, gpr_arithFlags, a, b], by simp [mem_setReg, mem_arithFlags],
    by simp [rd_setReg, rd_arithFlags], by simp [wr_setReg, wr_arithFlags]⟩
  simp only [zf_setReg, zf_arithFlags]
  rw [ofNat_beq_zero (by omega_using [hk'])]

section
variable {t u : State} {Src Dst : Addr} {cnt L i : Nat}

/-- What the loop has written is within `dst`. -/
theorem frame_of {xs : List Byte} (hm : u.mem = writeBytes t.mem Dst xs) (hx : xs.length ≤ L) :
    Frame [⟨Dst, L⟩] t.mem u.mem := by
  rw [hm]
  refine writeBytes_frame t.mem Dst _ ?_
  simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]
  omega_using [hx]

end

/-- The test of `src_count`. -/
theorem cmp_ok (t : State) {cnt : Nat} (h9 : t.gpr .r9 = BitVec.ofNat 64 cnt) (hc : cnt < 2 ^ 64) :
    WP isa (.block [.alu .cmp .r9 (imm 0)]) t fun t' => t'.zf = some (decide (cnt = 0)) ∧
      t'.gpr = t.gpr ∧ t'.mem = t.mem ∧ t'.rd = t.rd ∧ t'.wr = t.wr := by
  have i0 := imm_eq (n := 0) (by decide)
  apply WP.of_runBlock
  refine ⟨_, by xrun [h9, i0], ?_⟩
  refine ⟨?_, by simp [gpr_arithFlags], rfl, rfl, rfl⟩
  simp only [zf_arithFlags]
  show some (BitVec.ofNat 64 cnt - BitVec.ofNat 64 0 == 0) = _
  rw [Offset.ofNat_sub_ofNat_beq hc (by decide)]

theorem execBlock_unknowns_eq : ∀ {is : List Instr} {s s' : State} {t : List Leak},
    execBlock isa is s = some (s', t) → s'.unknowns = s.unknowns
  | [], _, _, _, h => by simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]
  | i :: is, s, s', t, h => by
    simp only [execBlock] at h
    split at h
    · cases h
    · rename_i s₁ e
      obtain ⟨⟨s₂, t₂⟩, h₂, e₂⟩ := Option.map_eq_some_iff.mp h
      cases e₂
      exact (execBlock_unknowns_eq h₂).trans (VG.X86_64.exec_unknowns e)

/-- Code of blocks, branches and loops only, with no call, frame or indirect
call: its runs keep the unknowns (`Exec.unknowns_of_flat`), as the code
before `seal_gather`'s call is. -/
def flatCode : Prog isa → Bool
  | .block _ => true
  | .seq a b => flatCode a && flatCode b
  | .ite _ a b => flatCode a && flatCode b
  | .loop b _ => flatCode b
  | _ => false

theorem Exec.unknowns_of_flat {c : Prog isa} {s u : State} {t : List Leak} (he : Exec isa c s t u) :
    flatCode c = true → u.unknowns = s.unknowns := by
  induction he with
  | block h => exact fun _ => execBlock_unknowns_eq h
  | seq _ _ ih₁ ih₂ =>
    intro hc; simp only [flatCode, Bool.and_eq_true] at hc; rw [ih₂ hc.2, ih₁ hc.1]
  | iteT _ _ ih => intro hc; simp only [flatCode, Bool.and_eq_true] at hc; exact ih hc.1
  | iteF _ _ ih => intro hc; simp only [flatCode, Bool.and_eq_true] at hc; exact ih hc.2
  | loopExit _ _ ih => exact ih
  | loopNext _ _ _ ih₁ ih₂ => intro hc; rw [ih₂ hc, ih₁ hc]
  | call => intro hc; cases hc
  | frame => intro hc; cases hc
  | icall => intro hc; cases hc
  | icallNext => intro hc; cases hc

/-- `Q` of the state after flat code, which may assume it has the unknowns
and the addresses of statics it had before. -/
theorem WP.mono_flat {c : Prog isa} {s : State} {Q R : State → Prop} (h : WP isa c s Q)
    (hc : flatCode c = true) (k : ∀ u, Q u → u.unknowns = s.unknowns → u.syms = s.syms → R u) :
    WP isa c s R := by
  obtain ⟨t, u, he, hq⟩ := h
  exact ⟨t, u, he, k u hq (Exec.unknowns_of_flat he hc) (Exec.syms he)⟩

theorem gather_flat (w : Width) : flatCode (gather w) = true := by cases w <;> rfl

theorem pushed_unknowns (rs : List Reg) (s : State) : (pushed rs s).unknowns = s.unknowns := by
  show (pushRegs s rs).unknowns = s.unknowns
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => exact (ih _).trans rfl

theorem pushed_syms (rs : List Reg) (s : State) : (pushed rs s).syms = s.syms := pushRegs_syms s rs

end VG.Proof.ChaCha20Poly1305.X86_64.Gather

end

end

/-!
# ChaCha20-Poly1305 encryption out of place, from a list of slices, x86-64: gathering in constant time

Untrusted: everything here is checked by Lean. Runs are related piece by
piece from given states (`Eq2`), as on x86 (`Proof/AesGcm/X86/Gather/LoopCT.lean`).
Two runs of `gather` whose descriptors agree, from states the correctness
proof describes with the same arguments (`GatherPre`), leak the same trace
(`gather_rel`): the gathering loads the descriptors from where they are
(`r11`), and copies each slice from and to the addresses they give
(`rsi`, `rdi`), with branches on the number of slices and their lengths
(`rcx`, `r9`), registers the correctness proof pins to the same values in
both runs, from which the taint analysis checks each block.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.ChaCha20Poly1305.X86_64.Gather

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64
open VG.Impl.ChaCha20Poly1305.X86_64.SealGather (Width copyBytes next advance gatherLoop gather)
open VG.Proof.AesGcm.X86_64 (rel_taint)

/-! ## Relating two runs -/

/-- Two runs from `σ₁` and `σ₂`. -/
abbrev Eq2 (σ₁ σ₂ : State) (a b : State) : Prop := a = σ₁ ∧ b = σ₂

/-- Nothing is required of the final states. -/
abbrev TT (_ _ : State) : Prop := True

/-- Then: the next piece, from the states the correctness proofs describe. -/
theorem rel_seq {c₁ c₂ : Prog isa} {σ₁ σ₂ : State} {F₁ F₂ : State → Prop}
    (h₁ : RelCT isa (Eq2 σ₁ σ₂) c₁ TT) (w₁ : WP isa c₁ σ₁ F₁) (w₂ : WP isa c₁ σ₂ F₂)
    (h₂ : ∀ τ₁ τ₂, F₁ τ₁ → F₂ τ₂ → RelCT isa (Eq2 τ₁ τ₂) c₂ TT) :
    RelCT isa (Eq2 σ₁ σ₂) (.seq c₁ c₂) TT := by
  refine RelCT.seq (R := fun a b => F₁ a ∧ F₂ b) ((h₁.wp (F₁ := F₁) (F₂ := F₂) fun a b hab => by
    obtain ⟨rfl, rfl⟩ := hab; exact ⟨w₁, w₂⟩).mono (fun _ _ h => h) fun _ _ h => h.2) ?_
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  exact h₂ s₁ s₂ hp.1 hp.2 s₁ s₂ t₁ t₂ s₁' s₂' ⟨rfl, rfl⟩ e₁ e₂

/-- Code the taint analysis checks, from registers the two runs agree on. -/
theorem rel_regs {c : Prog isa} {σ₁ σ₂ : State} (rs : List Reg) (hr : ∀ r ∈ rs, σ₁.gpr r = σ₂.gpr r)
    (hc : ∃ hc, (taint.check (Taint.ofRegs rs) c hc).isSome = true) : RelCT isa (Eq2 σ₁ σ₂) c TT :=
  rel_taint rs (fun _ _ hab => by obtain ⟨rfl, rfl⟩ := hab; exact hr) hc

/-- An empty block. -/
theorem rel_skip {σ₁ σ₂ : State} : RelCT isa (Eq2 σ₁ σ₂) (.block []) TT := by
  intro x y t₁ t₂ x' y' _ e₁ e₂
  cases e₁ with
  | block h₁ =>
    cases e₂ with
    | block h₂ =>
      simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := h₁; obtain ⟨rfl, rfl⟩ := h₂
      exact ⟨rfl, trivial⟩

/-- A branch both runs take the same way. -/
theorem rel_ite {c : Cond} {t e : Prog isa} {σ₁ σ₂ : State} {b : Bool} (e₁ : isa.eval c σ₁ = some b)
    (e₂ : isa.eval c σ₂ = some b) (ht : b = true → RelCT isa (Eq2 σ₁ σ₂) t TT)
    (hf : b = false → RelCT isa (Eq2 σ₁ σ₂) e TT) : RelCT isa (Eq2 σ₁ σ₂) (.ite c t e) TT := by
  refine RelCT.ite (fun a b' hab => by obtain ⟨rfl, rfl⟩ := hab; rw [e₁, e₂]) ?_ ?_
  · cases b
    · exact RelCT.of_false fun a b' h => by obtain ⟨⟨rfl, -⟩, h⟩ := h; rw [e₁] at h; cases h
    · exact (ht rfl).mono (fun _ _ h => h.1) fun _ _ h => h
  · cases b
    · exact (hf rfl).mono (fun _ _ h => h.1) fun _ _ h => h
    · exact RelCT.of_false fun a b' h => by obtain ⟨⟨rfl, -⟩, h⟩ := h; rw [e₁] at h; cases h

/-- Constant time, from related runs from every pair of states. -/
theorem ct_of {pre : State → Prop} {pub : State → State → Prop} {c : Prog isa}
    (h : ∀ σ₁ σ₂, pre σ₁ → pre σ₂ → pub σ₁ σ₂ → RelCT isa (Eq2 σ₁ σ₂) c TT) : ConstantTime isa pre pub c :=
  fun s₁ s₂ _ _ _ _ h₁ h₂ hp e₁ e₂ => (h s₁ s₂ h₁ h₂ hp _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-! ## The descriptors -/

/-- The descriptors agree in two memories: so do the slices they list. -/
theorem desc_agree {m₁ m₂ : Mem} {Src : Addr} {cnt : Nat}
    (hd : ∀ j < cnt * 16, m₁ (Src + BitVec.ofNat 64 j) = m₂ (Src + BitVec.ofNat 64 j)) {i : Nat} (hi : i ≤ cnt) :
    ∀ a, (Sig.descRegion 64 Src i).Contains a 1 → m₁ a = m₂ a := by
  intro a ha
  simp only [Sig.descRegion, Region.Contains] at ha
  have e : Src + BitVec.ofNat 64 (a - Src).toNat = a := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [← e]
  exact hd _ (by have := Nat.mul_le_mul_right 16 hi; simp only [show 2 * (64 / 8) = 16 from rfl] at ha; omega_using [hi, ha])

section
variable {m₁ m₂ : Mem} {Src : Addr} {cnt : Nat}
  (hd : ∀ j < cnt * 16, m₁ (Src + BitVec.ofNat 64 j) = m₂ (Src + BitVec.ofNat 64 j))
include hd

theorem desc_word {d : Nat} (h : d + 8 ≤ cnt * 16) :
    m₁.readW (Src + BitVec.ofNat 64 d) 64 = m₂.readW (Src + BitVec.ofNat 64 d) 64 :=
  Mem.readW_congr fun k hk => by
    rw [Offset.add_ofNat_add_ofNat]; exact hd _ (by simp at hk; omega_using [h, hk])

theorem sb_agree {i : Nat} (hi : i < cnt) : sb m₁ Src i = sb m₂ Src i :=
  desc_word hd (by omega_using [hi])

theorem sl_agree {i : Nat} (hi : i < cnt) : sl m₁ Src i = sl m₂ Src i := by
  simp only [sl]
  rw [Offset.add_ofNat_add_ofNat, desc_word hd (by omega_using [hi])]

end

/-! ## Gathering -/

end VG.Proof.ChaCha20Poly1305.X86_64.Gather
