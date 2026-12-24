module
public import Rind.MlDsaCall
public import Rind.Aarch64.Aapcs64Proof
public import Rind.Aarch64.Abi
public import Rind.Aarch64.MlDsaAccSail
@[expose] public section

/-! The generic call rule gives the multiply-accumulate proofs their entry
state and turns their result into Rust's. -/

open Aeneas Aeneas.Std Result VG VG.AArch64
open rind.abi rind.mldsaCall rind.aarch64.mldsa rind.aarch64.aapcs64 rind.aarch64.asm rind.spec.s2n.mldsa

namespace rind.aarch64.acc

theorem result {n : Usize} {d : CallDesc Coeffs} {c : Coeffs} {a b : Rows n} {rust : Result Coeffs} {prog : Prog I} {loads}
    (args : d.args = [(.x0, .refMut (bytes c) 4), (.x1, .ref (bytes a) 32), (.x2, .ref (bytes b) 32)])
    (clobbers : d.clobbers = gs) (vectors : d.vectors = vs) (sound : abi.Sound (d.sailBlock rust prog loads))
    (correct : ∀ s, Pre n.val s → ∃ t u, ArmPilot.Routine.SailBlock prog s t u ∧ Post n.val s u)
    (ha : Bounded n.val 8380416 (word a)) (hb : Bounded n.val 75423752 (word b)) :
    rust ⦃ r => ∀ i < 256, ResultAt n.val (word a) (word b) (fun i => (r.val[i]!).val) i ⦄ := by
  apply sound
  rintro s ⟨⟨regs, -, shared⟩, rd, wr⟩
  have la : (bytes a).length = 1024*n.val := by rw [(flat a).length]; omega
  have lb : (bytes b).length = 1024*n.val := by rw [(flat b).length]; omega
  have lc : (bytes c).length = 1024 := (cells c).length
  have reads : refs d.args s.vg.gpr = [src s n.val .x1, src s n.val .x2] := by simp [args, refs, la, lb, src]
  have writes : refMuts d.args s.vg.gpr = [out s] := by simp [args, refMuts, lc, out]
  rw [args] at regs
  simp only [List.forall_mem_cons, Arg.At] at regs
  obtain ⟨-, ⟨ma, -⟩, ⟨mb, -⟩, -⟩ := regs
  rw [reads] at rd shared
  rw [writes] at wr
  have sep := fun r hr => shared r hr (out s) (by rw [Operands.owned, writes]; exact .tail _ (.head _))
  have ax : ∀ k < 256*n.val, input s .x1 k = word a k := coeffs ma (flat a)
  have bx : ∀ k < 256*n.val, input s .x2 k = word b k := coeffs mb (flat b)
  obtain ⟨t, u, run, p⟩ := correct s ⟨rd, wr, sep _ (.head _), sep _ (.tail _ (.head _)),
    fun k hk => (ax k hk).symm ▸ ha k hk, fun k hk => (bx k hk).symm ▸ hb k hk⟩
  refine ⟨t, u, run, .of p.frame (by simp [clobbers]) (by simp [vectors]) (by decide) fun x hx => ?_, fun r hr i hi => ?_⟩
  · exact p.mem x (hx _ (by rw [Operands.owned, writes]; exact .tail _ (.head _)))
  change bytes r = contents _ (refMuts d.args s.vg.gpr) at hr
  rw [writes, contents, List.flatMap_singleton] at hr
  have res := p.result i hi
  unfold ResultAt at res ⊢
  have view : coeff u.vg.mem (s.vg.gpr .x0) i = (r.val[i]!).val := coeffs hr.symm (cells r) i hi
  rw [view, accSum_congr hi ax bx] at res
  exact res

theorem mldsa_pointwise_acc_l4_spec (c : Coeffs) (a b : Rows 4#usize)
    (ha : Bounded 4 8380416 (word a)) (hb : Bounded 4 75423752 (word b)) :
    low.aarch64.mldsa_pointwise_acc_l4.mldsa_pointwise_acc_l4 c a b ⦃ r => ∀ i < 256,
      ResultAt 4 (word a) (word b) (fun i => (r.val[i]!).val) i ⦄ :=
  result rfl rfl rfl (aapcs64_call.mldsa (.l4 c a b)) l4_sail.1 ha hb

theorem mldsa_pointwise_acc_l5_spec (c : Coeffs) (a b : Rows 5#usize)
    (ha : Bounded 5 8380416 (word a)) (hb : Bounded 5 75423752 (word b)) :
    low.aarch64.mldsa_pointwise_acc_l5.mldsa_pointwise_acc_l5 c a b ⦃ r => ∀ i < 256,
      ResultAt 5 (word a) (word b) (fun i => (r.val[i]!).val) i ⦄ :=
  result rfl rfl rfl (aapcs64_call.mldsa (.l5 c a b)) l5_sail.1 ha hb

theorem mldsa_pointwise_acc_l7_spec (c : Coeffs) (a b : Rows 7#usize)
    (ha : Bounded 7 8380416 (word a)) (hb : Bounded 7 75423752 (word b)) :
    low.aarch64.mldsa_pointwise_acc_l7.mldsa_pointwise_acc_l7 c a b ⦃ r => ∀ i < 256,
      ResultAt 7 (word a) (word b) (fun i => (r.val[i]!).val) i ⦄ :=
  result rfl rfl rfl (aapcs64_call.mldsa (.l7 c a b)) l7_sail.1 ha hb

end rind.aarch64.acc
