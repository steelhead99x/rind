module
public import Rind.X86_64.AesGcmAvx512Rest
public import Rind.X86_64.AesGcmAvx512Cipher
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.x86_64.gcm_init_avx512
open Rind.X86_64.AesGcmAvx512
open rind.vale rind.simd
open rind.x86_64.aesgcmavx2asm (roundAddr foldLane foldLane_xor)

/-!
# The AVX-512 kernels' interleaved bulk step

Each pass of either AVX-512 kernel's main loop runs nine AES rounds on four
counter vectors while it hashes four earlier vectors: the encrypting
kernel's last ciphertext, the decrypting kernel's input. The two
computations write disjoint registers and read none of each other's, so
`zrun_split` runs each alone: the rounds are `keyRegs`' rounds of the counter
vectors, and the hashing is `ghashLastCiphertext4x`'s, which reduces each
lane's sixteen products (`ghash_lanes`) and folds the lanes.
-/

namespace rind.x86_64.aesgcmavx512asm

abbrev ZV := Rind.X86_64.ZVOp

/-- Runs vector instructions of all thirty-two registers. -/
def zrun : List ZV → G → G
  | [], g => g
  | op :: ops, g => zrun ops (op.exec g)

theorem execBlock_zv (ops : List ZV) (s : S) :
    execBlock I (ops.map .zv) s = some ({ s with vg := zrun ops s.vg }, []) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons, execBlock]
    change (execBlock I (ops.map .zv) { s with vg := op.exec s.vg }).map _ = _
    rw [ih]
    rfl

/-- The register a vector instruction writes. -/
def zdst : ZV → VReg
  | .bin _ d _ _ => d
  | .vpclmulqdq d _ _ _ => d
  | .vpternlogd d _ _ _ => d
  | .vpshufd d _ _ => d

/-- The registers it reads. -/
def zsrcs : ZV → List VReg
  | .bin _ _ a b => [a, b]
  | .vpclmulqdq _ a b _ => [a, b]
  | .vpternlogd d a b _ => [d, a, b]
  | .vpshufd _ a _ => [a]

theorem zexec_ne (op : ZV) (g : G) {r : VReg} (h : r ≠ zdst op) (i : Nat) : (op.exec g).vz r i = g.vz r i := by
  cases op <;> exact vz_set_ne _ h _ _ _ _ _

theorem zexec_dst (op : ZV) (g g' : G) (h : ∀ r ∈ zsrcs op, ∀ i < 4, g.vz r i = g'.vz r i) (i : Nat)
    (hi : i < 4) : (op.exec g).vz (zdst op) i = (op.exec g').vz (zdst op) i := by
  cases op with
  | bin o d a b =>
    have ea := h a (by simp [zsrcs]) i hi
    have eb := h b (by simp [zsrcs]) i hi
    simp only [Rind.X86_64.ZVOp.exec, zdst]
    rw [vz_set _ _ _ _ _ _ _ hi, vz_set _ _ _ _ _ _ _ hi]
    interval_cases i <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ, ea, eb]
  | vpclmulqdq d a b n =>
    have ea := h a (by simp [zsrcs]) i hi
    have eb := h b (by simp [zsrcs]) i hi
    simp only [Rind.X86_64.ZVOp.exec, zdst]
    rw [vz_set _ _ _ _ _ _ _ hi, vz_set _ _ _ _ _ _ _ hi]
    interval_cases i <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ, ea, eb]
  | vpternlogd d a b n =>
    have ed := h d (by simp [zsrcs]) i hi
    have ea := h a (by simp [zsrcs]) i hi
    have eb := h b (by simp [zsrcs]) i hi
    simp only [Rind.X86_64.ZVOp.exec, zdst]
    rw [vz_set _ _ _ _ _ _ _ hi, vz_set _ _ _ _ _ _ _ hi]
    interval_cases i <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ, ed, ea, eb]
  | vpshufd d a o =>
    have ea := h a (by simp [zsrcs]) i hi
    simp only [Rind.X86_64.ZVOp.exec, zdst]
    rw [vz_set _ _ _ _ _ _ _ hi, vz_set _ _ _ _ _ _ _ hi]
    interval_cases i <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ, ea]

theorem zrun_frame : ∀ (ops : List ZV) (g : G), (zrun ops g).gpr = g.gpr ∧ (zrun ops g).mem = g.mem ∧
    (zrun ops g).rd = g.rd ∧ (zrun ops g).wr = g.wr ∧ (zrun ops g).mxcsr = g.mxcsr
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | op :: ops, g => by
    obtain ⟨a, b, c, d, e⟩ := zrun_frame ops (op.exec g)
    exact ⟨a.trans (zvexec_gpr (g := g) op), b.trans (zvexec_mem (g := g) op), c.trans (zvexec_rd (g := g) op), d.trans (zvexec_wr (g := g) op),
      e.trans (zvexec_mxcsr (g := g) op)⟩

/-- An instruction of one of two interleaved computations: it writes a
register of `A` and reads none of `B`'s, or the other way round. -/
def splits (A B : List VReg) (op : ZV) : Bool :=
  if zdst op ∈ A then (zsrcs op).all (· ∉ B) else zdst op ∈ B && (zsrcs op).all (· ∉ A)

/-- Running two interleaved computations runs each on its own registers. -/
theorem zrun_split (A B : List VReg) : ∀ (ops : List ZV), ops.all (splits A B) = true →
    ∀ (h a b : G), (∀ r ∉ B, ∀ i < 4, h.vz r i = a.vz r i) → (∀ r ∉ A, ∀ i < 4, h.vz r i = b.vz r i) →
      (∀ r ∉ B, ∀ i < 4, (zrun ops h).vz r i = (zrun (ops.filter (zdst · ∈ A)) a).vz r i) ∧
      (∀ r ∉ A, ∀ i < 4, (zrun ops h).vz r i = (zrun (ops.filter (zdst · ∉ A)) b).vz r i)
  | [], _, _, _, _, ha, hb => ⟨ha, hb⟩
  | op :: ops, hs, h, a, b, ha, hb => by
    simp only [List.all_cons, Bool.and_eq_true] at hs
    obtain ⟨hop, hs⟩ := hs
    simp only [splits] at hop
    by_cases hA : zdst op ∈ A
    · simp only [hA, ite_true, List.all_eq_true, decide_eq_true_eq] at hop
      have e₁ : (op :: ops).filter (zdst · ∈ A) = op :: ops.filter (zdst · ∈ A) := by
        simp [hA]
      have e₂ : (op :: ops).filter (zdst · ∉ A) = ops.filter (zdst · ∉ A) := by
        simp [hA]
      rw [e₁, e₂]
      refine zrun_split A B ops hs (op.exec h) (op.exec a) b (fun r hr i hi => ?_) (fun r hr i hi => ?_)
      · by_cases e : r = zdst op
        · subst e
          exact zexec_dst op h a (fun r' hr' i' hi' => ha r' (hop r' hr') i' hi') i hi
        · rw [zexec_ne _ _ e, zexec_ne _ _ e]; exact ha r hr i hi
      · have e : r ≠ zdst op := fun e => hr (e ▸ hA)
        rw [zexec_ne _ _ e]; exact hb r hr i hi
    · simp only [hA, ite_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hop
      obtain ⟨hB, hop⟩ := hop
      have e₁ : (op :: ops).filter (zdst · ∈ A) = ops.filter (zdst · ∈ A) := by
        simp [hA]
      have e₂ : (op :: ops).filter (zdst · ∉ A) = op :: ops.filter (zdst · ∉ A) := by
        simp [hA]
      rw [e₁, e₂]
      refine zrun_split A B ops hs (op.exec h) a (op.exec b) (fun r hr i hi => ?_) (fun r hr i hi => ?_)
      · have e : r ≠ zdst op := fun e => hr (e ▸ hB)
        rw [zexec_ne _ _ e]; exact ha r hr i hi
      · by_cases e : r = zdst op
        · subst e
          exact zexec_dst op h b (fun r' hr' i' hi' => hb r' (by simpa using hop r' hr') i' hi') i hi
        · rw [zexec_ne _ _ e, zexec_ne _ _ e]; exact hb r hr i hi

/-- The vector instruction an instruction is, if it is one. -/
def zvOf : Ins → Option ZV
  | .zv op => some op
  | _ => none

/-- The sixteen-block GHASH's products and reduction, before the lanes' fold. -/
def ghashOps : List ZV := (EncUpdate.ghashLastCiphertext4x.take 35).filterMap zvOf

/-- The lanes' fold. -/
def foldLanes : List Ins := EncUpdate.ghashLastCiphertext4x.drop 35

/-- The main loop's interleaved GHASH and middle AES rounds. -/
def bulkOps : List ZV := ((EncUpdate.aes128.drop 4).take 71).filterMap zvOf

theorem ghash_last_eq : EncUpdate.ghashLastCiphertext4x = ghashOps.map .zv ++ foldLanes := by decide

theorem aes128_eq : EncUpdate.aes128 =
    EncUpdate.aes128.take 4 ++ bulkOps.map .zv ++ foldLanes ++ EncUpdate.vaesencLoopFirst4Vecs_1 := by decide

theorem dec_aes128 : DecUpdate.aes128 = EncUpdate.aes128 := by decide

/-- The registers the interleaved AES rounds write. -/
def aesRegs : List VReg := [.lo .xmm0, .lo .xmm1, .lo .xmm2, .lo .xmm3]

/-- The registers the interleaved GHASH writes. -/
def ghashRegs : List VReg :=
  [.lo .xmm4, .lo .xmm5, .lo .xmm6, .lo .xmm7, .lo .xmm10, .hi .xmm24, .hi .xmm25, .hi .xmm26]

/-- The round keys the interleaved rounds read, in order. -/
def keyRegs : List VReg :=
  [.lo .xmm15, .hi .xmm16, .hi .xmm17, .hi .xmm18, .hi .xmm19, .hi .xmm20, .hi .xmm21, .hi .xmm22, .hi .xmm23]

/-- One AES round of the four counter vectors under the key in `k`. -/
def roundOps (k : VReg) : List ZV := counterRegs.map fun r => .bin .vaesenc (.lo r) (.lo r) k

theorem bulk_splits : bulkOps.all (splits aesRegs ghashRegs) = true := by decide

theorem bulk_ghash : bulkOps.filter (zdst · ∉ aesRegs) = ghashOps := by decide

theorem bulk_rounds : bulkOps.filter (zdst · ∈ aesRegs) = keyRegs.flatMap roundOps := by decide

theorem ghash_dsts : ∀ op ∈ ghashOps, zdst op ∈ ghashRegs := by decide

theorem zrun_append (a b : List ZV) (g : G) : zrun (a ++ b) g = zrun b (zrun a g) := by
  induction a generalizing g with
  | nil => rfl
  | cons op a ih => exact ih _

theorem zrun_ne : ∀ (ops : List ZV) (g : G) (r : VReg), (∀ op ∈ ops, zdst op ≠ r) → ∀ i,
    (zrun ops g).vz r i = g.vz r i
  | [], _, _, _, _ => rfl
  | op :: ops, g, r, h, i => by
    rw [zrun, zrun_ne ops _ r (fun o ho => h o (List.mem_cons_of_mem _ ho)) i,
      zexec_ne _ _ (fun e => h op (List.mem_cons_self ..) e.symm)]

theorem round_eq (x k : Quad32) : ZBinOp.vaesenc.sse.eval x k = evalRound x k := by
  change XBinOp.eval .aesenc x k = _
  rw [vaes.aesenc_eq, evalRound, rind.x86_64.aesgcmavx2asm.shiftRows_subBytes]

theorem round_ops (k : VReg) (hk : k ∉ aesRegs) (g : G) :
    (∀ r ∉ aesRegs, ∀ i, (zrun (roundOps k) g).vz r i = g.vz r i) ∧
    ∀ j < 4, ∀ i < 4, (zrun (roundOps k) g).vz (.lo counterRegs[j]!) i =
      evalRound (g.vz (.lo counterRegs[j]!) i) (g.vz k i) := by
  simp only [aesRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  obtain ⟨h0, h1, h2, h3⟩ := hk
  refine ⟨fun r hr i => zrun_ne _ _ _ (fun op hop e => hr (by
    simp only [roundOps, counterRegs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl <;> simp [zdst, aesRegs] at e ⊢ <;> simp [← e])) i, ?_⟩
  intro j hj i hi
  interval_cases j <;> interval_cases i <;>
    simp (disch := reg_ne) only [roundOps, counterRegs, List.map_cons, List.map_nil, zrun,
      Rind.X86_64.ZVOp.exec, vz_set0, vz_set1, vz_set2, vz_set3, vz_set_ne, round_eq,
      List.getElem!_cons_zero, List.getElem!_cons_succ]

theorem rounds_run (g : G) : ∀ (ks : List VReg), (∀ k ∈ ks, k ∉ aesRegs) →
    (∀ r ∉ aesRegs, ∀ i, (zrun (ks.flatMap roundOps) g).vz r i = g.vz r i) ∧
    ∀ j < 4, ∀ i < 4, (zrun (ks.flatMap roundOps) g).vz (.lo counterRegs[j]!) i =
      ks.foldl (fun x k => evalRound x (g.vz k i)) (g.vz (.lo counterRegs[j]!) i)
  | [], _ => ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | k :: ks, hks => by
    obtain ⟨f₁, l₁⟩ := round_ops k (hks k (List.mem_cons_self ..)) g
    obtain ⟨f₂, l₂⟩ := rounds_run (zrun (roundOps k) g) ks (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk'))
    rw [List.flatMap_cons, zrun_append]
    refine ⟨fun r hr i => (f₂ r hr i).trans (f₁ r hr i), fun j hj i hi => ?_⟩
    rw [l₂ j hj i hi, l₁ j hj i hi, List.foldl_cons]
    apply List.foldl_ext
    intro x k' hk'
    rw [f₁ k' (hks k' (List.mem_cons_of_mem _ hk')) i]

abbrev r7 : VReg := .lo .xmm7

/-- The low products of four blocks `x` with their powers `p`, as the kernels sum them. -/
def lo4 (x0 x1 x2 x3 p0 p1 p2 p3 : Quad32) : Quad32 :=
  rind.simd.clmul (lo x0) (lo p0) ^^^ rind.simd.clmul (lo x1) (lo p1) ^^^ rind.simd.clmul (lo x2) (lo p2) ^^^
    rind.simd.clmul (lo x3) (lo p3)

/-- The middle products. -/
def mi4 (x0 x1 x2 x3 p0 p1 p2 p3 : Quad32) : Quad32 :=
  rind.simd.clmul (hi x0) (lo p0) ^^^ rind.simd.clmul (hi x1) (lo p1) ^^^ rind.simd.clmul (hi x2) (lo p2) ^^^
    rind.simd.clmul (hi x3) (lo p3) ^^^ rind.simd.clmul (lo x0) (hi p0) ^^^ rind.simd.clmul (lo x1) (hi p1) ^^^
    rind.simd.clmul (lo x2) (hi p2) ^^^ rind.simd.clmul (lo x3) (hi p3)

/-- The high products. -/
def hi4 (x0 x1 x2 x3 p0 p1 p2 p3 : Quad32) : Quad32 :=
  rind.simd.clmul (hi x0) (hi p0) ^^^ rind.simd.clmul (hi x1) (hi p1) ^^^ rind.simd.clmul (hi x2) (hi p2) ^^^
    rind.simd.clmul (hi x3) (hi p3)

theorem fold4 (x0 x1 x2 x3 p0 p1 p2 p3 : Quad32) :
    foldLane (lo4 x0 x1 x2 x3 p0 p1 p2 p3) (mi4 x0 x1 x2 x3 p0 p1 p2 p3) (hi4 x0 x1 x2 x3 p0 p1 p2 p3) =
      mulModel x0 p0 ^^^ mulModel x1 p1 ^^^ mulModel x2 p2 ^^^ mulModel x3 p3 := by
  have mul (a b : Quad32) : foldLane (rind.simd.clmul (lo a) (lo b))
      (rind.simd.clmul (hi a) (lo b) ^^^ rind.simd.clmul (lo a) (hi b))
      (rind.simd.clmul (hi a) (hi b)) = mulModel a b := lane_mul a b
  have el : lo4 x0 x1 x2 x3 p0 p1 p2 p3 = rind.simd.clmul (lo x0) (lo p0) ^^^ (rind.simd.clmul (lo x1) (lo p1) ^^^
      (rind.simd.clmul (lo x2) (lo p2) ^^^ rind.simd.clmul (lo x3) (lo p3))) := by simp only [lo4]; ac_rfl
  have em : mi4 x0 x1 x2 x3 p0 p1 p2 p3 =
      (rind.simd.clmul (hi x0) (lo p0) ^^^ rind.simd.clmul (lo x0) (hi p0)) ^^^
      ((rind.simd.clmul (hi x1) (lo p1) ^^^ rind.simd.clmul (lo x1) (hi p1)) ^^^
      ((rind.simd.clmul (hi x2) (lo p2) ^^^ rind.simd.clmul (lo x2) (hi p2)) ^^^
      (rind.simd.clmul (hi x3) (lo p3) ^^^ rind.simd.clmul (lo x3) (hi p3)))) := by simp only [mi4]; ac_rfl
  have eh : hi4 x0 x1 x2 x3 p0 p1 p2 p3 = rind.simd.clmul (hi x0) (hi p0) ^^^ (rind.simd.clmul (hi x1) (hi p1) ^^^
      (rind.simd.clmul (hi x2) (hi p2) ^^^ rind.simd.clmul (hi x3) (hi p3))) := by simp only [hi4]; ac_rfl
  rw [el, em, eh, foldLane_xor, foldLane_xor, foldLane_xor, mul, mul, mul, mul]
  ac_rfl

theorem shuffle_mask (x : Quad32) : ZBinOp.vpshufb.sse.eval x counterMask = reverseBytesQuad32 x :=
  vaes.pshufb_bswap x

set_option maxHeartbeats 1600000 in
/-- The sixteen-block GHASH's products and reduction leave lane `i` of
`xmm10` the reduced sum of its four blocks' products with their powers. -/
theorem ghash_lanes (g : G) (hm : ∀ i < 4, g.vz r8 i = counterMask) (hp : ∀ i < 4, g.vz r31 i = gfv)
    (i : Nat) (hi : i < 4) :
    (zrun ghashOps g).vz r10 i = foldLane
      (lo4 (reverseBytesQuad32 (g.vz r4 i) ^^^ g.vz r10 i) (reverseBytesQuad32 (g.vz r5 i))
        (reverseBytesQuad32 (g.vz r6 i)) (reverseBytesQuad32 (g.vz r7 i)) (g.vz (.hi .xmm27) i)
        (g.vz (.hi .xmm28) i) (g.vz (.hi .xmm29) i) (g.vz r30 i))
      (mi4 (reverseBytesQuad32 (g.vz r4 i) ^^^ g.vz r10 i) (reverseBytesQuad32 (g.vz r5 i))
        (reverseBytesQuad32 (g.vz r6 i)) (reverseBytesQuad32 (g.vz r7 i)) (g.vz (.hi .xmm27) i)
        (g.vz (.hi .xmm28) i) (g.vz (.hi .xmm29) i) (g.vz r30 i))
      (hi4 (reverseBytesQuad32 (g.vz r4 i) ^^^ g.vz r10 i) (reverseBytesQuad32 (g.vz r5 i))
        (reverseBytesQuad32 (g.vz r6 i)) (reverseBytesQuad32 (g.vz r7 i)) (g.vz (.hi .xmm27) i)
        (g.vz (.hi .xmm28) i) (g.vz (.hi .xmm29) i) (g.vz r30 i)) := by
  have reducePoly (x : Quad32) : pclmul gfv x 1 = rind.simd.clmul c64 (lo x) := by
    rw [pclmul_01, hi_gfv]
  interval_cases i <;>
    simp (disch := reg_ne) only [ghashOps, EncUpdate.ghashLastCiphertext4x, List.take_succ_cons, List.take_zero,
      List.filterMap_cons, List.filterMap_nil, zvOf, zrun, Rind.X86_64.ZVOp.exec, vz_set0, vz_set1, vz_set2,
      vz_set3, vz_set_ne, pclmul_00, pclmul_01, pclmul_10, pclmul_11, zbin_pxord, eval_pxor, ternlog_96, shuf_4e,
      hm 0 (by decide), hm 1 (by decide), hm 2 (by decide), hm 3 (by decide), hp 0 (by decide),
      hp 1 (by decide), hp 2 (by decide), hp 3 (by decide), shuffle_mask, reducePoly] <;>
    simp only [foldLane, lo4, mi4, hi4]

/-- The lanes' fold XORs the four lanes of `xmm10` into its first and clears the rest. -/
theorem fold_lanes_run (s : S) : ∃ out, execBlock I foldLanes s = some (out, []) ∧ Keeps s out ∧ out.k = s.k ∧
    out.vg.mem = s.vg.mem ∧ (∀ r ∉ [r4, r5, r6, r10], ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
    out.vg.vz r10 0 = s.vg.vz r10 0 ^^^ s.vg.vz r10 1 ^^^ s.vg.vz r10 2 ^^^ s.vg.vz r10 3 ∧
    ∀ i, 1 ≤ i → i < 4 → out.vg.vz r10 i = 0 := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [foldLanes, EncUpdate.ghashLastCiphertext4x, v, List.drop_succ_cons, List.drop_zero]
    rfl
  · refine ⟨by zkeeps, rfl, by simp only [vexec_mem, zexec_mem], ?_, ?_, ?_⟩
    · intro r hr i
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h4, h5, h6, h10⟩ := hr
      cases r with
      | hi x => rfl
      | lo x =>
        have h4' : x ≠ .xmm4 := fun e => h4 (by rw [e])
        have h5' : x ≠ .xmm5 := fun e => h5 (by rw [e])
        have h6' : x ≠ .xmm6 := fun e => h6 (by rw [e])
        have h10' : x ≠ .xmm10 := fun e => h10 (by rw [e])
        zlanes
    · zlanes [r10, zlane_0, show (1#8).toNat % 4 = 1 by decide, show (2#8).toNat % 4 = 2 by decide,
        show (3#8).toNat % 4 = 3 by decide]
      ac_rfl
    · intro i h1 h4
      interval_cases i <;> simp [State.vz, State.zlane, State.lane, VOp.exec, State.setV]

/-- Lane `i`'s four GHASH products: the four vectors' blocks, byte-reversed,
the accumulator XORed into the first, times their powers. -/
def ghashLane (g : G) (i : Nat) : Quad32 :=
  mulModel (reverseBytesQuad32 (g.vz r4 i) ^^^ g.vz r10 i) (g.vz (.hi .xmm27) i) ^^^
    mulModel (reverseBytesQuad32 (g.vz r5 i)) (g.vz (.hi .xmm28) i) ^^^
    mulModel (reverseBytesQuad32 (g.vz r6 i)) (g.vz (.hi .xmm29) i) ^^^
    mulModel (reverseBytesQuad32 (g.vz r7 i)) (g.vz r30 i)

/-- The sum of the four lanes' products. -/
def ghashSum (g : G) : Quad32 := ghashLane g 0 ^^^ ghashLane g 1 ^^^ ghashLane g 2 ^^^ ghashLane g 3

theorem ghash_ops (g : G) (hm : ∀ i < 4, g.vz r8 i = counterMask) (hp : ∀ i < 4, g.vz r31 i = gfv)
    (i : Nat) (hi : i < 4) : (zrun ghashOps g).vz r10 i = ghashLane g i := by
  rw [ghash_lanes g hm hp i hi, fold4]
  rfl

theorem zrun_keeps (ops : List ZV) (s : S) : Keeps s { s with vg := zrun ops s.vg } :=
  let ⟨g, _, rd, wr, mx⟩ := zrun_frame ops s.vg
  ⟨rfl, g, rd, wr, mx⟩

theorem fold_not_mem (r : VReg) (hr : r ∉ ghashRegs) : r ∉ [r4, r5, r6, r10] := by
  intro h
  apply hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- The encrypting kernel's last sixteen blocks' GHASH. -/
theorem ghash_last (s : S) (hm : ∀ i < 4, s.vg.vz r8 i = counterMask) (hp : ∀ i < 4, s.vg.vz r31 i = gfv) :
    ∃ out, execBlock I EncUpdate.ghashLastCiphertext4x s = some (out, []) ∧ Keeps s out ∧ out.k = s.k ∧
      out.vg.mem = s.vg.mem ∧ (∀ r ∉ ghashRegs, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      out.vg.vz r10 0 = ghashSum s.vg ∧ ∀ i, 1 ≤ i → i < 4 → out.vg.vz r10 i = 0 := by
  obtain ⟨out, ho, ko, kko, mo, fo, o0, o1⟩ := fold_lanes_run { s with vg := zrun ghashOps s.vg }
  refine ⟨out, by rw [ghash_last_eq]; exact execBlock_app (execBlock_zv ghashOps s) ho,
    (zrun_keeps ghashOps s).trans ko, kko, mo.trans (zrun_frame ghashOps s.vg).2.1, fun r hr i => ?_, ?_, o1⟩
  · rw [fo r (fold_not_mem r fun h => hr h) i]
    exact zrun_ne _ _ _ (fun op hop (e : zdst op = r) => hr (e ▸ ghash_dsts op hop)) i
  · simp only at o0
    rw [o0, ghash_ops _ hm hp 0 (by decide), ghash_ops _ hm hp 1 (by decide), ghash_ops _ hm hp 2 (by decide),
      ghash_ops _ hm hp 3 (by decide)]
    rfl

/-- The interleaved part of a pass of the main loop. -/
def interleaved : List Ins := EncUpdate.aes128.take 4 ++ bulkOps.map .zv ++ foldLanes

theorem bulk_dsts : ∀ op ∈ bulkOps, zdst op ∈ aesRegs ++ ghashRegs := by decide

theorem prefetch_run (s : S) : ∃ tr, execBlock I (EncUpdate.aes128.take 4) s = some (s, tr) := by
  refine ⟨?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.aes128, List.take_succ_cons, List.take_zero]
    rfl

/-- The interleaved part of a pass runs the nine round keys' rounds on the
four counter vectors and the sixteen-block GHASH of the four vectors after
them. -/
theorem interleaved_run (s : S) (hm : ∀ i < 4, s.vg.vz r8 i = counterMask) (hp : ∀ i < 4, s.vg.vz r31 i = gfv) :
    ∃ out tr, execBlock I interleaved s = some (out, tr) ∧ Keeps s out ∧ out.k = s.k ∧ out.vg.mem = s.vg.mem ∧
      (∀ r ∉ aesRegs ++ ghashRegs, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      (∀ j < 4, ∀ i < 4, out.vg.vz (.lo counterRegs[j]!) i =
        keyRegs.foldl (fun x k => evalRound x (s.vg.vz k i)) (s.vg.vz (.lo counterRegs[j]!) i)) ∧
      out.vg.vz r10 0 = ghashSum s.vg ∧ ∀ i, 1 ≤ i → i < 4 → out.vg.vz r10 i = 0 := by
  obtain ⟨tp, hp'⟩ := prefetch_run s
  obtain ⟨out, ho, ko, kko, mo, fo, o0, o1⟩ := fold_lanes_run { s with vg := zrun bulkOps s.vg }
  obtain ⟨hA, hB⟩ := zrun_split aesRegs ghashRegs bulkOps bulk_splits s.vg s.vg s.vg
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  rw [bulk_rounds] at hA
  rw [bulk_ghash] at hB
  obtain ⟨-, rl⟩ := rounds_run s.vg keyRegs (by decide)
  refine ⟨out, _, execBlock_app (execBlock_app hp' (execBlock_zv bulkOps s)) ho,
    (zrun_keeps bulkOps s).trans ko, kko, mo.trans (zrun_frame bulkOps s.vg).2.1, fun r hr i => ?_,
    fun j hj i hi => ?_, ?_, o1⟩
  · rw [fo r (fold_not_mem r fun h => hr (List.mem_append_right _ h)) i]
    exact zrun_ne _ _ _ (fun op hop (e : zdst op = r) => hr (e ▸ bulk_dsts op hop)) i
  · have hj' : (.lo counterRegs[j]! : VReg) ∉ [r4, r5, r6, r10] := by interval_cases j <;> decide
    have hg : (.lo counterRegs[j]! : VReg) ∉ ghashRegs := by interval_cases j <;> decide
    rw [fo _ hj' i, hA _ hg i hi, rl j hj i hi]
  · simp only at o0
    rw [o0, hB r10 (by decide) 0 (by decide), hB r10 (by decide) 1 (by decide), hB r10 (by decide) 2 (by decide),
      hB r10 (by decide) 3 (by decide), ghash_ops _ hm hp 0 (by decide), ghash_ops _ hm hp 1 (by decide),
      ghash_ops _ hm hp 2 (by decide), ghash_ops _ hm hp 3 (by decide)]
    rfl

end rind.x86_64.aesgcmavx512asm
