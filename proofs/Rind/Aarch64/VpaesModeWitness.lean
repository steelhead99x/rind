module
public import Rind.Aarch64.VpaesModes
@[expose] public section

/-! A concrete call for every representable Rust slice, every IV
and every expanded schedule. This witnesses the in-place contract
independently of the proof that all such calls run. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

private def modeImage (a : Algorithm) (m : Mode) (ks : List Quad32) (iv : Quad32) (data : Nat → Quad32) : Mem :=
  fun x =>
    if x.toNat < 2048 then scheduleImage (nr a-1) (expanded m.inverse a ks) x
    else if x.toNat < 4096 then byte iv (x.toNat-2048)
    else byte (data ((x.toNat-4096)/16)) ((x.toNat-4096)%16)

private def modeJob (a : Algorithm) (m : Mode) (ks : List Quad32) (iv : Quad32) (data : Nat → Quad32)
    (n : Nat) : Job where
  mode := m
  alg := a
  ks := ks
  n := n
  data := 4096
  key := 0
  iv := 2048
  table := 1024
  sp := 4096 - BitVec.ofNat 64 m.depth
  start := ⟨{
    gpr := fun r => match r with
      | .x0 | .x1 => 4096
      | .x2 => BitVec.ofNat 64 (m.scale * n)
      | .x4 => 2048
      | .x5 => if m = .enc then 1 else 0
      | _ => 0
    sp := 4096
    mem := modeImage a m ks iv data
    syms := fun _ => 1024
    rd := [⟨0,244⟩,⟨1024,752⟩]
    wr := [⟨4096,16*n⟩,⟨2048,16⟩,⟨4016,80⟩]},0⟩

private theorem image_same (a : Algorithm) (m : Mode) (ks : List Quad32) (iv : Quad32) (data : Nat → Quad32)
    (x : Addr) (n : Nat) (hx : x.toNat+n ≤ 2048) :
    (modeImage a m ks iv data).read x n = (scheduleImage (nr a-1) (expanded m.inverse a ks)).read x n := by
  apply Mem.read_congr
  intro i hi
  unfold modeImage; rw [ite_eq_left (by bv_omega)]

private theorem valid_image (a : Algorithm) (m : Mode) (ks : List Quad32) (iv : Quad32) (data : Nat → Quad32)
    (n : Nat) (hb : 16*n < 2^63) : Valid (modeJob a m ks iv data n) := by
  refine ⟨by change 16*n < _; omega,?_,?_,?_,by simp only [modeJob]; decide,?_,?_,?_,?_,?_⟩
  · exact ⟨⟨4096,16*n⟩,List.mem_cons_self,by simp [Region.Contains,modeJob]⟩
  · intro x hx hy; simp only [modeJob] at hx hy; bv_omega
  · intro x hx hy; simp only [modeJob] at hx hy; bv_omega
  · exact ⟨⟨1024,752⟩,by simp [modeJob],by simp only [modeJob]; decide⟩
  · intro i hi
    exact (image_same a m ks iv data (rowAddr 1024 i) 16 (by unfold rowAddr; bv_omega)).trans
      (image_constants _ _ _ hi)
  · exact ⟨⟨0,244⟩,by simp [modeJob],by simp only [modeJob]; decide⟩
  · exact (image_same a m ks iv data 240 4 (by decide)).trans (image_rounds _ _)
  · intro i hi
    change i ≤ nr a at hi
    have := nr_bounds a
    exact (image_same a m ks iv data (rowAddr 0 i) 16 (by unfold rowAddr; bv_omega)).trans
      (image_schedule _ _ _ (by omega))

theorem mode_witness (a : Algorithm) (m : Mode) (ks : List Quad32) (iv : Quad32) (data : Nat → Quad32)
    (n : Nat) (pos : 0 < n) (hb : 16*n < 2^63) :
    ∃ j, ModePre j ∧ j.alg = a ∧ j.mode = m ∧ j.ks = ks ∧ j.n = n ∧ j.iv0 = iv ∧
      (∀ i < n, j.block i = data i) ∧ j.start.vg.syms consts = 1024 := by
  have stack (x : Addr) (h : (x-(4096-BitVec.ofNat 64 m.depth)).toNat < m.depth) :
      (x-4016).toNat < 80 := by
    cases m <;> simp only [Mode.depth, reduceCtorEq, ↓reduceIte] at h <;> bv_omega
  refine ⟨modeJob a m ks iv data n,
    ⟨valid_image a m ks iv data n hb,pos,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,by simp only [modeJob]; decide,?_,?_,?_,
      ?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl,?_,?_,rfl⟩
  · intro _; cases m <;> rfl
  · exact ⟨⟨4016,80⟩,by simp [modeJob],by simp only [modeJob]; cases m <;> decide⟩
  · exact ⟨⟨2048,16⟩,by simp [modeJob],by simp only [modeJob]; decide⟩
  · intro _; exact ⟨⟨2048,16⟩,by simp [modeJob],by simp only [modeJob]; decide⟩
  · intro x hx hy; simp only [modeJob] at hx hy; bv_omega
  · intro _ x hx hy; simp only [modeJob] at hx hy; bv_omega
  · intro _ x hx hy; simp only [modeJob] at hx hy; bv_omega
  all_goals try (intro x hx hy; have := stack x hy; simp only [modeJob] at hx; bv_omega)
  · change (modeImage a m ks iv data).read 2048 16 = _
    apply Mem.read_eq_of_bytes
    intro i hi
    have eq : ((2048 : Addr) + BitVec.ofNat 64 i).toNat = 2048+i := by bv_omega
    simp only [modeImage,eq,show ¬2048+i < 2048 by omega,show 2048+i < 4096 by omega,↓reduceIte,
      show 2048+i-2048 = i by omega,byte]
  · intro i hi
    change (modeImage a m ks iv data).read (rowAddr 4096 i) 16 = _
    apply Mem.read_eq_of_bytes
    intro k hk
    have eq : (rowAddr 4096 i + BitVec.ofNat 64 k).toNat = 4096+16*i+k := by unfold rowAddr; bv_omega
    simp only [modeImage,eq,show ¬4096+16*i+k < 2048 by omega,show ¬4096+16*i+k < 4096 by omega,↓reduceIte,
      show (4096+16*i+k-4096)/16 = i by omega,show (4096+16*i+k-4096)%16 = k by omega,byte]

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.mode_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.mode_witness
