module
public import Rind.Armv7.Poly1305Key
public import Rind.Armv7.Poly1305Stream
@[expose] public section

open Aeneas Aeneas.Std Result
namespace rind.armv7.poly1305
open low.arm.poly1305_arm

/-- The state after this message prefix. The live part of the buffer is
the suffix starting at the next pair boundary. -/
structure StateFor (key msg : List U8) (s : Poly1305Neon) : Prop where
  keyLane : ∀ i, (lane s.r i).Bounded 26 ∧ (lane s.r i).value = multiplier key
  table : powers s.precomp (multiplier key)
  pad : s.key.val = key.drop 16
  bound : ∀ i, (lane s.h i).Bounded 28
  lanes : represents (multiplier key) (msg.map U8.bv) (bufferedPairs msg.length)
    (lane s.h 0).value (lane s.h 1).value
  used : s.buf_used.val = msg.length - 32*bufferedPairs msg.length
  buf : s.buf.val.take s.buf_used.val = msg.drop (32*bufferedPairs msg.length)
  empty : msg = [] → s.h = ZERO

theorem zero_lane (i : Fin 2) : lane ZERO i = ⟨0,0,0,0,0⟩ := by
  fin_cases i <;> simp [lane, ZERO, Std.Array.repeat_val]

theorem new_state (key : Std.Array U8 32#usize) (hn : low.arm.cpu.HaveNeon) :
    Poly1305Neon.new key hn ⦃ st => StateFor key.val [] st ⦄ := by
  step with new_spec key hn as ⟨st,hr,hp,pad,acc,used⟩
  refine ⟨hr,hp,pad,?_,?_,by simpa [bufferedPairs] using used,by simp [used,bufferedPairs],fun _ => acc⟩
  · intro i; rw [acc,zero_lane]; simp [Limbs.Bounded]
  · rw [acc,zero_lane,zero_lane]
    exact represents_zero _ _

/-- With no complete pair to consume, the translated loop returns both
borrows unchanged. -/
theorem absorb_short (h : Fe1305x2) (pre : Std.Array Fe1305x2 2#usize) (s : Slice U8)
    (hl : s.val.length ≤ 32) : absorb_blocks h pre s = ok (s,h) := by
  unfold absorb_blocks absorb_blocks_loop
  conv_lhs => unfold loop
  simp only [absorb_blocks_loop.body]
  rw [ite_eq_right (by scalar_tac)]
  simp only [bind_ok]

/-- Multiplying the two accumulated lanes by the precomputed square
completes the outstanding powers before adding the next decoded pair. -/
theorem mul_square (h y : Fe1305x2) (r : Nat) (hh : ∀ i, (lane h i).Bounded 28)
    (hy : ∀ i, (lane y i).Bounded 27 ∧ (lane y i).value ≡ r^2 [MOD spec.poly1305.p]) :
    addmulmod h y ZERO ⦃ out => ∀ i, (lane out i).Bounded 27 ∧
      (lane out i).value ≡ (lane h i).value * r^2 [MOD spec.poly1305.p] ⦄ := by
  step with addmulmod_spec h y ZERO (by
    intro i; simpa [zero_lane,Limbs.plus] using hh i) (fun i => (hy i).1) as ⟨out,ho⟩
  rename_i i
  refine ⟨(ho i).1, ?_⟩
  have eq := (ho i).2
  simp [zero_lane,Limbs.value] at eq
  exact eq.trans ((hy i).2.mul_left _)

theorem square_table (s : Poly1305Neon) (key msg : List U8) (hs : StateFor key msg s)
    (y : Fe1305x2) (hy : y = s.precomp.val[0]'(by have := s.precomp.property; scalar_tac)) :
    ∀ i, (lane y i).Bounded 27 ∧ (lane y i).value ≡ (multiplier key)^2 [MOD spec.poly1305.p] :=
  hy ▸ fun i => ⟨(hs.table i).1, (hs.table i).2.2.1⟩

theorem block_drop (msg : List (BitVec 8)) (p j : Nat) :
    block (msg.drop (32*p)) j = block msg (2*p+j) := by
  simp only [block, List.drop_drop, show 32*p+16*j=16*(2*p+j) by omega]

end rind.armv7.poly1305
