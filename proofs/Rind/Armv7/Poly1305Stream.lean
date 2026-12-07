module
public import Rind.Armv7.Poly1305Asm
@[expose] public section

open Aeneas Aeneas.Std Result

namespace rind.armv7.poly1305
open low.arm.poly1305_arm

/-- Lift one assembly call's pair update over the translated Rust loop.
The invariant counts complete pairs from the start of this slice. -/
theorem absorb_blocks_spec (initial : Fe1305x2) (pre : Std.Array Fe1305x2 2#usize)
    (input : Slice U8) (P : Nat → Fe1305x2 → Prop) (hinit : P 0 initial)
    (hcall : ∀ (i : Nat) (h : Fe1305x2) (s : Slice U8),
      P i h → s.val = input.val.drop (32*i) → 32 < s.val.length →
      blocks h pre s ⦃ used h' =>
        let count := bufferedPairs (min s.val.length (2^20))
        used.val = 32*count ∧ P (i+count) h' ⦄) :
    absorb_blocks initial pre input ⦃ s h =>
      s.val = input.val.drop (32*bufferedPairs input.val.length) ∧
      P (bufferedPairs input.val.length) h ⦄ := by
  unfold absorb_blocks absorb_blocks_loop
  apply loop.spec_decr_nat (fun x : Fe1305x2 × Slice U8 => x.2.val.length)
    (fun x => ∃ i, i ≤ bufferedPairs input.val.length ∧ x.2.val = input.val.drop (32*i) ∧ P i x.1)
  · rintro ⟨h,s⟩ ⟨i, hi, hs, hh⟩
    unfold absorb_blocks_loop.body
    simp only []
    split
    · rename_i more
      have hmore : 32 < s.val.length := by simpa using more
      step with hcall i h s hh hs hmore as ⟨used, h', hu, hh'⟩
      have clen : s.val.length = input.val.length - 32*i := by rw [hs, List.length_drop]
      have hu' : used.val ≤ s.val.length := by dsimp [bufferedPairs] at hu; omega
      have hpos : 0 < used.val := by
        have hp : 32 < min s.val.length (2^20) := lt_min hmore (by decide)
        dsimp [bufferedPairs] at hu
        omega
      step as ⟨rest, hr, hlen⟩
      constructor
      · refine ⟨i+bufferedPairs (min s.val.length (2^20)), ?_, ?_, hh'⟩
        · dsimp [bufferedPairs] at *
          omega
        · rw [hr, hu, hs, List.drop_drop, Nat.mul_add]
      · rw [hr, List.length_drop]
        omega
    · have hshort : s.val.length ≤ 32 := by scalar_tac
      have hi' : i = bufferedPairs input.val.length := by
        rw [hs, List.length_drop] at hshort
        dsimp [bufferedPairs] at *
        omega
      simpa only [WP.spec_ok, WP.uncurry', hi'] using And.intro hs hh
  · exact ⟨0, Nat.zero_le _, by simp, hinit⟩

/-- The streaming loop advances the RFC accumulator over every consumed
pair, including when a single update needs several one-MiB calls. -/
theorem absorb_slice_spec (r : Nat) (msg : List (BitVec 8)) (start : Nat)
    (h : Fe1305x2) (pre : Std.Array Fe1305x2 2#usize) (input : Slice U8)
    (hin : input.val.map U8.bv = msg.drop (32*start)) (hp : powers pre r)
    (hh : ∀ i, (lane h i).Bounded 28)
    (hr : represents r msg start (lane h 0).value (lane h 1).value) :
    absorb_blocks h pre input ⦃ rest out =>
      let n := bufferedPairs input.val.length
      rest.val = input.val.drop (32*n) ∧ (∀ i, (lane out i).Bounded 28) ∧
        represents r msg (start+n) (lane out 0).value (lane out 1).value ⦄ := by
  apply absorb_blocks_spec h pre input (fun j a => (∀ i, (lane a i).Bounded 28) ∧
    represents r msg (start+j) (lane a 0).value (lane a 1).value) ⟨hh, by simpa using hr⟩
  rintro j a s ⟨ha, hrj⟩ hs hlen
  step with blocks_spec a pre s r hp ha hlen as ⟨used,out,hu,hbounds,h0,h1⟩
  refine ⟨hu, ?_, ?_⟩
  · intro i
    obtain ⟨a,b,c,d,e⟩ := hbounds i
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · have slice : s.val.map U8.bv = msg.drop (32*(start+j)) := by
      rw [hs, List.map_drop, hin, List.drop_drop, Nat.mul_add]
    rw [slice, absorb_drop, Nat.add_zero] at h0 h1
    have hfold := absorb_spec r msg (bufferedPairs (min s.val.length (2^20))) (start+j)
      (lane a 0).value (lane a 1).value hrj
    unfold represents at hfold ⊢
    rw [← Nat.add_assoc]
    exact ((h0.mul_right _).add (h1.mul_right _)).trans hfold

end rind.armv7.poly1305
