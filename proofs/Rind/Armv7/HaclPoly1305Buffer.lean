module
public import Rind.Spec
@[expose] public section

namespace rind.armv7.hacl

/-- The live portion of `mac_poly1305::state_t`'s 16-byte buffer. The updating code keeps
the last block pending even when the stream so far ends on a block boundary. -/
def pending (total : Nat) : Nat :=
  if total % 16 = 0 ∧ 0 < total then 16 else total % 16

/-- The pending count never exceeds the total or one block, and is zero only
for an empty stream. -/
theorem pending_bounds (n : Nat) :
    pending n ≤ n ∧ pending n ≤ 16 ∧ (pending n = 0 ↔ n = 0) := by
  unfold pending
  split <;> omega

/-- The byte count already submitted to the block accumulator is aligned. -/
theorem committed_aligned (n : Nat) : (n - pending n) % 16 = 0 := by
  unfold pending
  split <;> omega

private theorem pending_after_blocks {aligned rest : Nat} (h : aligned % 16 = 0) :
    pending (aligned + rest) = pending rest ∨ rest = 0 := by
  unfold pending
  split <;> split <;> omega

/-- The first update branch appends the whole chunk to the pending bytes. -/
theorem update_fits {total len : Nat} (h : len ≤ 16 - pending total) :
    pending (total + len) = pending total + len := by
  unfold pending at h ⊢
  split at h <;> split <;> omega

/-- The final update branch fills the old buffer, submits that block, and
keeps the last block of the remaining nonempty chunk. -/
theorem update_flush {total len : Nat} (hl : 16 - pending total < len) :
    let fill := 16 - pending total
    pending (total + fill) = 16 ∧ pending (total + len) = pending (len - fill) := by
  dsimp
  have hsize := pending_bounds total
  have hfit := update_fits (total := total) (len := 16 - pending total) (by omega)
  constructor
  · omega
  · have hmod := committed_aligned total
    have halign : (total + (16 - pending total)) % 16 = 0 := by omega
    have hsum : total + len = (total + (16 - pending total)) + (len - (16 - pending total)) :=
      by omega
    rw [hsum]
    exact (pending_after_blocks halign).resolve_right (by omega)

private abbrev Byte := BitVec 8

def blocks (msg : List Byte) : List (List Byte) :=
  (List.range ((msg.length + 15) / 16)).map fun i => (msg.drop (16 * i)).take 16

private theorem blocks_append (head tail : List Byte) (h : head.length % 16 = 0) :
    blocks (head ++ tail) = blocks head ++ blocks tail := by
  let n := head.length / 16
  have hn : head.length = 16 * n := by dsimp [n]; omega
  have hhead : (head.length + 15) / 16 = n := by omega
  have happend : ((head ++ tail).length + 15) / 16 = n + (tail.length + 15) / 16 := by
    simp only [List.length_append]
    omega
  simp only [blocks, hhead, happend, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    rw [show 16 * (n + i) = head.length + 16 * i by omega, ← List.drop_drop, List.drop_left]

/-- The RFC 8439 accumulator from `a`, including the one bit after each block. -/
def accumulate (r a : Nat) (msg : List Byte) : Nat :=
  (blocks msg).foldl (fun acc block =>
    (acc + rind.spec.poly1305.leNum block + 2 ^ (8 * block.length)) * r % rind.spec.poly1305.p) a

theorem accumulate_append (r a : Nat) (head tail : List Byte) (h : head.length % 16 = 0) :
    accumulate r a (head ++ tail) = accumulate r (accumulate r a head) tail := by
  simp only [accumulate, blocks_append head tail h, List.foldl_append]

@[simp] theorem accumulate_nil (r a : Nat) : accumulate r a [] = a := by
  simp [accumulate, blocks]

/-- One block of at most 16 bytes, with the one bit after its last byte. -/
theorem accumulate_block (r a : Nat) (block : List Byte) (h0 : block ≠ []) (h16 : block.length ≤ 16) :
    accumulate r a block =
      (a + rind.spec.poly1305.leNum block + 2 ^ (8 * block.length)) * r % rind.spec.poly1305.p := by
  have hl : (block.length + 15) / 16 = 1 := by
    have := List.length_pos_of_ne_nil h0
    omega
  simp [accumulate, blocks, hl, List.take_of_length_le h16]

/-- The first `i + 1` whole blocks of `msg`. -/
theorem accumulate_take_succ (r a i : Nat) (msg : List Byte) (h : 16 * (i + 1) ≤ msg.length) :
    accumulate r a (msg.take (16 * (i + 1))) =
      (accumulate r a (msg.take (16 * i)) + rind.spec.poly1305.leNum ((msg.drop (16 * i)).take 16) +
        2 ^ 128) * r % rind.spec.poly1305.p := by
  rw [show 16 * (i + 1) = 16 * i + 16 by ring, List.take_add,
    accumulate_append _ _ _ _ (by simp; omega),
    accumulate_block _ _ _ (by simp; omega) (by simp)]
  simp only [List.length_take, List.length_drop]
  rw [min_eq_left (by omega)]

/-- Congruent starting values give congruent accumulators. -/
theorem accumulate_modEq (r : Nat) {a b : Nat} (msg : List Byte)
    (h : a ≡ b [MOD rind.spec.poly1305.p]) :
    accumulate r a msg ≡ accumulate r b msg [MOD rind.spec.poly1305.p] := by
  unfold accumulate
  generalize blocks msg = bs
  induction bs generalizing a b with
  | nil => exact h
  | cons blk bs ih =>
    simp only [List.foldl_cons]
    apply ih
    exact Nat.ModEq.trans (Nat.mod_modEq _ _) <|
      (((h.add_right _).add_right _).mul_right _).trans (Nat.mod_modEq _ _).symm

/-- From below `p`, the accumulator stays below `p`. -/
theorem accumulate_lt (r : Nat) {a : Nat} (msg : List Byte) (h : a < rind.spec.poly1305.p) :
    accumulate r a msg < rind.spec.poly1305.p := by
  unfold accumulate
  generalize blocks msg = bs
  induction bs generalizing a with
  | nil => exact h
  | cons blk bs ih =>
    simp only [List.foldl_cons]
    exact ih (Nat.mod_lt _ (by unfold rind.spec.poly1305.p; omega))

/-- Submitting a prefix of whole blocks leaves the pending suffix to be
processed with the final block's actual byte count. -/
theorem mac_after_blocks (key committed buffer : List Byte) (h : committed.length % 16 = 0) :
    rind.spec.poly1305.mac key (committed ++ buffer) =
      let r := rind.spec.poly1305.clamp (rind.spec.poly1305.leNum (key.take 16))
      let s := rind.spec.poly1305.leNum (key.drop 16)
      (BitVec.ofNat 128 (accumulate r (accumulate r 0 committed) buffer + s)).toLEBytes := by
  dsimp only
  rw [← accumulate_append _ _ _ _ h]
  simp only [rind.spec.poly1305.mac, accumulate, blocks, List.foldl_map]

end rind.armv7.hacl
