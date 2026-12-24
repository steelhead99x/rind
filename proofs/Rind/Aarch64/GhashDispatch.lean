module
public import Rind.Aarch64.GhashPmull
public import Rind.Aarch64.VpaesFfi
public import Rind.AesModesBytes
public import Rind.Iter
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd Polynomial

namespace rind.aarch64
open rind.aarch64.aes

local notation "P" => Polynomial (ZMod 2)

/-- A GHASH table for H on either backend. NEON stores one twisted key,
whereas PMULL also stores its powers. -/
def GhashFor (H : P) : low.aarch64.ghash.GhashTable → Prop
  | .Pmull t => pmull.TableFor H t
  | .Neon t => ∃ h, toPoly h = H ∧ ghashNeon.pair t = rind.s2n.ghashTwist h

/-- The hash GHASH starts from. -/
theorem blockBE_zero : blockBE (Std.Array.repeat 16#usize 0#u8).val = 0 := by decide

theorem chunksOf_flatMap : ∀ bs : List vpaes.Block, chunksOf 16 (bs.flatMap (·.val)) = bs.map (·.val)
  | [] => rfl
  | b :: bs => by
    rw [List.flatMap_cons, chunksOf_append (by omega) 1 _ _ (by simp), chunksOf_self _ (by omega) (by simp),
      chunksOf_flatMap bs, List.map_cons, List.singleton_append]

/-- Either table folds whole blocks. Rust bounds the input as both bindings
require. -/
theorem blocks_dispatch (H : P) (t : low.aarch64.ghash.GhashTable) (ht : GhashFor H t) (x : vpaes.Block)
    (bs : Slice vpaes.Block) (hb : 16 * bs.length < 2 ^ 63) :
    low.aarch64.ghash.Ghash.add_blocks ⟨t, x⟩ bs ⦃ r => r.table = t ∧
      toPoly (blockBE r.current.val) =
        ghashPoly H (toPoly (blockBE x.val)) ((bs.val.map fun b => blockBE b.val).map toPoly) ⦄ := by
  unfold low.aarch64.ghash.Ghash.add_blocks
  cases t with
  | Pmull t =>
    obtain ⟨h, rfl, ht⟩ := ht
    apply WP.spec_bind (pmull.ghash_spec h t ht x bs hb)
    intro r hr
    exact (WP.spec_ok _).2 ⟨rfl, by rw [hr, rind.s2n.toPoly_nistGhash]⟩
  | Neon t =>
    obtain ⟨h, rfl, ht⟩ := ht
    apply WP.spec_bind (ghashNeon.ghash_spec h t ht x bs hb)
    intro r hr
    exact (WP.spec_ok _).2 ⟨rfl, by rw [hr, rind.s2n.toPoly_nistGhash]⟩

/-- The whole-block call and the optional zero-padded tail implement a
single GHASH on the padded input, including an empty input. -/
theorem add_dispatch (H : P) (t : low.aarch64.ghash.GhashTable) (ht : GhashFor H t) (x : vpaes.Block)
    (bytes : Slice U8) (hb : bytes.length < 2 ^ 63) :
    ∃ y, low.aarch64.ghash.Ghash.add ⟨t, x⟩ bytes = ok ⟨t, y⟩ ∧
      toPoly (blockBE y.val) = ghashPoly H (toPoly (blockBE x.val)) ((padBlocks bytes.val).map toPoly) := by
  suffices h : low.aarch64.ghash.Ghash.add ⟨t, x⟩ bytes ⦃ r => r.table = t ∧
      toPoly (blockBE r.current.val) =
        ghashPoly H (toPoly (blockBE x.val)) ((padBlocks bytes.val).map toPoly) ⦄ by
    obtain ⟨⟨_, y⟩, e, rfl, p⟩ := vpaes.ok_of_spec h
    exact ⟨y, e, p⟩
  unfold low.aarch64.ghash.Ghash.add
  step with _root_.rind.as_chunks_spec 16#usize (by decide) bytes as ⟨bs, rest, hcat, hrl⟩
  have hlen : 16 * bs.length + rest.length = bytes.length := by
    simp only [Slice.length, ← hcat, List.length_append, rind.modes.length_flatMap16]
  have hj : (bs.val.flatMap (·.val)).length = 16 * bs.length := rind.modes.length_flatMap16 _
  have hrest : chunksRest 16 bytes.val = rest.val := by
    rw [← hcat, chunksRest_append (by omega) _ _ _ hj, chunksRest_of_lt (by simp only [Slice.length] at hrl ⊢; omega)]
  have hsplit : padBlocks bytes.val = bs.val.map (fun b => blockBE b.val) ++
      if rest.val = [] then [] else [tailBlock rest.val] := by
    rw [padBlocks, hrest, ← hcat, chunksOf_append (by omega) _ _ _ hj, chunksOf_flatMap,
      chunksOf_of_lt (by simp only [Slice.length] at hrl ⊢; omega), List.append_nil, List.map_map]
    rfl
  apply WP.spec_bind (blocks_dispatch H t ht x bs (by omega))
  rintro ⟨_, x1⟩ ⟨rfl, hx1⟩
  have hpoly : ∀ z : vpaes.Block, toPoly (blockBE z.val) = ghashPoly H (toPoly (blockBE x1.val))
      ((if rest.val = [] then [] else [tailBlock rest.val]).map toPoly) →
      toPoly (blockBE z.val) = ghashPoly H (toPoly (blockBE x.val)) ((padBlocks bytes.val).map toPoly) := by
    intro z hz
    rw [hz, hx1, hsplit, List.map_append, ghashPoly_append]
  simp only [core.slice.Slice.is_empty, bind_ok]
  split
  · rename_i he
    have he : rest.val = [] := by simpa [Slice.length] using he
    exact (WP.spec_ok _).2 ⟨rfl, hpoly x1 (by simp [he, ghashPoly_nil])⟩
  · rename_i he
    have he : rest.val ≠ [] := by intro e; apply he; simp [e]
    have hrl' : rest.val.length < 16 := by simp only [Slice.length] at hrl ⊢; omega
    step with Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 16#usize 0#u8)
      { «end» := rest.len } (by scalar_tac) as ⟨s, back, hs, hsl, hback⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s rest (by rw [hsl]; simp) as ⟨s1, hs1⟩
    simp only [lift, bind_ok]
    apply WP.spec_mono (blocks_dispatch H _ ht x1 _ (by simp [Slice.length]))
    rintro ⟨_, z⟩ ⟨rfl, hz⟩
    refine ⟨rfl, hpoly z ?_⟩
    have hlast : (back s1).val = rest.val ++ List.replicate (16 - rest.val.length) 0#u8 := by
      have hrep : (Std.Array.repeat 16#usize 0#u8).val = List.replicate 16 0#u8 := rfl
      rw [hback, hs1, hrep, List.setSlice!]
      simp only [List.take_zero, List.length_replicate, Nat.sub_zero, Nat.min_eq_left hrl'.le,
        List.take_of_length_le le_rfl, Nat.zero_add, List.drop_replicate, List.nil_append]
    rw [hz, ite_eq_right he]
    simp [Std.Array.make, hlast, tailBlock]

end rind.aarch64
