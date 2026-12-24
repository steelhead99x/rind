module
public import Rind.Aarch64.Abi
public import Rind.Aarch64.Blockwise
public import Rind.Aarch64.RindPlacement
public import Rind.Aarch64.SailRun
public import Rind.Aarch64.Sha1HwRoutine
public import Rind.S2nSha256
@[expose] public section

/-!
# SHA-1's block function on AArch64

`contract` in `Sha1HwRoutine` and `Sha1NohwRoutine` proves both aws-lc
routines on Arm's Sail model. Here the loaded words supply their placement,
`aapcs64_call.sha1` carries both results to the Rust wrappers, and the
translated dispatch computes FIPS 180-4's block function for either CPU check
result. `hw_paired` and `nohw_paired` state each routine's leakage.
-/

open Aeneas Aeneas.Std Result VG ArmPilot ArmPilot.Routine rind.spec

namespace rind.aarch64.sha1
open rind.aarch64.sha1Nohw (digest expected)

/-! ## Loaded words -/

theorem LoadedCode.fetch {im : Image} {ws : List (BitVec 32)} {rs p} (h : LoadedCode im ⟨some (ws.map (·.toNat), rs)⟩ p)
    {i : Nat} (hi : i < ws.length) (plain : rs.find? (·.off == 4 * i) = none) :
    im.fetch (p + BitVec.ofNat 64 (4 * i)) = ws[i]? := by
  have := h.plain i ws[i].toNat (by simp [site, List.getElem?_eq_getElem hi, plain])
  rw [pc_eq] at this
  rw [this, List.getElem?_eq_getElem hi, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem nohw_placed {im : Image} {p : Addr} (h : LoadedCode im nohwObject p) : sha1Nohw.Placed im.direct p :=
  fun _ hi => LoadedCode.fetch h hi rfl

theorem hw_placed {im : Image} {p : Addr} (h : LoadedCode im hwObject p) :
    sha1Hw.Placed im.direct p (im.symbols tableName) := by
  obtain ⟨hi, lo, pair, fetchHi, fetchLo⟩ := h.address 2 .x4 tableName 0 (by constructor <;> rfl)
  rw [show im.symbols tableName + BitVec.ofNat 64 0 = im.symbols tableName from BitVec.add_zero _,
    show wordPc p 2 = p + 8 by rw [pc_eq]; rfl] at pair
  rw [pc_eq] at fetchHi fetchLo
  refine ⟨hi, lo, pair, fun i hi' => ?_⟩
  by_cases h2 : i = 2
  · subst h2
    rw [sha1Hw.linked, List.getElem?_set_ne (by decide), List.getElem?_set_self (by decide)]
    exact fetchHi
  by_cases h3 : i = 3
  · subst h3
    rw [sha1Hw.linked, List.getElem?_set_self (by rw [List.length_set]; decide)]
    exact fetchLo
  rw [sha1Hw.linked, List.getElem?_set_ne (Ne.symm h3), List.getElem?_set_ne (Ne.symm h2)]
  refine LoadedCode.fetch h hi' ?_
  have : ¬ 8 = 4 * i ∧ ¬ 12 = 4 * i := by omega
  simp [sha1Hw.relocs, this]

/-! ## The input's blocks -/

theorem expected_eq {state : Std.Array U32 5#usize} {bs : Slice U8} {a : Machine} (h : Arguments state bs a)
    (hm : bs.length % 64 = 0) :
    expected a = (blocks 64 (bv bs.val)).foldl spec.sha1.compress (words state.val) := by
  have len : (bv bs.val).length = bs.length := by simp [bv]
  have count : 64 * (bs.length / 64) = bs.length := by omega
  rw [expected, h.state, h.count, s2n.blocks_eq, len, List.foldl_map, elements, List.foldl_map]
  refine List.foldl_ext _ _ _ fun H i hi => ?_
  have lt := List.mem_range.mp hi
  congr 1
  rw [bv, ← h.input]
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 64
  · simp only [elements, List.map_map, List.getElem?_map, List.getElem?_take, List.getElem?_drop, hj, ite_true,
      List.getElem?_range hj, List.getElem?_range (show 64 * i + j < bs.length by omega), Option.map_some,
      Function.comp_apply, Nat.one_mul, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [List.getElem?_eq_none (by simp [elements]; omega), List.getElem?_eq_none (by simp; omega)]

/-! ## The Rust wrappers -/

theorem nohw_preserves {a b : Machine} (h : sha1Nohw.Post a b) : Preserves (sha1Nohw.writable a) a b :=
  ⟨h.frame, h.stack, h.saved, fun _ _ _ => by rw [h.vectors], h.dit⟩

theorem hw_preserves {a b : Machine} {table : Addr} (h : sha1Hw.Post a table b) :
    Preserves (sha1Hw.writable a) a b :=
  ⟨h.frame, h.stack, h.saved, fun i lo hi => by rw [h.vectors i (.inl ⟨lo, hi⟩)], h.dit⟩

theorem nohw_spec (state : Std.Array U32 5#usize) (bs : Slice U8) (hm : bs.length % 64 = 0) (hn : 0 < bs.length)
    (hs : bs.length < 2 ^ 63) :
    low.aarch64.sha1.compress_nohw state bs ⦃ r =>
      words r.val = (blocks 64 (bv bs.val)).foldl spec.sha1.compress (words state.val) ⦄ := by
  refine aapcs64_call.sha1 (.nohw state bs hm hn hs) _ ?_
  rintro s ⟨loaded, args, pre⟩
  obtain ⟨b, run, post⟩ := sha1Nohw.contract (nohw_placed loaded) s.cpu rfl pre
  refine ⟨[], ⟨s.image, b⟩, ⟨loaded, ⟨_, run.run⟩, post.ret⟩, nohw_preserves post, fun r hr => ?_⟩
  exact hr.symm.trans (post.hash.trans (expected_eq args hm))

theorem hw_spec (c : low.aarch64.cpu.HaveCryptoExt) (state : Std.Array U32 5#usize) (bs : Slice U8)
    (hm : bs.length % 64 = 0) (hn : 0 < bs.length) (hs : bs.length < 2 ^ 63) :
    low.aarch64.sha1.compress_hw c state bs ⦃ r =>
      words r.val = (blocks 64 (bv bs.val)).foldl spec.sha1.compress (words state.val) ⦄ := by
  refine aapcs64_call.sha1 (.hw c state bs hm hn hs) _ ?_
  rintro s ⟨loaded, args, pre⟩
  obtain ⟨b, run, post⟩ := sha1Hw.contract (hw_placed loaded) s.cpu rfl pre
  refine ⟨[], ⟨s.image, b⟩, ⟨loaded, ⟨_, run.run⟩, post.ret⟩, hw_preserves post, fun r hr => ?_⟩
  exact hr.symm.trans (post.hash.trans (expected_eq args hm))

/-- Either CPU check result selects a proven routine. Empty input leaves the
state unchanged before the check. -/
theorem compress_blocks_spec (hc : ∃ c, low.aarch64.cpu.HaveCryptoExt.check = ok c)
    (h : Std.Array U32 5#usize) (s : Slice U8) (hl : s.length % 64 = 0) (hs : s.length < 2 ^ 63) :
    low.aarch64.sha1.sha1_compress_blocks h s ⦃ h' =>
      words h'.val = (blocks 64 (bv s.val)).foldl spec.sha1.compress (words h.val) ⦄ := by
  obtain ⟨c, hc⟩ := hc
  unfold low.aarch64.sha1.sha1_compress_blocks
  step*
  · have empty : s.val = [] := by
      rw [← List.length_eq_zero_iff]; simp_all
    rw [empty, show bv ([] : List U8) = [] from rfl, blocks]
    simp
  · have hn : 0 < s.length := by simp_all [List.length_pos_iff]
    rw [hc, bind_ok]
    cases c
    · exact nohw_spec h s hl hn hs
    · exact hw_spec _ h s hl hn hs

/-! ## Leakage -/

/-- The public arguments of a call. -/
structure Public (a b : Machine) : Prop where
  pc : b.pc = a.pc
  state : b.x 0 = a.x 0
  input : b.x 1 = a.x 1
  count : b.x 2 = a.x 2
  sp : b.sp = a.sp

/-- Calls that agree on the pointers and block count fetch the same PCs and
append the same data addresses, each storing its own digest. -/
theorem nohw_paired {im : Image} {a b : Machine} (loaded : LoadedCode im nohwObject a.pc) (pub : Public a b)
    (pre : sha1Nohw.Pre a) (pre' : sha1Nohw.Pre b) :
    ∃ pcs data x y, im.Runs a pcs x ∧ im.Runs b pcs y ∧ sha1Nohw.Post a x ∧ sha1Nohw.Post b y ∧
      x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data := by
  obtain ⟨x, run, post⟩ := sha1Nohw.contract (nohw_placed loaded) a rfl pre
  obtain ⟨y, run', post'⟩ := sha1Nohw.contract (nohw_placed loaded) b pub.pc pre'
  have pcs : sha1Nohw.fetches b = sha1Nohw.fetches a := by simp only [sha1Nohw.fetches, pub.pc, pub.count]
  have data : sha1Nohw.addresses b = sha1Nohw.addresses a := by
    simp only [sha1Nohw.addresses, pub.state, pub.input, pub.count, pub.sp]
  exact ⟨_, _, x, y, run.run, pcs ▸ run'.run, post, post', post.trace, data ▸ post'.trace⟩

/-- `nohw_paired` for the crypto-extension routine, whose table is public too. -/
theorem hw_paired {im : Image} {a b : Machine} (loaded : LoadedCode im hwObject a.pc) (pub : Public a b)
    (pre : sha1Hw.Pre a (im.symbols tableName)) (pre' : sha1Hw.Pre b (im.symbols tableName)) :
    ∃ pcs data x y, im.Runs a pcs x ∧ im.Runs b pcs y ∧ sha1Hw.Post a (im.symbols tableName) x ∧
      sha1Hw.Post b (im.symbols tableName) y ∧ x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data := by
  obtain ⟨x, run, post⟩ := sha1Hw.contract (hw_placed loaded) a rfl pre
  obtain ⟨y, run', post'⟩ := sha1Hw.contract (hw_placed loaded) b pub.pc pre'
  have pcs : sha1Hw.fetches b = sha1Hw.fetches a := by simp only [sha1Hw.fetches, pub.pc, pub.count]
  have data : sha1Hw.addresses b (im.symbols tableName) = sha1Hw.addresses a (im.symbols tableName) := by
    simp only [sha1Hw.addresses, pub.state, pub.input, pub.count, pub.sp]
  exact ⟨_, _, x, y, run.run, pcs ▸ run'.run, post, post', post.trace, data ▸ post'.trace⟩

end rind.aarch64.sha1
