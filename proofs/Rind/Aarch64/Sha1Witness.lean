module
public import Rind.Aarch64.Sha1Sail
@[expose] public section

/-!
# Entry states of the SHA-1 calls

`Sound` transfers a postcondition shown from every entry state, so a call
without one would transfer any. Every call `Sha1Linked` admits has one, with
the table at address 0, the state at 64, the input at 128 and the stack above.
-/

open Aeneas Aeneas.Std VG ArmPilot ArmPilot.Routine

namespace rind.aarch64.sha1
open rind.aarch64.sha1Nohw (digest)

/-- Byte `j` of a little-endian word. -/
def byteOf (w : BitVec 32) (j : Nat) : BitVec 8 := w.extractLsb' (8 * j) 8

def witnessMem (state : List (BitVec 32)) (input : List (BitVec 8)) (p : Addr) : BitVec 8 :=
  if p.toNat < 64 then byteOf (sha1Hw.constants.getD (p.toNat / 4) 0) (p.toNat % 4)
  else if p.toNat < 128 then byteOf (state.getD ((p.toNat - 64) / 4) 0) ((p.toNat - 64) % 4)
  else input.getD (p.toNat - 128) 0

def witnessCpu (state : Std.Array U32 5#usize) (blocks : Slice U8) : Machine where
  x i := if i = 0 then 64 else if i = 1 then 128 else if i = 2 then BitVec.ofNat 64 (blocks.length / 64) else 0
  sp := 0xffffffffffffff00
  pc := 0
  nzcv := 0
  dit := false
  vl := .b128
  z _ := 0
  mem := witnessMem (state.val.map (·.bv)) (blocks.val.map (·.bv))

theorem witnessCpu_mem (state : Std.Array U32 5#usize) (blocks : Slice U8) : (witnessCpu state blocks).mem =
    witnessMem (state.val.map (·.bv)) (blocks.val.map (·.bv)) := rfl

theorem witnessCpu_state (state : Std.Array U32 5#usize) (blocks : Slice U8) :
    (witnessCpu state blocks).x 0 = 64#64 := rfl

theorem witnessCpu_input (state : Std.Array U32 5#usize) (blocks : Slice U8) :
    (witnessCpu state blocks).x 1 = 128#64 := rfl

/-- `ws` at address 0, with every symbol at address 0. -/
def witnessImage (ws : List (BitVec 32)) : Image where
  symbols _ := 0
  fetch p := ws[p.toNat / 4]?
  veneerAt _ := none
  ip0 _ := 0
  ip1 _ := 0
  nzcv _ := 0

theorem readLE_word (m : Mem) (p : Addr) (w : BitVec 32)
    (h : ∀ j < 4, m (p + BitVec.ofNat 64 j) = byteOf w j) : readLE m p 4 = w := by
  have h0 : m p = byteOf w 0 := by simpa using h 0 (by decide)
  have h1 : m (p + 1) = byteOf w 1 := h 1 (by decide)
  have h2 : m (p + 1 + 1) = byteOf w 2 := by
    rw [BitVec.add_assoc]; exact h 2 (by decide)
  have h3 : m (p + 1 + 1 + 1) = byteOf w 3 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; exact h 3 (by decide)
  simp only [readLE, h0, h1, h2, h3, byteOf]
  bv_decide

theorem fetch_word {ws : List (BitVec 32)} {i : Nat} (hi : i < 2 ^ 32) :
    (witnessImage ws).fetch (wordPc 0 i) = ws[i]? := by
  have : (wordPc 0 i).toNat / 4 = i := by
    rw [pc_eq]
    change ((0#64) + BitVec.ofNat 64 (4 * i)).toNat / 4 = i
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  change ws[(wordPc 0 i).toNat / 4]? = _
  rw [this]

theorem site_words {ws : List (BitVec 32)} {rs : List Rind.AArch64.Reloc} {i w r}
    (h : site ⟨some (ws.map (·.toNat), rs)⟩ i = some (w, r)) :
    ∃ v, ws[i]? = some v ∧ v.toNat = w ∧ rs.find? (·.off == 4 * i) = r := by
  have h' : ((ws.map (·.toNat))[i]?.bind fun w => some (w, rs.find? (·.off == 4 * i))) = some (w, r) := h
  rw [List.getElem?_map] at h'
  obtain ⟨v, hv⟩ | hv : (∃ v, ws[i]? = some v) ∨ ws[i]? = none := by cases ws[i]? <;> simp
  · rw [hv] at h'
    have e : (v.toNat, rs.find? (·.off == 4 * i)) = (w, r) := Option.some.inj h'
    exact ⟨v, hv, congrArg Prod.fst e, congrArg Prod.snd e⟩
  · rw [hv] at h'
    exact absurd h' (by simp)

variable (state : Std.Array U32 5#usize) (blocks : Slice U8)

theorem witness_arguments (hm : blocks.length % 64 = 0) (hs : blocks.length < 2 ^ 63) :
    Arguments state blocks (witnessCpu state blocks) where
  state := by
    have len : state.val.length = 5 := state.property
    apply List.ext_getElem
    · simp [digest, elements, len]
    intro i hi hi'
    have hi5 : i < 5 := by simpa [digest, elements] using hi
    simp only [digest, elements, List.getElem_map, List.getElem_range]
    apply readLE_word
    intro j hj
    have at' : (64#64 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j).toNat = 64 + 4 * i + j := by bv_omega
    have get : (state.val.map (·.bv)).getD i 0 = (state.val[i]'(by omega)).bv := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
    rw [witnessCpu_mem, witnessCpu_state, witnessMem, at', ite_eq_right (show ¬ 64 + 4 * i + j < 64 by omega),
      ite_eq_left (show 64 + 4 * i + j < 128 by omega), show (64 + 4 * i + j - 64) / 4 = i by omega,
      show (64 + 4 * i + j - 64) % 4 = j by omega, get]
  input := by
    apply List.ext_getElem
    · simp [elements]
    intro i hi hi'
    have hil : i < blocks.length := by simpa [elements] using hi
    simp only [elements, List.getElem_map, List.getElem_range]
    have at' : (128#64 + BitVec.ofNat 64 (1 * i)).toNat = 128 + i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have get : (blocks.val.map (·.bv)).getD i 0 = (blocks.val[i]'(by simpa using hi')).bv := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, List.getElem_map]
    rw [witnessCpu_mem, witnessCpu_input, witnessMem, at', ite_eq_right (show ¬ 128 + i < 64 by omega),
      ite_eq_right (show ¬ 128 + i < 128 by omega), Nat.add_sub_cancel_left, get]
  count := by
    change (BitVec.ofNat 64 (blocks.length / 64)).toNat = _
    rw [BitVec.toNat_ofNat]
    omega

theorem witness_table : (elements 0 4 16).map (fun q => readLE (witnessCpu state blocks).mem q 4) =
    sha1Hw.constants := by
  apply List.ext_getElem
  · simp [elements, sha1Hw.constants]
  intro i hi hi'
  have hi16 : i < 16 := hi'
  simp only [elements, List.getElem_map, List.getElem_range]
  apply readLE_word
  intro j hj
  have at' : ((0 : Addr) + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j).toNat = 4 * i + j := by bv_omega
  rw [witnessCpu_mem, witnessMem, at', ite_eq_left (show 4 * i + j < 64 by omega), show (4 * i + j) / 4 = i by omega,
    show (4 * i + j) % 4 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]

theorem nohw_pre (hm : blocks.length % 64 = 0) (hn : 0 < blocks.length) (hs : blocks.length < 2 ^ 63) :
    sha1Nohw.Pre (witnessCpu state blocks) := by
  have count := (witness_arguments state blocks hm hs).count
  constructor
  · rw [count]; omega
  · rw [count]; omega
  · change (0xffffffffffffff00#64).toNat % 16 = 0
    decide
  · intro x h1 h2
    change (x - 64#64).toNat < 20 at h1
    change (x - (0xffffffffffffff00#64 - 96#64)).toNat < 96 at h2
    bv_omega
  · rw [count]
    intro x h1 h2
    change (x - 128#64).toNat < 64 * (blocks.length / 64) at h1
    change (x - (0xffffffffffffff00#64 - 96#64)).toNat < 96 at h2
    bv_omega
  · rw [count]
    intro x h1 h2
    change (x - 128#64).toNat < 64 * (blocks.length / 64) at h1
    change (x - 64#64).toNat < 20 at h2
    bv_omega

theorem hw_pre (hm : blocks.length % 64 = 0) (hn : 0 < blocks.length) (hs : blocks.length < 2 ^ 63) :
    sha1Hw.Pre (witnessCpu state blocks) 0 := by
  have count := (witness_arguments state blocks hm hs).count
  constructor
  · rw [count]; omega
  · rw [count]; omega
  · change (0xffffffffffffff00#64).toNat % 16 = 0
    decide
  · intro x h1 h2
    change (x - 64#64).toNat < 20 at h1
    change (x - (0xffffffffffffff00#64 - 16#64)).toNat < 16 at h2
    bv_omega
  · rw [count]
    intro x h1 h2
    change (x - 128#64).toNat < 64 * (blocks.length / 64) at h1
    change (x - (0xffffffffffffff00#64 - 16#64)).toNat < 16 at h2
    bv_omega
  · intro x h1 h2
    change (x - 0#64).toNat < 64 at h1
    change (x - (0xffffffffffffff00#64 - 16#64)).toNat < 16 at h2
    bv_omega
  · exact witness_table state blocks

theorem nohw_loaded : LoadedCode (witnessImage sha1Nohw.words) nohwObject 0 where
  plain i w h := by
    obtain ⟨v, hv, rfl, -⟩ := site_words h
    have hi := (List.getElem?_eq_some_iff.mp hv).1
    have len : sha1Nohw.words.length = 1018 := by decide +kernel
    rw [fetch_word (by omega), hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  address i d sym off h := by
    obtain ⟨v, -, -, found⟩ := site_words h.1
    exact absurd found (by simp)

theorem hw_loaded : ∃ hi lo, LoadedCode (witnessImage (sha1Hw.linked hi lo)) hwObject 0 := by
  have pair : AddressWords .x4 8 0 (adrpWord .x4 ((delta 8 0).setWidth 21)) (loWord .x4 ((0 : Addr).setWidth 12)) :=
    .relocated (by decide)
  refine ⟨adrpWord .x4 ((delta 8 0).setWidth 21), loWord .x4 ((0 : Addr).setWidth 12),
    ⟨fun i w h => ?_, fun i d sym off h => ?_⟩⟩
  · obtain ⟨v, hv, rfl, plain⟩ := site_words h
    have hi : i < 115 := (List.getElem?_eq_some_iff.mp hv).1
    have h2 : i ≠ 2 := by rintro rfl; simp [sha1Hw.relocs] at plain
    have h3 : i ≠ 3 := by rintro rfl; simp [sha1Hw.relocs] at plain
    rw [fetch_word (by omega), sha1Hw.linked, List.getElem?_set_ne (Ne.symm h3), List.getElem?_set_ne (Ne.symm h2),
      hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · obtain ⟨v, hv, hw, found⟩ := site_words h.1
    have mem := List.mem_of_find?_eq_some found
    simp [sha1Hw.relocs] at mem
    obtain ⟨i8, rfl, rfl⟩ := mem
    obtain rfl : i = 2 := by omega
    have v4 : v = 0x90000004#32 := (Option.some.inj hv).symm
    subst v4
    obtain rfl : d = .x4 := by cases d <;> first | rfl | exact absurd hw (by decide)
    refine ⟨adrpWord .x4 ((delta 8 0).setWidth 21), loWord .x4 ((0 : Addr).setWidth 12), ?_, ?_, ?_⟩
    · change AddressWords .x4 (wordPc 0 2) (0#64 + BitVec.ofNat 64 0) _ _
      rw [show wordPc 0 2 = 8 by decide, show 0#64 + BitVec.ofNat 64 0 = 0 by decide]
      exact pair
    · rw [fetch_word (by decide)]; rfl
    · rw [fetch_word (by decide)]; rfl

/-- `aapcs64_call.sha1` covers no call without an entry state. -/
theorem linked_entry {α : Type} {c : MachineCall α} (h : Sha1Linked c) : ∃ s, c.entry s := by
  cases h with
  | hw c state blocks hm hn hs =>
    obtain ⟨hi, lo, loaded⟩ := hw_loaded
    exact ⟨⟨_, witnessCpu state blocks⟩, loaded, witness_arguments state blocks hm hs, hw_pre state blocks hm hn hs⟩
  | nohw state blocks hm hn hs =>
    exact ⟨⟨_, witnessCpu state blocks⟩, nohw_loaded, witness_arguments state blocks hm hs,
      nohw_pre state blocks hm hn hs⟩

end rind.aarch64.sha1
