module
public import Rind.Aarch64.Abi
public import Rind.Aarch64.AesGcmBytes
public import Rind.Aarch64.SailLink
public import Rind.Aarch64.VpaesModeWitness
public import Rind.Aarch64.VpaesPlacement
public import Rind.Aarch64.VpaesSetKey
@[expose] public section

/-!
# Entry states of the VPAES calls

`Sound` transfers a postcondition shown from every entry state and for every
readback, and `CallsRun` starts only from a machine whose image holds the
routine and every helper it reaches. A call short of either would transfer
every postcondition, even `False`. Every call `VpaesLinked` admits has both,
in one image that holds the six callers and their thirteen helpers.
-/

open Aeneas Aeneas.Std VG ArmPilot ArmPilot.Routine rind.vale rind.simd rind.aarch64.asm
open Rind.AArch64.Vpaes hiding transform smear

namespace rind.aarch64.vpaes

/-! ## The linked image -/

/-- The six callers and every helper they reach. -/
def routines : List (String × Prog I) := [
  (helperName "set_encrypt_key", setKey false), (helperName "set_decrypt_key", setKey true),
  (helperName "encrypt", encrypt), (helperName "decrypt", decrypt),
  (helperName "ctr32_encrypt_blocks", ctr), (helperName "cbc_encrypt", cbc),
  (helperName "schedule_core", scheduleCore),
  (helperName "key_preheat", .block keyPreheat),
  (helperName "schedule_transform", .block Rind.AArch64.Vpaes.transform),
  (helperName "schedule_192_smear", .block Rind.AArch64.Vpaes.smear),
  (helperName "schedule_low_round", .block lowRound), (helperName "schedule_round", .block scheduleRound),
  (helperName "schedule_mangle", scheduleMangle),
  (helperName "encrypt_preheat", .block encryptPreheat), (helperName "encrypt_core", encryptOne),
  (helperName "encrypt_2x", encryptPair),
  (helperName "decrypt_preheat", .block decryptPreheat), (helperName "decrypt_core", decryptOne),
  (helperName "decrypt_2x", decryptPair)]

def objects : List (String × Object) := routines.map fun x => (x.1, x.2)

/-- Every routine in one image. -/
def image : Image := linked objects

theorem objects_fit : fits objects := by decide +kernel

variable {k : Nat}

theorem image_code {x : String × Prog I} (at' : routines[k]? = some x) : LinkedCode image x.2 (loadAddr k) :=
  linked_code (x := (x.1, x.2)) (fits_all objects_fit) (by rw [objects, List.getElem?_map, at']; rfl)

theorem linked_calls {c : Prog I} {f : String} (at' : routines[k]? = some (f, c))
    (calls : (c.calls.map fun x => (routines.findIdx? (·.1 == x.1)).bind (routines[·]?)) = c.calls.map some) :
    LoadedCalls image c (loadAddr k) where
  toLinkedCode := image_code at'
  callee x hx := by
    have found := (List.map_inj_left.mp calls) x hx
    obtain ⟨j, index, at'⟩ := Option.bind_eq_some_iff.mp found
    have : image.symbols x.1 = loadAddr j := by
      change (objects.findIdx? (·.1 == x.1)).elim 1024 loadAddr = _
      rw [objects, List.findIdx?_map]
      exact congrArg (Option.elim · 1024 loadAddr) index
    rw [this]
    exact image_code at'

theorem linked_key (d : Bool) : ∃ k, LoadedCalls image (setKey d) (loadAddr k) := by
  cases d
  · exact ⟨0, linked_calls (f := helperName "set_encrypt_key") rfl rfl⟩
  · exact ⟨1, linked_calls (f := helperName "set_decrypt_key") rfl rfl⟩

theorem linked_block (d : Bool) : ∃ k, LoadedCalls image (blockCode d) (loadAddr k) := by
  cases d
  · exact ⟨2, linked_calls (f := helperName "encrypt") rfl rfl⟩
  · exact ⟨3, linked_calls (f := helperName "decrypt") rfl rfl⟩

theorem linked_mode (m : Mode) : ∃ k, LoadedCalls image (modeCode m) (loadAddr k) := by
  cases m
  · exact ⟨4, linked_calls (f := helperName "ctr32_encrypt_blocks") rfl rfl⟩
  all_goals exact ⟨5, linked_calls (f := helperName "cbc_encrypt") rfl rfl⟩

/-! ## Entry states -/

theorem tables : image.symbols consts = 1024 := by decide +kernel

/-- `s` with the linked image's symbols. -/
def relink (s : S) : S := { s with vg := { s.vg with syms := image.symbols } }

theorem KeyPre.relink {a kw s} (h : KeyPre a kw s) (at' : s.vg.syms consts = 1024) :
    KeyPre a kw (relink s) := by
  have eq : image.symbols consts = s.vg.syms consts := tables.trans at'.symm
  refine ⟨⟨?_, ?_⟩, ?_, h.stack, h.writable, h.bits, h.read, h.data, h.write, h.inputSafe, h.inputKey, ?_, ?_,
    h.keySafe⟩
  all_goals simp only [vpaes.relink, eq]
  exacts [h.constants.readable, h.constants.row, h.aligned, h.tablesSafe, h.tablesKey]

theorem BlockPre.relink {d a ks s} (h : BlockPre d a ks s) (at' : s.vg.syms consts = 1024) :
    BlockPre d a ks (relink s) := by
  have eq : image.symbols consts = s.vg.syms consts := tables.trans at'.symm
  have k := h.schedule
  refine ⟨⟨?_, ?_⟩, ?_, ⟨k.size, k.region, k.rounds, k.key⟩, h.stack, h.writable, h.read, h.write, h.inputSafe,
    h.outputSafe, ?_, h.keySafe⟩
  all_goals simp only [vpaes.relink, eq]
  exacts [h.constants.readable, h.constants.row, h.aligned, h.tablesSafe]

theorem ModePre.relink {j} (h : ModePre j) (at' : j.start.vg.syms consts = 1024) :
    ModePre { j with start := relink j.start } :=
  ⟨⟨h.bound, h.write, h.safeKey, h.safeTable, h.aligned, h.table, h.row, h.key, h.rounds, h.word⟩,
    h.pos, h.src, h.dst, h.len, h.schedule, h.iv, h.dir, (tables.trans at'.symm).trans h.syms, h.sp, h.stack,
    h.writable, h.read, h.update, h.ivSafe, h.ivKey, h.ivTable, h.dataStack, h.ivStack, h.keyStack, h.tableStack⟩

theorem empty_witness (m : Mode) : ∃ s, EmptyPre m s ∧ s.vg.syms = image.symbols := by
  refine ⟨⟨{ gpr := fun _ => 0, sp := 4096, mem := fun _ => 0, syms := image.symbols, rd := [], wr := [⟨4016, 80⟩] }, 0⟩,
    ⟨rfl, fun _ => ⟨by decide, ⟨4016, 80⟩, by simp, ?_⟩⟩, rfl⟩
  simp only [bottom]
  decide

theorem calls_entry {α : Type} {rust : Result α} {code : Prog I} {entry frame output}
    (loaded : ∃ k, LoadedCalls image code (loadAddr k)) (pre : ∃ s, entry s ∧ s.vg.syms = image.symbols) :
    ∃ s, (callsCall rust code entry frame output).entry s := by
  obtain ⟨k, loaded⟩ := loaded
  obtain ⟨s, pre, syms⟩ := pre
  exact ⟨⟨⟨image, machineAt k s⟩, s⟩, loaded, machineAt_related k s, syms, pre⟩

private theorem mode_entry {α : Type} {rust : Result α} {blocksOf : α → Slice Block} (m a kw iv)
    (blocks : Slice Block) (hn : 16 * blocks.length < 2 ^ 63) :
    ∃ s, (modeCall rust blocksOf m a kw iv blocks).entry s := by
  refine calls_entry (linked_mode m) ?_
  by_cases e : blocks.length = 0
  · simp only [e, ite_true]
    exact empty_witness m
  · simp only [e, ite_false]
    obtain ⟨j, pre, alg, mode, ks, n, iv0, data, syms⟩ := mode_witness a m (keyToRoundKeys a kw) (loadBytes iv.val)
      (fun i => loadBytes blocks.val[i]!.val) blocks.length (by omega) hn
    exact ⟨relink j.start, ⟨{ j with start := relink j.start }, rfl, mode, alg, ks, n, iv0,
      fun i hi => data i (n ▸ hi), pre.relink syms⟩, rfl⟩

/-- `aapcs64_call.vpaes` covers no call without an entry state: a machine at
the routine, in an image that holds it and every helper it reaches. -/
theorem linked_entry {α : Type} {c : CallsCall α} (h : VpaesLinked c) : ∃ s, c.entry s := by
  have key (a kw) : ∃ s, KeyPre a kw s ∧ s.vg.syms = image.symbols := by
    obtain ⟨s, pre, syms⟩ := key_witness a kw
    exact ⟨relink s, pre.relink syms, rfl⟩
  have block (d a ks x) : ∃ s, (BlockPre d a ks s ∧ s.vg.mem.read (src s) 16 = x) ∧ s.vg.syms = image.symbols := by
    obtain ⟨s, pre, input, syms⟩ := block_witness d a ks x
    exact ⟨relink s, ⟨pre.relink syms, input⟩, rfl⟩
  cases h with
  | set_encrypt a k hk => exact calls_entry (linked_key false) (key a _)
  | set_decrypt a k hk => exact calls_entry (linked_key true) (key a _)
  | encrypt h b => exact calls_entry (linked_block false) (block false _ _ _)
  | decrypt h b => exact calls_entry (linked_block true) (block true _ _ _)
  | ctr h iv blocks hn => exact mode_entry _ _ _ _ blocks hn
  | cbc h iv blocks bytes len hn => exact mode_entry _ _ _ _ blocks (len ▸ hn)

/-! ## Results -/

/-- The 60 schedule words at `p`. -/
def wordsAt (m : Mem) (p : Addr) : Std.Array U32 60#usize :=
  Std.Array.make 60#usize ((List.range 60).map fun i => ⟨(m.read (rowAddr p (i / 4)) 16).extractLsb' (32 * (i % 4)) 32⟩)
    (by simp)

theorem mkfour_lanes (x : Quad32) : mkfour (x.extractLsb' 0 32) (x.extractLsb' 32 32) (x.extractLsb' 64 32)
    (x.extractLsb' 96 32) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [mkfour, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split_ifs <;> (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

theorem wordsAt_row (m : Mem) (p : Addr) {i : Nat} (hi : i ≤ 14) :
    groupWords ((wordsAt m p).val.map (·.bv)) (4 * i) = m.read (rowAddr p i) 16 := by
  have word (k : Nat) (hk : k < 4) : ((wordsAt m p).val.map (·.bv))[4 * i + k]! =
      (m.read (rowAddr p i) 16).extractLsb' (32 * k) 32 := by
    rw [getElem!_pos _ _ (by simp [wordsAt]; omega)]
    simp only [wordsAt, Std.Array.make_val, List.getElem_map, List.getElem_range,
      show (4 * i + k) / 4 = i by omega, show (4 * i + k) % 4 = k by omega]
  rw [groupWords, word 1 (by decide), word 2 (by decide), word 3 (by decide)]
  exact (congrArg (mkfour · _ _ _) (word 0 (by decide))).trans (mkfour_lanes _)

/-- `n` blocks from `p`. -/
theorem blocks_read (m : Mem) (p : Addr) (blocks : Slice Block) : ∃ r : Slice Block, r.length = blocks.length ∧
    ∀ i < blocks.length, loadBytes r.val[i]!.val = m.read (rowAddr p i) 16 := by
  let out := (List.range blocks.length).map fun i => aes.bytesOf (m.read (rowAddr p i) 16)
  have len : out.length = blocks.length := by simp [out]
  refine ⟨Slice.from out (by rw [len]; exact blocks.property), by simp [Slice.length, Slice.from_val, len],
    fun i hi => ?_⟩
  simp only [Slice.from_val]
  rw [getElem!_pos out i (by omega)]
  simp [out]

/-- Every exit state reads back as some Rust result. -/
theorem linked_output {α : Type} {c : CallsCall α} (h : VpaesLinked c) (s u : Described) : ∃ r, c.output s u r := by
  cases h with
  | set_encrypt a k hk =>
    exact ⟨(⟨(u.state.vg.gpr .x0).setWidth 32⟩, ⟨wordsAt u.state.vg.mem (baseKey s.state),
      ⟨u.state.vg.mem.read (baseKey s.state + 240) 4⟩⟩), rfl, rfl,
      fun i hi => wordsAt_row _ _ (hi.trans (by cases a <;> decide))⟩
  | set_decrypt a k hk =>
    exact ⟨(⟨(u.state.vg.gpr .x0).setWidth 32⟩, ⟨wordsAt u.state.vg.mem (baseKey s.state),
      ⟨u.state.vg.mem.read (baseKey s.state + 240) 4⟩⟩), rfl, rfl,
      fun i hi => wordsAt_row _ _ (hi.trans (by cases a <;> decide))⟩
  | encrypt h b => exact ⟨_, aes.loadBytes_bytesOf _⟩
  | decrypt h b => exact ⟨_, aes.loadBytes_bytesOf _⟩
  | ctr h iv blocks hn => exact blocks_read _ _ blocks
  | cbc h iv blocks bytes len hn =>
    obtain ⟨r, out⟩ := blocks_read u.state.vg.mem (s.state.vg.gpr .x0) blocks
    exact ⟨(r, iv), out⟩

end rind.aarch64.vpaes
