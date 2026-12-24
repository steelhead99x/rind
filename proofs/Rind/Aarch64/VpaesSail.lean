module
import all ArmPilot.Scope
public import Rind.Aarch64.RindSail
public import Rind.Aarch64.SailRun
public import Rind.Aarch64.VpaesBlock
public import Rind.Aarch64.VpaesPlacement

@[expose] public section
open VG Rind.AArch64.Vpaes rind.aarch64.asm rind.vale ArmPilot.Routine

namespace ArmPilot.Routine

variable {im : Image} {p : Addr}

/-- A BL's field is `callWord`'s offset, read without a veneer. -/
theorem LinkedCode.direct {c : Prog Rind.AArch64.isa} (h : LinkedCode im c p) : Loaded im.direct c p where
  plain := h.plain
  address := h.address
  call _ _ at' := h.branch at'

/-- A function `c` calls, at its symbol. -/
theorem LoadedCalls.helperOf {c body : Prog Rind.AArch64.isa} {f : String} (h : LoadedCalls im c p)
    (mem : (f, body) ∈ c.calls) : Loaded im.direct body (im.symbols f) :=
  (h.callee _ mem).direct

theorem LoadedCalls.helper {c body : Prog Rind.AArch64.isa} {f : String} {k : Nat}
    (h : LoadedCalls im c p) (at' : c.calls[k]? = some (f, body)) :
    Loaded im.direct body (im.symbols f) :=
  h.helperOf (List.mem_of_getElem? at')

end ArmPilot.Routine

namespace rind.aarch64.vpaes

variable {dec : Bool} {alg : Algorithm} {ks : List Quad32} {s : S} {im : Image}

/-- Resolve both calls and the outer return from the emitted wrapper. -/
private theorem blockThroughRet {p : Addr} (caller : Loaded im (blockCode dec) p)
    (helpers : if dec then DecryptHelpers im else EncryptHelpers im) :
    ThroughRet im (blockCode dec) p := by
  obtain ⟨_, layout, ret⟩ := blockLayout dec caller helpers
  exact (layout.lifts (by cases dec <;> decide +kernel)).routine ret

theorem BlockPre.feed (pre : BlockPre dec alg ks s) (u : ArmPilot.Inputs) :
    BlockPre dec alg ks (ArmPilot.Routine.feed s u) :=
  ⟨⟨pre.constants.readable, pre.constants.row⟩, pre.aligned,
   ⟨pre.schedule.size, pre.schedule.region, pre.schedule.rounds, pre.schedule.key⟩,
   pre.stack, pre.writable, pre.read, pre.write, pre.inputSafe, pre.outputSafe,
   pre.tablesSafe, pre.keySafe⟩

private theorem block_inputs {t b} (pre : BlockPre dec alg ks s)
    (run : Exec I (blockCode dec) s t b) (u : ArmPilot.Inputs) :
    ∃ m, Exec I (blockCode dec) (feed s u) t m ∧ m.vg.gpr .x30 = s.vg.gpr .x30 ∧
      BlockPost dec alg ks s m := by
  obtain ⟨v, m, e, h⟩ := block_run (pre.feed u)
  have pub : Public s (feed s u) := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  have eq := block_ct dec alg _ _ _ _ _ _ ⟨ks, pre⟩ ⟨ks, pre.feed u⟩ pub run e
  exact ⟨m, eq.symm ▸ e, h.abi.1 .x30 (by decide),
    h.result, h.mem, h.abi, h.fp⟩

/-- Termination, AES result, memory frame, ABI preservation and return to
the original link for both encryption and decryption. -/
theorem block_sail {a : ArmPilot.Machine} (caller : Loaded im (blockCode dec) a.pc)
    (helpers : if dec then DecryptHelpers im else EncryptHelpers im)
    (pre : BlockPre dec alg ks s) (rel : ArmPilot.RindRelated s a) (sym : s.vg.syms = im.symbols) :
    ∃ pcs z b, SailExec im a pcs z ∧ ArmPilot.RindRelated b z ∧ z.pc = a.x 30 ∧
      BlockPost dec alg ks s b := by
  obtain ⟨t, b, run, _⟩ := block_run pre
  obtain ⟨_, _, go⟩ := blockThroughRet caller helpers
  obtain ⟨_, _, _, _, path, rb, pc, post, _⟩ :=
    go t (BlockPost dec alg ks s) rel sym rfl (block_inputs pre run)
  exact ⟨_, _, _, path, rb, pc, post⟩

/-- Both runs fetch the same PCs (including each branch and RET) and append
the same element addresses, even for different keys, data and veneer clobbers.
Each returns its own result with the memory and ABI guarantees. -/
theorem block_sail_ct {a b : ArmPilot.Machine} {u : S} {keys : List Quad32}
    (caller : Loaded im (blockCode dec) a.pc)
    (helpers : if dec then DecryptHelpers im else EncryptHelpers im) (pc : b.pc = a.pc)
    (pre : BlockPre dec alg ks s) (other : BlockPre dec alg keys u) (pub : Public s u)
    (rel : ArmPilot.RindRelated s a) (rel' : ArmPilot.RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols) :
    Paired (SailExec im) a b (BlockPost dec alg ks s) (BlockPost dec alg keys u) := by
  obtain ⟨t, _, run, _⟩ := block_run pre
  obtain ⟨v, _, run', _⟩ := block_run other
  obtain rfl := block_ct dec alg _ _ _ _ _ _ ⟨ks, pre⟩ ⟨keys, other⟩ pub run run'
  exact (blockThroughRet caller helpers).paired pc rel rel' sym sym' _ _
    (block_inputs pre run) (block_inputs other run')

/-- When both BLs encode their callees' addresses, the paired calls are the
machines' own word-by-word runs. -/
theorem block_direct {a b : ArmPilot.Machine} {u : S} {keys : List Quad32}
    (loaded : LoadedCalls im (blockCode dec) a.pc) (pc : b.pc = a.pc)
    (pre : BlockPre dec alg ks s) (other : BlockPre dec alg keys u) (pub : Public s u)
    (rel : ArmPilot.RindRelated s a) (rel' : ArmPilot.RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols) :
    Paired im.Runs a b (BlockPost dec alg ks s) (BlockPost dec alg keys u) := by
  refine (block_sail_ct loaded.direct ?_ pc pre other pub rel rel' sym sym').direct
  cases dec
  · exact ⟨loaded.helper (k := 0) rfl, loaded.helper (k := 1) rfl⟩
  · exact ⟨loaded.helper (k := 0) rfl, loaded.helper (k := 1) rfl⟩

end rind.aarch64.vpaes
