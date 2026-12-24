module
public import ArmPilot.Address
public import ArmPilot.Forward
public import ArmPilot.Generated.Execute

/-! Loaded code and the Sail machine's own run over it, without the lifts
that relate those runs to the models. -/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

/-- Executable words and the ABI clobbers at each linker veneer. -/
structure Image where
  symbols : String → Addr
  fetch : Addr → Option (BitVec 32)
  veneerAt : Addr → Option Addr
  ip0 : Machine → Addr
  ip1 : Machine → Addr
  nzcv : Machine → BitVec 4

/-- Word offsets relative to the function entry, with wrapping PC arithmetic. -/
def wordPc (p : Addr) : Nat → Addr
  | 0 => p
  | i+1 => wordPc p i + 4

/-- The printer appends RET to functions only. Inline blocks stop at the
first word of their continuation, which the caller owns. -/
structure Object where
  emitted : Option (List Nat × List Reloc)

instance : Coe (Prog isa) Object := ⟨fun c => ⟨function c⟩⟩

/-- An inline block's words, without a RET. -/
def inlineObject (c : Prog isa) : Object := ⟨layout c 0⟩

/-- The object word and relocation at the corresponding byte offset. -/
def site (c : Object) (i : Nat) : Option (Nat × Option Reloc) := do
  let (ws, rs) ← c.emitted
  return (← ws[i]?, rs.find? (·.off == 4*i))

/-- Both halves of the address refer to the same symbol and addend. -/
abbrev AddressAt (c : Object) (i : Nat) (d : AArch64.Reg) (name : String) (off : Nat) : Prop :=
    site c i = some (0x90000000 ||| d.index, some ⟨4*i, "R_AARCH64_ADR_PREL_PG_HI21", name, off⟩) ∧
    site c (i+1) = some (0x91000000 ||| d.index <<< 5 ||| d.index,
      some ⟨4*i+4, "R_AARCH64_ADD_ABS_LO12_NC", name, off⟩)

/-- Image obligations for plain code and static addresses, independent of
calls. Each address pair may be linked as relocated or relaxed. -/
structure LoadedCode (im : Image) (c : Object) (p : Addr) : Prop where
  plain : ∀ i w, site c i = some (w, none) → im.fetch (wordPc p i) = some (.ofNat 32 w)
  address : ∀ i (d : AArch64.Reg) name off,
    AddressAt c i d name off →
    ∃ w w', AddressWords d (wordPc p i) (im.symbols name + BitVec.ofNat 64 off) w w' ∧
      im.fetch (wordPc p i) = some w ∧ im.fetch (wordPc p (i+1)) = some w'

/-- `LoadedCode` whose every BL reaches its callee without a linker veneer:
its 26-bit field is the signed offset in words from its own PC. -/
structure LinkedCode (im : Image) (c : Object) (p : Addr) : Prop extends LoadedCode im c p where
  call : ∀ i name, site c i = some (0x94000000, some ⟨4*i, "R_AARCH64_CALL26", name, 0⟩) →
    ∃ off : BitVec 26, im.fetch (wordPc p i) = some (0b100101#6 ++ off) ∧
      wordPc p i + (off ++ 0#2).signExtend 64 = im.symbols name

/-- `c` at `p`, and each function it calls, directly or through another, at
its symbol. -/
structure LoadedCalls (im : Image) (c : Prog isa) (p : Addr) : Prop extends LinkedCode im c p where
  callee : ∀ x ∈ c.calls, LinkedCode im x.2 (im.symbols x.1)

/-- `n` steps of the Sail machine from `a`, each executing the word the image
holds at the current PC, with the PCs it fetched. -/
def Image.run (im : Image) : Nat → Machine → Option (List Addr × Machine)
  | 0, a => some ([], a)
  | n+1, a => (im.fetch a.pc).bind fun w => (step execute w a).bind fun b =>
      (im.run n b).map fun (pcs, z) => (a.pc :: pcs, z)

/-- The machine's own run from `a` fetches exactly `pcs` and stops at `z`. -/
def Image.Runs (im : Image) (a : Machine) (pcs : List Addr) (z : Machine) : Prop :=
  im.run pcs.length a = some (pcs, z)

end ArmPilot.Routine
