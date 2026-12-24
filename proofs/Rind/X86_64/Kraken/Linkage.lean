module
public import Rind.X86_64.Kraken.Stack
public import Rind.X86_64.Kraken.Table
public import Rind.X86_64.Kraken.Static
public import VerifiedGarbage.TCB.Sig

/-!
# The linked layout of a routine's symbols, statics and stack

`Linkage.Holds` is what a routine needs of its entry state to run any
instruction that names a symbol, reads a static or moves the stack pointer.
Its part about statics is VG's own calling convention (`Abi.withConsts`).
`Exec.keeps` carries it to every later state, so a routine establishes it
once.
-/

@[expose] public section
namespace Rind.X86_64.Ground

/-- What code asks of its linkage: the symbols it names, the immutable statics
whose words its instructions carry, and whether it moves the stack pointer. -/
structure Needs where
  symbols : List String := []
  statics : List (String × List (BitVec 64)) := []
  stack : Bool := false

/-- Those needs with the address the linker gives each name. -/
structure Linkage extends Needs where
  addr : String → VG.Addr

def Linkage.regions (L : Linkage) : List VG.Region := VG.Abi.constRegions L.addr L.statics

structure Linkage.Holds (L : Linkage) (base : DataMem) (s : State) : Prop where
  symbols : ∀ n ∈ L.symbols, s.vg.syms n = L.addr n
  named : ∀ c ∈ L.statics, s.vg.syms c.1 = L.addr c.1
  readable : ∀ r ∈ L.regions, r ∈ s.vg.rd
  words : VG.Abi.constsHeld s.vg.mem L.addr L.statics
  fits : ∀ r ∈ L.regions, r.base.toNat + r.len ≤ 2 ^ 64
  apart : ∀ r ∈ L.regions, ∀ w ∈ reach s, r.Disjoint w
  mapped : L.stack = true → Mapped base s

variable {L : Linkage} {base : DataMem} {s t : State} {name : String} {ws : List (BitVec 64)}

theorem Linkage.region (h : (name, ws) ∈ L.statics) :
    ⟨L.addr name, 8 * ws.length⟩ ∈ L.regions := List.mem_map.mpr ⟨_, h, rfl⟩

theorem Linkage.Holds.keeps (h : L.Holds base s) (k : Keeps s t) : L.Holds base t where
  symbols n hn := by rw [k.syms]; exact h.symbols n hn
  named c hc := by rw [k.syms]; exact h.named c hc
  readable r hr := by rw [k.rd]; exact h.readable r hr
  words := by
    rintro ⟨name, ws⟩ hc i hi
    have region := Linkage.region hc
    have fits := h.fits _ region
    rw [← h.words _ hc i hi]
    refine k.mem.readW (r := ⟨L.addr name, 8 * ws.length⟩) ?_ (h.apart _ region) (by decide)
    simp only [VG.Region.Contains] at fits ⊢ hi
    bv_omega
  fits := h.fits
  apart r hr w hw x hx hx' :=
    let ⟨w', hw', c⟩ := k.reach x ⟨w, hw, hx'⟩
    h.apart r hr w' hw' x hx c
  mapped m := (h.mapped m).keeps k

theorem Linkage.Holds.exec (h : L.Holds base s) {i : Instr} (e : Rind.X86_64.exec i s = some t) :
    L.Holds base t := h.keeps (exec_keeps e)

private theorem readBit (m : VG.Mem) (a : VG.Addr) (n i : Nat) :
    (m.read a n).getLsbD i =
      (decide (i < 8 * n) && (m (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)) := by
  induction n generalizing a i with
  | zero => simp [VG.Mem.read]
  | succ n ih =>
    simp only [VG.Mem.read]
    rw [BitVec.getLsbD_append]
    split
    · rename_i lt
      rw [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
      simp [show i < 8 * (n + 1) by omega]
    · rename_i ge
      rw [ih, show (i - 8) % 8 = i % 8 by omega,
        show a + 1 + BitVec.ofNat 64 ((i - 8) / 8) = a + BitVec.ofNat 64 (i / 8) by
          rw [show i / 8 = 1 + (i - 8) / 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]; rfl]
      congr 1
      simp only [decide_eq_decide]
      omega

/-- A read of twice the width is its two halves, the low one first in memory. -/
theorem readHalves {w : Nat} (hw : w % 8 = 0) (m : VG.Mem) (a : VG.Addr) :
    m.readW a (w + w) = m.readW (a + BitVec.ofNat 64 (w / 8)) w ++ m.readW a w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  simp only [VG.Mem.readW, BitVec.getLsbD_setWidth, readBit]
  split
  · simp [show i < 8 * (w / 8) by omega, show i < 8 * ((w + w) / 8) by omega, *]
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show w / 8 + (i - w) / 8 = i / 8 by omega,
      show (i - w) % 8 = i % 8 by omega]
    simp [show i - w < 8 * (w / 8) by omega, show i < 8 * ((w + w) / 8) by omega,
      show i - w < w by omega, hi]

section Reads
variable (h : L.Holds base s) (hc : (name, ws) ∈ L.statics) {i : Nat}
include h hc

private theorem allowed {n : Nat} (hi : 8 * i + n ≤ 8 * ws.length) :
    VG.InRegions (s.vg.rd ++ s.vg.wr) (L.addr name + BitVec.ofNat 64 (8 * i)) n := by
  have region := Linkage.region hc
  have fits := h.fits _ region
  refine ⟨_, List.mem_append_left _ (h.readable _ region), ?_⟩
  simp only [VG.Region.Contains] at fits ⊢
  have back : L.addr name + BitVec.ofNat 64 (8 * i) - L.addr name = BitVec.ofNat 64 (8 * i) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [back, BitVec.toNat_ofNat]
  have := Nat.mod_le (8 * i) (2 ^ 64)
  omega

private theorem word (hi : i < ws.length) :
    s.vg.mem.readW (L.addr name + BitVec.ofNat 64 (8 * i)) 64 = ws.getD i 0 := h.words _ hc i hi

private theorem pair (hi : i + 2 ≤ ws.length) :
    s.vg.mem.readW (L.addr name + BitVec.ofNat 64 (8 * i)) 128 = ws.getD (i + 1) 0 ++ ws.getD i 0 := by
  refine (readHalves (w := 64) (by decide) _ _).trans ?_
  rw [word h hc (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
    show 8 * i + 64 / 8 = 8 * (i + 1) by omega, word h hc (by omega)]

private theorem four (hi : i + 4 ≤ ws.length) :
    s.vg.mem.readW (L.addr name + BitVec.ofNat 64 (8 * i)) 256 =
      (ws.getD (i + 2 + 1) 0 ++ ws.getD (i + 2) 0) ++ (ws.getD (i + 1) 0 ++ ws.getD i 0) := by
  refine (readHalves (w := 128) (by decide) _ _).trans ?_
  rw [pair h hc (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
    show 8 * i + 128 / 8 = 8 * (i + 2) by omega, pair h hc (by omega)]

private theorem eight (hi : i + 8 ≤ ws.length) :
    s.vg.mem.readW (L.addr name + BitVec.ofNat 64 (8 * i)) 512 =
      ((ws.getD (i + 4 + 2 + 1) 0 ++ ws.getD (i + 4 + 2) 0) ++ (ws.getD (i + 4 + 1) 0 ++ ws.getD (i + 4) 0)) ++
        ((ws.getD (i + 2 + 1) 0 ++ ws.getD (i + 2) 0) ++ (ws.getD (i + 1) 0 ++ ws.getD i 0)) := by
  refine (readHalves (w := 256) (by decide) _ _).trans ?_
  rw [four h hc (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
    show 8 * i + 256 / 8 = 8 * (i + 4) by omega, four h hc (by omega)]

theorem Linkage.Holds.load64 (hi : i + 1 ≤ ws.length) :
    s.vg.load64 (L.addr name + BitVec.ofNat 64 (8 * i)) = some (ws.getD i 0) := by
  rw [VG.X86_64.State.load64, ite_eq_left (allowed h hc (by omega)), word h hc hi]

theorem Linkage.Holds.load128 (hi : i + 2 ≤ ws.length) :
    s.vg.load128 (L.addr name + BitVec.ofNat 64 (8 * i)) = some (ws.getD (i + 1) 0 ++ ws.getD i 0) := by
  rw [VG.X86_64.State.load128, ite_eq_left (allowed h hc (by omega)), pair h hc hi]

theorem Linkage.Holds.load256 (hi : i + 4 ≤ ws.length) :
    s.vg.load256 (L.addr name + BitVec.ofNat 64 (8 * i)) =
      some ((ws.getD (i + 2 + 1) 0 ++ ws.getD (i + 2) 0) ++ (ws.getD (i + 1) 0 ++ ws.getD i 0)) := by
  rw [VG.X86_64.State.load256, ite_eq_left (allowed h hc (by omega)), four h hc hi]

theorem Linkage.Holds.load512 (hi : i + 8 ≤ ws.length) :
    s.vg.load512 (L.addr name + BitVec.ofNat 64 (8 * i)) =
      some (((ws.getD (i + 4 + 2 + 1) 0 ++ ws.getD (i + 4 + 2) 0) ++ (ws.getD (i + 4 + 1) 0 ++ ws.getD (i + 4) 0)) ++
        ((ws.getD (i + 2 + 1) 0 ++ ws.getD (i + 2) 0) ++ (ws.getD (i + 1) 0 ++ ws.getD i 0))) := by
  rw [VG.X86_64.State.load512, ite_eq_left (allowed h hc (by omega)), eight h hc hi]

/-- The entry contract gives every table step its image. -/
theorem Linkage.Holds.table : TableAt s.vg name ws := by
  intro m hm
  rw [h.named _ hc] at hm
  generalize ho : tableOffset s.vg m = o
  have ea (aligned : o % 8 = 0) : s.vg.ea m = L.addr name + BitVec.ofNat 64 (8 * (o / 8)) := by
    rw [show 8 * (o / 8) = o by omega, ← ho, tableOffset, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      ← hm, BitVec.add_comm, BitVec.sub_add_cancel]
  have off : (s.vg.ea m - s.vg.gpr m.base).toNat = o := ho
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rintro ⟨aligned, fits⟩
    simp only [tableImage, off]
    rw [ea aligned]
    first
    | exact h.load64 hc fits
    | exact h.load128 hc fits
    | exact h.load256 hc fits
    | exact h.load512 hc fits

theorem Linkage.Holds.static : StaticAt s.vg name ws := by
  have base := h.named _ hc
  dsimp only at base
  constructor <;> intro v hv <;> rw [base]
  · unfold static128 at hv
    split at hv <;> cases hv
    simpa using h.load128 hc (i := 0) ‹_›
  · unfold static256 at hv
    split at hv <;> cases hv
    have full := h.load256 hc (i := 0) ‹_›
    simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.zero_add] at full
    rw [full]
    exact congrArg some (BitVec.append_assoc' (x₁ := ws.getD 3 0 ++ ws.getD 2 0) (x₂ := ws.getD 1 0) (x₃ := ws.getD 0 0))

end Reads

/-- info: 'Rind.X86_64.Ground.Linkage.Holds.table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Linkage.Holds.table

end Rind.X86_64.Ground
