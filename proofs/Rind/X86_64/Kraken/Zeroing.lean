module
public import Rind.X86_64.Kraken.Grounded
public import RindIsa.X86_64.Zero

/-! The two zeroing loops, in the linked text. -/

@[expose] public section
namespace Rind.X86_64.Ground

set_option maxRecDepth 100000

namespace Zeroing
def Pre (s : State) : Prop := s.vg.wr = [⟨s.vg.gpr .rdi, (s.vg.gpr .rsi).toNat⟩]

def Post (s t : State) : Prop :=
  t.vg.mem = Rind.Zero.wipe s.vg.mem (s.vg.gpr .rdi) (s.vg.gpr .rsi).toNat ∧
    t.vg.gpr .rbx = s.vg.gpr .rbx

/-- A buffer of one byte at the address 0. -/
def start : State where
  vg := { gpr := fun r => if r = .rsi then 1 else 0, cf := none, of := none, zf := none, sf := none,
          mem := fun _ => 0, rd := [], wr := [⟨0, 1⟩] }
  lo := 0

theorem proven (avx : Bool) (s : State) (pre : Pre s) :
    ∃ l t, VG.Exec isa (Rind.X86_64.Zero.prog avx) s l t ∧ Post s t :=
  have ⟨t, l, e, post⟩ := Rind.X86_64.Zero.correct avx s pre
  ⟨l, t, e, post⟩

end Zeroing

theorem zero_bytes (avx : Bool) :
    Grounded {} (Rind.X86_64.Zero.prog avx) Zeroing.Pre Zeroing.Post :=
  grounded (by cases avx <;> decide +kernel) rfl ⟨fun _ h => h, fun _ h => h⟩
    (start := Zeroing.start) ⟨rfl, by decide +kernel⟩ (leaf (by cases avx <;> rfl)) (Zeroing.proven avx)

/-- info: 'Rind.X86_64.Ground.zero_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero_bytes

end Rind.X86_64.Ground
