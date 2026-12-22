module
public import VerifiedGarbage.TCB.AArch64.Encode

/-! The words a linker leaves for an ADRP/ADD address load. -/

@[expose] public section
namespace ArmPilot
open VG.AArch64

def page (p : VG.Addr) := p &&& ~~~4095
def delta (pc p : VG.Addr) := (p >>> 12) - (pc >>> 12)

/-- The linker inserts the low two and high nineteen bits of the signed
page delta in ADRP and the unsigned byte offset in ADD. -/
def adrpWord (d : Reg) (q : BitVec 21) : BitVec 32 :=
  .ofNat 32 (0x90000000 ||| d.index) |||
    (q.setWidth 32 <<< 29) ||| ((q.setWidth 32 >>> 2) <<< 5)

def loWord (d : Reg) (v : BitVec 12) : BitVec 32 :=
  .ofNat 32 (0x91000000 ||| d.index <<< 5 ||| d.index) ||| (v.setWidth 32 <<< 10)

/-- ADR takes the signed byte offset from its own PC in ADRP's fields. -/
def adrWord (d : Reg) (q : BitVec 21) : BitVec 32 :=
  .ofNat 32 (0x10000000 ||| d.index) |||
    ((q.setWidth 32 &&& 3) <<< 29) ||| ((q.setWidth 32 >>> 2) <<< 5)

/-- The two words a linker leaves at `pc` to load `p` into `d`: ADRP with
the signed page delta from its own PC and ADD with the low twelve bits, or
NOP and ADR, to which lld relaxes such a pair by default when `p` is within
ADR's signed 21-bit reach of the second word. -/
inductive AddressWords (d : Reg) (pc p : VG.Addr) : BitVec 32 → BitVec 32 → Prop
  | relocated : ((delta pc p).setWidth 21).signExtend 64 = delta pc p →
      AddressWords d pc p (adrpWord d ((delta pc p).setWidth 21)) (loWord d (p.setWidth 12))
  | relaxed : ((p - (pc + 4)).setWidth 21).signExtend 64 = p - (pc + 4) →
      AddressWords d pc p 0xd503201f (adrWord d ((p - (pc + 4)).setWidth 21))

end ArmPilot
