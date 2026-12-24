module
import Rind.Asm
import VerifiedGarbage.Proof.Framework.Mem
public import Rind.X86_64.VpaesCbc
public import Rind.X86_64.VpaesCtr
@[expose] public section

/-!
# States that the vpaes contracts cover

`Ssse3Witnesses.lean` shows with them that no spec is vacuous, and
`Kraken/Vpaes.lean` that a machine can enter each routine.
-/

namespace Rind.X86_64.Vpaes.Witness
open VG rind.vale
open VG.X86_64 (Reg XReg)

-- Each aligned slot stores one row in little-endian order.
def memory (f : Nat → Quad32) : VG.Mem := fun x =>
  (f (x.toNat / 16)).extractLsb' (8 * (x.toNat % 16)) 8

theorem read (f : Nat → Quad32) (i : Nat) (hi : i < 4096) :
    (memory f).readW (shiftIndex i) 128 = f i := by
  refine Eq.trans ?_ (Mem.readW_writeW_self (memory f) (shiftIndex i) 16 (f i) (by decide))
  unfold Mem.readW
  refine congrArg (BitVec.setWidth 128) ?_
  apply rind.asm.read_congr
  intro k hk
  change k < 16 at hk
  simp only [memory, Mem.writeW, Mem.write, add_sub_cancel_left, BitVec.toNat_ofNat,
    BitVec.setWidth_eq]
  have e : (shiftIndex i + BitVec.ofNat 64 k).toNat = 16 * i + k := by
    simp only [shiftIndex, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e, show (16*i+k)/16 = i by omega, show (16*i+k)%16 = k by omega]
  simp only [Nat.mod_eq_of_lt (show k < 2^64 by omega), ite_eq_left hk]

def rows (keys : Nat → Quad32) (i : Nat) : Quad32 :=
  if i < 52 then row i else if i = 143 then 9 else if 128 ≤ i then keys (i-128) else 0

def stack : Stack := ⟨131072, 0, [⟨4096, 512⟩]⟩

def start (keys : Nat → Quad32) (regs : Reg → Addr)
    (x0 x7 : Quad32 := 0) : State where
  lo := 65536
  vg := { gpr := fun r => if r == .rsp then stack.sp else regs r
          xmm := fun r => match r with
            | .xmm0 => x0 | .xmm7 => x7 | .xmm8 => rcon 0 | .xmm9 => row 2
            | .xmm10 => row 0 | .xmm11 => row 1 | .xmm12 => row 6 | .xmm13 => row 5
            | .xmm14 => row 8 | .xmm15 => row 7 | _ => 0
          syms := fun _ => 0
          cf := none, zf := none, sf := none, of := none
          mem := memory (rows keys), rd := [⟨0, 4096⟩], wr := stack.writes }

theorem tables (keys regs x y) : Tables (start keys regs x y) := by
  intro i hi
  change (0#64 + shiftIndex i).toNat % 16 = 0 ∧ Read _ (0#64 + shiftIndex i) _
  rw [BitVec.zero_add]
  refine ⟨?_, ⟨_, List.mem_cons_self .., ?_⟩, (read _ i (by omega)).trans (ite_eq_left hi)⟩
  · simp only [shiftIndex, BitVec.toNat_ofNat]; omega
  · change (shiftIndex i - 0).toNat + 16 ≤ 4096
    simp only [sub_zero, shiftIndex, BitVec.toNat_ofNat]; omega

def zero := start (fun _ => 0) (fun _ => 0)
theorem hot (keys regs x y) : Hot (start keys regs x y) := ⟨rfl, rfl, rfl, rfl, rfl⟩

abbrev key : List (BitVec 32) := [0, 0, 0, 0]
def window (a b : Quad32) := start (fun _ => 0) (fun _ => 0) a b

-- Static rows occupy bytes 0..831. Both the schedule and the writable
-- buffers are below the return slots, and distinct from each other.
theorem apart {r : Region} (hr : 4096 ≤ r.base.toNat)
    (he : r.base.toNat + r.len ≤ 131072) : Apart 0 r := by
  intro i hi a ha hb
  simp only [Region.Contains, zero_add, shiftIndex, BitVec.toNat_sub, BitVec.toNat_ofNat] at ha hb
  omega

theorem separate {r : Region} (hr : 4096 ≤ r.base.toNat)
    (he : r.base.toNat + r.len ≤ 131072) {p : Addr} {n : Nat}
    (hp : p.toNat + n ≤ 4096) : Region.Disjoint ⟨p, n⟩ r := by
  intro a ha hb
  simp only [Region.Contains, BitVec.toNat_sub] at ha hb
  omega

def cipher (dec : Bool) (d : Addr := 2048) : Cipher :=
  ⟨start (if dec then decKey .AES_128 key else encKey .AES_128 key)
    (fun | .rdx => d | .rcx => 2048 | .r8 => 4128 | .r9 => 1 | _ => 4096),
    stack, .AES_128, key, 2048⟩

theorem bounds (dec d) (r) (hr : r ∈ (cipher dec d).changes) :
    4096 ≤ r.base.toNat ∧ r.base.toNat + r.len ≤ 131072 := by
  change r ∈ [stack.slot, ⟨4096, 512⟩] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> decide

theorem valid (dec d) : (cipher dec d).Valid dec := by
  refine ⟨⟨⟨rfl, rfl⟩, by exact (show 65536 + 8 ≤ 131072 by decide)⟩, tables _ _ _ _, fun r hr =>
    apart (bounds dec d r hr).1 (bounds dec d r hr).2, by exact (show 0 + 832 ≤ 2^64 by decide),
    by exact (show 2048 + 244 ≤ 2^64 by decide), by exact (show InRegions [⟨0,4096⟩] 2288 4 by decide),
    ?_, fun r hr => separate (bounds dec d r hr).1 (bounds dec d r hr).2 (by exact (show 2288 + 4 ≤ 4096 by decide)), ?_⟩
  · change (memory (rows (if dec then decKey .AES_128 key else encKey .AES_128 key))).readW 2288 32 = 9
    cases dec <;> decide +kernel
  intro i hi
  change i ≤ 10 at hi
  have lim : (2048#64 + shiftIndex i).toNat + 16 ≤ 4096 := by
    simp only [shiftIndex, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨⟨⟨⟨0, 4096⟩, List.mem_cons_self .., ?_⟩, ?_⟩,
    fun r hr => separate (bounds dec d r hr).1 (bounds dec d r hr).2 lim⟩
  · change (2048#64 + shiftIndex i - 0).toNat + 16 ≤ 4096
    rwa [sub_zero]
  · have e : 2048#64 + shiftIndex i = shiftIndex (128+i) := by
      simp only [shiftIndex, Nat.mul_add, BitVec.ofNat_add]
    change (memory (rows (if dec then decKey .AES_128 key else encKey .AES_128 key))).readW
      (2048#64 + shiftIndex i) 128 = _
    rw [e, read _ _ (by omega), rows, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
    cases dec <;> rfl

theorem live (dec) : Live (cipher dec) dec (cipher dec).start :=
  ⟨valid .., rfl, ⟨rfl, rfl⟩, fun _ _ => rfl, rfl⟩

def core (dec) := (cipher dec).core (cipher dec).start

theorem ready (dec) : (core dec).Ready ((cipher dec).keys dec) :=
  ⟨(live dec).schedule, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem block (dec) : (cipher dec).Block dec ((cipher dec).start.vg.mem.readW 4096 128) :=
  ⟨valid .., rfl, by rw [VG.X86_64.State.load128, ite_eq_left (by exact (show InRegions ([⟨0,4096⟩] ++ stack.writes) 4096 16 by decide))]; rfl, by exact (show InRegions stack.wr 4096 16 by decide)⟩

def mode (d : Addr) : Mode :=
  let c := cipher false d
  ⟨c, 1, fun _ => c.start.vg.mem.readW 4096 128, c.start.vg.mem.readW 4128 128⟩

theorem modeValid (d) : (mode d).Valid false := by
  refine ⟨valid .., rfl, rfl, by exact (show 16 * 1 < 2^63 by decide), ?_, ?_, ?_, ?_⟩
  · intro i hi
    change i < 1 at hi
    have eq : i = 0 := by omega
    subst i; rfl
  · intro i hi
    change i < 1 at hi
    have eq : i = 0 := by omega
    subst i; exact (show InRegions stack.wr 4096 16 by decide)
  · intro i hi a ha hb
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    change (a - 4096#64).toNat + 1 ≤ 16 at ha
    change (a - (131072#64 - 8#64)).toNat + 1 ≤ 8 at hb
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at ha hb
    omega
  · rw [VG.X86_64.State.load128, ite_eq_left (by exact (show InRegions ([⟨0,4096⟩] ++ stack.writes) 4128 16 by decide))]; rfl

theorem cbcCall : (mode 16).CbcCall false := by
  refine ⟨modeValid 16, rfl, rfl, by decide, ?_⟩
  intro i hi a ha hb
  change i < 1 at hi
  obtain rfl : i = 0 := by omega
  change (a - 4096#64).toNat + 1 ≤ 16 at ha
  change (a - 4128#64).toNat + 1 ≤ 16 at hb
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at ha hb
  omega

end Rind.X86_64.Vpaes.Witness
