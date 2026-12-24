module
public import Rind.Aarch64.Sha1NohwRounds
@[expose] public section

namespace rind.aarch64.sha1Nohw
open ArmPilot VG rind.spec holSha1

theorem one {f : Fields} {s u : Machine} (e : execute f s = some u)
    (br : f.branch = false) (pc : u.pc = s.pc) :
    line [f] s = some { u with pc := s.pc + 4 } := by
  simp [line, e, br, pc]

def splitPair (t : Nat) := Fields.ubfm (reg (slot (t+1))) (reg (slot t)) 63 32 1 2 1

theorem split_ok (s : Machine) (t : Nat) (a b : W) (h : s.x (slot t).val = b ++ a) :
    line [splitPair t] s = some (setW s (slot (t+1)) b) := by
  refine one (s := s) (f := splitPair t) (u := put s (slot (t+1)) b) ?_ rfl rfl
  simp only [splitPair, execute, run, decode_ubfm_aarch64_instrs_integer_bitfield,
    execute_aarch64_instrs_integer_bitfield, X_read, X_set, regVal, regOk]
  let mask := 0xffffffff#64
  change some (s.writeX (slot (t+1)).val
    ((0 &&& ~~~mask) ||| (((0 &&& ~~~(-1#64)) ||| (ROR (s.x (slot t).val) 32 &&& (-1#64))) &&& mask))) = _
  rw [h]
  apply congrArg (fun v => some (s.writeX (slot (t+1)).val v))
  unfold ROR mask
  simp only [show Nat.mod 32 64 = 32 by rfl, show 64 - 32 = 32 by rfl]
  bv_decide

def loadPair (t : Nat) :=
  Fields.ldur (reg (slot (t+2))) 1 (.ofNat 9 (448+4*(t+2))) 1 3

def offset (p : Addr) (i : Nat) := p + BitVec.ofNat 64 (4*i)

def fetched (s : Machine) (p : Addr) (j : Nat) : Machine :=
  { s.writeX (slot j).val (readLE s.mem (offset p j) 8) with
    trace := s.trace ++ [offset p j], pc := s.pc + 4 }

theorem load_ok (s : Machine) (p : Addr) (t : Nat) (ht : t < 13) (hp : s.x 1 = p + 64) :
    line [loadPair t] s = some (fetched s p (t+2)) := by
  have eff : execute (loadPair t) s =
      some { s.writeX (slot (t+2)).val
        (readLE s.mem ((s.x 1).setWidth 64 + sign_extend (.ofNat 9 (448+4*(t+2))) 64) 8) with
          trace := s.trace ++ [(s.x 1).setWidth 64 + sign_extend (.ofNat 9 (448+4*(t+2))) 64] } := by
    simp only [loadPair, execute, run, decode_ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
      execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
      execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, X_read, X_set, regVal, regOk]
    rfl
  have addr : (s.x 1).setWidth 64 + sign_extend (.ofNat 9 (448+4*(t+2))) 64 = offset p (t+2) := by
    rw [hp, BitVec.setWidth_eq, BitVec.add_assoc]
    unfold offset
    congr 1
    have eq : ∀ i : Fin 13, 64 + sign_extend (.ofNat 9 (448+4*(i.val+2))) 64 = BitVec.ofNat 64 (4*(i.val+2)) := by decide +kernel
    exact eq ⟨t,ht⟩
  rw [addr] at eff
  exact one eff rfl rfl

def inputWords (m : Mem) (p : Addr) := rind.spec.words ((elements p 1 64).map m)

theorem word_eq (m : Mem) (p : Addr) (i : Nat) (hi : i < 16) :
    msgSchedule (inputWords m p) i =
      be32 (m (offset p i)) (m (offset p i + 1)) (m (offset p i + 2)) (m (offset p i + 3)) := by
  rw [msgSchedule_lt _ hi]
  unfold inputWords rind.spec.words elements offset
  simp (disch := omega) only [List.getElem!_eq_getElem?_getD, List.getElem?_map,
    List.length_map, List.length_range, List.getElem?_range, Option.map_some,
    Option.getD_some, Nat.one_mul, BitVec.ofNat_add, BitVec.add_assoc]
  rfl


end rind.aarch64.sha1Nohw
