module
import all ArmPilot.Scope
public import Rind.Aarch64.AesCbc
public import Rind.Aarch64.AsmFrame
public import Rind.Aarch64.SailCall
@[expose] public section

/-! # The AES instructions' routines on Arm's Sail model, from the loaded words through RET -/

open VG VG.AArch64 ArmPilot.Routine Rind.AArch64.AesBlock rind.vale rind.simd
open rind.aarch64.asm rind.aarch64.taint

namespace rind.aarch64.aesBlock

/-- The registers that every AES routine keeps to. -/
abbrev Keeps (s t : S) : Prop := Frame s t ctrVectors ctrGprs

private theorem Keeps.link {s t : S} (h : Keeps s t) : t.vg.gpr .x30 = s.vg.gpr .x30 := h.gpr .x30 (by decide)

private theorem keeps {is : List Ins} {s t : S} {l} (h : is.all (writesOnly ctrVectors ctrGprs) = true)
    (e : VG.Exec I (.block is) s l t) : Keeps s t := block_frame h e

/-- x0 holds the block and x1 the round keys. -/
structure BlockPre (dec : Bool) (n : Nat) (p : BitVec 128 × List (BitVec 128)) (s : S) : Prop where
  length : p.2.length = n + 1
  block : s.vg.load (s.vg.gpr .x0) 16 = some p.1
  keys : Keys s p.2
  out : InRegions s.vg.wr (s.vg.gpr (dest dec)) 16

theorem block_sail (dec : Bool) {n : Nat} (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    SailContract (prog dec n) (Agree [] ⟨if dec then 3 else 7, false⟩) (BlockPre dec n) fun p s t =>
      t.vg.mem = s.vg.mem.write (s.vg.gpr (dest dec)) 16 (result dec n p.1 p.2) ∧ Keeps s t := by
  refine sailContract ?_ ?_ ?_ (fun p s h => ?_) (fun _ _ _ h => h.2.link) (constant_time dec n hn)
  iterate 3 (rcases hn with rfl | rfl | rfl <;> cases dec <;> decide +kernel)
  obtain ⟨t, tr, run, mem⟩ := correct dec n hn s p.1 p.2 h.length h.block h.keys h.out
  exact ⟨tr, t, run, mem, keeps (by rcases hn with rfl | rfl | rfl <;> cases dec <;> decide +kernel) run⟩

/-- x0 holds the round keys, which the routine inverts in place. -/
structure InvertPre (alg : Algorithm) (rk : List (BitVec 128)) (s : S) : Prop where
  keys : ∀ i ≤ nr alg, s.vg.load (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16 = some rk[i]!
  out : ∀ i ≤ nr alg, InRegions s.vg.wr (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16

theorem invert_sail (alg : Algorithm) :
    SailContract (invert (nr alg)) (Agree [] ⟨1, false⟩) (InvertPre alg) fun rk s t =>
      t.vg.mem = writeKeys s.vg.mem (s.vg.gpr .x0) (eqInvRoundKeys alg rk).reverse (nr alg + 1) ∧ Keeps s t := by
  refine sailContract ?_ ?_ ?_ (fun rk s h => ?_) (fun _ _ _ h => h.2.link) (invert_constant_time alg)
  iterate 3 (cases alg <;> decide +kernel)
  obtain ⟨t, tr, run, -, mem⟩ := invert_correct alg s rk h.keys h.out
  exact ⟨tr, t, run, mem, keeps (by cases alg <;> decide +kernel) run⟩

def schedule : Algorithm → Prog I
  | .AES_128 => schedule128
  | .AES_192 => schedule192
  | .AES_256 => schedule256

/-- What the key schedules load after the key's first 16 bytes. -/
def Tail (key : List (BitVec 8)) (s : S) : Algorithm → Prop
  | .AES_128 => True
  | .AES_192 => s.vg.load (s.vg.gpr .x0 + BitVec.ofNat 64 16) 8 =
      some ((seqNat8ToSeqNat32LE key)[5]! ++ (seqNat8ToSeqNat32LE key)[4]!)
  | .AES_256 => s.vg.load (s.vg.gpr .x0 + BitVec.ofNat 64 16) 16 = some (leBytesToQuad32 (key.drop 16))

/-- x0 holds the key, and x1 points to room for the round keys. -/
structure ExpandPre (alg : Algorithm) (key : List (BitVec 8)) (s : S) : Prop where
  length : key.length = 4 * nk alg
  head : s.vg.load (s.vg.gpr .x0) 16 = some (leBytesToQuad32 key)
  tail : Tail key s alg
  out : ∀ i ≤ nr alg, InRegions s.vg.wr (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16

theorem expand_sail (alg : Algorithm) :
    SailContract (schedule alg) (Agree [] ⟨3, false⟩) (ExpandPre alg) fun key s t =>
      t.vg.mem = writeKeys s.vg.mem (s.vg.gpr .x1) (keyToRoundKeys alg (seqNat8ToSeqNat32LE key)) (nr alg + 1) ∧
        Keeps s t := by
  refine sailContract ?_ ?_ ?_ (fun key s h => ?_) (fun _ _ _ h => h.2.link) ?_
  iterate 3 (cases alg <;> decide +kernel)
  · have run : ∃ t tr, VG.Exec I (schedule alg) s tr t ∧ t.vg.mem = writeKeys s.vg.mem (s.vg.gpr .x1)
        (keyToRoundKeys alg (seqNat8ToSeqNat32LE key)) (nr alg + 1) := by
      cases alg
      · exact expand_correct s key h.length h.head h.out
      · exact expand192_correct s key h.length h.head h.tail h.out
      · exact expand256_correct s key h.length h.head h.tail h.out
    obtain ⟨t, tr, run, mem⟩ := run
    refine ⟨tr, t, run, mem, ?_⟩
    cases alg <;> exact keeps (by decide +kernel) run
  · cases alg
    exacts [expand_constant_time, expand192_constant_time, expand256_constant_time]

/-- `Ctr8Pre` for some round keys and chunk count. -/
abbrev Ctr8Entry (n : Nat) (p : List (BitVec 128) × Nat) : S → Prop := Ctr8Pre n p.1 p.2

theorem ctr8_sail {n : Nat} (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    SailContract (ctr8 n) (Agree [] ⟨15, false⟩) (Ctr8Entry n) fun p =>
      Ctr8Post n p.1 p.2 := by
  refine sailContract ?_ ?_ ?_ (fun p s h => ?_) (fun _ _ _ h => Keeps.link h.frame) (ctr8_constant_time n hn)
  iterate 3 (rcases hn with rfl | rfl | rfl <;> decide +kernel)
  obtain ⟨t, tr, run, post⟩ := ctr8_correct h
  exact ⟨tr, t, run, post⟩

def cbc (dec : Bool) (n : Nat) : Prog I := if dec then cbcDec n else cbcEnc n

/-- `CbcPre` for some run of `n` rounds and block count. -/
abbrev CbcEntry (n : Nat) (p : Cbc × Nat) (s : S) : Prop := p.1.n = n ∧ CbcPre p.1 p.2 s

theorem cbc_sail (dec : Bool) {n : Nat} (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    SailContract (cbc dec n) (Agree [] ⟨15, false⟩) (CbcEntry n) fun p => CbcPost dec p.1 p.2 := by
  refine sailContract ?_ ?_ ?_ (fun p s h => ?_) (fun _ _ _ h => h.frame.gpr .x30 (by decide)) ?_
  iterate 3 (rcases hn with rfl | rfl | rfl <;> cases dec <;> decide +kernel)
  · obtain ⟨rfl, h⟩ := h
    cases dec
    · obtain ⟨t, tr, run, post⟩ := cbcEnc_correct h
      exact ⟨tr, t, run, post⟩
    · obtain ⟨t, tr, run, post⟩ := cbcDec_correct h
      exact ⟨tr, t, run, post⟩
  · cases dec
    exacts [cbcEnc_constant_time n hn, cbcDec_constant_time n hn]

end rind.aarch64.aesBlock
