module
public import Rind.Aarch64.Generated.VgLinked
public import Rind.Aarch64.VgCall
@[expose] public section

namespace rind.aarch64

def rsaPrecomputeSig : VG.Sig where
  params := [("pre", .slice true .u64 "pre_len"), ("n", .slice false .u8 "n_len"),
    ("scratch", .slice true .u64 "scratch_len")]
  ret := some .u32

def rsaPrecomputeInputs := leakage.inputs VG.AArch64.abi 0 rsaPrecomputeSig
  (fun _ i _ j _ k _ => (64 ≤ j.toNat ∧ j.toNat ≤ 1024) ∧
    i.toNat = 2 * ((j.toNat + 7) / 8) ∧ 8 * ((j.toNat + 7) / 8) + 48 ≤ k.toNat)
  (some fun _ _ n len _ _ m => (memoryBytes m n len.toNat).map (·.toNat))

def rsaWordsAt (m : VG.Mem) (p : VG.Addr) (n : Nat) :=
  (List.range n).map fun i => m.readW (p + BitVec.ofNat 64 (8 * i)) 64

/-- The modulus and Montgomery R² as little-endian limbs, or rejection. -/
def rsaPrecompute (bs : List (BitVec 8)) : Option (List (BitVec 64)) :=
  let n := bs.foldl (fun x b => 256 * x + b.toNat) 0
  let w := (bs.length + 7) / 8
  let limbs := fun (x : Nat) => (List.range w).map fun i => BitVec.ofNat 64 (x / 2 ^ (64 * i))
  if n % 2 == 1 && 2 ^ 511 ≤ n && n < 2 ^ 8192 && 256 ^ (bs.length - 1) ≤ n then
    some (limbs n ++ limbs (2 ^ (128 * w) % n))
  else none

def rsaPrecomputePost (s u : VG.AArch64.isa.State) : Prop :=
  let v := (VG.AArch64.abi.ret u).setWidth 32
  let out := rsaWordsAt u.mem (s.gpr .x0) (s.gpr .x1).toNat
  match rsaPrecompute (memoryBytes s.mem (s.gpr .x2) (s.gpr .x3).toNat) with
  | some ws => v = 1 ∧ out = ws
  | none => v = 0 ∧ out = List.replicate (s.gpr .x1).toNat 0

def RsaPrecomputeExec : Prop :=
  ArmPilot.Routine.VgRuns rsaPrecomputeCode 0 rsaPrecomputeInputs.pre rsaPrecomputePost

end rind.aarch64
