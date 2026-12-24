import Rind.X86_64.CopyRowSpec
import Rind.X86_64.S2nNist
import Rind.X86_64.Generated.S2nBignum
import Rind.X86_64.Generated.S2nRsa
open Aeneas Aeneas.Std rind.spec

/-! `admin/prove lean` checks this file: a hand-written statement that says
more than its generated axiom does not follow from it. Without its bound on
the inputs' product, `bignum_montmul_p256_spec` would claim a Montgomery
product s2n-bignum's theorem does not give, and the proof the theorem uses
fails. The same proof of the statement with its bound succeeds, so the
failure is the dropped bound's. -/

namespace rind.x86_64

example (z x y : Std.Array U64 4#usize) :
    low.x86_64.bignum_montmul_p256.bignum_montmul_p256 z x y ⦃ r =>
      wordsNat x.val * wordsNat y.val ≤ 2 ^ 256 * p256 →
        wordsNat r.val = p256RInv * wordsNat x.val * wordsNat y.val % p256 ⦄ := by
  simpa only [Nat.mul_assoc] using bignum_montmul_p256_spec_generated z x y

set_option linter.unusedVariables false in
example (z x y : Std.Array U64 4#usize) : True := by
  fail_if_success
    have : low.x86_64.bignum_montmul_p256.bignum_montmul_p256 z x y ⦃ r =>
        wordsNat r.val = p256RInv * wordsNat x.val * wordsNat y.val % p256 ⦄ := by
      simpa only [Nat.mul_assoc] using bignum_montmul_p256_spec_generated z x y
  trivial

-- The unchecked multiply needs every word its block reads. Changing
-- only the input length from 16 to 15 must break the application.
example (z x y : Slice U64) (t : Std.Array U64 32#usize)
    (hz : z.length = 32) (hx : x.length = 16) (hy : y.length = 16) :
    low.x86_64.bignum_kmul_16_32.bignum_kmul_16_32_unchecked z x y t ⦃ r =>
      r.1.length = z.length ∧ wordsNat r.1.val = wordsNat x.val * wordsNat y.val ⦄ := by
  apply bignum_kmul_16_32_unchecked_spec_generated <;> assumption

set_option linter.unusedVariables false in
example (z x y : Slice U64) (t : Std.Array U64 32#usize)
    (hz : z.length = 32) (hx : x.length = 15) (hy : y.length = 16) : True := by
  fail_if_success
    have : low.x86_64.bignum_kmul_16_32.bignum_kmul_16_32_unchecked z x y t ⦃ r =>
        r.1.length = z.length ∧ wordsNat r.1.val = wordsNat x.val * wordsNat y.val ⦄ := by
      apply bignum_kmul_16_32_unchecked_spec_generated <;> assumption
  trivial

/-! No `CallDesc` describes a call that cannot happen. Such a call has no entry
state, so its ABI axiom would prove `False` (kixel-ai/rind#2552). -/

section
open abi sysv

-- Two slices under 2^64 bytes need not fit in memory beside the row copy's frame.
example (z table : Slice U64) (hz : z.length = 2 ^ 60) (ht : table.length = 2 ^ 60) :
    8 * z.length < 2 ^ 64 ∧ 8 * table.length < 2 ^ 64 ∧ ∀ d : CallDesc (Slice U64), d.stack = 16 →
      ∀ rest, d.args ≠ (.rdi, .refMut (bytes z)) :: (.rsi, .ref (bytes table)) :: rest := by
  refine ⟨by omega, by omega, fun d stack rest args => ?_⟩
  have fits := d.fits.2
  simp only [stack, args, Arg.room, List.map_cons, List.sum_cons, slice_length, size_u64] at fits
  change z.val.length = _ at hz
  change table.val.length = _ at ht
  omega

-- 2^64 - 48 bytes and 40 bytes fit in memory, but not both at multiples of 32, on either target.
example {R α} [Layout α] (d : Operands R α) (r s : R) (a b : List (BitVec 8)) (ha : a.length = 2 ^ 64 - 48)
    (hb : b.length = 40) : d.args ≠ [(r, .refMut a 32), (s, .ref b 32)] := by
  intro args
  have fits := d.fits.2
  simp only [args, Arg.room, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha, hb, PNat.val_ofNat] at fits
  omega

local instance (n : Nat) : Layout {bs : List (BitVec 8) // bs.length = n} := ⟨(·.1)⟩
example (a b : List (BitVec 8)) (ha : a.length = 2 ^ 64 - 48) (hb : b.length = 40) :
    ∃ d : CallDesc {bs : List (BitVec 8) // bs.length = a.length}, d.args = [(.rdi, .refMut a), (.rsi, .ref b)] :=
  ⟨{ args := [(.rdi, .refMut a), (.rsi, .ref b)], clobbers := []
     fits := by
      simp only [Arg.room, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha, hb, PNat.val_ofNat]
      omega
     onto := fun m gpr => ⟨⟨contents m (refMuts [(.rdi, .refMut a), (.rsi, .ref b)] gpr),
      by simp [refMuts, contents, memoryBytes]⟩, rfl⟩ }, rfl⟩

-- A call that returns a register writes no buffer, which `Unit` could not hold.
example (d : CallDesc Unit) (r : VG.X86_64.Reg) (bs : List (BitVec 8)) (al : ℕ+)
    (h : (r, .refMut bs al) ∈ d.args) : bs = [] := by
  obtain ⟨_, e⟩ := d.onto (fun _ => 0) (fun _ => 0)
  have := List.flatMap_eq_nil_iff.mp (Eq.symm e) ⟨0, bs.length⟩ (List.mem_filterMap.mpr ⟨_, h, rfl⟩)
  simpa [memoryBytes] using this

-- A description that does not mention the vector registers or masks keeps them all.
example (o : Operands VG.X86_64.Reg Unit) (rsp) :
    let d : CallDesc Unit := { o with rsp }
    (d.low, d.high, d.masks) = (false, false, false) := rfl

end

end rind.x86_64
