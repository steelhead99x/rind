module
public import Rind.X86_64.GcmInitAvx2
public import Rind.X86_64.Mul4xRun
public import Rind.X86_64.VaesRound
public import RindIsa.X86_64.AesGcmAvx2
public import RindIsa.X86_64.AesGcmAvx512
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.vale
open rind.x86_64.mul4x (store128_of)

namespace rind.x86_64.vaes_update

/-- The single push common to all four update kernels claims eight bytes
below the entry stack pointer and saves `r12` there. -/
theorem save_r12 (s : S) (n : Nat) (tail : List Region)
    (hw : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: tail)
    (hsp : 8 ≤ (s.vg.gpr .rsp).toNat)
    (hlo : s.lo.toNat ≤ (s.vg.gpr .rsp - 8).toNat) :
    ∃ out, execBlock I [.push .r12] s = some (out, [.addr (s.vg.gpr .rsp - 8)]) ∧
      out.vg.gpr .rsp = s.vg.gpr .rsp - 8 ∧
      (∀ r ≠ .rsp, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.wr = ⟨s.vg.gpr .rsp - 8, n + 8⟩ :: tail ∧ out.vg.rd = s.vg.rd ∧
      out.lo = s.lo ∧ out.vg.mxcsr = s.vg.mxcsr ∧
      out.vg.mem = s.vg.mem.writeW (s.vg.gpr .rsp - 8) (s.vg.gpr .r12) ∧
      out.vg.mem.readW (s.vg.gpr .rsp - 8) 64 = s.vg.gpr .r12 := by
  let sp := s.vg.gpr .rsp
  change 8 ≤ sp.toNat at hsp
  change s.lo.toNat ≤ (sp - 8).toNat at hlo
  change s.vg.wr = ⟨sp, n⟩ :: tail at hw
  let a : S := { s with vg := { s.vg.setReg .rsp (sp - 8) with wr := ⟨sp - 8, n + 8⟩ :: tail } }
  have hsub : (sp - 8).toNat = sp.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (by exact hsp)]
    rfl
  have he : sp.toNat - (sp - 8).toNat = 8 := by omega
  have hmove : Rind.X86_64.moveSp s (sp - 8) = some a := by
    have hle : (sp - 8).toNat ≤ sp.toNat := by omega
    have hbase : sp = s.vg.gpr .rsp := rfl
    simp only [Rind.X86_64.moveSp, Rind.X86_64.claimed, hw,
      ← hbase, ite_eq_left (And.intro hlo hle), he]
    rfl
  have ha : InRegions a.vg.wr (sp - 8) 8 :=
    ⟨⟨sp - 8, n + 8⟩, by simp [a], by simp [Region.Contains]⟩
  refine ⟨{ a with vg := setMem a.vg (s.vg.mem.writeW (sp - 8) (s.vg.gpr .r12)) }, ?_, rfl,
    fun r hr => by simp [a, hr], rfl, rfl, rfl, rfl, rfl, readW_writeW_self _ _ _⟩
  have hstore := store64_of a.vg (v := s.vg.gpr .r12) ha
  change a.vg.store64 (a.vg.gpr .rsp) _ = _ at hstore
  change Rind.X86_64.moveSp s (s.vg.gpr .rsp - 8) = _ at hmove
  run_block [hmove, hstore, reduceCtorEq, ite_false, Option.bind_some]
  rfl

def finish (acc mask : XReg) : List Ins :=
  [.vg (.vop (.vbin .vpshufb .l128 acc acc mask)),
   .vg (.vmovdquStore .l128 { base := .r12 } acc),
   .vg (.vop .vzeroupper), .pop .r12]

open Rind.X86_64 in
private theorem finish_run (s : S) (code : List Ins) (acc mask : XReg)
    (hcode : code = finish acc mask) (n : Nat) (tail : List Region) (saved : BitVec 64)
    (hm : s.vg.lane mask 0 = 0x000102030405060708090a0b0c0d0e0f#128)
    (hw : s.vg.wr = ⟨s.vg.gpr .rsp, n + 8⟩ :: tail)
    (hsp : (s.vg.gpr .rsp).toNat + 8 < 2 ^ 64)
    (hstore : InRegions s.vg.wr (s.vg.gpr .r12) 16)
    (hsep : 16 ≤ (s.vg.gpr .rsp - s.vg.gpr .r12).toNat ∧
      8 ≤ (s.vg.gpr .r12 - s.vg.gpr .rsp).toNat)
    (hread : s.vg.mem.readW (s.vg.gpr .rsp) 64 = saved) :
    ∃ out trace, execBlock I code s = some (out, trace) ∧
      out.vg.gpr .rsp = s.vg.gpr .rsp + 8 ∧ out.vg.gpr .r12 = saved ∧
      (∀ r ≠ .rsp, r ≠ .r12 → out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.wr = ⟨s.vg.gpr .rsp + 8, n⟩ :: tail ∧ out.vg.rd = s.vg.rd ∧
      out.lo = s.lo ∧ out.vg.mxcsr = s.vg.mxcsr ∧
      out.vg.mem = lose
        (s.vg.mem.writeW (s.vg.gpr .r12) (reverseBytesQuad32 (s.vg.lane acc 0)))
        (s.vg.gpr .rsp) 8 s.vg.unknowns := by
  subst code
  let x := reverseBytesQuad32 (s.vg.lane acc 0)
  let a : G := s.vg.setV .l128 acc x 0
  have hv : (VOp.vbin .vpshufb .l128 acc acc mask).exec s.vg = a := by
    change s.vg.setV .l128 acc (XBinOp.eval .pshufb (s.vg.lane acc 0) (s.vg.lane mask 0)) 0 = a
    rw [hm, vaes.pshufb_bswap]
  have hs : a.store128 (a.ea { base := .r12 }) x = some (setMem a (s.vg.mem.writeW (s.vg.gpr .r12) x)) := by
    simpa [a, State.ea] using store128_of a (v := x) (by simpa [a] using hstore)
  let b : S := { s with vg := (VOp.vzeroupper.exec (setMem a (s.vg.mem.writeW (s.vg.gpr .r12) x))) }
  have hg : b.vg.gpr = s.vg.gpr := rfl
  have hb : b.vg.wr = s.vg.wr := rfl
  have hr : b.vg.load64 (b.vg.gpr .rsp) = some saved := by
    have h : InRegions (b.vg.rd ++ b.vg.wr) (b.vg.gpr .rsp) 8 :=
      ⟨⟨s.vg.gpr .rsp, n + 8⟩, by simp [hb, hw], by simp [hg, Region.Contains]⟩
    rw [load64_of _ h, hg, Option.some.injEq]
    change (s.vg.mem.writeW (s.vg.gpr .r12) x).readW (s.vg.gpr .rsp) 64 = _
    rw [readW_writeW_disj _ _ _ _ _ hsep, hread]
  let sp := s.vg.gpr .rsp
  let c : S := { b with vg := { b.vg.setReg .rsp (sp + 8) with
    wr := ⟨sp + 8, n⟩ :: tail, mem := lose b.vg.mem sp 8 s.vg.unknowns,
    unknowns := fun i => s.vg.unknowns (i + 2) } }
  have hadd : (sp + 8).toNat = sp.toNat + 8 := by
    simp only [BitVec.toNat_add, Nat.reducePow]
    exact Nat.mod_eq_of_lt hsp
  have hmove : moveSp b (b.vg.gpr .rsp + 8) = some c := by
    have hlt : sp.toNat < (sp + 8).toNat := by omega
    have hdiff : (sp + 8).toNat - sp.toNat = 8 := by omega
    have hspb : b.vg.gpr .rsp = sp := rfl
    have hwb : b.vg.wr = ⟨sp, n + 8⟩ :: tail := hb.trans hw
    have hgrow : ¬ (b.lo.toNat ≤ (sp + 8).toNat ∧ (sp + 8).toNat ≤ sp.toNat) :=
      fun h => Nat.not_le_of_gt hlt h.2
    have hshrink : sp.toNat < (sp + 8).toNat ∧ 8 ≤ n + 8 := ⟨hlt, by omega⟩
    simp only [moveSp, claimed, hspb, hwb, ↓reduceIte, Option.bind_some,
      ite_eq_right hgrow, ite_eq_left hshrink, hdiff, Nat.add_sub_cancel]
    rfl
  let out : S := { c with vg := c.vg.setReg .r12 saved }
  have hpop : execBlock I [.pop .r12] b = some (out, [.addr (b.vg.gpr .rsp)]) := by
    run_block [hr, hmove, reduceCtorEq, ite_false, Option.bind_some]
    rfl
  have hax : a.xmm acc = x := by simp [a, xmm_lane]
  have hstoreRun : execBlock I ((finish acc mask).take 3) s = some (b, [.addr (s.vg.gpr .r12)]) := by
    run_block [finish, List.take_succ_cons, List.take_zero, hv, hs, hax]
    simp [b, a, State.ea]
  exact ⟨out, _, execBlock_app hstoreRun hpop, rfl, rfl,
    fun r h₁ h₂ => by simp [out, c, b, a, h₁, h₂], rfl, rfl, rfl, rfl, rfl⟩

/-- The final store of each generated update program. -/
def storeBlock (wide enc : Bool) : List Ins :=
  if wide then
    if enc then Rind.X86_64.AesGcmAvx512.EncUpdate.store else Rind.X86_64.AesGcmAvx512.DecUpdate.store
  else
    if enc then Rind.X86_64.AesGcmAvx2.EncUpdate.store else Rind.X86_64.AesGcmAvx2.DecUpdate.store

/-- All four epilogues write the accumulator in byte order, release the saved
stack slot, and restore `r12`. The store and stack slot are disjoint. -/
theorem store_update (wide enc : Bool) (s : S) (n : Nat) (tail : List Region) (saved : BitVec 64)
    (hm : s.vg.lane (if wide then .xmm8 else .xmm0) 0 = 0x000102030405060708090a0b0c0d0e0f#128)
    (hw : s.vg.wr = ⟨s.vg.gpr .rsp, n + 8⟩ :: tail)
    (hsp : (s.vg.gpr .rsp).toNat + 8 < 2 ^ 64)
    (hstore : InRegions s.vg.wr (s.vg.gpr .r12) 16)
    (hsep : 16 ≤ (s.vg.gpr .rsp - s.vg.gpr .r12).toNat ∧
      8 ≤ (s.vg.gpr .r12 - s.vg.gpr .rsp).toNat)
    (hread : s.vg.mem.readW (s.vg.gpr .rsp) 64 = saved) :
    ∃ out trace, execBlock I (storeBlock wide enc) s = some (out, trace) ∧
      out.vg.gpr .rsp = s.vg.gpr .rsp + 8 ∧ out.vg.gpr .r12 = saved ∧
      (∀ r ≠ .rsp, r ≠ .r12 → out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.wr = ⟨s.vg.gpr .rsp + 8, n⟩ :: tail ∧ out.vg.rd = s.vg.rd ∧
      out.lo = s.lo ∧ out.vg.mxcsr = s.vg.mxcsr ∧
      out.vg.mem = lose
        (s.vg.mem.writeW (s.vg.gpr .r12) (reverseBytesQuad32 (s.vg.lane (if wide then .xmm10 else .xmm1) 0)))
        (s.vg.gpr .rsp) 8 s.vg.unknowns :=
  finish_run s _ _ _ (by cases wide <;> cases enc <;> rfl) n tail saved hm hw hsp hstore hsep hread

end rind.x86_64.vaes_update
