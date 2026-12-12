module
public import Rind.X86_64.AesGcmAvx2Reduce
public import Rind.X86_64.AesGcmAvx2Rounds
public import Rind.X86_64.Mul4xRun
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.vale
open rind.x86_64.mul4x (load128_of store128_of)
open Rind.X86_64.AesGcmAvx2

namespace rind.x86_64.aesgcmavx2asm

/-- The direction-dependent one-block tail. -/
def xorOneBlock (ENC : Bool) : List Ins :=
  if ENC then EncUpdate.xorOneBlock else DecUpdate.xorOneBlock

/-- The direction-dependent two-block tail. -/
def xorTwoBlocks (ENC : Bool) : List Ins :=
  if ENC then EncUpdate.xorTwoBlocks else DecUpdate.xorTwoBlocks

private theorem tail_one_split (ENC : Bool) :
    xorOneBlock ENC = EncUpdate.xorOneBlock.take 3 ++ (xorOneBlock ENC).drop 3 := by
  cases ENC <;> rfl

/-- The one-block tail stores its GCTR result and prepares the ciphertext
and key power for GHASH, with lane one cleared by the 128-bit operations. -/
theorem xor_one_block (ENC : Bool) (s : S)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi) 16)
    (hw : InRegions s.vg.wr (s.vg.gpr .rsi) 16)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8) 16)
    (hsep : 16 ≤ (s.vg.gpr .r8 - s.vg.gpr .rsi).toNat ∧ 16 ≤ (s.vg.gpr .rsi - s.vg.gpr .r8).toNat)
    (hm : s.vg.lane .xmm0 0 = 0x000102030405060708090a0b0c0d0e0f#128) :
    let input := s.vg.mem.readW (s.vg.gpr .rdi) 128
    let p := s.vg.mem.readW (s.vg.gpr .r8) 128
    let result := s.vg.lane .xmm12 0 ^^^ input
    ∃ out trace, execBlock I (xorOneBlock ENC) s = some (out, trace) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem.writeW (s.vg.gpr .rsi) result ∧
      out.vg.lane .xmm12 0 = reverseBytesQuad32 (if ENC then result else input) ^^^ s.vg.lane .xmm1 0 ∧
      out.vg.lane .xmm12 1 = 0 ∧ out.vg.lane .xmm2 0 = p ∧ out.vg.lane .xmm2 1 = 0 ∧
      (∀ r ∉ [.xmm2, .xmm12], ∀ i, out.vg.lane r i = s.vg.lane r i) := by
  let input := s.vg.mem.readW (s.vg.gpr .rdi) 128
  let p := s.vg.mem.readW (s.vg.gpr .r8) 128
  let result := s.vg.lane .xmm12 0 ^^^ input
  let dm := s.vg.mem.writeW (s.vg.gpr .rsi) result
  let loaded := s.vg.setV .l128 .xmm2 input 0
  let ciphered := loaded.setV .l128 .xmm12 result 0
  let mid : S := { s with vg := setMem ciphered dm }
  have hl : s.vg.load128 (s.vg.ea (m .rdi 0)) = some input := by
    simpa [m, State.ea, input] using load128_of s.vg hr
  have hst : ciphered.store128 (ciphered.ea (m .rsi 0)) result = some (setMem ciphered dm) := by
    simpa [m, State.ea, ciphered, loaded, dm] using store128_of ciphered (v := result) (by simpa [ciphered, loaded] using hw)
  have hp' : mid.vg.load128 (mid.vg.ea (m .r8 0)) = some p := by
    rw [show mid.vg.ea (m .r8 0) = s.vg.gpr .r8 by simp [mid, m, State.ea, ciphered, loaded]]
    have hr' : InRegions (mid.vg.rd ++ mid.vg.wr) (s.vg.gpr .r8) 16 := by simpa [mid, ciphered, loaded] using hp
    rw [load128_of _ hr', Option.some.injEq]
    change dm.readW (s.vg.gpr .r8) 128 = p
    exact readW_writeW_disj _ _ _ _ _ hsep
  have hhead : execBlock I (EncUpdate.xorOneBlock.take 3) s =
      some (mid, [.addr (s.vg.gpr .rdi), .addr (s.vg.gpr .rsi)]) := by
    run_block [EncUpdate.xorOneBlock, List.take_succ_cons, List.take_zero, v, hl]
    simp only [VOp.exec, VBinOp.sse, lane_setV_ne _ _ _ _ _ (by decide : .xmm12 ≠ .xmm2),
      lane_setV_0, eval_pxor]
    change execAcc (Option.map (fun g => { s with vg := g })
      (ciphered.store128 (ciphered.ea (m .rsi 0)) (ciphered.lane .xmm12 0))) _ [] = _
    rw [lane_setV_0, hst]
    simp [mid, m, State.ea, ciphered, loaded, Option.map_some, execAcc_nil, BitVec.add_zero]
  let cipherText := if ENC then result else input
  let x := reverseBytesQuad32 cipherText ^^^ s.vg.lane .xmm1 0
  let swapped := mid.vg.setV .l128 .xmm12 (reverseBytesQuad32 cipherText) 0
  let pre := swapped.setV .l128 .xmm12 x 0
  let out : S := { s with vg := pre.setV .l128 .xmm2 p 0 }
  have hfold : execBlock I (((xorOneBlock ENC).drop 3).take 2) mid =
      some ({ s with vg := pre }, []) := by
    cases ENC
    all_goals
      run_block [xorOneBlock, EncUpdate.xorOneBlock, DecUpdate.xorOneBlock, v,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        ite_true, ite_false, Bool.false_eq_true]
      lanes [pre, swapped, x, cipherText, mid, ciphered, loaded, hm, vaes.pshufb_bswap,
        ite_true, ite_false, Bool.false_eq_true]
      rfl
  have hp'' : pre.load128 (pre.ea (m .r8 0)) = some p := by
    change mid.vg.load128 (mid.vg.ea (m .r8 0)) = some p
    exact hp'
  have hlast : execBlock I (((xorOneBlock ENC).drop 3).drop 2) { s with vg := pre } =
      some (out, [.addr (s.vg.gpr .r8)]) := by
    have code : ((xorOneBlock ENC).drop 3).drop 2 = [.vg (.vmovdquLoad .l128 .xmm2 (m .r8 0))] := by
      cases ENC <;> rfl
    run_block [code, hp'']
    simp [out, pre, swapped, mid, ciphered, loaded, State.ea, m]
  have hrun : execBlock I ((xorOneBlock ENC).drop 3) mid = some (out, [.addr (s.vg.gpr .r8)]) := by
    have e := execBlock_app hfold hlast
    rwa [List.take_append_drop] at e
  dsimp only
  refine ⟨out, [.addr (s.vg.gpr .rdi), .addr (s.vg.gpr .rsi), .addr (s.vg.gpr .r8)], ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tail_one_split]
    exact execBlock_app hhead hrun
  · exact ⟨rfl,
      by simp only [out, pre, swapped, mid, ciphered, loaded, setV_gpr, gpr_setMem'],
      by simp only [out, pre, swapped, mid, ciphered, loaded, setV_rd, rd_setMem'],
      by simp only [out, pre, swapped, mid, ciphered, loaded, setV_wr, wr_setMem'],
      by simp only [out, pre, swapped, mid, ciphered, loaded, setV_mxcsr, mxcsr_setMem']⟩
  · lanes [out, pre, x, cipherText, input, result]
  · lanes [out, pre]
  · lanes [out, p]
  · lanes [out]
  · intro r hr i
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h₂, h₁₂⟩ := hr
    lanes [out, pre, swapped, mid, ciphered, loaded]

/-- The one-block tail writes only the cipher result. Its GHASH includes
the incoming accumulator and any products held over from the four-block tail. -/
theorem last_one_block (ENC : Bool) (s : S) (h : Quad32)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi) 16)
    (hw : InRegions s.vg.wr (s.vg.gpr .rsi) 16)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8) 16)
    (hsep : 16 ≤ (s.vg.gpr .r8 - s.vg.gpr .rsi).toNat ∧
      16 ≤ (s.vg.gpr .rsi - s.vg.gpr .r8).toNat)
    (hm : s.vg.lane .xmm0 0 = 0x000102030405060708090a0b0c0d0e0f#128)
    (hh : s.vg.mem.readW (s.vg.gpr .r8) 128 = pw h 1) :
    let input := s.vg.mem.readW (s.vg.gpr .rdi) 128
    let ciphered := s.vg.lane .xmm12 0 ^^^ input
    let ct := reverseBytesQuad32 (if ENC then ciphered else input)
    ∃ out trace, execBlock I (xorOneBlock ENC ++ EncUpdate.ghashMulOneVecUnreduced ++ EncUpdate.reduction) s =
        some (out, trace) ∧ Keeps s out ∧
      out.vg.mem = s.vg.mem.writeW (s.vg.gpr .rsi) ciphered ∧ (∀ i, out.vg.lane .xmm0 i = s.vg.lane .xmm0 i) ∧
      toPoly (out.vg.lane .xmm1 0) =
        toPoly (foldLane (s.vg.lane .xmm5 0) (s.vg.lane .xmm6 0) (s.vg.lane .xmm7 0) ^^^
          foldLane (s.vg.lane .xmm5 1) (s.vg.lane .xmm6 1) (s.vg.lane .xmm7 1)) +
        ghashPoly (toPoly h) (toPoly (s.vg.lane .xmm1 0)) [toPoly ct] := by
  dsimp only
  obtain ⟨a, t, ha, ka, ma, hv, hz, hk, -, hf⟩ := xor_one_block ENC s hr hw hp hsep hm
  obtain ⟨out, he, ke, me, mask, hg⟩ := ghash_one_block_pending a h (s.vg.lane .xmm1 0)
    (reverseBytesQuad32 (if ENC then s.vg.lane .xmm12 0 ^^^ s.vg.mem.readW (s.vg.gpr .rdi) 128
                                    else s.vg.mem.readW (s.vg.gpr .rdi) 128))
    (hv.trans (BitVec.xor_comm _ _)) hz (hk.trans hh)
  refine ⟨out, t ++ [.addr 0], ?_, ka.trans ke, me.trans ma, fun i => (mask i).trans (hf .xmm0 (by decide) i), ?_⟩
  · rw [List.append_assoc]
    exact execBlock_app ha he
  · simpa only [hf .xmm5 (by decide), hf .xmm6 (by decide), hf .xmm7 (by decide)] using hg

private theorem load256_of (s : G) (a : Addr) (h : InRegions (s.rd ++ s.wr) a 32) :
    s.load256 a = some (s.mem.readW a 256) := by simp [State.load256, h]

set_option maxHeartbeats 600000 in
/-- The two-block tail stores both GCTR lanes and loads the matching hash
powers. Opening supplies the original ciphertext to GHASH. -/
theorem xor_two_blocks (ENC : Bool) (s : S)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi) 32)
    (hw : InRegions s.vg.wr (s.vg.gpr .rsi) 32)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8) 32)
    (hsep : 32 ≤ (s.vg.gpr .r8 - s.vg.gpr .rsi).toNat ∧
      32 ≤ (s.vg.gpr .rsi - s.vg.gpr .r8).toNat)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = 0x000102030405060708090a0b0c0d0e0f#128) :
    let result := fun i => s.vg.lane .xmm12 i ^^^ pairLane s.vg .rdi 0 i
    ∃ out trace, execBlock I (xorTwoBlocks ENC) s = some (out, trace) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem.writeW (s.vg.gpr .rsi) (result 1 ++ result 0) ∧
      (∀ i < 2, out.vg.lane .xmm12 i =
        reverseBytesQuad32 (if ENC then result i else pairLane s.vg .rdi 0 i) ^^^ s.vg.lane .xmm1 i ∧
        out.vg.lane .xmm2 i = pairLane s.vg .r8 0 i) ∧
      (∀ r ∉ [.xmm2, .xmm12], ∀ i, out.vg.lane r i = s.vg.lane r i) := by
  let input := fun i => pairLane s.vg .rdi 0 i
  let p := fun i => pairLane s.vg .r8 0 i
  let result := fun i => s.vg.lane .xmm12 i ^^^ input i
  let dm := s.vg.mem.writeW (s.vg.gpr .rsi) (result 1 ++ result 0)
  let loaded := s.vg.setV .l256 .xmm2 (input 0) (input 1)
  let ciphered := loaded.setV .l256 .xmm12 (result 0) (result 1)
  let a : S := { s with vg := loaded }
  let b : S := { s with vg := ciphered }
  let mid : S := { s with vg := setMem ciphered dm }
  have ea0 (g : G) (r : Reg) : g.ea (m r 0) = g.gpr r := by simp [m, State.ea]
  have hl := load256_of s.vg _ hr
  have hst := store256_of ciphered (v := result 1 ++ result 0)
    (a := s.vg.gpr .rsi) (by simpa only [ciphered, loaded, setV_wr] using hw)
  have hy : ciphered.ymm .xmm12 = result 1 ++ result 0 := by
    change (ciphered.lane .xmm12 1 ++ ciphered.lane .xmm12 0) = (result 1 ++ result 0)
    lanes [ciphered]
  have hload : execBlock I [.vg (.vmovdquLoad .l256 .xmm2 (m .rdi 0))] s =
      some (a, [.addr (s.vg.gpr .rdi)]) := by
    run_block [ea0, hl]
    simp only [a, loaded, input, pairLane, ea0, Nat.reduceMul]
  have hxor : execBlock I [v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm2)] a = some (b, []) := by
    run_block [v]
    simp only [a, b, ciphered, VOp.exec, VBinOp.sse, eval_pxor, result]
    lanes [loaded]
  have hs : b.vg.store256 (b.vg.ea (m .rsi 0)) (b.vg.ymm .xmm12) = some (setMem ciphered dm) := by
    simp only [b, ea0, hy, ciphered, loaded, setV_gpr]
    exact hst
  have hstore : execBlock I [.vg (.vmovdquStore .l256 (m .rsi 0) .xmm12)] b =
      some (mid, [.addr (s.vg.gpr .rsi)]) := by
    rw [ea0] at hs
    run_block [ea0, hs]
    simp only [mid, b, ciphered, loaded, setV_gpr]
  have hhead : execBlock I (EncUpdate.xorTwoBlocks.take 3) s =
      some (mid, [.addr (s.vg.gpr .rdi), .addr (s.vg.gpr .rsi)]) := by
    exact execBlock_app (execBlock_app hload hxor) hstore
  let ct := fun i => reverseBytesQuad32 (if ENC then result i else input i)
  let swapped := mid.vg.setV .l256 .xmm12 (ct 0) (ct 1)
  let pre := swapped.setV .l256 .xmm12 (ct 0 ^^^ s.vg.lane .xmm1 0) (ct 1 ^^^ s.vg.lane .xmm1 1)
  let out : S := { s with vg := pre.setV .l256 .xmm2 (p 0) (p 1) }
  have hfold : execBlock I (((xorTwoBlocks ENC).drop 3).take 2) mid = some ({ s with vg := pre }, []) := by
    have code : ((xorTwoBlocks ENC).drop 3).take 2 =
        [v (.vbin .vpshufb .l256 .xmm12 (if ENC then .xmm12 else .xmm2) .xmm0),
         v (.vbin .vpxor .l256 .xmm12 .xmm12 .xmm1)] := by cases ENC <;> rfl
    run_block [code, v]
    cases ENC <;>
      lanes [pre, swapped, mid, ciphered, loaded, ct, hm 0 (by decide), hm 1 (by decide),
        vaes.pshufb_bswap, Bool.false_eq_true, ite_false]
  have hp' : pre.load256 (pre.ea (m .r8 0)) = some (s.vg.mem.readW (s.vg.gpr .r8) 256) := by
    rw [ea0, show pre.gpr = s.vg.gpr from rfl, load256_of pre _ (by exact hp), Option.some.injEq]
    exact readW_writeW_disj _ _ _ _ _ hsep
  have hlast : execBlock I (((xorTwoBlocks ENC).drop 3).drop 2) { s with vg := pre } =
      some (out, [.addr (s.vg.gpr .r8)]) := by
    have code : ((xorTwoBlocks ENC).drop 3).drop 2 = [.vg (.vmovdquLoad .l256 .xmm2 (m .r8 0))] := by
      cases ENC <;> rfl
    rw [ea0] at hp'
    run_block [code, ea0, hp']
    simp only [out, p, pairLane, ea0, Nat.reduceMul, pre, swapped, mid, ciphered, loaded, setV_gpr, gpr_setMem']
  have hsplit : xorTwoBlocks ENC = EncUpdate.xorTwoBlocks.take 3 ++
      (((xorTwoBlocks ENC).drop 3).take 2 ++ ((xorTwoBlocks ENC).drop 3).drop 2) := by
    cases ENC <;> rfl
  dsimp only
  refine ⟨out, [.addr (s.vg.gpr .rdi), .addr (s.vg.gpr .rsi), .addr (s.vg.gpr .r8)],
    hsplit ▸ execBlock_app hhead (execBlock_app hfold hlast), ?_, rfl, ?_, ?_⟩
  · exact ⟨rfl,
      by simp only [out, pre, swapped, mid, ciphered, loaded, setV_gpr, gpr_setMem'],
      by simp only [out, pre, swapped, mid, ciphered, loaded, setV_rd, rd_setMem'],
      by simp only [out, pre, swapped, mid, ciphered, loaded, setV_wr, wr_setMem'],
      by simp only [out, pre, swapped, mid, ciphered, loaded, setV_mxcsr, mxcsr_setMem']⟩
  · intro i hi
    interval_cases i <;> lanes [out, pre, ct, result, input, p, and_self]
  · intro r hr i
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h₂, h₁₂⟩ := hr
    lanes [out, pre, swapped, mid, ciphered, loaded]

/-- The two-block tail advances GHASH from the incoming accumulator with
one reduction shared by the two new blocks and the previous pending terms. -/
theorem last_two_blocks (ENC : Bool) (s : S) (h : Quad32)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi) 32)
    (hw : InRegions s.vg.wr (s.vg.gpr .rsi) 32)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8) 32)
    (hsep : 32 ≤ (s.vg.gpr .r8 - s.vg.gpr .rsi).toNat ∧
      32 ≤ (s.vg.gpr .rsi - s.vg.gpr .r8).toNat)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = 0x000102030405060708090a0b0c0d0e0f#128)
    (hz : s.vg.lane .xmm1 1 = 0#128)
    (hh₀ : pairLane s.vg .r8 0 0 = pw h 2) (hh₁ : pairLane s.vg .r8 0 1 = pw h 1) :
    let input := fun i => pairLane s.vg .rdi 0 i
    let ciphered := fun i => s.vg.lane .xmm12 i ^^^ input i
    let ct := fun i => reverseBytesQuad32 (if ENC then ciphered i else input i)
    ∃ out trace, execBlock I (xorTwoBlocks ENC ++ EncUpdate.ghashMulOneVecUnreduced ++ EncUpdate.reduction) s =
        some (out, trace) ∧ Keeps s out ∧
      out.vg.mem = s.vg.mem.writeW (s.vg.gpr .rsi) (ciphered 1 ++ ciphered 0) ∧
      (∀ i, out.vg.lane .xmm0 i = s.vg.lane .xmm0 i) ∧
      toPoly (out.vg.lane .xmm1 0) =
        toPoly (foldLane (s.vg.lane .xmm5 0) (s.vg.lane .xmm6 0) (s.vg.lane .xmm7 0) ^^^
          foldLane (s.vg.lane .xmm5 1) (s.vg.lane .xmm6 1) (s.vg.lane .xmm7 1)) +
        ghashPoly (toPoly h) (toPoly (s.vg.lane .xmm1 0)) [toPoly (ct 0), toPoly (ct 1)] := by
  intro input ciphered ct
  obtain ⟨a, t, ha, ka, ma, hv, hf⟩ := xor_two_blocks ENC s hr hw hp hsep hm
  obtain ⟨x₀, k₀⟩ := hv 0 (by decide)
  obtain ⟨x₁, k₁⟩ := hv 1 (by decide)
  obtain ⟨out, he, ke, me, mask, hg⟩ := ghash_two_blocks_pending a h (s.vg.lane .xmm1 0) (ct 0) (ct 1)
    (x₀.trans (BitVec.xor_comm _ _)) (by simpa only [hz, BitVec.xor_zero] using x₁) (k₀.trans hh₀) (k₁.trans hh₁)
  refine ⟨out, t ++ [.addr 0], ?_, ka.trans ke, me.trans ma, fun i => (mask i).trans (hf .xmm0 (by decide) i), ?_⟩
  · rw [List.append_assoc]
    exact execBlock_app ha he
  · simpa only [hf .xmm5 (by decide), hf .xmm6 (by decide), hf .xmm7 (by decide)] using hg

def tailIo (four : Bool) : List Ins :=
  if four then (EncUpdate.vaesencLoopTail1_1.drop 2).take 6 else EncUpdate.xorThreeBlocks.take 6

def tailWidth (four : Bool) : Nat := if four then 32 else 16

def tailInput (four : Bool) (s : G) (j i : Nat) : Quad32 :=
  if j = 0 then pairLane s .rdi 0 i
  else if four then pairLane s .rdi 32 i
  else if i = 0 then s.mem.readW (s.ea (m .rdi 32)) 128 else 0

def tailOutput (four : Bool) (s : G) (j i : Nat) : Quad32 :=
  if j = 0 then s.lane .xmm12 i ^^^ tailInput four s j i
  else if four = true ∨ i = 0 then s.lane .xmm13 i ^^^ tailInput four s j i else 0

def tailMemory (four : Bool) (s : G) : Mem :=
  let mem := s.mem.writeW (s.ea (m .rsi 0)) (tailOutput four s 0 1 ++ tailOutput four s 0 0)
  if four then mem.writeW (s.ea (m .rsi 32)) (tailOutput four s 1 1 ++ tailOutput four s 1 0)
  else mem.writeW (s.ea (m .rsi 32)) (tailOutput four s 1 0)

private theorem load256_setV (s : G) (len : VLen) (r : XReg) (x y : Quad32) (a : Addr) :
    (s.setV len r x y).load256 a = s.load256 a := rfl

private theorem load128_setV (s : G) (len : VLen) (r : XReg) (x y : Quad32) (a : Addr) :
    (s.setV len r x y).load128 a = s.load128 a := rfl

set_option maxHeartbeats 800000 in
private theorem tail_io (four : Bool) (s : S)
    (hr₀ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi 0)) 32)
    (hr₁ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi 32)) (tailWidth four))
    (hw₀ : InRegions s.vg.wr (s.vg.ea (m .rsi 0)) 32)
    (hw₁ : InRegions s.vg.wr (s.vg.ea (m .rsi 32)) (tailWidth four)) :
    ∃ out, execBlock I (tailIo four) s = some (out,
      [(.addr (s.vg.ea (m .rdi 0))), .addr (s.vg.ea (m .rdi 32)),
        .addr (s.vg.ea (m .rsi 0)), .addr (s.vg.ea (m .rsi 32))]) ∧
      Keeps s out ∧ out.vg.mem = tailMemory four s.vg ∧
      (∀ i < 2, out.vg.lane .xmm2 i = tailInput four s.vg 0 i ∧
        out.vg.lane .xmm3 i = tailInput four s.vg 1 i ∧
        out.vg.lane .xmm12 i = tailOutput four s.vg 0 i ∧
        out.vg.lane .xmm13 i = tailOutput four s.vg 1 i) ∧
      (∀ r ∉ [.xmm2, .xmm3, .xmm12, .xmm13], ∀ i, out.vg.lane r i = s.vg.lane r i) := by
  have h₀ := load256_of s.vg _ hr₀
  have load :
      ∃ a, execBlock I ((tailIo four).take 4) s =
        some (a, [.addr (s.vg.ea (m .rdi 0)), .addr (s.vg.ea (m .rdi 32))]) ∧
        Keeps s a ∧ a.vg.mem = s.vg.mem ∧
        (∀ i < 2, a.vg.lane .xmm2 i = tailInput four s.vg 0 i ∧
          a.vg.lane .xmm3 i = tailInput four s.vg 1 i ∧
          a.vg.lane .xmm12 i = tailOutput four s.vg 0 i ∧
          a.vg.lane .xmm13 i = tailOutput four s.vg 1 i) ∧
        (∀ r ∉ [.xmm2, .xmm3, .xmm12, .xmm13], ∀ i, a.vg.lane r i = s.vg.lane r i) := by
    cases four
    · have h₁ := load128_of s.vg hr₁
      refine ⟨?_, ?_, ?_⟩
      pick_goal 2
      · run_block [tailIo, EncUpdate.xorThreeBlocks, Bool.false_eq_true, ite_false, List.take_succ_cons,
          List.take_zero, v, setV_ea, load128_setV, h₀, h₁]
        rfl
      · refine ⟨by keeps, by simp only [vexec_mem, setV_mem], ?_, ?_⟩
        · intro i hi
          interval_cases i <;>
            lanes [tailOutput, tailInput, pairLane, Bool.false_eq_true, false_or, Nat.reduceEqDiff,
              ite_false, ite_true, Nat.reduceMul, and_self, true_and]
        · intro r hr i
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          obtain ⟨h₂, h₃, h₁₂, h₁₃⟩ := hr
          lanes
    · have h₁ := load256_of s.vg _ hr₁
      refine ⟨?_, ?_, ?_⟩
      pick_goal 2
      · run_block [tailIo, EncUpdate.vaesencLoopTail1_1, ite_true, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, v, setV_ea, load256_setV, h₀, h₁]
        rfl
      · refine ⟨by keeps, by simp only [vexec_mem, setV_mem], ?_, ?_⟩
        · intro i hi
          interval_cases i <;>
            lanes [tailOutput, tailInput, pairLane, Nat.reduceEqDiff, ite_false, ite_true,
              true_or, Nat.reduceMul, and_self, true_and]
        · intro r hr i
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          obtain ⟨h₂, h₃, h₁₂, h₁₃⟩ := hr
          lanes
  obtain ⟨a, ha, ka, am, vals, outside⟩ := load
  have ea (addr : MemOp) : a.vg.ea addr = s.vg.ea addr := by simp only [State.ea, ka.gpr]
  have w₀ : InRegions a.vg.wr (a.vg.ea (m .rsi 0)) 32 := by rw [ka.wr, ea]; exact hw₀
  have w₁ : InRegions a.vg.wr (a.vg.ea (m .rsi 32)) (tailWidth four) := by rw [ka.wr, ea]; exact hw₁
  let M := a.vg.mem.writeW (a.vg.ea (m .rsi 0)) (a.vg.ymm .xmm12)
  let dest := if four then M.writeW (a.vg.ea (m .rsi 32)) (a.vg.ymm .xmm13)
    else M.writeW (a.vg.ea (m .rsi 32)) (a.vg.xmm .xmm13)
  let out : S := { a with vg := setMem a.vg dest }
  have hs : execBlock I ((tailIo four).drop 4) a =
      some (out, [.addr (s.vg.ea (m .rsi 0)), .addr (s.vg.ea (m .rsi 32))]) := by
    have first := store256_of _ (v := a.vg.ymm .xmm12) w₀
    cases four
    · have second := store128_of (setMem a.vg M) (v := a.vg.xmm .xmm13)
        (by simpa only [wr_setMem', tailWidth, Bool.false_eq_true, ite_false] using w₁)
      dsimp only [M] at second
      run_block [tailIo, EncUpdate.xorThreeBlocks, Bool.false_eq_true, ite_false, List.take_succ_cons,
        List.take_zero, List.drop_succ_cons, List.drop_zero, first, ea_setMem, xmm_setMem, second]
      simp only [out, dest, M, ea, Bool.false_eq_true, ite_false, mem_setMem']
      rfl
    · have second := store256_setMem a.vg M (v := a.vg.ymm .xmm13) w₁
      dsimp only [M] at second
      run_block [tailIo, EncUpdate.vaesencLoopTail1_1, ite_true, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, first, ea_setMem, ymm_setMem, second]
      simp only [out, dest, M, ea, ite_true]
  refine ⟨out, ?_, ka.trans (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩), ?_, vals, outside⟩
  · have run := execBlock_app ha hs
    rwa [List.take_append_drop] at run
  · simp only [out, dest, mem_setMem', M, am, ea, ymm_lane, xmm_lane, (vals 0 (by decide)).2.2.1,
      (vals 1 (by decide)).2.2.1, (vals 0 (by decide)).2.2.2, (vals 1 (by decide)).2.2.2, tailMemory]

def tailHash (four ENC : Bool) : List Ins :=
  if four then
    if ENC then (EncUpdate.vaesencLoopTail1_1.drop 8).take 18
    else (DecUpdate.vaesencLoopTail1_1.drop 8).take 18
  else
    if ENC then EncUpdate.xorThreeBlocks.drop 6 else DecUpdate.xorThreeBlocks.drop 6

def tailPower (four : Bool) (s : G) (j i : Nat) : Quad32 :=
  if j = 0 then pairLane s .r8 0 i
  else if four then pairLane s .r8 32 i
  else if i = 0 then s.mem.readW (s.ea (m .r8 32)) 128 else 0

def tailTerms (four : Bool) (s : G) (i : Nat) : Quad32 × Quad32 × Quad32 :=
  if four then (0#128, 0#128, 0#128) else (s.lane .xmm5 i, s.lane .xmm6 i, s.lane .xmm7 i)

def addSchoolbook (t : Quad32 × Quad32 × Quad32) (x h : Quad32) :
    Quad32 × Quad32 × Quad32 :=
  (t.1 ^^^ rind.simd.clmul (lo x) (lo h),
    t.2.1 ^^^ (rind.simd.clmul (hi x) (lo h) ^^^ rind.simd.clmul (lo x) (hi h)),
    t.2.2 ^^^ rind.simd.clmul (hi x) (hi h))

def newTailTerms (four : Bool) (t : Quad32 × Quad32 × Quad32) (i : Nat)
    (x₀ h₀ x₁ h₁ : Quad32) : Quad32 × Quad32 × Quad32 :=
  let t := if four then addSchoolbook t x₀ h₀ else t
  if four ∨ i = 0 then addSchoolbook t x₁ h₁ else t

def firstHashData (ENC : Bool) (s : G) (i : Nat) : Quad32 :=
  reverseBytesQuad32 (s.lane (if ENC then .xmm12 else .xmm2) i) ^^^ s.lane .xmm1 i

def secondHashData (four ENC : Bool) (s : G) (i : Nat) : Quad32 :=
  if four ∨ i = 0 then reverseBytesQuad32 (s.lane (if ENC then .xmm13 else .xmm3) i) else 0

set_option maxHeartbeats 800000 in
private theorem tail_hash_inputs (four ENC : Bool) (s : S)
    (hp₀ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r8 0)) 32)
    (hp₁ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r8 32)) (tailWidth four))
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = 0x000102030405060708090a0b0c0d0e0f#128) :
    ∃ out, execBlock I ((tailHash four ENC).take 5) s =
      some (out, [.addr (s.vg.ea (m .r8 0)), .addr (s.vg.ea (m .r8 32))]) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ i < 2, out.vg.lane .xmm12 i = firstHashData ENC s.vg i ∧
        out.vg.lane .xmm13 i = secondHashData four ENC s.vg i ∧
        out.vg.lane .xmm2 i = tailPower four s.vg 0 i ∧ out.vg.lane .xmm3 i = tailPower four s.vg 1 i) ∧
      (∀ r ∉ [.xmm2, .xmm3, .xmm12, .xmm13], ∀ i, out.vg.lane r i = s.vg.lane r i) := by
  have l₀ := load256_of s.vg _ hp₀
  have l₁ : if four then
      s.vg.load256 (s.vg.ea (m .r8 32)) = some (s.vg.mem.readW (s.vg.ea (m .r8 32)) 256)
    else s.vg.load128 (s.vg.ea (m .r8 32)) = some (s.vg.mem.readW (s.vg.ea (m .r8 32)) 128) := by
    cases four
    · exact load128_of s.vg hp₁
    · exact load256_of s.vg _ hp₁
  have load128_vexec (g : G) (o : VOp) (a : Addr) : (o.exec g).load128 a = g.load128 a := by
    simp only [State.load128, vexec_rd, vexec_wr, vexec_mem]
  have load256_vexec (g : G) (o : VOp) (a : Addr) : (o.exec g).load256 a = g.load256 a := by
    simp only [State.load256, vexec_rd, vexec_wr, vexec_mem]
  cases four <;> cases ENC
  all_goals
    simp only [Bool.false_eq_true, ite_false, ite_true] at l₁
    refine ⟨?_, ?_, ?_⟩
    pick_goal 2
    · run_block [tailHash, EncUpdate.xorThreeBlocks, DecUpdate.xorThreeBlocks,
        EncUpdate.vaesencLoopTail1_1, DecUpdate.vaesencLoopTail1_1,
        Bool.false_eq_true, ite_false, ite_true, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, v, vexec_ea, setV_ea,
        load128_setV, load256_setV, load128_vexec, load256_vexec, l₀, l₁]
      rfl
    · refine ⟨by keeps, by simp only [vexec_mem, setV_mem], ?_, ?_⟩
      · intro i hi
        interval_cases i <;>
          lanes [firstHashData, secondHashData, tailPower, pairLane, hm 0 (by decide), hm 1 (by decide),
            vaes.pshufb_bswap, Bool.false_eq_true, false_or, true_or, Nat.reduceEqDiff, Nat.reduceMul,
            ite_true, ite_false, and_self, true_and]
      · intro r hr i
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        obtain ⟨h₂, h₃, h₁₂, h₁₃⟩ := hr
        lanes

set_option maxHeartbeats 800000 in
private theorem tail_products (four ENC : Bool) (s : S) :
    ∃ out, execBlock I ((tailHash four ENC).drop 5) s = some (out, []) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ i < 2, (out.vg.lane .xmm5 i, out.vg.lane .xmm6 i, out.vg.lane .xmm7 i) =
        newTailTerms four (tailTerms four s.vg i) i
          (s.vg.lane .xmm12 i) (s.vg.lane .xmm2 i) (s.vg.lane .xmm13 i) (s.vg.lane .xmm3 i)) ∧
      (∀ r ∉ [.xmm4, .xmm5, .xmm6, .xmm7], ∀ i, out.vg.lane r i = s.vg.lane r i) := by
  have code : (tailHash four ENC).drop 5 = (tailHash four true).drop 5 := by
    cases four <;> cases ENC <;> rfl
  rw [code]
  cases four
  · refine ⟨?_, ?_, ?_⟩
    pick_goal 2
    · run_block [tailHash, EncUpdate.xorThreeBlocks, Bool.false_eq_true, ite_false, ite_true,
        List.drop_succ_cons, List.drop_zero, v]
      rfl
    · refine ⟨by keeps, by simp only [vexec_mem], ?_, ?_⟩
      · intro i hi
        interval_cases i <;> lanes [newTailTerms, tailTerms, addSchoolbook, Bool.false_eq_true,
          false_or, Nat.reduceEqDiff, ite_true, ite_false, show (0 : Quad32) = 0#128 from rfl,
          BitVec.xor_zero, BitVec.xor_assoc]
      · intro r hr i
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        obtain ⟨h₄, h₅, h₆, h₇⟩ := hr
        lanes
  · refine ⟨?_, ?_, ?_⟩
    pick_goal 2
    · run_block [tailHash, EncUpdate.vaesencLoopTail1_1, ite_true, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, v]
      rfl
    · refine ⟨by keeps, by simp only [vexec_mem], ?_, ?_⟩
      · intro i hi
        interval_cases i <;> lanes [newTailTerms, tailTerms, addSchoolbook, true_or, ite_true,
          BitVec.zero_xor, BitVec.xor_assoc]
      · intro r hr i
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        obtain ⟨h₄, h₅, h₆, h₇⟩ := hr
        lanes

def tailBatch (four ENC : Bool) : List Ins :=
  if four then
    if ENC then (EncUpdate.vaesencLoopTail1_1.drop 2).take 24
    else (DecUpdate.vaesencLoopTail1_1.drop 2).take 24
  else if ENC then EncUpdate.xorThreeBlocks else DecUpdate.xorThreeBlocks

def tailCt (four ENC : Bool) (s : G) (j i : Nat) : Quad32 :=
  reverseBytesQuad32 (if ENC then tailOutput four s j i else tailInput four s j i)

def TailDisjoint (r w : Addr) (n m : Nat) : Prop :=
  m ≤ (r - w).toNat ∧ n ≤ (w - r).toNat

private theorem tail_read (four : Bool) (s : G) (a : Addr) {w : Nat}
    (h₀ : TailDisjoint a (s.ea (m .rsi 0)) (w / 8) 32)
    (h₁ : TailDisjoint a (s.ea (m .rsi 32)) (w / 8) (tailWidth four)) :
    (tailMemory four s).readW a w = s.mem.readW a w := by
  cases four
  · simp only [tailMemory, Bool.false_eq_true, ite_false]
    exact (readW_writeW_disj _ (s.ea (m .rsi 32)) a (tailOutput false s 1 0) w h₁).trans
      (readW_writeW_disj _ (s.ea (m .rsi 0)) a (tailOutput false s 0 1 ++ tailOutput false s 0 0) w h₀)
  · simp only [tailMemory, ite_true]
    exact (readW_writeW_disj _ (s.ea (m .rsi 32)) a (tailOutput true s 1 1 ++ tailOutput true s 1 0) w h₁).trans
      (readW_writeW_disj _ (s.ea (m .rsi 0)) a (tailOutput true s 0 1 ++ tailOutput true s 0 0) w h₀)

set_option maxHeartbeats 800000 in
/-- The AVX2 three- and four-block tails store the XOR results and
accumulate the schoolbook products with the selected descending powers. -/
private theorem tail_batch (four ENC : Bool) (s : S)
    (hr₀ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi 0)) 32)
    (hr₁ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi 32)) (tailWidth four))
    (hw₀ : InRegions s.vg.wr (s.vg.ea (m .rsi 0)) 32)
    (hw₁ : InRegions s.vg.wr (s.vg.ea (m .rsi 32)) (tailWidth four))
    (hp₀ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r8 0)) 32)
    (hp₁ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r8 32)) (tailWidth four))
    (hf : ∀ i j : Nat, i < 2 → j < 2 →
      TailDisjoint (s.vg.ea (m .r8 (32 * (i : Int)))) (s.vg.ea (m .rsi (32 * (j : Int))))
        (if i = 0 then 32 else tailWidth four) (if j = 0 then 32 else tailWidth four))
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = 0x000102030405060708090a0b0c0d0e0f#128) :
    ∃ out trace, execBlock I (tailBatch four ENC) s = some (out, trace) ∧
      Keeps s out ∧ out.vg.mem = tailMemory four s.vg ∧
      (∀ i < 2, (out.vg.lane .xmm5 i, out.vg.lane .xmm6 i, out.vg.lane .xmm7 i) =
        newTailTerms four (tailTerms four s.vg i) i
          (tailCt four ENC s.vg 0 i ^^^ s.vg.lane .xmm1 i) (tailPower four s.vg 0 i)
          (tailCt four ENC s.vg 1 i) (tailPower four s.vg 1 i)) ∧
      (∀ i < 2, out.vg.lane .xmm12 i = tailCt four ENC s.vg 0 i ^^^ s.vg.lane .xmm1 i ∧
        out.vg.lane .xmm2 i = tailPower four s.vg 0 i) ∧
      (∀ r ∉ [.xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7, .xmm12, .xmm13], ∀ i,
        out.vg.lane r i = s.vg.lane r i) := by
  obtain ⟨a, ha, ka, ma, av, af⟩ := tail_io four s hr₀ hr₁ hw₀ hw₁
  have ea (addr : MemOp) : a.vg.ea addr = s.vg.ea addr := by simp only [State.ea, ka.gpr]
  obtain ⟨b, hb, kb, mb, bv, bf⟩ := tail_hash_inputs four ENC a
    (by rw [ka.rd, ka.wr, ea]; exact hp₀) (by rw [ka.rd, ka.wr, ea]; exact hp₁)
    (fun i hi => (af .xmm0 (by decide) i).trans (hm i hi))
  obtain ⟨out, hc, kc, mc, vals, outside⟩ := tail_products four ENC b
  have hspan : tailIo four ++ ((tailHash four ENC).take 5 ++ (tailHash four ENC).drop 5) =
      tailBatch four ENC := by cases four <;> cases ENC <;> rfl
  have read₀ : a.vg.mem.readW (a.vg.ea (m .r8 0)) 256 = s.vg.mem.readW (s.vg.ea (m .r8 0)) 256 := by
    rw [ma, ea]
    exact tail_read four s.vg _ (hf 0 0 (by decide) (by decide)) (hf 0 1 (by decide) (by decide))
  have read₁ : a.vg.mem.readW (a.vg.ea (m .r8 32)) (8 * tailWidth four) =
      s.vg.mem.readW (s.vg.ea (m .r8 32)) (8 * tailWidth four) := by
    rw [ma, ea]
    have size : 8 * tailWidth four / 8 = tailWidth four := by omega
    apply tail_read four s.vg _
    · rw [size]
      exact hf 1 0 (by decide) (by decide)
    · rw [size]
      exact hf 1 1 (by decide) (by decide)
  have power (j : Nat) (i : Nat) : tailPower four a.vg j i = tailPower four s.vg j i := by
    by_cases hj : j = 0
    · simp only [tailPower, hj, ite_true, pairLane, read₀]
    · cases four
      · change a.vg.mem.readW (a.vg.ea (m .r8 32)) 128 = _ at read₁
        simp only [tailPower, hj, Bool.false_eq_true, ite_false, read₁]
        rfl
      · change a.vg.mem.readW (a.vg.ea (m .r8 32)) 256 = _ at read₁
        simp only [tailPower, hj, ite_false, ite_true, pairLane, read₁]
        rfl
  have first (i : Nat) (hi : i < 2) :
      firstHashData ENC a.vg i = tailCt four ENC s.vg 0 i ^^^ s.vg.lane .xmm1 i := by
    obtain ⟨x, _, y, _⟩ := av i hi
    cases ENC <;> simp only [firstHashData, tailCt, Bool.false_eq_true, ite_true, ite_false,
      af .xmm1 (by decide), x, y]
  have second (i : Nat) (hi : i < 2) (h : four ∨ i = 0) :
      secondHashData four ENC a.vg i = tailCt four ENC s.vg 1 i := by
    obtain ⟨_, x, _, y⟩ := av i hi
    cases ENC <;> simp only [secondHashData, tailCt, Bool.false_eq_true, h, ite_true, ite_false, x, y]
  refine ⟨out, _, hspan ▸ execBlock_app ha (execBlock_app hb hc), ka.trans (kb.trans kc),
    mc.trans (mb.trans ma), ?_, ?_, ?_⟩
  · intro i hi
    have same (r : XReg) (hr : r ∉ [.xmm2, .xmm3, .xmm12, .xmm13]) :=
      (bf r hr i).trans (af r hr i)
    obtain ⟨x₀, x₁, h₀, h₁⟩ := bv i hi
    rw [vals i hi, x₀, h₀, h₁, first i hi, power, power]
    simp only [newTailTerms, tailTerms, same .xmm5 (by decide), same .xmm6 (by decide), same .xmm7 (by decide)]
    split
    · rename_i h
      rw [x₁, second i hi h]
    · rfl
  · intro i hi
    exact ⟨(outside .xmm12 (by decide) i).trans ((bv i hi).1.trans (first i hi)),
      (outside .xmm2 (by decide) i).trans ((bv i hi).2.2.1.trans (power 0 i))⟩
  · intro r hr i
    have h₁ : r ∉ [.xmm2, .xmm3, .xmm12, .xmm13] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      tauto
    have h₂ : r ∉ [.xmm4, .xmm5, .xmm6, .xmm7] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      tauto
    exact (outside r h₂ i).trans ((bf r h₁ i).trans (af r h₁ i))

def foldTerms (t : Quad32 × Quad32 × Quad32) : Quad32 :=
  foldLane t.1 t.2.1 t.2.2

/-- The two lanes' pending GHASH products, viewed after field reduction. -/
def pendingTail (s : G) : Quad32 :=
  foldLane (s.lane .xmm5 0) (s.lane .xmm6 0) (s.lane .xmm7 0) ^^^
    foldLane (s.lane .xmm5 1) (s.lane .xmm6 1) (s.lane .xmm7 1)

private theorem fold_addSchoolbook (t : Quad32 × Quad32 × Quad32) (x h : Quad32) :
    foldTerms (addSchoolbook t x h) = foldTerms t ^^^ mulModel x h := by
  simp only [foldTerms, addSchoolbook, foldLane_xor]
  exact congrArg (foldTerms t ^^^ ·) (lane_mul x h)

private theorem mul_power (h x : Quad32) (k : Nat) (hk : 0 < k) :
    toPoly (mulModel x (pw h k)) = gf128MulRev (toPoly x) (gPower (toPoly h) k) :=
  mul_data _ _ _ (small_gPower _ (small_toPoly h) k) (pw_spec h k hk)

set_option maxRecDepth 20000 in
private theorem hash_three (h c x y z : Quad32) :
    gf128MulRev (toPoly (c ^^^ x)) (gPower (toPoly h) 3) +
      gf128MulRev (toPoly y) (gPower (toPoly h) 2) +
      gf128MulRev (toPoly z) (gPower (toPoly h) 1) =
        ghashPoly (toPoly h) (toPoly c) [toPoly x, toPoly y, toPoly z] := by
  change _ = ghashPoly (toPoly h) (toPoly c) ([x, y, z].map toPoly)
  rw [← sumPow_tailInputs (toPoly h) c [x, y, z] (by simp)]
  simp only [tailInputs_cons, List.map_cons, List.map_nil, sumPow_cons, sumPow_nil, List.length_cons,
    List.length_nil, Nat.reduceAdd, add_zero]
  ac_rfl

/-- The final three blocks store the cipher output and advance GHASH, including
any products from a preceding four-block tail. -/
theorem last_three_blocks (ENC : Bool) (s : S) (h : Quad32)
    (hr₀ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi 0)) 32)
    (hr₁ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi 32)) 16)
    (hw₀ : InRegions s.vg.wr (s.vg.ea (m .rsi 0)) 32)
    (hw₁ : InRegions s.vg.wr (s.vg.ea (m .rsi 32)) 16)
    (hp₀ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r8 0)) 32)
    (hp₁ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r8 32)) 16)
    (hf : ∀ i j : Nat, i < 2 → j < 2 →
      TailDisjoint (s.vg.ea (m .r8 (32 * (i : Int)))) (s.vg.ea (m .rsi (32 * (j : Int))))
        (if i = 0 then 32 else 16) (if j = 0 then 32 else 16))
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = 0x000102030405060708090a0b0c0d0e0f#128)
    (hc : s.vg.lane .xmm1 1 = 0#128)
    (hk₀ : pairLane s.vg .r8 0 0 = pw h 3) (hk₁ : pairLane s.vg .r8 0 1 = pw h 2)
    (hk₂ : s.vg.mem.readW (s.vg.ea (m .r8 32)) 128 = pw h 1) :
    ∃ out trace, execBlock I ((if ENC then EncUpdate.xorThreeBlocks else DecUpdate.xorThreeBlocks) ++
        EncUpdate.ghashMulOneVecUnreduced ++ EncUpdate.reduction) s = some (out, trace) ∧
      Keeps s out ∧ out.vg.mem = tailMemory false s.vg ∧ (∀ i, out.vg.lane .xmm0 i = s.vg.lane .xmm0 i) ∧
      toPoly (out.vg.lane .xmm1 0) =
        toPoly (pendingTail s.vg) +
        ghashPoly (toPoly h) (toPoly (s.vg.lane .xmm1 0))
          [toPoly (tailCt false ENC s.vg 0 0), toPoly (tailCt false ENC s.vg 0 1),
            toPoly (tailCt false ENC s.vg 1 0)] := by
  obtain ⟨a, tr, ha, ka, ma, vals, first, outside⟩ :=
    tail_batch false ENC s hr₀ hr₁ hw₀ hw₁ hp₀ hp₁ hf hm
  obtain ⟨out, hb, kb, mb, mask, res⟩ := ghash_vector_pending a
  refine ⟨out, tr ++ [.addr 0], ?_, ka.trans kb, mb.trans ma, fun i => (mask i).trans (outside .xmm0 (by decide) i), ?_⟩
  · rw [List.append_assoc]
    exact execBlock_app ha hb
  · rw [res]
    change toPoly ((foldTerms (a.vg.lane .xmm5 0, a.vg.lane .xmm6 0, a.vg.lane .xmm7 0) ^^^
      foldTerms (a.vg.lane .xmm5 1, a.vg.lane .xmm6 1, a.vg.lane .xmm7 1)) ^^^ _) = _
    rw [vals 0 (by decide), vals 1 (by decide), (first 0 (by decide)).1, (first 1 (by decide)).1,
      (first 0 (by decide)).2, (first 1 (by decide)).2]
    simp only [newTailTerms, Bool.false_eq_true, false_or, Nat.reduceEqDiff, ite_true, ite_false,
      fold_addSchoolbook, hc, BitVec.xor_zero, tailPower, hk₀, hk₁, hk₂, toPoly_xor]
    rw [BitVec.xor_comm (tailCt false ENC s.vg 0 0), mul_power h _ 3 (by decide),
      mul_power h _ 2 (by decide), mul_power h _ 1 (by decide), ← hash_three]
    simp only [pendingTail, toPoly_xor, tailTerms, Bool.false_eq_true, ite_false, foldTerms]
    ac_rfl

private theorem tail_advance (s : S) :
    ∃ out, execBlock I (EncUpdate.vaesencLoopTail1_1.drop 26) s = some (out, []) ∧
      out.vg.gpr .r8 = s.vg.gpr .r8 + 64#64 ∧ out.vg.gpr .rdi = s.vg.gpr .rdi + 64#64 ∧
      out.vg.gpr .rsi = s.vg.gpr .rsi + 64#64 ∧ out.vg.gpr .rdx = s.vg.gpr .rdx - 64#64 ∧
      (∀ r, r ∉ [Reg.r8, .rdi, .rsi, .rdx] → out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.vg.xmm = s.vg.xmm ∧ out.vg.ymmHi = s.vg.ymmHi ∧
      out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      out.vg.zf = some (s.vg.gpr .rdx == 64#64) := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.vaesencLoopTail1_1, List.drop_succ_cons, List.drop_zero,
      readSrc, srcAddrs, execAlu, gpr_setReg, gpr_arithFlags, reduceCtorEq, ite_false, ite_true]
    rfl
  · refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h₈, hdi, hsi, hdx⟩ := hr
      simp only [gpr_setReg, gpr_arithFlags, h₈, hdi, hsi, hdx, ite_false]
    · exact congrArg some (cmp_eq _ _)

/-- After the four-block tail's final AES rounds, it stores the ciphered
blocks, retains their GHASH products, and advances past those blocks. -/
theorem tail_four_blocks (ENC : Bool) (s : S)
    (hr₀ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi 0)) 32)
    (hr₁ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi 32)) 32)
    (hw₀ : InRegions s.vg.wr (s.vg.ea (m .rsi 0)) 32)
    (hw₁ : InRegions s.vg.wr (s.vg.ea (m .rsi 32)) 32)
    (hp₀ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r8 0)) 32)
    (hp₁ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r8 32)) 32)
    (hf : ∀ i j : Nat, i < 2 → j < 2 →
      TailDisjoint (s.vg.ea (m .r8 (32 * (i : Int)))) (s.vg.ea (m .rsi (32 * (j : Int)))) 32 32)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = 0x000102030405060708090a0b0c0d0e0f#128)
    (hc : s.vg.lane .xmm1 1 = 0#128) :
    ∃ out trace, execBlock I ((if ENC then EncUpdate.vaesencLoopTail1_1 else DecUpdate.vaesencLoopTail1_1).drop 2)
        s = some (out, trace) ∧
      out.vg.gpr .r8 = s.vg.gpr .r8 + 64#64 ∧ out.vg.gpr .rdi = s.vg.gpr .rdi + 64#64 ∧
      out.vg.gpr .rsi = s.vg.gpr .rsi + 64#64 ∧ out.vg.gpr .rdx = s.vg.gpr .rdx - 64#64 ∧
      (∀ r, r ∉ [Reg.r8, .rdi, .rsi, .rdx] → out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = tailMemory true s.vg ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧ out.vg.zf = some (s.vg.gpr .rdx == 64#64) ∧
      (∀ r ∈ [.xmm0, .xmm1, .xmm9, .xmm10, .xmm11], ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      pendingTail out.vg =
        mulModel (tailCt true ENC s.vg 0 0 ^^^ s.vg.lane .xmm1 0) (pairLane s.vg .r8 0 0) ^^^
        mulModel (tailCt true ENC s.vg 0 1) (pairLane s.vg .r8 0 1) ^^^
        mulModel (tailCt true ENC s.vg 1 0) (pairLane s.vg .r8 32 0) ^^^
        mulModel (tailCt true ENC s.vg 1 1) (pairLane s.vg .r8 32 1) := by
  obtain ⟨a, tr, ha, ka, ma, vals, _, outside⟩ := tail_batch true ENC s hr₀ hr₁ hw₀ hw₁ hp₀ hp₁
    (fun i j hi hj => by simpa only [tailWidth, ite_true, ite_self] using hf i j hi hj) hm
  obtain ⟨out, hb, r₈, di, si, dx, others, mem, rd, wr, xmm, ymm, mxcsr, lo, zf⟩ := tail_advance a
  have code : (if ENC then EncUpdate.vaesencLoopTail1_1 else DecUpdate.vaesencLoopTail1_1).drop 2 =
      tailBatch true ENC ++ EncUpdate.vaesencLoopTail1_1.drop 26 := by cases ENC <;> rfl
  have lane (r : XReg) (i : Nat) : out.vg.lane r i = a.vg.lane r i := by simp only [State.lane, xmm, ymm]
  refine ⟨out, tr ++ [], code ▸ execBlock_app ha hb, ?_, ?_, ?_, ?_, ?_, mem.trans ma,
    rd.trans ka.rd, wr.trans ka.wr, mxcsr.trans ka.mxcsr, lo.trans ka.lo, ?_, ?_, ?_⟩
  · rw [r₈, ka.gpr]
  · rw [di, ka.gpr]
  · rw [si, ka.gpr]
  · rw [dx, ka.gpr]
  · intro r hr
    rw [others r hr, ka.gpr]
  · rw [zf, ka.gpr]
  · intro r hr i
    refine (lane r i).trans (outside r ?_ i)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  · have clzero : rind.simd.clmul c64 0#64 = 0#128 := by
      apply toPoly_inj
      simp only [toPoly_clmul, toPoly_zero', mul_zero]
    have hz : foldTerms (0#128, 0#128, 0#128) = 0#128 := by
      simp only [foldTerms, foldLane, show rind.vale.lo 0#128 = 0#64 from rfl, show swap 0#128 = 0#128 from rfl,
        clzero, BitVec.xor_zero]
    simp only [pendingTail, lane]
    change foldTerms (a.vg.lane .xmm5 0, a.vg.lane .xmm6 0, a.vg.lane .xmm7 0) ^^^
      foldTerms (a.vg.lane .xmm5 1, a.vg.lane .xmm6 1, a.vg.lane .xmm7 1) = _
    rw [vals 0 (by decide), vals 1 (by decide)]
    simp only [newTailTerms, tailTerms, tailPower, ite_true, true_or, Nat.reduceEqDiff, ite_false,
      fold_addSchoolbook, hz, BitVec.zero_xor, hc, BitVec.xor_zero]
    ac_rfl

end rind.x86_64.aesgcmavx2asm
