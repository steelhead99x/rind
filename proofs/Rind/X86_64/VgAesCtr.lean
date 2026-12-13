module
public import Rind.X86_64.AesKey
public import Rind.VgAes
public import VerifiedGarbage.Spec.Ctr.Contract
import Rind.AesKw
import VerifiedGarbage.Proof.AesCtr.Inc
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.spec

namespace rind.x86_64

/-- The round count `HwKey::vg_schedule` passes, selected by the key variant. -/
def vgCtrRounds : low.x86_64.aes.HwKey → Nat
  | .Aes128 _ => 10
  | .Aes192 _ => 12
  | .Aes256 _ => 14

/-- `vg_aes_ctr_vaes` meets `aesContract`. The Rust wrapper passes a uniquely
borrowed run, a local copy of the counter and 2176 bytes of scratch, and a
shared 240-byte schedule whose first `16 * (rounds + 1)` bytes its theorem
interprets as `Aes.KeySchedule`. The CPU token supplies the instruction
features. The wrapper discards VG's updated counter.
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Aes/X86_64/FinalScrub.lean#L112
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/AesCtr/X86_64.lean#L21
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/AesCtr32/X86_64.lean#L17
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Aes/X86_64/Variant.lean#L311
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Spec/Ctr/Contract.lean#L57 -/
axiom vg_aes_ctr_vaes_spec (k : low.x86_64.aes.HwKey)
    (token : low.x86_64.cpu.HaveVaesForVgAesCtr) (ctr : Std.Array U8 16#usize)
    (blocks : Slice (Std.Array U8 16#usize)) (key : List VG.Byte)
    (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32)
    (hr : vgCtrRounds k = VG.Spec.Aes.rounds (key.length / 4))
    (hs : (hwRoundKeys k).flatMap leQuad32ToBytes = VG.Spec.Aes.expandKey key)
    (hn : 16 * blocks.length < 2 ^ 64) :
    low.x86_64.aes_ctr.vg_ctr128 k token ctr blocks ⦃ result =>
      result.val.map (fun b => bvs b.val) =
        VG.Spec.Ctr.crypt (VG.Spec.Cbc.aes key) (bvs ctr.val) (blocks.val.map fun b => bvs b.val) ⦄

private theorem vgCounters_ofNat (t : Nat) (len : Nat) :
    VG.Spec.Ctr.counters (be128 t) len = (List.range len).map (fun j => be128 (t + j)) := by
  induction len generalizing t with
  | zero => rfl
  | succ len ih =>
    have hinc : VG.Spec.Ctr.inc (be128 t) = be128 (t + 1) := by
      change VG.Spec.Ctr.ofNat (VG.Spec.Ctr.toNat (VG.Spec.Ctr.ofNat t 16) + 1) 16 = _
      rw [VG.Proof.AesCtr.toNat_ofNat]
      exact VG.Proof.AesCtr.ofNat_congr (Nat.mod_add_mod _ _ _)
    rw [VG.Spec.Ctr.counters, hinc, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- CTR on whole blocks with a counter confined to the low 32 bits. -/
def crypt32 (ciph : VG.Spec.Cbc.Cipher) (t : Nat) (xs : List (List VG.Byte)) : List (List VG.Byte) :=
  List.zipWith VG.Spec.Cbc.xor xs ((List.range xs.length).map fun j =>
    ciph (be128 (ctrBlock 32 t j)))

@[simp]
theorem length_crypt32 (ciph : VG.Spec.Cbc.Cipher) (t : Nat) (xs : List (List VG.Byte)) :
    (crypt32 ciph t xs).length = xs.length := by simp [crypt32]

/-- The next run retains the nonce and starts at the wrapped counter. -/
theorem crypt32_append (ciph : VG.Spec.Cbc.Cipher) (t : Nat) (xs ys : List (List VG.Byte)) :
    crypt32 ciph t (xs ++ ys) =
      crypt32 ciph t xs ++ crypt32 ciph (ctrBlock 32 t xs.length) ys := by
  simp only [crypt32, List.length_append, List.range_add, List.map_append, List.map_map]
  rw [List.zipWith_append (by simp)]
  have hnext (j : Nat) : ctrBlock 32 (ctrBlock 32 t xs.length) j = ctrBlock 32 t (xs.length + j) := by
    unfold ctrBlock
    omega
  simp only [hnext, Function.comp_def]

/-- One VG run agrees with the 32-bit counter for every block before the
wrap. It may finish exactly at the wrap because the final counter is discarded. -/
theorem vgCrypt_before_wrap (ciph : VG.Spec.Cbc.Cipher) (t : Nat) (xs : List (List VG.Byte))
    (hr : xs.length ≤ 2 ^ 32 - t % 2 ^ 32) :
    VG.Spec.Ctr.crypt ciph (be128 t) xs = crypt32 ciph t xs := by
  rw [VG.Spec.Ctr.crypt, vgCounters_ofNat, List.map_map, crypt32]
  apply congrArg (List.zipWith VG.Spec.Cbc.xor xs)
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  have ht : t % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hctr : ctrBlock 32 t j = t + j := by
    unfold ctrBlock
    rw [Nat.mod_eq_of_lt (show t % 2 ^ 32 + j < 2 ^ 32 by omega)]
    omega
  simp [hctr]

/-- The schedule bytes in the wrapper's borrowed key are the ones VG reads. -/
theorem vgCtrSchedule (alg : Algorithm) (key : List VG.Byte) (hkey : key.length = 4 * nk alg)
    (k : low.x86_64.aes.HwKey) (hk : HwKeyIs alg (seqNat8ToSeqNat32LE key) k) :
    vgCtrRounds k = VG.Spec.Aes.rounds (key.length / 4) ∧
      (hwRoundKeys k).flatMap leQuad32ToBytes = VG.Spec.Aes.expandKey key := by
  rw [rind.vale.vg.expandKey_eq alg key hkey]
  cases k <;> rcases hk with ⟨rfl, h⟩ <;>
    simp [vgCtrRounds, hwRoundKeys, h, leSeqQuad32ToBytes, hkey, nk, VG.Spec.Aes.rounds]

/-- One invocation of the opaque wrapper implements a segment of CTR32. -/
theorem vgCtr128_spec (alg : Algorithm) (key : List VG.Byte) (hkey : key.length = 4 * nk alg)
    (k : low.x86_64.aes.HwKey) (hk : HwKeyIs alg (seqNat8ToSeqNat32LE key) k)
    (token : low.x86_64.cpu.HaveVaesForVgAesCtr) (ctr : Std.Array U8 16#usize)
    (t : Nat) (hctr : bvs ctr.val = be128 t) (blocks : Slice (Std.Array U8 16#usize))
    (hw : blocks.length ≤ 2 ^ 32 - t % 2 ^ 32) :
    low.x86_64.aes_ctr.vg_ctr128 k token ctr blocks ⦃ result =>
      result.val.map (fun b => bvs b.val) =
        crypt32 (VG.Spec.Cbc.aes key) t (blocks.val.map fun b => bvs b.val) ⦄ := by
  obtain ⟨hr, hs⟩ := vgCtrSchedule alg key hkey k hk
  have hk' : key.length = 16 ∨ key.length = 24 ∨ key.length = 32 := by
    rw [hkey]
    cases alg <;> decide
  apply WP.spec_mono (vg_aes_ctr_vaes_spec k token ctr blocks key hk' hr hs (by omega))
  intro r h
  rw [h, hctr, vgCrypt_before_wrap _ _ _ (by simpa [Slice.length] using hw)]

/-- A mutable run of AES blocks. -/
abbrev Blocks := Slice (Std.Array U8 16#usize)

/-- The bytes of each block in a run. -/
def blockBytes (s : Blocks) : List (List VG.Byte) := s.val.map fun b => bvs b.val

private theorem replaceCounter (x : U128) (c : U32) :
    ((x &&& ~~~(core.convert.num.FromU128U32.from core.num.U32.MAX)) |||
      core.convert.num.FromU128U32.from c).val = x.val / 2 ^ 32 * 2 ^ 32 + c.val := by
  change ((x.bv &&& ~~~(0xffffffff#128)) ||| c.bv.setWidth 128).toNat = _
  -- Bit by bit, not `bv_decide`, so no native-evaluation axiom enters the proof.
  have he : (x.bv &&& ~~~(0xffffffff#128)) ||| c.bv.setWidth 128 =
      x.bv.extractLsb' 32 96 ++ c.bv := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hm : (0xffffffff#128).getLsbD i = decide (i < 32) := by
      rw [show (0xffffffff#128) = BitVec.ofNat 128 (2 ^ 32 - 1) from rfl, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow_sub_one]
      simp [hi]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hm, BitVec.getLsbD_append,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h : i < 32
    · simp [h]
    · simp only [h, decide_false, Bool.not_false, Bool.and_true, ↓reduceIte]
      rw [BitVec.getLsbD_of_ge c.bv i (by omega), Bool.or_false]
      simp [show i - 32 < 96 by omega, show 32 + (i - 32) = i by omega]
  rw [he, BitVec.toNat_append_eq_mul_add,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hx : x.val < 2 ^ 128 := x.hBounds
  change x.val / 2 ^ 32 % 2 ^ 96 * 2 ^ 32 + c.val = _
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem runLength (c : U32) (r : Blocks) :
    low.x86_64.aes_ctr.vg_run_len c r.len ⦃ len => len.val = min r.length (2 ^ 32 - c.val) ⦄ := by
  let w := core.num.U64.wrapping_add (core.convert.num.FromU64U32.from (~~~c)) 1#u64
  have hc : c.val < 2 ^ 32 := c.hBounds
  have hw : w.val = 2 ^ 32 - c.val := by
    simp only [w, core.num.U64.wrapping_add_val_eq, core.convert.num.FromU64U32.from_val_eq]
    have hnot : (~~~c).val = 2 ^ 32 - 1 - c.val := by
      change (~~~c.bv).toNat = _
      rw [BitVec.toNat_not]
      rfl
    rw [hnot, UScalar.size_def, UScalarTy.U64_numBits_eq]
    change (2 ^ 32 - 1 - c.val + 1) % 2 ^ 64 = _
    omega
  unfold low.x86_64.aes_ctr.vg_run_len
  simp only [lift, bind_ok]
  change (do
    let z ← Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from w
    ok (core.cmp.impls.OrdUsize.min r.len (core.result.Result.unwrap_or z core.num.Usize.MAX)))
      ⦃ len => len.val = min r.length (2 ^ 32 - c.val) ⦄
  simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar]
  split
  · rename_i hfit
    simp only [bind_ok, WP.spec_ok, core.result.Result.unwrap_or, core.cmp.impls.OrdUsize.min_val, Slice.len_val]
    have hcast := UScalar.cast_inBounds_spec .Usize w hfit
    simp only [lift, WP.spec_ok] at hcast
    rw [hcast, hw]
  · rename_i hfit
    simp only [bind_ok, WP.spec_ok, core.result.Result.unwrap_or, core.cmp.impls.OrdUsize.min_val, Slice.len_val]
    rw [UScalar.max_USize_eq] at hfit
    have hr := Slice.length_ineq r
    have hrl : r.length = r.val.length := rfl
    change min r.length Usize.max = _
    rw [Nat.min_eq_left hr, Nat.min_eq_left (by omega)]

/-- The wrap-splitting Rust loop composes calls to the single-run wrapper. -/
theorem vgCtr32_spec (alg : Algorithm) (key : List VG.Byte) (hkey : key.length = 4 * nk alg)
    (k : low.x86_64.aes.HwKey) (hk : HwKeyIs alg (seqNat8ToSeqNat32LE key) k)
    (token : low.x86_64.cpu.HaveVaesForVgAesCtr) (iv : Std.Array U8 16#usize) (blocks : Blocks)
    (hn : 16 * blocks.length < 2 ^ 64) :
    low.x86_64.aes_ctr.vg_ctr32 k token iv blocks ⦃ s =>
      blockBytes s = crypt32 (VG.Spec.Cbc.aes key) (ofBe (bvs iv.val)) (blockBytes blocks) ⦄ := by
  let cipher := VG.Spec.Cbc.aes key
  let input := core.num.U128.from_be_bytes iv
  let nonce := input &&& ~~~(core.convert.num.FromU128U32.from core.num.U32.MAX)
  let start (c : U32) := input.val / 2 ^ 32 * 2 ^ 32 + c.val
  have hinput : input.val = ofBe (bvs iv.val) := by
    unfold input core.num.U128.from_be_bytes
    simpa only [UScalar.val, BitVec.toNat_cast] using rind.vale.toNat_fromBEBytes (bvs iv.val)
  rw [← hinput]
  unfold low.x86_64.aes_ctr.vg_ctr32
  simp only [lift, bind_ok]
  unfold low.x86_64.aes_ctr.vg_ctr32_loop
  apply loop.spec_decr_nat (fun x => x.2.1.length)
    (fun x => 16 * x.2.1.length < 2 ^ 64 ∧
      ∀ r : Blocks, r.length = x.2.1.length →
        blockBytes r = crypt32 cipher (start x.2.2) (blockBytes x.2.1) →
        blockBytes (x.1 r) = crypt32 cipher input.val (blockBytes blocks))
  · rintro ⟨back, rest, c⟩ ⟨hb, hback⟩
    simp only at hb hback ⊢
    unfold low.x86_64.aes_ctr.vg_ctr32_loop.body
    simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
    by_cases h0 : rest.val.length = 0
    · simp only [decide_eq_true h0, ↓reduceIte, WP.spec_ok]
      rw [hback _ rfl]
      have he : rest.val = [] := List.length_eq_zero_iff.mp h0
      simp [blockBytes, he, crypt32]
    simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    apply WP.spec_bind (runLength c rest)
    intro len hlen
    have hrestl : rest.length = rest.val.length := rfl
    have hc : c.val < 2 ^ 32 := c.hBounds
    have hbound : len.val ≤ rest.length ∧ len.val ≤ 2 ^ 32 - c.val := by omega
    have hpos : 0 < len.val := by omega
    apply WP.spec_bind (core.slice.Slice.split_at_mut.spec rest len hbound.1)
    rintro ⟨⟨run, tail⟩, sback⟩ ⟨hr, ht, hrun, htail, hsback⟩
    simp only at hr ht hrun htail
    have e (n : U128) : bvs (core.num.U128.to_be_bytes n).val = be128 n.val := by
      simp only [core.num.U128.to_be_bytes, Std.Array.from_val, bvs, List.map_map]
      rw [show ((fun x : U8 => x.bv) ∘ UScalar.mk) = id from rfl, List.map_id, toBEBytes_eq 16 rfl]
      rfl
    apply WP.spec_bind (vgCtr128_spec alg key hkey k hk token _ (start c)
      (by rw [e, replaceCounter input c]) run (by
        have hstart : start c % 2 ^ 32 = c.val := by unfold start; omega
        rw [hr, hstart]
        exact hbound.2))
    intro updated hu
    have hupdated : updated.length = run.length := by
      have he := congrArg List.length hu
      simpa [blockBytes, Slice.length] using he
    refine (WP.spec_ok _).2 ?_
    change (16 * tail.length < 2 ^ 64 ∧ _) ∧ tail.length < rest.length
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    intro r hrl hsv
    obtain ⟨hs, hfull⟩ := hsback updated r (hupdated.trans hr) (hrl.trans ht)
    have hrlen : (blockBytes run).length = len.val := by simpa [blockBytes, Slice.length] using hr
    have hsplit : blockBytes rest = blockBytes run ++ blockBytes tail := by
      simp only [blockBytes, hrun, htail, ← List.map_append, List.take_append_drop]
    have hc' : start (core.num.U32.wrapping_add c (UScalar.cast .U32 len)) =
        ctrBlock 32 (start c) len.val := by
      simp only [start, ctrBlock, core.num.U32.wrapping_add_val_eq, UScalar.cast_val_eq]
      rw [UScalar.size_def, UScalarTy.U32_numBits_eq]
      omega
    apply hback _ hfull
    have hmerged : blockBytes (sback (updated, r)) = blockBytes updated ++ blockBytes r := by
      simp only [blockBytes, hs, List.map_append]
    change blockBytes updated = _ at hu
    rw [hmerged, hu, hsv, hsplit, crypt32_append, hrlen, hc']
    rfl
  · refine ⟨hn, fun r _ h => ?_⟩
    have hstart : start (UScalar.cast .U32 input) = input.val := by
      simp only [start, UScalar.cast_val_eq]
      change input.val / 2 ^ 32 * 2 ^ 32 + input.val % 2 ^ 32 = input.val
      omega
    rw [hstart] at h
    exact h

end rind.x86_64
