module
public import Rind.X86_64.MlDsaExpandS
@[expose] public section

/-!
# ML-DSA's `ExpandMask` on x86_64

`expand_mask` squeezes each mask polynomial's 5 SHAKE256 blocks from its seed
`ρ'' ‖ IntegerToBytes(κ + r, 2)`, 8 lanes at once, and unpacks the first
`32 (1 + bitlen (γ₁ - 1))` bytes as `unpack_z` does a signature's `z`: FIPS
204's `ExpandMask` (Algorithm 34).
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64

namespace MlDsaMask

open MlKemCoding MlDsaRoutines MlDsaPack MlDsaBall MlDsaExpand MlDsaExpandS

/-- `IntegerToBytes(x, 2)` of a `u16`, as `to_le_bytes` writes it. -/
theorem le16_u16 (x : U16) :
    ((x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)).map (·.bv)) = integerToBytes x.val 2 := by
  have hc : x.bv.toNat = x.val := UScalar.bv_toNat x
  rw [BitVec.toLEBytes, BitVec.toLEBytes, BitVec.toLEBytes]
  simp only [integerToBytes, List.map_cons, List.map_nil,
    List.range_succ, List.range_zero, List.nil_append, List.map_append]
  refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩
  · apply BitVec.eq_of_toNat_eq
    show (BitVec.setWidth 8 x.bv).toNat = (BitVec.ofNat 8 (x.val / 256 ^ 0)).toNat
    rw [BitVec.toNat_setWidth, hc, BitVec.toNat_ofNat]
    simp
  · apply BitVec.eq_of_toNat_eq
    show (BitVec.setWidth 8 (BitVec.setWidth (16 - 8) (x.bv >>> 8))).toNat =
      (BitVec.ofNat 8 (x.val / 256 ^ 1)).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hc, BitVec.toNat_ofNat]
    have := x.hBounds
    simp only [Nat.shiftRight_eq_div_pow]
    omega

/-- The seeds loop writes lane `n`'s seed `ρ'' ‖ IntegerToBytes(κ + n, 2)`. -/
theorem seeds_loop_spec (rho : Std.Array U8 64#usize) (kappa : U16)
    (iter : core.ops.range.Range Usize) (he : iter.end.val = 8) (hs : iter.start.val = 0)
    (seeds : Std.Array (Std.Array U8 66#usize) 8#usize) :
    mid.mldsa.expand_mask_loop0 iter rho kappa seeds ⦃ r =>
      ∀ n < 8, bv (r.val[n]!).val = seedS (bv rho.val) ((kappa.val + n) % 65536) ⦄ := by
  unfold mid.mldsa.expand_mask_loop0
  apply range_loop' (σ := Std.Array (Std.Array U8 66#usize) 8#usize) 8
    (fun t (g : Std.Array (Std.Array U8 66#usize) 8#usize) =>
      ∀ n < t, bv (g.val[n]!).val = seedS (bv rho.val) ((kappa.val + n) % 65536)) _ _ _
    iter seeds he (by omega) (by rw [hs]; intro n hn; omega)
  rintro it g he' hs' hinv
  unfold mid.mldsa.expand_mask_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    step*
    refine ⟨by rw [he1]; exact he', hst, by omega, fun n hn => ?_⟩
    have hgl : g.val.length = 8 := g.property
    rw [index_mut_back2_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by
      rw [index_mut_back_post, Std.Array.set_val_eq, List.length_set, hgl]; omega)]
    by_cases hn' : it.start.val = n
    · rw [ite_eq_left hn']
      subst hn'
      have ha2 : a2 = index_mut_back1 s2 := by
        rw [a2_post, index_mut_back_post]; simp
      have hv : (index_mut_back3 s5).val = (a.val.setSlice! 0 rho.val).setSlice! 64 a3.val := by
        rw [s3_post2, ha2, s_post2, s2_post, s1_post, s5_post, s4_post]; simp
      rw [hv, seedS_bytes _ _ _ a.property rho.property a3.property, a3_post, seedS]
      congr 1
      rw [bv, le16_u16]
      congr 1
      have hi : i.val = it.start.val := by rw [i_post, UScalar.cast_val_eq]; simp; omega
      rw [i1_post, core.num.U16.wrapping_add_val_eq, hi, UScalar.size,
        show (2 : ℕ) ^ UScalarTy.U16.numBits = 65536 from rfl]
    · rw [ite_eq_right hn', index_mut_back_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by rw [hgl]; omega),
        ite_eq_right hn']
      exact hinv n (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = 8 := by omega
    rw [this] at hinv
    exact hinv

/-- The unpack loop reads each of the first `L` lanes' first `ZP` bytes as
`BitUnpack(·, γ₁ - 1, γ₁)`. -/
theorem unpack_loop_spec (havx : MlDsaRoutines.HasAvx2) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (bits : U32) (ZP : Usize)
    (hbits : P.GAMMA1_BITS = ok bits) (hb : bits.val = 17 ∨ bits.val = 19)
    (hZP : P.Z_PACKED = ok ZP) (hZPv : ZP.val = 32 * (bits.val + 1))
    (buf : Std.Array (Std.Array U8 680#usize) 8#usize) (L : ℕ) (hL : L ≤ 8)
    (iter : core.ops.range.Range Usize) (he : iter.end.val = L) (hs : iter.start.val = 0)
    (y : Slice Coeffs) (hy : y.length = L) :
    mid.mldsa.expand_mask_loop1 P iter y buf ⦃ r => r.length = L ∧ ∀ n < L, ∀ i < 256,
      ((r.val[n]!).val[i]!).val =
        (bitUnpack ((bv (buf.val[n]!).val).take ZP.val) (2 ^ bits.val - 1) (2 ^ bits.val))[i]! ⦄ := by
  have hbl : bitlen (2 ^ bits.val - 1 + 2 ^ bits.val) = bits.val + 1 := by
    rcases hb with e | e <;> rw [e] <;> decide
  unfold mid.mldsa.expand_mask_loop1
  apply range_loop' (σ := Slice Coeffs) L
    (fun t (g : Slice Coeffs) => g.length = L ∧ ∀ n < t, ∀ i < 256, ((g.val[n]!).val[i]!).val =
        (bitUnpack ((bv (buf.val[n]!).val).take ZP.val) (2 ^ bits.val - 1) (2 ^ bits.val))[i]!) _ _ _
    iter y he (by omega) ⟨hy, by rw [hs]; intro n hn; omega⟩
  rintro it g he' hs' ⟨hgl, hinv⟩
  unfold mid.mldsa.expand_mask_loop1.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    step*
    simp only [hZP, bind_ok]
    step as ⟨sl, hsl1, hsl2⟩
    case h => simp; omega
    step with unpack_z_spec havx P bits hbits hb mp sl (by rw [hsl2, hZPv]) as ⟨mp1, hmp1⟩
    refine ⟨by rw [he1]; exact he', hst, by omega, by rw [index_mut_back_post]; simp [hgl],
      fun n hn i hi => ?_⟩
    rw [index_mut_back_post, Slice.set_val_eq, list_set_getElem! _ _ _ (by
      simp only [Slice.length] at hgl; omega)]
    by_cases hn' : it.start.val = n
    · rw [ite_eq_left hn', hmp1 i hi]
      have hsb : (bv (buf.val[n]!).val).take ZP.val = sl.val.map (·.bv) := by
        rw [hsl1, ← hn', getElem!_pos buf.val it.start.val (by simp; omega), ← a_post]
        simp [List.slice, bv, List.map_take]
      rw [hsb, bitUnpack_leNat _ _ _ _ hi, hbl, mul_comm i]
      push_cast
      rfl
    · rw [ite_eq_right hn']
      exact hinv n (by omega) i hi
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = L := by omega
    rw [this] at hinv
    exact ⟨hgl, hinv⟩

/-- `expand_mask` writes FIPS 204's `ExpandMask(ρ'', κ)` (Algorithm 34) into
the first `ℓ` polynomials of `y`, for `κ + ℓ ≤ 2 ^ 16`. -/
theorem expand_mask_spec (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (L : Usize) (bits : U32) (ZP : Usize) (hL : P.L = ok L) (hLv : 1 ≤ L.val ∧ L.val ≤ 7)
    (hbits : P.GAMMA1_BITS = ok bits) (hb : bits.val = 17 ∨ bits.val = 19)
    (hZP : P.Z_PACKED = ok ZP) (hZPv : ZP.val = 32 * (bits.val + 1))
    (rho : Std.Array U8 64#usize) (kappa : U16) (hk : kappa.val + L.val ≤ 2 ^ 16)
    (y : Slice Coeffs) (hy : y.length = L.val) (p : Params) (hpl : p.ℓ = L.val)
    (hγ : p.γ₁ = 2 ^ bits.val) :
    mid.mldsa.expand_mask P rho kappa y ⦃ y' => y'.length = L.val ∧ ∀ r < L.val, ∀ i < 256,
      ((y'.val[r]!).val[i]!).val = ((expandMask p (bv rho.val) kappa.val)[r]!)[i]! ⦄ := by
  unfold mid.mldsa.expand_mask
  simp only [hL, bind_ok]
  step with massert_spec (L ≤ mid.mldsa.MAX_L) (by simp [mid.mldsa.MAX_L]; omega)
  step with seeds_loop_spec rho kappa { start := 0#usize, «end» := 8#usize } rfl rfl _ as ⟨seeds1, hseeds⟩
  step as ⟨sd, hsd, hsdl⟩
  have hsv : ∀ j < L.val, sd.val[j]! = seeds1.val[j]! := by
    intro j hj
    rw [hsd, Std.Array.val_to_slice, List.getElem!_slice _ _ _ _ ⟨by rw [seeds1.property]; scalar_tac, by omega⟩,
      Nat.zero_add]
  have hMs : ∀ j < L.val, bv (sd.val[j]!).val = seedS (bv rho.val) (kappa.val + j) := by
    intro j hj
    rw [hsv j hj, hseeds j (by omega), Nat.mod_eq_of_lt (by omega)]
  step with shake8x_new_spec 136#usize (by decide) (LEN := 66#usize) (by decide) sd
    ⟨by rw [hsdl]; exact hLv.1, by rw [hsdl]; omega⟩ as ⟨xof, hxl, hx⟩
  step with shake8x_squeeze_spec h (N := 680#usize) (by decide) (by decide) xof _ 0 hx _
    as ⟨xof1, buf1, hx1l, hx1, hbuf⟩
  step with unpack_loop_spec havx P bits ZP hbits hb hZP hZPv buf1 L.val (by omega) { start := 0#usize, «end» := L } rfl rfl y hy
    as ⟨y', hy'l, hy'⟩
  refine ⟨hy'l, fun r hr i hi => ?_⟩
  rw [hy' r hr i hi]
  have hc : 32 * (1 + bitlen (p.γ₁ - 1)) = ZP.val := by
    rcases hb with e | e <;> rw [hγ, hZPv, e] <;> decide
  have he : (expandMask p (bv rho.val) kappa.val)[r]! =
      bitUnpack (rind.spec.shake256 (seedS (bv rho.val) (kappa.val + r)) ZP.val) (2 ^ bits.val - 1) (2 ^ bits.val) := by
    unfold expandMask
    dsimp only
    rw [getElem!_pos _ r (by simp; omega), List.getElem_map, List.getElem_range, hc, H,
      rind.spec.vgSha3.shake256_eq_vg, ← seedS, hγ]
  have hZ : ZP.val ≤ 680 := by rw [hZPv]; omega
  have ht : List.take ZP.val (bv (buf1.val[r]!).val) = rind.spec.shake256 (bv (sd.val[r]!).val) ZP.val := by
    rw [hbuf r (by rw [hxl, hsdl]; exact hr), Nat.mul_zero, Nat.zero_add, List.drop_zero]
    exact shake256_take _ _ _ hZ
  rw [he, ← hMs r hr, ht]

end MlDsaMask

end rind.x86_64
