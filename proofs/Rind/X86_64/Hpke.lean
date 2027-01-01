module
public import Rind.X86_64.HkdfAead
public import Rind.X86_64.ChaCha20Poly1305Api
public import Rind.X86_64.Sha3
public import Rind.HpkeSpec
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.hpke rind.vale

/-!
# HPKE's key schedule and contexts, `high::hpke`

RFC 9180's `LabeledExtract` (`Labels::extract`) and `LabeledExpand`
(`labeled_expand`), a DHKEM's `ExtractAndExpand` (`SharedSecret::dh`), base
mode's `KeySchedule` (`KeySchedule::new` and `KeySchedule::exporter`, and
`schedule`, which also derives the AEAD key and base nonce), and `Export`
(`Exporter::export`), against `Rind.HpkeSpec`, over HMAC with any of
`high::hmac`'s hashes, down to `Rind.X86_64.Hkdf`. They are translated in the
KDF pass alongside the sender and recipient operations and the PQ seed
derivation. The AEAD and SHAKE256 proofs apply across translation families. Every input the caller passes is taken to be at most
2^56 bytes, far below the hashes' 2^61-byte limit. `admin/prove` writes the
aarch64 proof from this file with the target renamed.
-/

namespace rind.x86_64.kdf

/-! ## Bytes -/

/-- A `u16`'s big-endian bytes are `I2OSP(n, 2)`. -/
theorem bv_toBE16 (x : U16) :
    bv (x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8)) = i2osp2 x.val := by
  simp only [bv, List.map_map, i2osp2, rind.exec.bytesBE_eq]
  rw [show ((fun x : U8 => x.bv) ∘ @UScalar.mk UScalarTy.U8) = id from rfl, List.map_id]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt x.bv.isLt).symm

theorem bv_to_be_bytes_u16 (x : U16) :
    bv (core.num.U16.to_be_bytes x).val = i2osp2 x.val := by
  have h := core.num.U16.to_be_bytes.step_spec x
  simp only [lift, WP.spec_ok] at h
  rw [h, bv_toBE16]

theorem length_toBE16 (x : U16) :
    (x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8)).length = 2 := by
  simp [BitVec.toBEBytes_length]

/-- Taking the written prefix after writing `b` into `X` at `i`. -/
theorem take_set (X b : List U8) (i n : Nat) (hn : n = i + b.length) (h : n ≤ X.length) :
    (X.setSlice! i b).take n = X.take i ++ b := by
  rw [setSlice!_eq _ _ _ (by omega), List.take_left' (by simp; omega)]

theorem version_bv : bv high.hpke.VERSION.val = version := by
  unfold high.hpke.VERSION; rfl

theorem version_length : high.hpke.VERSION.length = 7 := by
  unfold high.hpke.VERSION; rfl

theorem maxInput_ge : 2 ^ 58 ≤ maxInput := by simp [maxInput, U64.max_eq]

theorem hmacBlock_le (a : high.hmac.Algorithm) : hmacBlock a ≤ 128 := by cases a <;> decide

theorem tagLen_le_64 (a : high.hmac.Algorithm) : tagLen a ≤ 64 := by cases a <;> decide

/-! ## The labels' literals -/

theorem lit_empty : bv (Array.to_slice (Std.Array.empty U8)).val = [] := rfl

theorem lit_eae_prk : bv (Array.to_slice
    (Array.make 7#usize [101#u8, 97#u8, 101#u8, 95#u8, 112#u8, 114#u8, 107#u8])).val =
    labelEaePrk := by decide

theorem lit_shared_secret : bv (Array.to_slice (Array.make 13#usize [115#u8, 104#u8, 97#u8,
    114#u8, 101#u8, 100#u8, 95#u8, 115#u8, 101#u8, 99#u8, 114#u8, 101#u8, 116#u8])).val =
    labelSharedSecret := by decide

theorem lit_psk_id_hash : bv (Array.to_slice (Array.make 11#usize [112#u8, 115#u8, 107#u8,
    95#u8, 105#u8, 100#u8, 95#u8, 104#u8, 97#u8, 115#u8, 104#u8])).val = labelPskIdHash := by
  decide

theorem lit_info_hash : bv (Array.to_slice (Array.make 9#usize [105#u8, 110#u8, 102#u8, 111#u8,
    95#u8, 104#u8, 97#u8, 115#u8, 104#u8])).val = labelInfoHash := by decide

theorem lit_secret : bv (Array.to_slice
    (Array.make 6#usize [115#u8, 101#u8, 99#u8, 114#u8, 101#u8, 116#u8])).val = labelSecret := by
  decide

theorem lit_key : bv (Array.to_slice (Array.make 3#usize [107#u8, 101#u8, 121#u8])).val =
    labelKey := by decide

theorem lit_base_nonce : bv (Array.to_slice (Array.make 10#usize [98#u8, 97#u8, 115#u8, 101#u8,
    95#u8, 110#u8, 111#u8, 110#u8, 99#u8, 101#u8])).val = labelBaseNonce := by decide

theorem lit_exp : bv (Array.to_slice (Array.make 3#usize [101#u8, 120#u8, 112#u8])).val =
    labelExp := by decide

theorem lit_sec : bv (Array.to_slice (Array.make 3#usize [115#u8, 101#u8, 99#u8])).val =
    labelSec := by decide

/-! ## `Labels` -/

/-- `l` labels under `suite_id` `sid` with HKDF over `a`. -/
def LabelsOf (a : high.hmac.Algorithm) (sid : List Byte) (l : high.hpke.Labels) : Prop :=
  l.kdf = a ∧ l.suite_id_len.val = sid.length ∧ sid.length ≤ 10 ∧
    bv (l.suite_id.val.take sid.length) = sid

theorem suite_id_spec (a : high.hmac.Algorithm) (sid : List Byte) (l : high.hpke.Labels)
    (hl : LabelsOf a sid l) :
    high.hpke.Labels.impl.suite_id l ⦃ s => bv s.val = sid ∧ s.length = sid.length ⦄ := by
  obtain ⟨-, hlen, h10, hb⟩ := hl
  unfold high.hpke.Labels.impl.suite_id
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec as ⟨s, hs1, hs2⟩
  · refine ⟨?_, ?_⟩
    · rw [hs1, ← hb, hlen]; simp [List.slice, Array.val_to_slice]
    · rw [hs2, hlen]

/-- `Labels::for_kem`: `suite_id` is `"KEM" || I2OSP(kem_id, 2)`. -/
theorem labels_kem_spec (kem : high.hpke.Kem) (a : high.hmac.Algorithm) :
    high.hpke.Labels.for_kem kem a ⦃ l => LabelsOf a (kemSuiteId kem.id.val) l ⦄ := by
  unfold high.hpke.Labels.for_kem
  step as ⟨s, back, hs1, hs2, hback⟩
  step as ⟨s1, hs1v⟩
  step as ⟨s2, hs2v⟩
  step as ⟨s3, back1, h31, h32, hback1⟩
  step as ⟨a1, ha1⟩
  step as ⟨s4, hs4⟩
  step as ⟨s5, hs5⟩
  have hk : (kemSuiteId kem.id.val).length = 5 := by simp [kemSuiteId, labelKem, i2osp2, ascii]
  refine ⟨rfl, by rw [hk]; rfl, by rw [hk]; decide, ?_⟩
  rw [hk, hback1, hs5, hs4, hback, hs2v, hs1v]
  simp only [Array.val_to_slice, Array.make_val, Array.repeat_val, ha1]
  rw [take_set _ _ _ _ (by rw [length_toBE16]) (by simp), take_set _ _ _ _ (by simp) (by simp)]
  simp only [List.take_zero, List.nil_append, bv_append, bv_toBE16, kemSuiteId]
  rw [show bv [75#u8, 69#u8, 77#u8] = labelKem by decide]

/-- `Labels::hpke`: `suite_id` is `"HPKE" || I2OSP(kem_id, 2) ||
I2OSP(kdf_id, 2) || I2OSP(aead_id, 2)`. -/
theorem labels_hpke_spec (kem : high.hpke.Kem) (kdf : high.hpke.Kdf) (aead_id : U16) :
    high.hpke.Labels.hpke kem kdf aead_id ⦃ l =>
      LabelsOf kdf.hkdf (hpkeSuiteId kem.id.val kdf.id.val aead_id.val) l ⦄ := by
  unfold high.hpke.Labels.hpke
  step as ⟨s, back, hs1, hs2, hback⟩
  step as ⟨s1, hs1v⟩
  step as ⟨s2, hs2v⟩
  step as ⟨s3, back1, h31, h32, hback1⟩
  step as ⟨a1, ha1⟩
  step as ⟨s4, hs4⟩
  step as ⟨s5, hs5⟩
  step as ⟨s6, back2, h61, h62, hback2⟩
  step as ⟨a2, ha2⟩
  step as ⟨s7, hs7⟩
  step as ⟨s8, hs8⟩
  step as ⟨s9, back3, h91, h92, hback3⟩
  step as ⟨a3, ha3⟩
  step as ⟨s10, hs10⟩
  step as ⟨s11, hs11⟩
  have hk : (hpkeSuiteId kem.id.val kdf.id.val aead_id.val).length = 10 := by
    simp [hpkeSuiteId, labelHpke, i2osp2, ascii]
  refine ⟨rfl, by rw [hk]; rfl, by rw [hk], ?_⟩
  rw [hk, hback3, hs11, hs10, hback2, hs8, hs7, hback1, hs5, hs4, hback, hs2v, hs1v]
  simp only [Array.val_to_slice, Array.make_val, Array.repeat_val, ha1, ha2, ha3]
  rw [take_set _ _ _ _ (by rw [length_toBE16]) (by simp),
    take_set _ _ _ _ (by rw [length_toBE16]) (by simp),
    take_set _ _ _ _ (by rw [length_toBE16]) (by simp),
    take_set _ _ _ _ (by simp) (by simp)]
  simp only [List.take_zero, List.nil_append, bv_append, bv_toBE16, hpkeSuiteId]
  rw [show bv [72#u8, 80#u8, 75#u8, 69#u8] = labelHpke by decide]

/-- `Labels::extract` is `LabeledExtract(salt, label, ikm)`. -/
theorem labels_extract_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (sid : List Byte)
    (l : high.hpke.Labels) (hl : LabelsOf a sid l) (salt label ikm : Slice U8)
    (hs : salt.length ≤ 2 ^ 56) (hlab : label.length ≤ 2 ^ 56) (hikm : ikm.length ≤ 2 ^ 56) :
    high.hpke.Labels.extract l salt label ikm ⦃ d =>
      outLen d.id = tagLen a ∧
        digestBytes d = labeledExtract (hmacOf a) sid (bv salt.val) (bv label.val) (bv ikm.val) ⦄ := by
  have hmax := maxInput_ge
  have hb := hmacBlock_le a
  have h10 := hl.2.2.1
  unfold high.hpke.Labels.extract
  simp only [high.hkdf.Algorithm.hmac, bind_ok, hl.1]
  apply WP.spec_bind (key_new_spec a hr salt (by omega))
  intro k hk
  apply WP.spec_bind (key_start_spec a hr _ k hk)
  intro c0 hc0
  apply WP.spec_bind (stream_update_spec a hr _ [] c0 hc0 high.hpke.VERSION (by
    rw [version_length]; simp; omega))
  intro c1 hc1
  apply WP.spec_bind (suite_id_spec a sid l hl)
  rintro s ⟨hsv, hsl⟩
  have hv7 := version_length
  simp only [Slice.length] at hv7
  apply WP.spec_bind (stream_update_spec a hr _ _ c1 hc1 s (by
    simp only [Slice.length, List.nil_append] at hsl ⊢; omega))
  intro c2 hc2
  apply WP.spec_bind (stream_update_spec a hr _ _ c2 hc2 label (by
    simp only [List.length_append, List.length_nil]
    have := version_length; simp only [Slice.length] at *; omega))
  intro c3 hc3
  apply WP.spec_bind (stream_update_spec a hr _ _ c3 hc3 ikm (by
    simp only [List.length_append, List.length_nil]
    have := version_length; simp only [Slice.length] at *; omega))
  intro c4 hc4
  apply WP.spec_mono (stream_finish_spec a hr _ _ c4 hc4 (by
    simp only [List.length_append, List.length_nil]
    have := version_length; simp only [Slice.length] at *; omega))
  rintro d ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [h2, labeledExtract, hkdfExtract]
  simp only [List.nil_append, bv_append, version_bv, hsv]

/-- `Labels::extract_prk` keys HMAC with `LabeledExtract(salt, label, ikm)`. -/
theorem labels_extract_prk_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (sid : List Byte)
    (l : high.hpke.Labels) (hl : LabelsOf a sid l) (salt label ikm : Slice U8)
    (hs : salt.length ≤ 2 ^ 56) (hlab : label.length ≤ 2 ^ 56) (hikm : ikm.length ≤ 2 ^ 56) :
    high.hpke.Labels.extract_prk l salt label ikm ⦃ k =>
      KeyOf a (labeledExtract (hmacOf a) sid (bv salt.val) (bv label.val) (bv ikm.val)) k ⦄ := by
  have hmax := maxInput_ge
  have h64 := tagLen_le_64 a
  unfold high.hpke.Labels.extract_prk
  apply WP.spec_bind (labels_extract_spec a hr sid l hl salt label ikm hs hlab hikm)
  rintro d ⟨h1, h2⟩
  step with digest_as_ref_spec d as ⟨s, hsl, hsb⟩
  simp only [high.hkdf.Prk.new]
  rw [hl.1]
  apply WP.spec_bind (key_new_spec a hr s (by rw [hsl, h1]; omega))
  intro k hk
  rw [hsb, h2] at hk
  exact (WP.spec_ok _).mpr hk

/-! ## `LabeledExpand` -/

/-- `labeled_expand` fills `out` with `LabeledExpand(prk, label, info ||
info_tail, len(out))`, and refuses an `out` past 255 hash outputs, leaving it
as it was. -/
theorem labeled_expand_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (prk : List Byte)
    (k : high.hmac.Key) (hk : KeyOf a prk k) (sid label info tail out : Slice U8)
    (hsid : sid.length ≤ 10) (hlab : label.length ≤ 2 ^ 56) (hinfo : info.length ≤ 2 ^ 56)
    (htail : tail.length ≤ 2 ^ 56) :
    high.hpke.labeled_expand sid k label info tail out ⦃ r =>
      if out.length ≤ 255 * tagLen a then
        r.1 = .Ok () ∧ r.2.length = out.length ∧
          bv r.2.val = labeledExpand (hmacOf a) (tagLen a) (bv sid.val) prk (bv label.val)
            (bv info.val ++ bv tail.val) out.length
      else r = (.Err .WrongLength, out) ⦄ := by
  have hmax := maxInput_ge
  have hb := hmacBlock_le a
  have h64 := tagLen_le_64 a
  unfold high.hpke.labeled_expand
  simp only [U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar]
  by_cases hL : out.length ≤ 65535
  · have hle : (Slice.len out).val ≤ UScalar.max .U16 := by
      simp only [Slice.len_val, UScalar.max]; simpa using hL
    have hu : (UScalar.cast UScalarTy.U16 (Slice.len out)).val = out.length := by
      rw [UScalar.cast_val_eq]
      simp only [Slice.len_val]
      exact Nat.mod_eq_of_lt (by simp [Slice.length] at hL ⊢; omega)
    simp only [hle, ite_true, bind_ok, lift]
    have hbe := bv_to_be_bytes_u16 (UScalar.cast UScalarTy.U16 (Slice.len out))
    rw [hu] at hbe
    let parts : Slice (Slice U8) := Array.to_slice (Array.make 6#usize [
      Array.to_slice (core.num.U16.to_be_bytes (UScalar.cast UScalarTy.U16 (Slice.len out))),
      high.hpke.VERSION, sid, label, info, tail])
    have hparts : bv (infoBytes parts) =
        i2osp2 out.length ++ version ++ bv sid.val ++ bv label.val ++ bv info.val ++ bv tail.val := by
      simp only [parts, infoBytes, Array.val_to_slice, Array.make_val, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, bv_append, hbe, version_bv, List.append_assoc]
    have hplen : (infoBytes parts).length ≤ 19 + 3 * 2 ^ 56 := by
      rw [← bv_length, hparts]
      simp only [List.length_append, bv_length, version, ascii, i2osp2, List.length_map]
      simp only [Slice.length] at hsid hlab hinfo htail
      simp; omega
    apply WP.spec_mono (prk_fill_spec a hr prk k hk parts (by omega) out)
    intro r hr'
    split
    · rename_i hfit
      rw [ite_eq_left hfit] at hr'
      obtain ⟨h1, h2, h3⟩ := hr'
      refine ⟨h1, h2, ?_⟩
      rw [h3, hparts, labeledExpand]
      simp only [List.append_assoc]
    · rename_i hfit
      rw [ite_eq_right hfit] at hr'
      exact hr'
  · have hle : ¬(Slice.len out).val ≤ UScalar.max .U16 := by
      simp only [Slice.len_val, UScalar.max]; simpa using hL
    simp only [hle, ite_false, bind_ok, WP.spec_ok]
    rw [ite_eq_right (by omega)]
    trivial

/-- `Labels::expand` is `labeled_expand` under the labels' `suite_id`. -/
theorem labels_expand_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (sid : List Byte)
    (l : high.hpke.Labels) (hl : LabelsOf a sid l) (prk : List Byte)
    (k : high.hmac.Key) (hk : KeyOf a prk k) (label info tail out : Slice U8)
    (hlab : label.length ≤ 2 ^ 56) (hinfo : info.length ≤ 2 ^ 56)
    (htail : tail.length ≤ 2 ^ 56) :
    high.hpke.Labels.expand l k label info tail out ⦃ r =>
      if out.length ≤ 255 * tagLen a then
        r.1 = .Ok () ∧ r.2.length = out.length ∧
          bv r.2.val = labeledExpand (hmacOf a) (tagLen a) sid prk (bv label.val)
            (bv info.val ++ bv tail.val) out.length
      else r = (.Err .WrongLength, out) ⦄ := by
  unfold high.hpke.Labels.expand
  apply WP.spec_bind (suite_id_spec a sid l hl)
  rintro s ⟨hsv, hsl⟩
  have := labeled_expand_spec a hr prk k hk s label info tail out
    (by rw [hsl]; exact hl.2.2.1) hlab hinfo htail
  rw [hsv] at this
  exact this

private theorem mask_prefix (xs : List U8) (n : Nat) (mask : U8) (h : 0 < xs.length) :
    bv ((xs.set 0 (xs[0] &&& mask)).take n) =
      (bv (xs.take n)).modify 0 (· &&& mask.bv) := by
  cases xs with
  | nil => simp at h
  | cons x xs => cases n <;> rfl

/-- Expand exactly the scalar width and mask its most significant octet. -/
theorem labels_expand_scalar_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (sid : List Byte)
    (l : high.hpke.Labels) (hl : LabelsOf a sid l) (prk : List Byte)
    (k : high.hmac.Key) (hk : KeyOf a prk k) (label info : Slice U8) (len : Usize) (mask : U8)
    (hlab : label.length ≤ 2 ^ 56) (hinfo : info.length ≤ 2 ^ 56) (hlen : len.val ≤ 66) :
    high.hpke.Labels.expand_scalar l k label info len mask ⦃ out =>
      bv (out.val.take len.val) =
        (labeledExpand (hmacOf a) (tagLen a) sid prk (bv label.val) (bv info.val) len.val).modify
          0 (· &&& mask.bv) ⦄ := by
  unfold high.hpke.Labels.expand_scalar
  simp only [lift, bind_ok]
  apply WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 66#usize 0#u8)
    { «end» := len } (by scalar_tac))
  rintro ⟨out, back⟩ ⟨_, ho, hb⟩
  apply WP.spec_bind (labels_expand_spec a hr _ l hl _ k hk label info _ out
    hlab hinfo (by simp [Slice.length]))
  rintro ⟨r, bytes⟩ hs
  have := tagLen_pos a
  simp only at ho
  rw [ite_eq_left (by rw [ho]; omega)] at hs
  obtain ⟨h, hlen', hv⟩ := hs
  simp only at h hlen' hv
  subst h
  simp only [Std.uncurry_apply_pair, core.result.Result.expect, bind_ok]
  apply WP.spec_bind (Array.index_usize_spec (back bytes) 0#usize (by simp))
  rintro i rfl
  apply WP.spec_mono (Array.update_spec (back bytes) 0#usize _ (by simp))
  rintro x rfl
  rw [lit_empty, List.append_nil, ho] at hv
  rw [← hv]
  rw [Array.set_val_eq]
  simp only [show (0#usize).val = 0 by rfl]
  rw [mask_prefix _ _ _ (by simp), hb]
  rw [ho] at hlen'
  rw [take_set _ _ _ _ (by simp [Slice.length] at hlen' ⊢; omega) (by simp; omega)]
  simp

/-! ## `Export` -/

/-- `ex` exports from `exporter_secret` `secret` under `suite_id` `sid`, with
HKDF over `a`. -/
def ExporterOf (a : high.hmac.Algorithm) (sid secret : List Byte) (ex : high.hpke.Exporter) :
    Prop :=
  sid.length = 10 ∧ bv ex.suite_id.val = sid ∧ KeyOf a secret ex.secret

/-- `Exporter::export` is `Export(exporter_context, len(out))`, refusing an
`out` past 255 hash outputs. -/
theorem exporter_export_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (sid secret : List Byte)
    (ex : high.hpke.Exporter) (hex : ExporterOf a sid secret ex) (exporter_context out : Slice U8)
    (hc : exporter_context.length ≤ 2 ^ 56) :
    high.hpke.Exporter.export ex exporter_context out ⦃ r =>
      if out.length ≤ 255 * tagLen a then
        r.1 = .Ok () ∧ r.2.length = out.length ∧
          bv r.2.val = secretExport (hmacOf a) (tagLen a) sid secret (bv exporter_context.val) out.length
      else r = (.Err .WrongLength, out) ⦄ := by
  obtain ⟨e, he⟩ := hr.1
  obtain ⟨h10, hsid, hk⟩ := hex
  unfold high.hpke.Exporter.export
  simp only [he, bind_ok, lift]
  apply WP.spec_mono (labeled_expand_spec a hr secret ex.secret hk (Array.to_slice ex.suite_id) _
    exporter_context _ out (by simp) (by decide) hc (by decide))
  intro r hr'
  split
  · rename_i hfit
    rw [ite_eq_left hfit] at hr'
    obtain ⟨h1, h2, h3⟩ := hr'
    refine ⟨h1, h2, ?_⟩
    rw [h3, secretExport, Array.val_to_slice, hsid, lit_sec, lit_empty, List.append_nil]
  · rename_i hfit
    rw [ite_eq_right hfit] at hr'
    exact hr'

/-! ## `SharedSecret` -/

/-- `ss` is a KEM's shared secret `secret` for `kem`. -/
def SharedSecretOf (kem : high.hpke.Kem) (secret : List Byte) (ss : high.hpke.SharedSecret) :
    Prop :=
  ss.kem = kem ∧ ss.len.val = secret.length ∧ secret.length ≤ 64 ∧
    bv (ss.bytes.val.take secret.length) = secret

theorem shared_secret_as_ref_spec (kem : high.hpke.Kem) (secret : List Byte)
    (ss : high.hpke.SharedSecret) (h : SharedSecretOf kem secret ss) :
    high.hpke.SharedSecret.as_ref ss ⦃ s => bv s.val = secret ∧ s.length = secret.length ⦄ := by
  obtain ⟨-, hlen, h64, hb⟩ := h
  unfold high.hpke.SharedSecret.as_ref
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec as ⟨s, hs1, hs2⟩
  · refine ⟨?_, ?_⟩
    · rw [hs1, ← hb, hlen]; simp [List.slice, Array.val_to_slice]
    · rw [hs2, hlen]

/-! ## `ExtractAndExpand` -/

/-- `SharedSecret::dh` is a DHKEM's `ExtractAndExpand(dh, enc || pk_rm)`,
under the KEM's own KDF. -/
theorem shared_secret_dh_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (kem : high.hpke.Kem)
    (dh enc pk_rm : Slice U8) (hdh : dh.length ≤ 2 ^ 56) (henc : enc.length ≤ 2 ^ 56)
    (hpk : pk_rm.length ≤ 2 ^ 56) :
    high.hpke.SharedSecret.dh kem a dh enc pk_rm ⦃ ss =>
      SharedSecretOf kem (extractAndExpand (hmacOf a) (tagLen a) kem.id.val (bv dh.val)
        (bv enc.val ++ bv pk_rm.val)) ss ⦄ := by
  have h64 := tagLen_le_64 a
  have hpos := tagLen_pos a
  obtain ⟨n, hn, hnv⟩ := tagLen_eq a
  unfold high.hpke.SharedSecret.dh
  apply WP.spec_bind (labels_kem_spec kem a)
  intro l hl
  simp only [lift, bind_ok]
  apply WP.spec_bind (labels_extract_prk_spec a hr _ l hl _ _ dh (by simp [Slice.length])
    (by simp [Slice.length]) hdh)
  intro prk hprk
  simp only [high.hkdf.Algorithm.hash_len, hn, bind_ok]
  apply WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 64#usize 0#u8)
    { «end» := n } (by scalar_tac))
  rintro ⟨bytes, back⟩ ⟨hb1, hb2, hb3⟩
  apply WP.spec_bind (labels_expand_spec a hr _ l hl _ prk hprk _ enc pk_rm bytes
    (by simp [Slice.length]) henc hpk)
  rintro ⟨r1, r2⟩ hr'
  rw [ite_eq_left (by simp only at hb2; rw [hb2, hnv]; omega)] at hr'
  obtain ⟨h1, h2, h3⟩ := hr'
  simp only at h1 h2 h3
  subst h1
  simp only [Std.uncurry_apply_pair, core.result.Result.expect, bind_ok, WP.spec_ok]
  simp only at hb2
  rw [lit_empty, lit_eae_prk, lit_shared_secret, hb2, hnv] at h3
  have hS : extractAndExpand (hmacOf a) (tagLen a) kem.id.val (bv dh.val)
      (bv enc.val ++ bv pk_rm.val) = bv r2.val := by
    rw [h3]; rfl
  have hl2 : r2.length = tagLen a := by rw [h2, hb2, hnv]
  rw [hS]
  refine ⟨rfl, by rw [bv_length, hnv]; exact hl2.symm, by rw [bv_length]; have := hl2; simp only [Slice.length] at this; omega, ?_⟩
  rw [hb3, bv_length]
  simp only [Array.repeat_val]
  rw [setSlice!_eq _ _ _ (by simp [Slice.length] at hl2 ⊢; omega)]
  simp [Slice.length] at hl2 ⊢

/-- `SharedSecret::kem` holds a post-quantum KEM's secret as it is. -/
theorem shared_secret_kem_spec (kem : high.hpke.Kem) (secret : Slice U8)
    (hs : secret.length ≤ 64) :
    high.hpke.SharedSecret.impl.kem kem secret ⦃ ss => SharedSecretOf kem (bv secret.val) ss ⦄ := by
  unfold high.hpke.SharedSecret.impl.kem
  apply WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 64#usize 0#u8)
    { «end» := Slice.len secret } (by scalar_tac))
  rintro ⟨bytes, back⟩ ⟨hb1, hb2, hb3⟩
  apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 bytes secret
    (by simp [Slice.length] at hb2 ⊢; omega))
  rintro s1 rfl
  simp only [WP.spec_ok]
  refine ⟨rfl, by simp [bv_length], by rw [bv_length]; exact hs, ?_⟩
  rw [hb3, bv_length]
  simp only [Array.repeat_val]
  rw [setSlice!_eq _ _ _ (by simp [Slice.length] at hs ⊢; omega)]
  simp

/-! ## `KeySchedule` -/

/-- `ks` is base mode's key schedule for `suite_id` `sid`, shared secret `ss`,
and `info`, over HKDF with `a`: its `secret` and `key_schedule_context`. -/
def KeyScheduleOf (a : high.hmac.Algorithm) (sid ss info : List Byte)
    (ks : high.hpke.KeySchedule) : Prop :=
  ks.context_len.val = (keyScheduleContext (hmacOf a) sid info).length ∧
    (keyScheduleContext (hmacOf a) sid info).length ≤ 129 ∧
    bv (ks.context.val.take (keyScheduleContext (hmacOf a) sid info).length) =
      keyScheduleContext (hmacOf a) sid info ∧
    KeyOf a (keyScheduleSecret (hmacOf a) sid ss) ks.secret

theorem context_spec (a : high.hmac.Algorithm) (sid ss info : List Byte)
    (ks : high.hpke.KeySchedule) (h : KeyScheduleOf a sid ss info ks) :
    high.hpke.KeySchedule.impl.context ks ⦃ s =>
      bv s.val = keyScheduleContext (hmacOf a) sid info ∧
        s.length = (keyScheduleContext (hmacOf a) sid info).length ⦄ := by
  obtain ⟨hlen, h129, hb, -⟩ := h
  unfold high.hpke.KeySchedule.impl.context
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec as ⟨s, hs1, hs2⟩
  · refine ⟨?_, ?_⟩
    · rw [hs1, ← hb, hlen]; simp [List.slice, Array.val_to_slice]
    · rw [hs2, hlen]

/-- The context layout `KeySchedule::new` writes: the mode byte, then the two
hashes. -/
theorem context_layout (p q : List U8) (hp : p.length ≤ 64) (hq : q.length ≤ 64) (n : Nat)
    (hn : n = 1 + p.length + q.length) :
    ((((List.replicate 129 (0#u8 : U8)).set 0 0#u8).setSlice! 1 p).setSlice! (1 + p.length) q).take
      n = [0#u8] ++ p ++ q := by
  subst hn
  have hs : (List.replicate 129 (0#u8 : U8)).set 0 0#u8 = List.replicate 129 0#u8 := by simp
  rw [hs, setSlice!_eq _ _ _ (by simp; omega), setSlice!_eq _ _ _ (by simp; omega)]
  rw [List.take_left' (by simp; omega), List.take_left' (by simp; omega)]
  simp

/-- `KeySchedule::new` is base mode's `KeySchedule` up to its `secret` and
`key_schedule_context`. -/
theorem key_schedule_new_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (sid : List Byte)
    (l : high.hpke.Labels) (hl : LabelsOf a sid l) (kem : high.hpke.Kem) (ss : List Byte)
    (sh : high.hpke.SharedSecret) (hss : SharedSecretOf kem ss sh) (info : Slice U8)
    (hinfo : info.length ≤ 2 ^ 56) :
    high.hpke.KeySchedule.new l sh info ⦃ ks => KeyScheduleOf a sid ss (bv info.val) ks ⦄ := by
  have h64 := tagLen_le_64 a
  unfold high.hpke.KeySchedule.new
  simp only [lift, bind_ok]
  apply WP.spec_bind (labels_extract_spec a hr sid l hl _ _ _ (by simp [Slice.length])
    (by simp [Slice.length]) (by simp [Slice.length]))
  rintro d1 ⟨hd1l, hd1⟩
  step with digest_as_ref_spec d1 as ⟨p, hpl, hpb⟩
  apply WP.spec_bind (labels_extract_spec a hr sid l hl _ _ info (by simp [Slice.length])
    (by simp [Slice.length]) hinfo)
  rintro d2 ⟨hd2l, hd2⟩
  step with digest_as_ref_spec d2 as ⟨q, hql, hqb⟩
  rw [hd1l] at hpl
  rw [hd2l] at hql
  unfold high.hpke.KeySchedule.new.MODE_BASE
  apply WP.spec_bind (Array.update_spec (Array.repeat 129#usize 0#u8) 0#usize 0#u8 (by simp))
  intro c1 hc1
  step as ⟨st, hst⟩
  step as ⟨cl, hcl⟩
  have hp' : p.length = tagLen a := hpl
  have hq' : q.length = tagLen a := hql
  apply WP.spec_bind (Array.index_mut_SliceIndexRangeUsizeSlice.step c1
    { start := 1#usize, «end» := st } (by scalar_tac) (by scalar_tac))
  rintro ⟨s5, back⟩ ⟨h51, h52, hback⟩
  apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s5 p
    (by simp only at h52; scalar_tac))
  intro s6 hs6
  apply WP.spec_bind (Array.index_mut_SliceIndexRangeUsizeSlice.step (back s6)
    { start := st, «end» := cl } (by scalar_tac) (by scalar_tac))
  rintro ⟨s7, back1⟩ ⟨h71, h72, hback1⟩
  apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s7 q
    (by simp only at h72; scalar_tac))
  intro s8 hs8
  apply WP.spec_bind (shared_secret_as_ref_spec kem ss sh hss)
  rintro s9 ⟨h9b, h9l⟩
  apply WP.spec_bind (labels_extract_prk_spec a hr sid l hl s9 _ _
    (by rw [h9l]; have := hss.2.2.1; omega) (by simp [Slice.length]) (by simp [Slice.length]))
  intro prk hprk
  simp only [WP.spec_ok]
  rw [lit_empty, lit_psk_id_hash] at hd1
  rw [lit_empty, lit_info_hash] at hd2
  rw [lit_empty, lit_secret, h9b] at hprk
  have hctx : keyScheduleContext (hmacOf a) sid (bv info.val) = bv ([0#u8] ++ p.val ++ q.val) := by
    rw [keyScheduleContext, bv_append, bv_append, hpb, hqb, hd1, hd2]; rfl
  have hlen : (keyScheduleContext (hmacOf a) sid (bv info.val)).length = 1 + tagLen a + tagLen a := by
    rw [hctx, bv_length]; simp [Slice.length] at hpl hql ⊢; omega
  refine ⟨?_, by omega, ?_, hprk⟩
  · rw [hlen, hcl, hst]; simp [Slice.length] at hpl hql ⊢; omega
  · rw [hctx, bv_length]
    congr 1
    rw [hback1, hs8, hback, hs6, hc1]
    have hp' : p.val.length = tagLen a := by simpa [Slice.length] using hpl
    have hq' : q.val.length = tagLen a := by simpa [Slice.length] using hql
    have hst' : st.val = 1 + p.val.length := by rw [hst]; simp
    simp only [Array.set_val_eq, Array.repeat_val, hst']
    rw [show (129#usize : Usize).val = 129 by simp, show (0#usize : Usize).val = 0 by simp,
      show (1#usize : Usize).val = 1 by simp]
    rw [context_layout p.val q.val (by omega) (by omega) _ ?_]
    simp; omega

/-- `ex` exports from `exporter_secret` `secret` under `suite_id` `sid`. -/
theorem key_schedule_exporter_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (sid : List Byte)
    (l : high.hpke.Labels) (hl : LabelsOf a sid l) (h10 : sid.length = 10) (ss info : List Byte)
    (ks : high.hpke.KeySchedule) (hks : KeyScheduleOf a sid ss info ks) :
    high.hpke.KeySchedule.exporter ks l ⦃ ex =>
      ExporterOf a sid (scheduleExporterSecret (hmacOf a) (tagLen a) sid ss info) ex ⦄ := by
  have h64 := tagLen_le_64 a
  have hpos := tagLen_pos a
  have hmax := maxInput_ge
  obtain ⟨n, hn, hnv⟩ := tagLen_eq a
  unfold high.hpke.KeySchedule.exporter
  simp only [high.hkdf.Algorithm.hash_len, hl.1, hn, bind_ok]
  apply WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 64#usize 0#u8)
    { «end» := n } (by scalar_tac))
  rintro ⟨bytes, back⟩ ⟨hb1, hb2, -⟩
  simp only [lift, bind_ok]
  apply WP.spec_bind (context_spec a sid ss info ks hks)
  rintro c ⟨hcb, hcl⟩
  apply WP.spec_bind (labels_expand_spec a hr sid l hl _ ks.secret hks.2.2.2 _ c _ bytes
    (by simp [Slice.length]) (by rw [hcl]; have := hks.2.1; omega) (by simp [Slice.length]))
  rintro ⟨r1, r2⟩ hr'
  rw [ite_eq_left (by simp only at hb2; rw [hb2, hnv]; omega)] at hr'
  obtain ⟨h1, h2, h3⟩ := hr'
  simp only at h1 h2 h3 hb2
  subst h1
  simp only [Std.uncurry_apply_pair, core.result.Result.expect, bind_ok, high.hkdf.Prk.new,
    Aeneas.Std.bind_pure]
  apply WP.spec_bind (key_new_spec a hr r2 (by rw [h2, hb2, hnv]; omega))
  intro k hk
  simp only [WP.spec_ok]
  refine ⟨h10, ?_, ?_⟩
  · have := hl.2.2.2
    rw [h10] at this
    rw [← this, List.take_of_length_le (by simp)]
  · rw [h3, lit_exp, lit_empty, hcb, hb2, hnv, List.append_nil] at hk
    exact hk

/-- `Exporter::schedule` is base mode's `KeySchedule` with the export-only
AEAD identifier: its context exports from `exporter_secret`. -/
theorem exporter_schedule_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (kdf : high.hpke.Kdf)
    (ha : kdf.hkdf = a) (kem : high.hpke.Kem) (ss : List Byte) (sh : high.hpke.SharedSecret)
    (hss : SharedSecretOf kem ss sh) (info : Slice U8) (hinfo : info.length ≤ 2 ^ 56) :
    high.hpke.Exporter.schedule kdf sh info ⦃ ex =>
      ExporterOf a (hpkeSuiteId kem.id.val kdf.id.val 0xffff)
        (scheduleExporterSecret (hmacOf a) (tagLen a) (hpkeSuiteId kem.id.val kdf.id.val 0xffff)
          ss (bv info.val)) ex ⦄ := by
  unfold high.hpke.Exporter.schedule
  rw [hss.1]
  apply WP.spec_bind (labels_hpke_spec kem kdf high.hpke.EXPORT_ONLY)
  intro l hl
  rw [ha] at hl
  have he : high.hpke.EXPORT_ONLY.val = 0xffff := by unfold high.hpke.EXPORT_ONLY; rfl
  rw [he] at hl
  apply WP.spec_bind (key_schedule_new_spec a hr _ l hl kem ss sh hss info hinfo)
  intro ks hks
  exact key_schedule_exporter_spec a hr _ l hl (by simp [hpkeSuiteId, labelHpke, ascii, i2osp2])
    ss _ ks hks

/-- The key lengths RFC 9180, section 7.3, gives its AEADs. -/
def high.hpke.Cipher.keyBytes : high.hpke.Cipher → Nat
  | .Aes128Gcm => 16
  | .Aes256Gcm => 32
  | .ChaCha20Poly1305 => 32

/-- The suite's AEAD and the key invariant its seal and open proofs consume. -/
inductive HpkeAead : high.hpke.Cipher → (List Byte → high.hpke.AeadKey → Prop) → Prop where
  | aes128 (h : RunsAesGcm) :
      HpkeAead .Aes128Gcm fun key k => ∃ g, k = .Aes128Gcm g ∧ KeyReady .AES_128 key g
  | aes256 (h : RunsAesGcm) :
      HpkeAead .Aes256Gcm fun key k => ∃ g, k = .Aes256Gcm g ∧ KeyReady .AES_256 key g
  | chacha : HpkeAead .ChaCha20Poly1305 fun key k => ∃ g, k = .ChaCha20Poly1305 g ∧ ChaChaKeyHolds key g

/-- Each HPKE key fits the schedule's buffer and keys its AEAD. -/
theorem HpkeAead.key_spec {cipher : high.hpke.Cipher} {holds : List Byte → high.hpke.AeadKey → Prop}
    (haead : HpkeAead cipher holds) :
    (∃ n : Usize, high.hpke.Cipher.key_len cipher = ok n ∧ n.val = cipher.keyBytes ∧ n.val ≤ 32) ∧
    ∀ key : Slice U8, key.length = cipher.keyBytes →
      high.hpke.AeadKey.expand cipher key ⦃ k => holds (bv key.val) k ⦄ := by
  cases haead <;>
    refine ⟨⟨_, rfl, by simp only [high.hpke.Cipher.keyBytes, global_simps]; decide,
      by simp only [global_simps]; decide⟩, fun key hk => ?_⟩ <;>
    unfold high.hpke.AeadKey.expand
  case aes128 h =>
    apply WP.spec_bind (aes_gcm_expand h aes_128_gcm key hk)
    exact fun k hk => (WP.spec_ok _).2 ⟨k, rfl, hk⟩
  case aes256 h =>
    apply WP.spec_bind (aes_gcm_expand h aes_256_gcm key hk)
    exact fun k hk => (WP.spec_ok _).2 ⟨k, rfl, hk⟩
  case chacha =>
    apply WP.spec_bind (chacha20_poly1305_expand key hk)
    exact fun k hk => (WP.spec_ok _).2 ⟨k, rfl, hk⟩

/-- Base mode's `KeySchedule` initializes the suite's AEAD with the derived key,
sets the base nonce and sequence number, and keys the exporter. -/
theorem schedule_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (suite : high.hpke.Suite)
    (ha : suite.kdf.hkdf = a) (kem : high.hpke.Kem) (ss : List Byte)
    (sh : high.hpke.SharedSecret) (hss : SharedSecretOf kem ss sh) (info : Slice U8)
    (hinfo : info.length ≤ 2 ^ 56)
    {holds : List Byte → high.hpke.AeadKey → Prop} (haead : HpkeAead suite.aead.cipher holds) :
    high.hpke.schedule suite sh info ⦃ r =>
      holds
        (scheduleKey (hmacOf a) (tagLen a) (hpkeSuiteId kem.id.val suite.kdf.id.val suite.aead.id.val)
          ss (bv info.val) suite.aead.cipher.keyBytes) r.1.key ∧
      bv r.1.base_nonce.val = scheduleBaseNonce (hmacOf a) (tagLen a)
        (hpkeSuiteId kem.id.val suite.kdf.id.val suite.aead.id.val) ss (bv info.val) 12 ∧
      r.1.seq = 0#u64 ∧
      ExporterOf a (hpkeSuiteId kem.id.val suite.kdf.id.val suite.aead.id.val)
        (scheduleExporterSecret (hmacOf a) (tagLen a)
          (hpkeSuiteId kem.id.val suite.kdf.id.val suite.aead.id.val) ss (bv info.val)) r.2 ⦄ := by
  have h64 := tagLen_le_64 a
  have hpos := tagLen_pos a
  obtain ⟨⟨n, hlen, hn, hnk⟩, hnew⟩ := haead.key_spec
  unfold high.hpke.schedule
  rw [hss.1]
  apply WP.spec_bind (labels_hpke_spec kem suite.kdf suite.aead.id)
  intro l hl
  rw [ha] at hl
  apply WP.spec_bind (key_schedule_new_spec a hr _ l hl kem ss sh hss info hinfo)
  intro ks hks
  simp only [hlen, bind_ok]
  apply WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 32#usize 0#u8)
    { «end» := n } (by scalar_tac))
  rintro ⟨key1, back⟩ ⟨hk1, hk2, -⟩
  simp only at hk2
  simp only [lift, bind_ok]
  apply WP.spec_bind (context_spec a _ ss _ ks hks)
  rintro c ⟨hcb, hcl⟩
  have hc : c.length ≤ 2 ^ 56 := by rw [hcl]; have := hks.2.1; omega
  apply WP.spec_bind (labels_expand_spec a hr _ l hl _ ks.secret hks.2.2.2 _ c _ key1
    (by simp [Slice.length]) hc (by simp [Slice.length]))
  rintro ⟨r1, key2⟩ hr'
  rw [ite_eq_left (by rw [hk2]; omega)] at hr'
  obtain ⟨h1, h2, h3⟩ := hr'
  simp only at h1 h2 h3
  subst h1
  simp only [Std.uncurry_apply_pair, core.result.Result.expect, bind_ok, Array.to_slice_mut]
  have hl12 : (Array.repeat 12#usize 0#u8).to_slice.length = 12 := by
    simp [Slice.length, Array.val_to_slice]
  apply WP.spec_bind (labels_expand_spec a hr _ l hl _ ks.secret hks.2.2.2 _ c _
    (Array.repeat 12#usize 0#u8).to_slice (by simp [Slice.length]) hc (by simp [Slice.length]))
  rintro ⟨r2, nonce2⟩ hr2
  rw [ite_eq_left (by rw [hl12]; omega)] at hr2
  obtain ⟨h21, h22, h23⟩ := hr2
  simp only at h21 h22 h23
  subst h21
  simp only [Std.uncurry_apply_pair, bind_ok]
  apply WP.spec_bind (hnew key2 (by rw [h2, hk2]; exact hn))
  intro k hk
  simp only [core.mem.manually_drop.ManuallyDrop.new, bind_ok]
  apply WP.spec_bind (key_schedule_exporter_spec a hr _ l hl
    (by simp [hpkeSuiteId, labelHpke, ascii, i2osp2]) ss _ ks hks)
  intro ex hex
  simp only [WP.spec_ok]
  rw [h3, lit_key, lit_empty, hcb, hk2, show ({ «end» := n } : core.ops.range.RangeTo Usize).end.val = n.val from rfl, hn, List.append_nil] at hk
  refine ⟨hk, ?_, trivial, hex⟩
  rw [show (Array.from_slice (Array.repeat 12#usize 0#u8) nonce2).val = nonce2.val by
    simp [Array.from_slice, h22]]
  rw [h23, lit_base_nonce, lit_empty, hcb, hl12, List.append_nil]; rfl

/-- Both context export methods run RFC 9180 Export, including the HKDF length check. -/
theorem context_export_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (sid secret : List Byte)
    (ctx out : Slice U8) (hc : ctx.length ≤ 2 ^ 56) :
    let post := fun r : core.result.Result Unit error.Error × Slice U8 =>
      if out.length ≤ 255 * tagLen a then
        r.1 = .Ok () ∧ r.2.length = out.length ∧
          bv r.2.val = secretExport (hmacOf a) (tagLen a) sid secret (bv ctx.val) out.length
      else r = (.Err .WrongLength, out)
    (∀ s : high.hpke.Sender, ExporterOf a sid secret s.exporter →
      high.hpke.Sender.export s ctx out ⦃ r => post r ⦄) ∧
    (∀ s : high.hpke.Recipient, ExporterOf a sid secret s.exporter →
      high.hpke.Recipient.export s ctx out ⦃ r => post r ⦄) := by
  constructor <;> intro s hs <;> exact exporter_export_spec a hr sid secret _ hs ctx out hc

/-- XOR on words is XOR on their big-endian bytes. -/
private theorem toBEBytes_xor (l : List Byte) (s x : BitVec 64) (hl : l.length = 8)
    (hx : x = (BitVec.fromBEBytes l).cast (by simp [hl]) ^^^ s) :
    x.toBEBytes = List.zipWith (· ^^^ ·) l s.toBEBytes := by
  have hc : ((BitVec.fromBEBytes l).cast (by simp [hl]) : BitVec 64).toLEBytes = l.reverse := by
    rw [BitVec.fromBEBytes, BitVec.cast_cast]
    exact toLEBytes_fromLEBytes l.reverse (by simp [hl])
  rw [hx, BitVec.toBEBytes, toLEBytes_xor, hc, xorBytes, BitVec.toBEBytes,
    List.reverse_zipWith (by simp [hl]), List.reverse_reverse]

/-- The four leading IV bytes are unchanged by XOR with the zero padding. -/
theorem nonce_spec (iv : Std.Array U8 12#usize) (seq : U64) :
    aead.Nonce.from_sequence iv seq ⦃ n => bv n.val = computeNonce (bv iv.val) seq.bv ⦄ := by
  unfold aead.Nonce.from_sequence
  step*
  have hiv : iv.val = [a, b, c, d] ++ [e, f, g, h, i, j, k, l] := by
    apply List.ext_getElem (by simp)
    intro n h1 _
    have : n < 12 := by simpa using h1
    interval_cases n
    exacts [a_post.symm, b_post.symm, c_post.symm, d_post.symm, e_post.symm, f_post.symm, g_post.symm,
      h_post.symm, i_post.symm, j_post.symm, k_post.symm, l_post.symm]
  have hx := toBEBytes_xor (bv [e, f, g, h, i, j, k, l]) seq.bv tail.bv (by simp [bv])
    (tail_post1.trans (congrArg (· ^^^ seq.bv) i1_post))
  have ha : a1.val = [e1, f1, g1, h1, i2, j1, k1, l1] := by
    apply List.ext_getElem (by simp)
    intro n h1 _
    have : n < 8 := by simpa using h1
    interval_cases n
    exacts [e1_post.symm, f1_post.symm, g1_post.symm, h1_post.symm, i2_post.symm, j1_post.symm,
      k1_post.symm, l1_post.symm]
  have hb : bv [e1, f1, g1, h1, i2, j1, k1, l1] = tail.bv.toBEBytes := by
    rw [← ha, a1_post, bv, List.map_map]
    exact List.map_id _
  rw [hiv, computeNonce, bv_append, List.zipWith_append (by simp [bv]), rind.exec.bytesBE_eq, ← hx, ← hb]
  simp [bv, List.replicate_succ]

/-- Refuse an exhausted counter, otherwise prepare the current nonce and successor. -/
theorem sealing_step_spec (s : high.hpke.Sealing) :
    high.hpke.Sealing.step s ⦃ r =>
      if s.seq.val < 2^64 - 1 then
        ∃ n next, r = .Ok (n, next) ∧ next.val = s.seq.val + 1 ∧
          bv n.val = computeNonce (bv s.base_nonce.val) s.seq.bv
      else r = .Err .MessageLimitReached ⦄ := by
  have h := U64.checked_add_bv_spec s.seq 1#u64
  unfold high.hpke.Sealing.step
  cases he : s.seq.checked_add 1#u64 with
  | none =>
    rw [he] at h
    simp [U64.max_eq] at h
    simp [lift, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, WP.spec_ok, h]
  | some next =>
    rw [he] at h
    simp [U64.max_eq] at h
    have lt : s.seq.val < 2^64 - 1 := by omega
    simp only [lift, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      ite_eq_left lt]
    apply WP.spec_bind (nonce_spec s.base_nonce s.seq)
    intro n hn
    exact (WP.spec_ok _).2 ⟨n, next, rfl, h.2.1, hn⟩

/-- `NonceCounter::new` starts from sequence number 0 under `iv`. -/
theorem nonce_counter_new_spec (iv : Std.Array U8 12#usize) :
    symmetric.aead.NonceCounter.new iv ⦃ c => c.iv = iv ∧ c.next = .Some 0#u64 ⦄ := by
  simp [symmetric.aead.NonceCounter.new, WP.spec_ok]

/-- `NonceCounter::next` gives its sequence number's nonce, as HPKE computes
it, and moves to the next number, or to none after 2^64 - 1. With none left it
fails, and stays so. -/
theorem nonce_counter_next_spec (c : symmetric.aead.NonceCounter) :
    aead.NonceCounter.impl.next c ⦃ r => match (generalizing := false) c.next with
      | .None => r = (.Err .MessageLimitReached, c)
      | .Some seq => r.2.iv = c.iv ∧
          (∃ n, r.1 = .Ok n ∧ bv n.val = computeNonce (bv c.iv.val) seq.bv) ∧
          match r.2.next with
          | .None => seq.val = 2 ^ 64 - 1
          | .Some next => next.val = seq.val + 1 ⦄ := by
  obtain ⟨iv, next⟩ := c
  unfold aead.NonceCounter.impl.next
  cases next with
  | None => simp [WP.spec_ok]
  | Some seq =>
    have h := U64.checked_add_bv_spec seq 1#u64
    simp only [lift, bind_ok]
    cases he : seq.checked_add 1#u64 with
    | none =>
      rw [he] at h
      simp [U64.max_eq] at h
      simp only [bind_ok]
      apply WP.spec_bind (nonce_spec iv seq)
      intro n hn
      exact (WP.spec_ok _).2 ⟨rfl, ⟨n, rfl, hn⟩, by scalar_tac⟩
    | some next =>
      rw [he] at h
      simp [U64.max_eq] at h
      simp only [bind_ok]
      apply WP.spec_bind (nonce_spec iv seq)
      intro n hn
      exact (WP.spec_ok _).2 ⟨rfl, ⟨n, rfl, hn⟩, h.2.1⟩

/-- The draft's SHAKE256 LabeledDerive, for both ML-KEM's 64-byte d || z
and X-Wing's 32-byte seed. -/
theorem labeled_derive_seed_spec (h : RunsSha3) (kem : high.hpke.Kem) (ikm out : Slice U8)
    (hL : out.length ≤ 65535) :
    high.hpke.labeled_derive_seed kem ikm out ⦃ r =>
      r.1 = .Ok () ∧ r.2.length = out.length ∧
      bv r.2.val = shake256 (deriveSeedInput kem.id.val (bv ikm.val) out.length) out.length ⦄ := by
  have hle : (Slice.len out).val ≤ UScalar.max .U16 := by
    simp only [Slice.len_val, UScalar.max]; simpa using hL
  have hu : (UScalar.cast UScalarTy.U16 (Slice.len out)).val = out.length := by
    rw [UScalar.cast_val_eq, Slice.len_val]
    exact Nat.mod_eq_of_lt (by simp [Slice.length] at hL ⊢; omega)
  have hR : 0 < (136#usize).val ∧ (136#usize).val ≤ 200 := by decide
  unfold high.hpke.labeled_derive_seed
  simp only [U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar,
    hle, ite_true, bind_ok, lift, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hs⟩
  step with sponge_absorb_spec h hR sp [] hs _ as ⟨s1, h1⟩
  step with sponge_absorb_spec h hR s1 _ h1 _ as ⟨s2, h2⟩
  step with sponge_absorb_spec h hR s2 _ h2 _ as ⟨s3, h3⟩
  step with sponge_absorb_spec h hR s3 _ h3 _ as ⟨s4, h4⟩
  step with sponge_absorb_spec h hR s4 _ h4 _ as ⟨s5, h5⟩
  step with sponge_absorb_spec h hR s5 _ h5 _ as ⟨s6, h6⟩
  step with sponge_absorb_spec h hR s6 _ h6 _ as ⟨s7, h7⟩
  step with sponge_finish_spec (by decide) s7 _ h7 as ⟨ss, hss⟩
  step with squeezing_squeeze_spec h hR ss _ _ 0 hss out as ⟨_, result, hl, hv, _⟩
  refine ⟨hl, ?_⟩
  rw [hv]
  simp only [Array.val_to_slice, bv_to_be_bytes_u16, hu, version_bv, List.nil_append,
    Nat.mul_zero, Nat.zero_add, List.drop_zero, deriveSeedInput, kemSuiteId, List.append_assoc]
  unfold shake256 high.hpke.labeled_derive_seed.LABEL
  simp only [Array.val_to_slice, Array.make_val]
  rw [show bv [75#u8, 69#u8, 77#u8] = labelKem by decide,
    show bv [0#u8, 13#u8] = i2osp2 13 by decide +kernel]
  rfl

/-- The AEAD operation selected by an initialized context. ChaCha's two
assembly contracts stay explicit, so AES never depends on them. -/
inductive Cipher (key : List Byte) (len : Nat) (chachaOp : Nat → Prop) :
    high.hpke.AeadKey →
    (List Byte → List Byte → List Byte → List Byte × List Byte) →
    (List Byte → List Byte → List Byte → List Byte → List Byte × Bool) →
    (Nat → Prop) → Prop where
  | aes128 (k) (hk : KeyReady .AES_128 key k) :
      Cipher key len chachaOp (.Aes128Gcm k) (fun n a m => gcmEncrypt .AES_128 key n m a)
        (fun n a c t => gcmDecrypt .AES_128 key n c a t)
        (fun aad => 2^61 ≤ aad ∨ 2^36 - 32 < len)
  | aes256 (k) (hk : KeyReady .AES_256 key k) :
      Cipher key len chachaOp (.Aes256Gcm k) (fun n a m => gcmEncrypt .AES_256 key n m a)
        (fun n a c t => gcmDecrypt .AES_256 key n c a t)
        (fun aad => 2^61 ≤ aad ∨ 2^36 - 32 < len)
  | chacha (k) (hk : ChaChaKeyHolds key k) (hop : chachaOp len) :
      Cipher key len chachaOp (.ChaCha20Poly1305 k) (chacha20poly1305.seal key) (chacha20poly1305.open key)
        (fun _ => 2^38 - 64 < len)

/-- HPKE gives the AEAD its associated data as one part. -/
private abbrev onePart (aad : Slice U8) : Slice (Slice U8) := (Array.make 1#usize [aad]).to_slice

private theorem one_part (aad : Slice U8) : (onePart aad).val = [aad] := rfl

private theorem gcm_too_long (aad : Slice U8) : gcm.AadTooLong (onePart aad) ↔ 2 ^ 61 ≤ aad.length := by
  have : aad.val.length ≤ Usize.max := aad.property
  rw [gcm.AadTooLong, joined_one aad _ (one_part aad), Slice.length]
  omega

private theorem chacha_too_long (aad : Slice U8) (len : Nat) :
    chacha20.TooLong (onePart aad) len ↔ 2 ^ 38 - 64 < len := by
  have : aad.val.length ≤ Usize.max := aad.property
  rw [chacha20.TooLong, joined_one aad _ (one_part aad)]
  omega

/-- The context's key seals one message as the suite's AEAD does. -/
theorem aead_key_seal_spec (he : ∃ e, low.entry.Entry.new_secret = ok e) (k : high.hpke.AeadKey)
    (key : List Byte) (n : Std.Array U8 12#usize) (aad : Slice U8) (buf : alloc.vec.Vec U8)
    (room : buf.length + 16 ≤ Usize.max) {enc dec limit}
    (hc : Cipher key buf.length (fun len => aad.length < 2 ^ 63 ∧ Seals aad len) k enc dec limit)
    [Decidable (limit aad.length)] :
    high.hpke.AeadKey.seal_in_place_append_tag VecAsMut VecExtend k n aad buf ⦃ r =>
      if limit aad.length then r.1 = .Err .WrongLength ∧ r.2 = buf
      else r.1 = .Ok () ∧ r.2.length = buf.length + 16 ∧
        (bv (r.2.val.take buf.length), bv (r.2.val.drop buf.length)) = enc (bv n.val) (bv aad.val) (bv buf.val) ⦄ := by
  have hj := joined_one aad _ (one_part aad)
  unfold high.hpke.AeadKey.seal_in_place_append_tag
  cases hc with
  | aes128 k hk =>
    simp only [lift, bind_ok]
    apply WP.spec_mono (aes_gcm_seal_append_tag_vec he .AES_128 key k hk n (onePart aad) buf room)
    intro r hr
    simp only [gcm_too_long, hj] at hr
    exact hr
  | aes256 k hk =>
    simp only [lift, bind_ok]
    apply WP.spec_mono (aes_gcm_seal_append_tag_vec he .AES_256 key k hk n (onePart aad) buf room)
    intro r hr
    simp only [gcm_too_long, hj] at hr
    exact hr
  | chacha k hk hs =>
    simp only [lift, bind_ok]
    apply WP.spec_mono (chacha20_poly1305_seal_append_tag_vec key k hk n (onePart aad) buf (seals_one hs.2 (one_part aad))
      (by simp only [one_part, List.mem_singleton, forall_eq]; have := hs.1; omega)
      room)
    intro r hr
    simp only [chacha_too_long, hj] at hr
    exact hr

/-- The context's key seals one message, its tag apart, as the suite's AEAD does. -/
theorem aead_key_seal_separate_spec (he : ∃ e, low.entry.Entry.new_secret = ok e) (k : high.hpke.AeadKey)
    (key : List Byte) (n : Std.Array U8 12#usize) (aad in_out : Slice U8)
    {enc dec limit}
    (hc : Cipher key in_out.length (fun len => aad.length < 2 ^ 63 ∧ Seals aad len) k enc dec limit)
    [Decidable (limit aad.length)] :
    high.hpke.AeadKey.seal_in_place_separate_tag k n aad in_out ⦃ r =>
      if limit aad.length then r.1 = .Err .WrongLength ∧ r.2 = in_out
      else ∃ tag : rind.x86_64.symmetric.aead.Tag, r.1 = .Ok tag ∧ r.2.length = in_out.length ∧
        (bv r.2.val, bv tag.val) = enc (bv n.val) (bv aad.val) (bv in_out.val) ⦄ := by
  have hj := joined_one aad _ (one_part aad)
  unfold high.hpke.AeadKey.seal_in_place_separate_tag
  cases hc with
  | aes128 k hk =>
    simp only [lift, bind_ok]
    apply WP.spec_mono (aes_gcm_seal he .AES_128 key k hk n (onePart aad) in_out)
    intro r hr
    simp only [gcm_too_long, hj] at hr
    exact hr
  | aes256 k hk =>
    simp only [lift, bind_ok]
    apply WP.spec_mono (aes_gcm_seal he .AES_256 key k hk n (onePart aad) in_out)
    intro r hr
    simp only [gcm_too_long, hj] at hr
    exact hr
  | chacha k hk hs =>
    simp only [lift, bind_ok]
    apply WP.spec_mono (chacha20_poly1305_seal key k hk n (onePart aad) in_out (seals_one hs.2 (one_part aad))
      (by simp only [one_part, List.mem_singleton, forall_eq]; have := hs.1; omega)
     )
    intro r hr
    simp only [chacha_too_long, hj] at hr
    exact hr

/-- What opening says of the result alone. -/
private theorem opened {α : Type} {short long good : Prop} [Decidable short] [Decidable long] [Decidable good]
    {r : core.result.Result (Slice U8) error.Error × α} {out : List Byte}
    {p₁ p₂ p₄ : Prop} {p₃ : Slice U8 → Prop}
    (h : if short then r.1 = .Err .DecryptFailed ∧ p₁ else if long then r.1 = .Err .WrongLength ∧ p₂
      else if good then ∃ p : Slice U8, r.1 = .Ok p ∧ bv p.val = out ∧ p₃ p else r.1 = .Err .DecryptFailed ∧ p₄) :
    if short then r.1 = .Err .DecryptFailed else if long then r.1 = .Err .WrongLength
      else if good then ∃ p : Slice U8, r.1 = .Ok p ∧ bv p.val = out else r.1 = .Err .DecryptFailed := by
  split at h
  · rw [ite_eq_left (by assumption)]; exact h.1
  rw [ite_eq_right (by assumption)]
  split at h
  · rw [ite_eq_left (by assumption)]; exact h.1
  rw [ite_eq_right (by assumption)]
  split at h
  · rw [ite_eq_left (by assumption)]; obtain ⟨p, hp, hb, _⟩ := h; exact ⟨p, hp, hb⟩
  · rw [ite_eq_right (by assumption)]; exact h.1

/-- The context's key opens one message as the suite's AEAD does. -/
theorem aead_key_open_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_held = ok ()) (k : high.hpke.AeadKey)
    (key : List Byte) (n : Std.Array U8 12#usize) (aad buf : Slice U8)
    {enc dec limit}
    (hc : Cipher key (buf.length - 16) (fun len => aad.length < 2 ^ 63 ∧ Opens aad len) k enc dec limit)
    [Decidable (limit aad.length)] :
    high.hpke.AeadKey.open_in_place k n aad buf ⦃ r =>
      let out := dec (bv n.val) (bv aad.val) (bv (buf.val.take (buf.length - 16)))
        (bv (buf.val.drop (buf.length - 16)))
      if buf.length < 16 then r.1 = .Err .DecryptFailed
      else if limit aad.length then r.1 = .Err .WrongLength
      else if out.2 then ∃ p : Slice U8, r.1 = .Ok p ∧ bv p.val = out.1
      else r.1 = .Err .DecryptFailed ⦄ := by
  have hj := joined_one aad _ (one_part aad)
  unfold high.hpke.AeadKey.open_in_place
  cases hc with
  | aes128 k hk =>
    simp only [lift, bind_ok]
    apply WP.spec_mono (aes_gcm_open he held .AES_128 key k hk n (onePart aad) buf)
    intro r hr
    simp only [gcm_too_long, hj] at hr
    exact opened hr
  | aes256 k hk =>
    simp only [lift, bind_ok]
    apply WP.spec_mono (aes_gcm_open he held .AES_256 key k hk n (onePart aad) buf)
    intro r hr
    simp only [gcm_too_long, hj] at hr
    exact opened hr
  | chacha k hk ho =>
    simp only [lift, bind_ok]
    apply WP.spec_mono (chacha20_poly1305_open key k hk n (onePart aad) buf (opens_one ho.2 (one_part aad))
      (by simp only [one_part, List.mem_singleton, forall_eq]; have := ho.1; omega)
     )
    intro r hr
    simp only [chacha_too_long, hj] at hr
    exact opened hr

/-- What opening with a separate tag says of the result alone. -/
private theorem openedSeparate {α : Type} {long good : Prop} [Decidable long] [Decidable good]
    {r : core.result.Result (Slice U8) error.Error × α} {out : List Byte}
    {p₁ p₃ : Prop} {p₂ : Slice U8 → Prop}
    (h : if long then r.1 = .Err .WrongLength ∧ p₁
      else if good then ∃ p : Slice U8, r.1 = .Ok p ∧ bv p.val = out ∧ p₂ p else r.1 = .Err .DecryptFailed ∧ p₃) :
    if long then r.1 = .Err .WrongLength
      else if good then ∃ p : Slice U8, r.1 = .Ok p ∧ bv p.val = out else r.1 = .Err .DecryptFailed := by
  split at h
  · rw [ite_eq_left (by assumption)]; exact h.1
  rw [ite_eq_right (by assumption)]
  split at h
  · rw [ite_eq_left (by assumption)]; obtain ⟨p, hp, hb, _⟩ := h; exact ⟨p, hp, hb⟩
  · rw [ite_eq_right (by assumption)]; exact h.1

/-- The context's key opens one message against a separate tag as the suite's AEAD does. -/
theorem aead_key_open_separate_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_held = ok ()) (k : high.hpke.AeadKey)
    (key : List Byte) (n : Std.Array U8 12#usize) (aad : Slice U8) (tag : rind.x86_64.symmetric.aead.Tag) (in_out : Slice U8)
    {enc dec limit}
    (hc : Cipher key in_out.length (fun len => aad.length < 2 ^ 63 ∧ Opens aad len) k enc dec limit)
    [Decidable (limit aad.length)] :
    high.hpke.AeadKey.open_in_place_separate_tag k n aad tag in_out ⦃ r =>
      let out := dec (bv n.val) (bv aad.val) (bv in_out.val) (bv tag.val)
      if limit aad.length then r.1 = .Err .WrongLength
      else if out.2 then ∃ p : Slice U8, r.1 = .Ok p ∧ bv p.val = out.1
      else r.1 = .Err .DecryptFailed ⦄ := by
  have hj := joined_one aad _ (one_part aad)
  unfold high.hpke.AeadKey.open_in_place_separate_tag
  cases hc with
  | aes128 k hk =>
    simp only [lift, bind_ok]
    apply WP.spec_mono (aes_gcm_open_separate_tag he held .AES_128 key k hk n (onePart aad) tag in_out)
    intro r hr
    simp only [gcm_too_long, hj] at hr
    exact openedSeparate hr
  | aes256 k hk =>
    simp only [lift, bind_ok]
    apply WP.spec_mono (aes_gcm_open_separate_tag he held .AES_256 key k hk n (onePart aad) tag in_out)
    intro r hr
    simp only [gcm_too_long, hj] at hr
    exact openedSeparate hr
  | chacha k hk ho =>
    simp only [lift, bind_ok]
    apply WP.spec_mono (chacha20_poly1305_open_separate_tag key k hk n (onePart aad) tag in_out (opens_one ho.2 (one_part aad))
      (by simp only [one_part, List.mem_singleton, forall_eq]; have := ho.1; omega)
     )
    intro r hr
    simp only [chacha_too_long, hj] at hr
    exact openedSeparate hr

/-- Seal one message. A failed operation leaves both the vector and the
sender unchanged. Success appends the tag and advances exactly once. -/
theorem sender_seal_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (s : high.hpke.Sender) (key : List Byte) (aad : Slice U8) (buf : alloc.vec.Vec U8)
    (room : buf.length + 16 ≤ Usize.max) {enc dec limit}
    (hc : Cipher key buf.length (fun len => aad.length < 2 ^ 63 ∧ Seals aad len) s.sealing.key enc dec limit)
    [Decidable (limit aad.length)] :
    high.hpke.Sender.seal_in_place_append_tag VecAsMut VecExtend s aad buf ⦃ r =>
      if s.sealing.seq.val < 2^64 - 1 then
        if limit aad.length then r = (.Err .WrongLength, s, buf)
        else ∃ next : U64, next.val = s.sealing.seq.val + 1 ∧
          r.1 = .Ok () ∧ r.2.1 = {s with sealing := {s.sealing with seq := next}} ∧
          r.2.2.length = buf.length + 16 ∧
          (bv (r.2.2.val.take buf.length), bv (r.2.2.val.drop buf.length)) =
            enc (computeNonce (bv s.sealing.base_nonce.val) s.sealing.seq.bv) (bv aad.val) (bv buf.val)
      else r = (.Err .MessageLimitReached, s, buf) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold high.hpke.Sender.seal_in_place_append_tag
  simp only [he, bind_ok]
  apply WP.spec_bind (sealing_step_spec s.sealing)
  intro step hs
  split at hs
  case isFalse h =>
    subst step
    simp only [ite_eq_right h, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
  rename_i h
  obtain ⟨n, next, rfl, hn, hv⟩ := hs
  simp only [ite_eq_left h, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.uncurry_apply_pair,
    core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref]
  apply WP.spec_bind (aead_key_seal_spec ⟨e, he⟩ s.sealing.key key n aad buf room hc)
  rintro ⟨r, out⟩ hr
  split at hr
  · rename_i long
    obtain ⟨rfl, rfl⟩ := hr
    simp only [bind_ok, Std.uncurry_apply_pair, ite_eq_left long,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
  · rename_i short
    obtain ⟨rfl, hl, henc⟩ := hr
    simp only [bind_ok, Std.uncurry_apply_pair, ite_eq_right short]
    refine (WP.spec_ok _).2 ⟨next, hn, rfl, rfl, hl, ?_⟩
    rw [← hv]
    exact henc

/-! Detached-tag context operations. These mirror the append/open contracts
above while keeping the tag outside the mutable message buffer. -/

theorem sender_seal_separate_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (s : high.hpke.Sender) (key : List Byte) (aad in_out : Slice U8)
    {enc dec limit}
    (hc : Cipher key in_out.length (fun len => aad.length < 2 ^ 63 ∧ Seals aad len) s.sealing.key enc dec limit)
    [Decidable (limit aad.length)] :
    high.hpke.Sender.seal_in_place_separate_tag s aad in_out ⦃ r =>
      if s.sealing.seq.val < 2^64 - 1 then
        if limit aad.length then r = (.Err .WrongLength, s, in_out)
        else ∃ (tag : rind.x86_64.symmetric.aead.Tag) (next : U64), next.val = s.sealing.seq.val + 1 ∧
          r.1 = .Ok tag ∧ r.2.1 = {s with sealing := {s.sealing with seq := next}} ∧
          r.2.2.length = in_out.length ∧
          (bv r.2.2.val, bv tag.val) =
            enc (computeNonce (bv s.sealing.base_nonce.val) s.sealing.seq.bv) (bv aad.val) (bv in_out.val)
      else r = (.Err .MessageLimitReached, s, in_out) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold high.hpke.Sender.seal_in_place_separate_tag
  simp only [he, bind_ok]
  apply WP.spec_bind (sealing_step_spec s.sealing)
  intro step hs
  split at hs
  case isFalse h =>
    subst step
    simp only [ite_eq_right h, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
  rename_i h
  obtain ⟨n, next, rfl, hn, hv⟩ := hs
  simp only [ite_eq_left h, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.uncurry_apply_pair,
    core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref]
  apply WP.spec_bind (aead_key_seal_separate_spec ⟨e, he⟩ s.sealing.key key n aad in_out hc)
  rintro ⟨r, out⟩ hr
  split at hr
  · rename_i long
    obtain ⟨rfl, rfl⟩ := hr
    simp only [bind_ok, Std.uncurry_apply_pair, ite_eq_left long,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
  · rename_i short
    obtain ⟨tag, rfl, hl, henc⟩ := hr
    simp only [bind_ok, Std.uncurry_apply_pair, ite_eq_right short]
    refine (WP.spec_ok _).2 ⟨tag, next, hn, rfl, rfl, hl, ?_⟩
    rw [← hv]
    exact henc

/-- Open one message. Authentication failure, short input, excessive length
and sequence exhaustion all preserve the entire context for a retry. -/
theorem recipient_open_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_held = ok ())
    (s : high.hpke.Recipient) (key : List Byte) (aad buf : Slice U8)
    {enc dec limit}
    (hc : Cipher key (buf.length - 16) (fun len => aad.length < 2 ^ 63 ∧ Opens aad len) s.sealing.key enc dec limit)
    [Decidable (limit aad.length)] :
    high.hpke.Recipient.open_in_place s aad buf ⦃ r =>
      if s.sealing.seq.val < 2^64 - 1 then
        if buf.length < 16 then r.1 = .Err .DecryptFailed ∧ r.2.2 = s else
        if limit aad.length then r.1 = .Err .WrongLength ∧ r.2.2 = s else
        let out := dec (computeNonce (bv s.sealing.base_nonce.val) s.sealing.seq.bv) (bv aad.val)
          (bv (buf.val.take (buf.length - 16))) (bv (buf.val.drop (buf.length - 16)))
        if out.2 then ∃ pt next, r.1 = .Ok pt ∧ bv pt.val = out.1 ∧
          r.2.2 = {s with sealing := {s.sealing with seq := next}} ∧ next.val = s.sealing.seq.val + 1
        else r.1 = .Err .DecryptFailed ∧ r.2.2 = s
      else r.1 = .Err .MessageLimitReached ∧ r.2.2 = s ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold high.hpke.Recipient.open_in_place
  simp only [he, bind_ok]
  apply WP.spec_bind (sealing_step_spec s.sealing)
  intro step hs
  split at hs
  case isFalse h =>
    subst step
    simp only [ite_eq_right h, WP.spec_ok, and_self]
  rename_i h
  obtain ⟨n, next, rfl, hn, hv⟩ := hs
  simp only [ite_eq_left h, aead.Nonce.Insts.CoreConvertAsRefArrayU812.as_ref, bind_ok, Std.uncurry_apply_pair,
    core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref, ← hv]
  apply WP.spec_bind (aead_key_open_spec ⟨e, he⟩ held s.sealing.key key n aad buf hc)
  rintro ⟨r, back⟩ hr
  dsimp only at hr
  split at hr
  · subst r
    simp [core.result.Result.is_ok, WP.spec_ok, *]
  rename_i notShort
  simp only [ite_eq_right notShort]
  split at hr
  · subst r
    simp [core.result.Result.is_ok, WP.spec_ok, *]
  rename_i fits
  simp only [ite_eq_right fits]
  split at hr
  · rename_i good
    obtain ⟨pt, rfl, hp⟩ := hr
    simp only [ite_eq_left good, bind_ok, Std.uncurry_apply_pair, core.result.Result.is_ok,
      ite_true, WP.spec_ok]
    exact ⟨pt, next, rfl, hp, rfl, hn⟩
  · subst r
    rename_i bad
    simp only [ite_eq_right bad, bind_ok, Std.uncurry_apply_pair, core.result.Result.is_ok,
      Bool.false_eq_true, ite_false, WP.spec_ok, and_self]

/-- Opening with a detached tag has the same state-transition contract as
`recipient_open_spec`, with the ciphertext and tag kept in separate inputs. -/
theorem recipient_open_separate_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_held = ok ())
    (s : high.hpke.Recipient) (key : List Byte) (aad in_out : Slice U8) (tag : rind.x86_64.symmetric.aead.Tag)
    {enc dec limit}
    (hc : Cipher key in_out.length (fun len => aad.length < 2 ^ 63 ∧ Opens aad len) s.sealing.key enc dec limit)
    [Decidable (limit aad.length)] :
    high.hpke.Recipient.open_in_place_separate_tag s aad tag in_out ⦃ r =>
      if s.sealing.seq.val < 2^64 - 1 then
        if limit aad.length then r.1 = .Err .WrongLength ∧ r.2.2 = s else
        let out := dec (computeNonce (bv s.sealing.base_nonce.val) s.sealing.seq.bv)
          (bv aad.val) (bv in_out.val) (bv tag.val)
        if out.2 then ∃ pt next, r.1 = .Ok pt ∧ bv pt.val = out.1 ∧
          r.2.2 = {s with sealing := {s.sealing with seq := next}} ∧
          next.val = s.sealing.seq.val + 1
        else r.1 = .Err .DecryptFailed ∧ r.2.2 = s
      else r.1 = .Err .MessageLimitReached ∧ r.2.2 = s ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold high.hpke.Recipient.open_in_place_separate_tag
  simp only [he, bind_ok]
  apply WP.spec_bind (sealing_step_spec s.sealing)
  intro step hs
  split at hs
  case isFalse h =>
    subst step
    simp only [ite_eq_right h, WP.spec_ok, and_self]
  rename_i h
  obtain ⟨n, next, rfl, hn, hv⟩ := hs
  simp only [ite_eq_left h, aead.Nonce.Insts.CoreConvertAsRefArrayU812.as_ref, bind_ok, Std.uncurry_apply_pair,
    core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref, ← hv]
  apply WP.spec_bind (aead_key_open_separate_spec ⟨e, he⟩ held s.sealing.key key n aad tag in_out hc)
  rintro ⟨r, back⟩ hr
  dsimp only at hr
  split at hr
  · subst r
    simp [core.result.Result.is_ok, WP.spec_ok, *]
  rename_i fits
  simp only [ite_eq_right fits]
  split at hr
  · rename_i good
    obtain ⟨pt, rfl, hp⟩ := hr
    simp only [ite_eq_left good, bind_ok, Std.uncurry_apply_pair, core.result.Result.is_ok,
      ite_true, WP.spec_ok]
    exact ⟨pt, next, rfl, hp, rfl, hn⟩
  · subst r
    rename_i bad
    simp only [ite_eq_right bad, bind_ok, Std.uncurry_apply_pair, core.result.Result.is_ok,
      Bool.false_eq_true, ite_false, WP.spec_ok, and_self]

end rind.x86_64.kdf
