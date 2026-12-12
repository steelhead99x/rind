module
public import Rind.X86_64.HkdfAead
public import Rind.HpkeSpec
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.hpke rind.vale

/-!
# HPKE's key schedule, `high::hpke`

RFC 9180's `LabeledExtract` (`Labels::extract`) and `LabeledExpand`
(`labeled_expand`), a DHKEM's `ExtractAndExpand` (`SharedSecret::dh`), base
mode's `KeySchedule` (`KeySchedule::new` and `KeySchedule::exporter`, and
`schedule`, which also derives the AEAD key and base nonce), and `Export`
(`Exporter::export`), against `Rind.HpkeSpec`, over HMAC with any of
`high::hmac`'s hashes, down to `Rind.X86_64.Hkdf`. They are translated in the
second Aeneas pass, with HKDF; the KEMs' agreement and the AEAD are the first
pass's, opaque there. Every input the caller passes is taken to be at most
2^56 bytes, far below the hashes' 2^61-byte limit. `admin/prove` writes the
aarch64 proof from this file, specializing `RunsAesGcm` to the AES variant.
-/

namespace rind.x86_64.kdf

/-! ## Bytes -/

/-- A `u16`'s big-endian bytes are `I2OSP(n, 2)`. -/
theorem bv_toBE16 (x : U16) :
    bv (x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8)) = i2osp2 x.val := by
  simp only [bv, List.map_map, i2osp2]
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

/-- `Labels::kem`: `suite_id` is `"KEM" || I2OSP(kem_id, 2)`. -/
theorem labels_kem_spec (kem : high.hpke.Kem) (a : high.hmac.Algorithm) :
    high.hpke.Labels.kem kem a ⦃ l => LabelsOf a (kemSuiteId kem.id.val) l ⦄ := by
  unfold high.hpke.Labels.kem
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
      outLen d.algorithm = tagLen a ∧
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

/-- The suite's AEAD and the key invariant its seal and open proofs consume. -/
inductive HpkeAead : aead.Algorithm → (List Byte → aead.Key → Prop) → Prop where
  | aes (alg : Algorithm) (h : RunsAesGcm) (algorithm : aead.Algorithm)
      (halg : (algorithm = aead.AES_128_GCM ∧ alg = .AES_128) ∨
        (algorithm = aead.AES_256_GCM ∧ alg = .AES_256)) :
      HpkeAead algorithm (KeyReady alg)
  | chacha : HpkeAead aead.CHACHA20_POLY1305 ChaChaKeyHolds

/-- Each HPKE key fits the schedule's buffer and keys its AEAD. -/
theorem HpkeAead.key_spec {algorithm : aead.Algorithm} {holds : List Byte → aead.Key → Prop}
    (haead : HpkeAead algorithm holds) :
    (rind.x86_64.aead.Algorithm.key_len algorithm).val ≤ 32 ∧
    ∀ key : Slice U8, key.length = (rind.x86_64.aead.Algorithm.key_len algorithm).val →
      aead.Key.new algorithm key ⦃ r => ∃ k, r = .Ok k ∧ holds (bv key.val) k ⦄ := by
  cases haead with
  | aes alg h algorithm halg =>
    rcases halg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by decide, aead_key_new_spec .AES_128 h _ (.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨by decide, aead_key_new_spec .AES_256 h _ (.inr (.inr ⟨rfl, rfl⟩))⟩
  | chacha => exact ⟨by decide, aead_key_new_chacha20_poly1305_spec⟩

/-- Base mode's `KeySchedule` initializes the suite's AEAD with the derived key,
sets the base nonce and sequence number, and keys the exporter. -/
theorem schedule_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (suite : high.hpke.Suite)
    (ha : suite.kdf.hkdf = a) (kem : high.hpke.Kem) (ss : List Byte)
    (sh : high.hpke.SharedSecret) (hss : SharedSecretOf kem ss sh) (info : Slice U8)
    (hinfo : info.length ≤ 2 ^ 56)
    {holds : List Byte → aead.Key → Prop} (haead : HpkeAead suite.aead.algorithm holds) :
    high.hpke.schedule suite sh info ⦃ r =>
      holds
        (scheduleKey (hmacOf a) (tagLen a) (hpkeSuiteId kem.id.val suite.kdf.id.val suite.aead.id.val)
          ss (bv info.val) (rind.x86_64.aead.Algorithm.key_len suite.aead.algorithm).val) r.1.key ∧
      bv r.1.base_nonce.val = scheduleBaseNonce (hmacOf a) (tagLen a)
        (hpkeSuiteId kem.id.val suite.kdf.id.val suite.aead.id.val) ss (bv info.val) 12 ∧
      r.1.seq = 0#u64 ∧
      ExporterOf a (hpkeSuiteId kem.id.val suite.kdf.id.val suite.aead.id.val)
        (scheduleExporterSecret (hmacOf a) (tagLen a)
          (hpkeSuiteId kem.id.val suite.kdf.id.val suite.aead.id.val) ss (bv info.val)) r.2 ⦄ := by
  have h64 := tagLen_le_64 a
  have hpos := tagLen_pos a
  obtain ⟨hnk, hnew⟩ := haead.key_spec
  unfold high.hpke.schedule
  rw [hss.1]
  apply WP.spec_bind (labels_hpke_spec kem suite.kdf suite.aead.id)
  intro l hl
  rw [ha] at hl
  apply WP.spec_bind (key_schedule_new_spec a hr _ l hl kem ss sh hss info hinfo)
  intro ks hks
  simp only [aead.Algorithm.key_len, bind_ok]
  apply WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 32#usize 0#u8)
    { «end» := rind.x86_64.aead.Algorithm.key_len suite.aead.algorithm } (by scalar_tac))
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
  apply WP.spec_bind (hnew key2 (by rw [h2, hk2]))
  rintro _ ⟨k, rfl, hk⟩
  simp only [bind_ok]
  apply WP.spec_bind (key_schedule_exporter_spec a hr _ l hl
    (by simp [hpkeSuiteId, labelHpke, ascii, i2osp2]) ss _ ks hks)
  intro ex hex
  simp only [WP.spec_ok]
  rw [h3, lit_key, lit_empty, hcb, hk2, List.append_nil] at hk
  refine ⟨hk, ?_, trivial, hex⟩
  rw [show (Array.from_slice (Array.repeat 12#usize 0#u8) nonce2).val = nonce2.val by
    simp [Array.from_slice, h22]]
  rw [h23, lit_base_nonce, lit_empty, hcb, hl12, List.append_nil]; rfl

end rind.x86_64.kdf
