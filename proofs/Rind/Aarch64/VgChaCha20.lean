module
public import Rind.Aarch64.Generated.VgChaCha20
public import Rind.Aarch64.Abi
public import Rind.Aarch64.ChaCha20Scalar
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec
open VG.Spec.ChaCha20 (bytesAt keyAt leftAt restAt keystreamOf wordLE)

/-!
# `cipher::ChaCha20` on aarch64, on pyca/verified-garbage's routines

VG's SVE2 and NEON routines each handle a whole request after
`vg_chacha20_init`. The scalar proof covers shorter requests.
`cipher_vg_spec` composes the checked calls and `apply_keystream_spec`
proves the API's result against RFC 8439 on both paths.

The closed ABI rule `aapcs64_call.vgchacha20` assumes each wrapper passes the routine its
state's 768 bytes, which `Rind.Aarch64.TypesExternal` models as the state,
and the key's and counter and nonce's words as the little-endian bytes VG
reads. The specs below take VG's contracts on Arm's Sail model as `StreamRuns`,
which `VgStreamAudit` supplies. VG's definitions of the state's key and keystream
read only those 768 bytes, wherever they are (`Rind.VgChaCha20`'s
`keyAt_congr`, `leftAt_congr`, and `restAt_congr`), so the specs state
them for any memory holding the state. VG
proves its contracts over its own models of the instructions, and
`Rind.Aarch64.VgCallSail` carries them to Arm's.
-/

namespace rind.aarch64
open rind.aarch64.chacha20

open low.aarch64.chacha20 (VgState)

export vg (wordBytes length_wordBytes wordBytes_drop_one wordLE_wordBytes)

/-! ## Results from the checked contracts

VG's contracts (`Spec/ChaCha20/Contract.lean`) are over its model's memory
`m` before the call and `m'` after, with the state at the address Rust
passes: each spec holds for any `m` and `m'` holding the state's 768 bytes
at any `p` before and after the call, and reads the key's and counter and
nonce's words for the bytes at theirs, and the data's bytes for those at the
data. Each precondition holds
for every call safe Rust makes: the state is 768 bytes; the state and the
data, which the routines write, are objects distinct from every other
argument, so neither overlaps another argument or the stack below the stack
pointer; no argument wraps the address space; rind requires NEON; and
the token proves SVE2. VG's contracts hold for any bytes of the state, so
these do too, and need no premise that `init` has run. A slice's length is
its own, which no call changes. -/

@[step]
theorem vg_chacha20_init_spec (runs : StreamRuns) (st : VgState) (key : Std.Array U32 8#usize)
    (counter_nonce : Std.Array U32 4#usize) :
    VgState.init st key counter_nonce ⦃ st' =>
      ∀ (m' : VG.Mem) (p : VG.Addr), bytesAt m' p 768 = bvs st'.val →
        keyAt m' p = wordBytes key.val ∧
        restAt m' p = keystreamOf (wordBytes key.val) (wordBytes counter_nonce.val) ⦄ := by
  apply WP.spec_mono (vg_chacha20_init_ffi runs.init st key counter_nonce
    (aapcs64_call.vgchacha20 (.chacha20_init st key counter_nonce)))
  rintro st' ⟨p₀, k, iv, m, m₀, hk, hiv, hst, result⟩ m' p h
  unfold vg_chacha20_init_post at result
  rw [hk, hiv] at result
  have hb := hst.trans h.symm
  rw [← vg.keyAt_congr hb, ← vg.restAt_congr hb]
  exact result

@[step]
theorem vg_chacha20_apply_neon_spec (runs : StreamRuns) (st : VgState) (data : Slice U8)
    (hb : data.length < 2 ^ 63) :
    VgState.apply_neon st data ⦃ r st' data' =>
      data'.length = data.length ∧
      ∀ (m m' : VG.Mem) (p : VG.Addr), bytesAt m p 768 = bvs st.val → bytesAt m' p 768 = bvs st'.val →
        keyAt m' p = keyAt m p ∧
        if data.length ≤ leftAt m p then
          r.val = 1 ∧
            bvs data'.val = List.zipWith (· ^^^ ·) (bvs data.val) ((restAt m p).take data.length) ∧
            restAt m' p = (restAt m p).drop data.length
        else
          r.val = 0 ∧ bvs data'.val = bvs data.val ∧ restAt m' p = restAt m p ⦄ := by
  apply WP.spec_mono (vg_chacha20_apply_neon_ffi runs.apply_neon st data hb
    (aapcs64_call.vgchacha20 (.chacha20_apply_neon st data hb)))
  rintro ⟨r, st', data'⟩ ⟨hl, p₀, d, s, s', n, hn, hs, hs', hd, hd', result⟩
  refine ⟨hl, ?_⟩
  intro m m' p hm hm'
  have hi := hs.trans hm.symm
  have ho := hs'.trans hm'.symm
  unfold vg_chacha20_apply_neon_post at result
  rw [hn, hd, hd', vg.keyAt_congr hi, vg.keyAt_congr ho, vg.leftAt_congr hi,
    vg.restAt_congr hi, vg.restAt_congr ho] at result
  split at result <;> rename_i h <;> simp only [h, ↓reduceIte] <;>
    exact ⟨result.1, congrArg BitVec.toNat result.2.1, result.2.2⟩

@[step]
theorem vg_chacha20_apply_sve2_spec (runs : StreamRuns) (st : VgState) (t : low.aarch64.cpu.HaveSve2) (data : Slice U8)
    (hb : data.length < 2 ^ 63) :
    VgState.apply_sve2 st t data ⦃ r st' data' =>
      data'.length = data.length ∧
      ∀ (m m' : VG.Mem) (p : VG.Addr), bytesAt m p 768 = bvs st.val → bytesAt m' p 768 = bvs st'.val →
        keyAt m' p = keyAt m p ∧
        if data.length ≤ leftAt m p then
          r.val = 1 ∧
            bvs data'.val = List.zipWith (· ^^^ ·) (bvs data.val) ((restAt m p).take data.length) ∧
            restAt m' p = (restAt m p).drop data.length
        else
          r.val = 0 ∧ bvs data'.val = bvs data.val ∧ restAt m' p = restAt m p ⦄ := by
  apply WP.spec_mono (vg_chacha20_apply_sve2_ffi runs.apply_sve2 st t data hb
    (aapcs64_call.vgchacha20 (.chacha20_apply_sve2 st t data hb)))
  rintro ⟨r, st', data'⟩ ⟨hl, p₀, d, s, s', n, hn, hs, hs', hd, hd', result⟩
  refine ⟨hl, ?_⟩
  intro m m' p hm hm'
  have hi := hs.trans hm.symm
  have ho := hs'.trans hm'.symm
  unfold vg_chacha20_apply_sve2_post at result
  rw [hn, hd, hd', vg.keyAt_congr hi, vg.keyAt_congr ho, vg.leftAt_congr hi,
    vg.restAt_congr hi, vg.restAt_congr ho] at result
  split at result <;> rename_i h <;> simp only [h, ↓reduceIte] <;>
    exact ⟨result.1, congrArg BitVec.toNat result.2.1, result.2.2⟩

/-! ## Composing the routines, `cipher_vg` -/

/-- VG's routines XOR RFC 8439's keystream for the key and the counter and
nonce into a buffer, for as many blocks as remain before the block counter
wraps, on either routine. -/
@[step]
theorem cipher_vg_spec (runs : StreamRuns) (sve2 : Option low.aarch64.cpu.HaveSve2)
    (key : Std.Array U32 8#usize) (counter_nonce : Std.Array U32 4#usize) (buffer : Slice U8)
    (hl : counter_nonce.val[0]!.val + (buffer.length + 63) / 64 ≤ 2 ^ 32) :
    low.aarch64.chacha20.cipher_vg sve2 key counter_nonce buffer ⦃ r =>
      bvs r.val = chacha20.encrypt (wordBytes key.val) counter_nonce.val[0]!.bv
        (wordBytes (counter_nonce.val.drop 1)) (bvs buffer.val) ⦄ := by
  unfold low.aarch64.chacha20.cipher_vg
  simp only [VgState.uninit, bind_ok]
  step as ⟨st, hst⟩
  have hm := vg.bytesAt_mem_state
  obtain ⟨-, hr⟩ := hst _ 0 (hm st)
  have hn := vg.leftAt_init _ _ key counter_nonce hr buffer.length hl
  have he := vg.keystream_encrypt key counter_nonce (bvs buffer.val) (by rw [length_bvs]; exact hl)
  rw [length_bvs] at he
  cases sve2 <;>
  · step as ⟨r, _, happ⟩
    obtain ⟨r1, st', b'⟩ := r
    simp only at happ
    obtain ⟨-, hif⟩ := happ _ _ 0 (hm st) (hm st')
    rw [ite_eq_left hn, hr] at hif
    obtain ⟨hr1, hb, -⟩ := hif
    have hr1' : r1 = 1#u32 := by scalar_tac
    subst hr1'
    step*

/-! ## The key and the counter and nonce as words, `ChaCha20::new` -/

theorem words_loop_spec {B W : Usize} (bytes : Std.Array U8 B) (iter : core.ops.range.Range Usize)
    (ws : Std.Array U32 W) (F : List (BitVec 32)) (hB : B.val = 4 * W.val) (hs : iter.start.val ≤ W.val)
    (he : iter.end.val = W.val)
    (hF : (List.range' iter.start.val (W.val - iter.start.val)).foldl
      (fun l i => l.set i (chacha20.words (bvs bytes.val))[i]!) (ws.val.map (·.bv)) = F) :
    low.aarch64.chacha20.words_loop iter bytes ws ⦃ r => r.val.map (·.bv) = F ⦄ := by
  unfold low.aarch64.chacha20.words_loop
  apply loop.spec_decr_nat (fun x => W.val - x.1.start.val)
    (fun x => x.1.start.val ≤ W.val ∧ x.1.end.val = W.val ∧
      (List.range' x.1.start.val (W.val - x.1.start.val)).foldl
        (fun l i => l.set i (chacha20.words (bvs bytes.val))[i]!) (x.2.val.map (·.bv)) = F)
  · rintro ⟨it, ws⟩ ⟨hs, he, hF⟩
    simp only at hs he hF ⊢
    unfold low.aarch64.chacha20.words_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      have hb : (bytes.val.length) = B.val := bytes.property
      step*
      refine ⟨by agrind, by agrind, ?_, by agrind⟩
      have hr : List.range' it.start.val (W.val - it.start.val) =
          it.start.val :: List.range' it'.start.val (W.val - it'.start.val) := by
        rw [hst, show W.val - it.start.val = (W.val - (it.start.val + 1)) + 1 by agrind]
        rfl
      rw [hr, List.foldl_cons] at hF
      rw [← hF]
      congr 1
      simp only [a_post, Array.set_val_eq, List.map_set]
      congr 1
      rw [i9_post]
      refine (fromLEBytes_le32 i2 i4 i6 i8).trans ?_
      rw [words_getElem! _ _ (by simp [bvs]; agrind)]
      simp only [i2_post, i4_post, i6_post, i8_post, i7_post, i5_post, i3_post, i1_post, bv_getElem, bvs]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      have hW : it.start.val = W.val := by agrind
      simpa [hW] using hF
  · exact ⟨hs, he, hF⟩

@[step]
theorem words_spec {B : Usize} (W : Usize) (bytes : Std.Array U8 B) (hB : B.val = 4 * W.val) :
    low.aarch64.chacha20.words W bytes ⦃ r => r.val.map (·.bv) = chacha20.words (bvs bytes.val) ⦄ := by
  unfold low.aarch64.chacha20.words
  have hb : (bvs bytes.val).length = 4 * W.val := by simp [bvs, hB]
  have hw : (chacha20.words (bvs bytes.val)).length = W.val := by simp [chacha20.words, hb]
  step*
  apply words_loop_spec bytes _ _ _ hB (by simp) (by simp)
  rw [vg.foldl_set_range' _ _ _ _ (by simp)]
  apply List.ext_getElem (by simp [hw])
  intro i h1 h2
  simp [List.getElem_range', List.getElem?_eq_getElem h2]

/-- `ChaCha20::new` holds the key and the counter and nonce as words, and
SVE2's token where the CPU has it. -/
@[step]
theorem new_spec (key : Std.Array U8 32#usize) (counter_nonce : Std.Array U8 16#usize)
    (s : Option low.aarch64.cpu.HaveSve2) (hs : low.aarch64.cpu.HaveSve2.check = ok s) :
    low.aarch64.chacha20.ChaCha20.new key counter_nonce ⦃ c =>
      wordBytes c.key.val = bvs key.val ∧ wordBytes c.counter_nonce.val = bvs counter_nonce.val ∧
      c.sve2 = s ⦄ := by
  unfold low.aarch64.chacha20.ChaCha20.new
  simp only [hs, bind_ok]
  step with words_spec 8#usize key (by simp) as ⟨k, hk⟩
  step with words_spec 4#usize counter_nonce (by simp) as ⟨cn, hcn⟩
  have e1 := vg.wordBytes_of_words _ _ 8 (by simp [bvs]) hk
  have e2 := vg.wordBytes_of_words _ _ 4 (by simp [bvs]) hcn
  simp [e1, e2]

/-! ## Which routine runs, `ChaCha20::cipher` -/

/-- Both the assembly and scalar paths encrypt according to RFC 8439, and move
the block counter, wrapping, past every block. -/
theorem cipher_spec (runs : StreamRuns) (c : low.aarch64.chacha20.ChaCha20)
    (buffer : Slice U8)
    (hl : c.counter_nonce.val[0]!.val + (buffer.length + 63) / 64 ≤ 2 ^ 32) :
    low.aarch64.chacha20.ChaCha20.cipher c buffer ⦃ c' r =>
      bvs r.val = chacha20.encrypt (wordBytes c.key.val) c.counter_nonce.val[0]!.bv
        (wordBytes (c.counter_nonce.val.drop 1)) (bvs buffer.val) ∧
      c'.key = c.key ∧ c'.sve2 = c.sve2 ∧
      c'.counter_nonce = c.counter_nonce.set 0#usize
        ⟨c.counter_nonce.val[0]!.bv + BitVec.ofNat 32 ((buffer.length + 63) / 64)⟩ ⦄ := by
  unfold low.aarch64.chacha20.ChaCha20.cipher
  refine WP.spec_bind (Pₘ := fun b1 : Slice U8 => bvs b1.val = chacha20.encrypt (wordBytes c.key.val)
    c.counter_nonce.val[0]!.bv (wordBytes (c.counter_nonce.val.drop 1)) (bvs buffer.val)) ?_ ?_
  rotate_left
  · intro b1 hb1
    have hk : (wordBytes c.key.val).length = 32 := by simp [length_wordBytes]
    have hn : (wordBytes (c.counter_nonce.val.drop 1)).length = 12 := by simp [length_wordBytes]
    have hlen1 : b1.length = buffer.length := by
      have h := congrArg List.length hb1
      simp only [bvs, List.length_map] at h
      rw [vg.length_encrypt _ _ _ _ hk hn] at h
      simpa [Slice.length] using h
    simp only [core.num.Usize.div_ceil, lift, show ¬ (64#usize : Usize).val = 0 by decide, ↓reduceDIte,
      bind_ok]
    step*
    refine ⟨hb1, ?_⟩
    rw [a_post]
    apply congrArg (fun x => c.counter_nonce.set 0#usize x)
    simp only [core.num.U32.wrapping_add, UScalar.wrapping_add, UScalar.cast_bv_eq]
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val, BitVec.toNat_add, BitVec.toNat_setWidth, UScalar.ofNatCore,
      BitVec.toNat_ofFin, BitVec.toNat_ofNat, UScalarTy.U32_numBits_eq]
    rw [i1_post]
    have hcn : c.counter_nonce.val.length = 4 := c.counter_nonce.property
    have h0 : c.counter_nonce.val[0]! = c.counter_nonce.val[0] :=
      getElem!_pos _ _ (by simp [hcn])
    have hdiv : ((b1.len.val + 64 - 1) / 64) = (buffer.length + 63) / 64 := by
      have hlenv : b1.len.val = b1.length := by simp [Slice.length]
      rw [hlenv, hlen1]
      rfl
    have hdiv' : ((b1.len.bv.toNat + 64 - 1) / 64) = (buffer.length + 63) / 64 := by
      simpa [UScalar.bv_toNat] using hdiv
    rw [h0, hdiv']
  have hvg := cipher_vg_spec runs c.sve2 c.key c.counter_nonce buffer hl
  have hscalar := scalar.cipher_spec c.key c.counter_nonce buffer
  rcases hs : c.sve2 with _ | t <;> simp only [hs] at hvg ⊢ <;>
    split_ifs <;> first | exact hvg | exact hscalar

/-! ## The API, `mid::chacha20` -/

/-- The 32-bit block counter `counter` covers `len` bytes, or the check fails. -/
@[step]
theorem check_counter_spec (counter : U32) (len : Usize) :
    mid.chacha20.check_counter counter len ⦃ r =>
      r = if counter.val + (len.val + 63) / 64 ≤ 2 ^ 32 then .Ok () else .Err .WrongLength ⦄ := by
  unfold mid.chacha20.check_counter core.num.Usize.div_ceil
  simp only [lift, bind_ok, show ¬ (64#usize : Usize).val = 0 by decide, ↓reduceDIte]
  have h1 : (core.convert.num.FromU64U32.from counter : U64).val = counter.val :=
    core.convert.num.FromU64U32.from_val_eq counter
  have hb : len.val < 2 ^ 64 := by
    have := len.hmax
    rcases System.Platform.numBits_eq with h | h
    · simp_all [UScalarTy.Usize_numBits_eq]; omega
    · simp_all [UScalarTy.Usize_numBits_eq]
  have hm : (len.val + 64 - 1) / 64 % 2 ^ UScalarTy.U64.numBits = (len.val + 63) / 64 := by
    rw [UScalarTy.U64_numBits_eq]; apply Nat.mod_eq_of_lt; omega
  have hc := counter.hBounds
  step*
  simp only [h1, UScalar.cast_val_eq, UScalar.ofNatCore_val_eq] at *
  simp only [hm] at *
  have h4 : i4.val = 2 ^ 32 := by rw [i4_post]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
  split_ifs <;> first | rfl | (exfalso; scalar_tac)

/-- ChaCha20 on a CPU whose SVE2 check returns `s`, computes
RFC 8439's encryption of the buffer under the key, the block counter, and the
nonce, if the counter covers it before it wraps; otherwise `WrongLength`,
with the buffer unchanged. -/
theorem apply_keystream_spec (runs : StreamRuns) (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (s : Option low.aarch64.cpu.HaveSve2)
    (hs : low.aarch64.cpu.HaveSve2.check = ok s) (k : mid.chacha20.ChaCha20)
    (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8) :
    k.apply_keystream nonce counter inout ⦃ r inout' =>
      if counter.val + (inout.length + 63) / 64 ≤ 2 ^ 32 then
        r = .Ok () ∧
          bvs inout'.val = chacha20.encrypt (bvs k.key.val) counter.bv (bvs nonce.val) (bvs inout.val)
      else r = .Err .WrongLength ∧ inout' = inout ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.chacha20.ChaCha20.apply_keystream
  simp only [he, bind_ok, low.ct.secret_slice, low.ct.public_slice]
  step*
  · rw [Slice.len_val] at r_post
    split_ifs at r_post with hc
    · subst r_post
      simp only [hc, ↓reduceIte]
      have hT : counter.bv.toLEBytes.length = 4 := by simp [BitVec.toLEBytes_length]
      have hB : wordBytes cc.counter_nonce.val = counter.bv.toLEBytes ++ bvs nonce.val := by
        rw [cc_post1, s3_post2, s5_post, s4_post, s_post2, s2_post, s1_post]
        have hnl : nonce.val.length = 12 := nonce.property
        simp [List.setSlice!, a_post, hT, bvs, Function.comp_def]
        rw [List.take_of_length_le (by rw [hT]), List.take_of_length_le (by simp [hnl])]
      obtain ⟨hcn0, hcnd⟩ := vg.counter_nonce_words _ _ _ (by simp) hB
      have hcv : cc.counter_nonce.val[0]!.val = counter.val := by
        have := congrArg BitVec.toNat hcn0
        simpa only [UScalar.bv_toNat] using this
      step with cipher_spec runs cc inout (by rw [hcv]; exact hc)
        as ⟨c', inout1, h1, _⟩
      step*
    · subst r_post
      simp_all
  · rw [Slice.len_val] at r_post
    split_ifs at r_post ⊢ <;> subst r_post <;> simp_all

/-- rind runs ChaCha20 on this CPU: the entry guard admits the call and the SVE2
check returns, whatever it finds. Neither reads an input. -/
def RunsCipher : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ ∃ s, low.aarch64.cpu.HaveSve2.check = ok s

/-- ChaCha20 on any aarch64 CPU, at every length: RFC 8439's encryption of
the buffer under the key, the block counter, and the nonce, if the counter
covers it before it wraps; otherwise `WrongLength`, with the buffer
unchanged. -/
theorem chacha20_apply_keystream_of_runs (runs : StreamRuns) (h : RunsCipher) (k : mid.chacha20.ChaCha20)
    (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8) :
    k.apply_keystream nonce counter inout ⦃ r inout' =>
      if counter.val + (inout.length + 63) / 64 ≤ 2 ^ 32 then
        r = .Ok () ∧
          bvs inout'.val = chacha20.encrypt (bvs k.key.val) counter.bv (bvs nonce.val) (bvs inout.val)
      else r = .Err .WrongLength ∧ inout' = inout ⦄ :=
  let ⟨he, s, hs⟩ := h
  apply_keystream_spec runs he s hs k nonce counter inout

end rind.aarch64
