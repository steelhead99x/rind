module
public import Rind.X86_64.Generated.VgChaCha20
public import Rind.X86_64.Abi
public import Rind.X86_64.ChaCha20
public import Rind.X86_64.CipherBytes
public import Rind.VgChaCha20Glue
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec
open VG.Spec.ChaCha20 (bytesAt keyAt leftAt restAt keystreamOf wordLE)

/-!
# `cipher::ChaCha20` on pyca/verified-garbage's routines, from 65 bytes on x86_64

Where the CPU-feature checks find AVX2 or AVX-512 VL,
`cipher::ChaCha20` runs pyca/verified-garbage's (VG's) routine from 65 bytes.
The proofs below use VG's Lean theorems about `vg_chacha20_init`,
`vg_chacha20_apply_avx2`, and `vg_chacha20_apply_avx512vl` about the Rust
wrappers that call them, `VgState::init`, `VgState::apply_avx2`, and
`VgState::apply_avx512vl`, over VG's own spec,
`VerifiedGarbage.Spec.ChaCha20`, which `admin/import-vg-models` vendors byte
for byte. `cipher_vg_spec` composes them for RFC 8439's encryption, as `Rind.Spec`
transliterates it.

`Rind.X86_64.ChaCha20Cipher` composes this contract at every length and up to the API.

The closed ABI rule `sysv_x86_64_call.vgchacha20` assumes each wrapper passes the routine its
state's 768 bytes, which `Rind.X86_64.TypesExternal` models as the state,
and the key's and counter and nonce's words as the little-endian bytes VG
reads. The specs below take VG's checked executions as `StreamRuns`, which
`VgStreamAudit` supplies. VG's definitions of the state's key and keystream
read only those 768 bytes, wherever they are (`Rind.VgChaCha20`'s
`keyAt_congr`, `leftAt_congr`, and `restAt_congr`), so the specs state
them for any memory holding the state. VG's theorems rest on its models of the
instructions, which `admin/prove vg` cosimulates for each instruction of VG's
code rind runs, on the CPU or, where it lacks a feature, under Intel SDE, but
for `jmp`, static addresses, and a lone `ret`, which its check that rind's
copies are VG's text covers; and on VG's own Lean kernel check, at the commit
`admin/import-vg` pins.
-/

namespace rind.x86_64
open rind.x86_64.chacha20

open low.x86_64.chacha20 (VgState)

export vg (wordBytes length_wordBytes wordBytes_drop_one wordLE_wordBytes)

/-! ## Results from the checked contracts

VG's contracts (`Spec/ChaCha20/Contract.lean`) are over its model's memory
`m` before the call and `m'` after, with the state at the address Rust
passes: each spec holds for any `m` and `m'` holding the state's 768 bytes
at any `p` before and after the call, and reads the key's and counter and
nonce's words for the bytes at theirs, and the data's bytes for those at the
data. Each precondition holds
for every call safe Rust makes: the state is 768 bytes; the state and the data, which
the routines write, are objects distinct from every other argument, so
neither overlaps another argument, the return address, or the stack below it;
no argument wraps the address space; and the token proves the CPU features.
VG's contracts hold for any bytes of the state, so these do too, and need no
premise that `init` has run. A slice's length is its own, which no call
changes. -/

@[step]
theorem vg_chacha20_init_spec (runs : StreamRuns) (st : VgState) (key : Std.Array U32 8#usize)
    (counter_nonce : Std.Array U32 4#usize) :
    VgState.init st key counter_nonce ⦃ st' =>
      ∀ (m' : VG.Mem) (p : VG.Addr), bytesAt m' p 768 = bvs st'.val →
        keyAt m' p = wordBytes key.val ∧
        restAt m' p = keystreamOf (wordBytes key.val) (wordBytes counter_nonce.val) ⦄ := by
  apply WP.spec_mono (vg_chacha20_init_ffi runs.init st key counter_nonce
    (sysv_x86_64_call.vgchacha20 (.chacha20_init st key counter_nonce)))
  rintro st' ⟨p₀, k, iv, m, m₀, hk, hiv, hst, result⟩ m' p h
  unfold vg_chacha20_init_post at result
  rw [hk, hiv] at result
  have hb := hst.trans h.symm
  rw [← vg.keyAt_congr hb, ← vg.restAt_congr hb]
  exact result

@[step]
theorem vg_chacha20_apply_avx2_spec (runs : StreamRuns) (st : VgState) (t : low.x86_64.cpu.HaveAvx2) (data : Slice U8)
    (hb : data.length < 2 ^ 63) :
    VgState.apply_avx2 st t data ⦃ r st' data' =>
      data'.length = data.length ∧
      ∀ (m m' : VG.Mem) (p : VG.Addr), bytesAt m p 768 = bvs st.val → bytesAt m' p 768 = bvs st'.val →
        keyAt m' p = keyAt m p ∧
        if data.length ≤ leftAt m p then
          r.val = 1 ∧
            bvs data'.val = List.zipWith (· ^^^ ·) (bvs data.val) ((restAt m p).take data.length) ∧
            restAt m' p = (restAt m p).drop data.length
        else
          r.val = 0 ∧ bvs data'.val = bvs data.val ∧ restAt m' p = restAt m p ⦄ := by
  apply WP.spec_mono (vg_chacha20_apply_avx2_ffi runs.apply_avx2 st t data
    (sysv_x86_64_call.vgchacha20 (.chacha20_apply_avx2 st t data hb)))
  rintro ⟨r, st', data'⟩ ⟨hl, p₀, d, s, s', n, hn, hs, hs', hd, hd', result⟩
  refine ⟨hl, ?_⟩
  intro m m' p hm hm'
  have hi := hs.trans hm.symm
  have ho := hs'.trans hm'.symm
  unfold vg_chacha20_apply_avx2_post at result
  rw [hn, hd, hd', vg.keyAt_congr hi, vg.keyAt_congr ho, vg.leftAt_congr hi,
    vg.restAt_congr hi, vg.restAt_congr ho] at result
  split at result <;> rename_i h <;> simp only [h, ↓reduceIte] <;>
    exact ⟨result.1, congrArg BitVec.toNat result.2.1, result.2.2⟩

@[step]
theorem vg_chacha20_apply_avx512vl_spec (runs : StreamRuns) (st : VgState) (t : low.x86_64.cpu.HaveAvx512Vl) (data : Slice U8)
    (hb : data.length < 2 ^ 63) :
    VgState.apply_avx512vl st t data ⦃ r st' data' =>
      data'.length = data.length ∧
      ∀ (m m' : VG.Mem) (p : VG.Addr), bytesAt m p 768 = bvs st.val → bytesAt m' p 768 = bvs st'.val →
        keyAt m' p = keyAt m p ∧
        if data.length ≤ leftAt m p then
          r.val = 1 ∧
            bvs data'.val = List.zipWith (· ^^^ ·) (bvs data.val) ((restAt m p).take data.length) ∧
            restAt m' p = (restAt m p).drop data.length
        else
          r.val = 0 ∧ bvs data'.val = bvs data.val ∧ restAt m' p = restAt m p ⦄ := by
  apply WP.spec_mono (vg_chacha20_apply_avx512vl_ffi runs.apply_avx512vl st t data
    (sysv_x86_64_call.vgchacha20 (.chacha20_apply_avx512vl st t data hb)))
  rintro ⟨r, st', data'⟩ ⟨hl, p₀, d, s, s', n, hn, hs, hs', hd, hd', result⟩
  refine ⟨hl, ?_⟩
  intro m m' p hm hm'
  have hi := hs.trans hm.symm
  have ho := hs'.trans hm'.symm
  unfold vg_chacha20_apply_avx512vl_post at result
  rw [hn, hd, hd', vg.keyAt_congr hi, vg.keyAt_congr ho, vg.leftAt_congr hi,
    vg.restAt_congr hi, vg.restAt_congr ho] at result
  split at result <;> rename_i h <;> simp only [h, ↓reduceIte] <;>
    exact ⟨result.1, congrArg BitVec.toNat result.2.1, result.2.2⟩

/-! ## Composing the routines, `cipher_vg` -/

/-- VG's routines XOR RFC 8439's keystream for the key and the counter and
nonce into a buffer, for as many blocks as remain before the block counter
wraps, on either routine. -/
@[step]
theorem cipher_vg_spec (runs : StreamRuns) (v : low.x86_64.chacha20.Vg)
    (key : Std.Array U32 8#usize) (counter_nonce : Std.Array U32 4#usize) (buffer : Slice U8)
    (hl : counter_nonce.val[0]!.val + (buffer.length + 63) / 64 ≤ 2 ^ 32) :
    low.x86_64.chacha20.cipher_vg v key counter_nonce buffer ⦃ r =>
      r.length = buffer.length ∧
      bvs r.val = chacha20.encrypt (wordBytes key.val) counter_nonce.val[0]!.bv
        (wordBytes (counter_nonce.val.drop 1)) (bvs buffer.val) ⦄ := by
  unfold low.x86_64.chacha20.cipher_vg
  cases v <;> simp only [VgState.uninit, bind_ok]
  all_goals
    step as ⟨st, hst⟩
    have hm := vg.bytesAt_mem_state
    obtain ⟨-, hr⟩ := hst _ 0 (hm st)
    have hn := vg.leftAt_init _ _ key counter_nonce hr buffer.length hl
    have he := vg.keystream_encrypt key counter_nonce (bvs buffer.val) (by rw [bvs_length]; exact hl)
    rw [bvs_length] at he
    have hbuf : buffer.length < 2 ^ 63 := by omega
    step as ⟨r, _, happ⟩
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
    low.x86_64.chacha20.words_loop iter bytes ws ⦃ r => r.val.map (·.bv) = F ⦄ := by
  unfold low.x86_64.chacha20.words_loop
  apply loop.spec_decr_nat (fun x => W.val - x.1.start.val)
    (fun x => x.1.start.val ≤ W.val ∧ x.1.end.val = W.val ∧
      (List.range' x.1.start.val (W.val - x.1.start.val)).foldl
        (fun l i => l.set i (chacha20.words (bvs bytes.val))[i]!) (x.2.val.map (·.bv)) = F)
  · rintro ⟨it, ws⟩ ⟨hs, he, hF⟩
    simp only at hs he hF ⊢
    unfold low.x86_64.chacha20.words_loop.body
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
      rw [words_getElem! _ _ (by simp; agrind)]
      simp only [i2_post, i4_post, i6_post, i8_post, i7_post, i5_post, i3_post, i1_post, bv_getElem]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      have hW : it.start.val = W.val := by agrind
      simpa [hW] using hF
  · exact ⟨hs, he, hF⟩

@[step]
theorem words_spec {B : Usize} (W : Usize) (bytes : Std.Array U8 B) (hB : B.val = 4 * W.val) :
    low.x86_64.chacha20.words W bytes ⦃ r => r.val.map (·.bv) = chacha20.words (bvs bytes.val) ⦄ := by
  unfold low.x86_64.chacha20.words
  have hb : (bvs bytes.val).length = 4 * W.val := by simp [bvs, hB]
  have hw : (chacha20.words (bvs bytes.val)).length = W.val := by simp [chacha20.words, hb]
  step*
  apply words_loop_spec bytes _ _ _ hB (by simp) (by simp)
  rw [vg.foldl_set_range' _ _ _ _ (by simp)]
  apply List.ext_getElem (by simp [hw])
  intro i h1 h2
  simp [List.getElem_range', List.getElem?_eq_getElem h2]

/-- `ChaCha20::new` holds the key and the counter and nonce as words, picks a
VG routine where either VG feature check returns a token (AVX2 with the BMI2
they require), and keeps the SSSE3 check's result. -/
@[step]
theorem new_spec (key : Std.Array U8 32#usize) (counter_nonce : Std.Array U8 16#usize)
    (a : Option low.x86_64.cpu.HaveAvx512Vl) (b : Option low.x86_64.cpu.HaveAvx2)
    (s : Option low.x86_64.cpu.HaveSsse3) (ha : low.x86_64.cpu.HaveAvx512Vl.check = ok a)
    (hb : low.x86_64.cpu.HaveAvx2.check = ok b) (hs : low.x86_64.cpu.HaveSsse3.check = ok s) :
    low.x86_64.chacha20.ChaCha20.new key counter_nonce ⦃ c =>
      wordBytes c.key.val = bvs key.val ∧ wordBytes c.counter_nonce.val = bvs counter_nonce.val ∧
      (c.vg.isSome ↔ (a.isSome ∨ b.isSome)) ∧ c.ssse3 = s ⦄ := by
  unfold low.x86_64.chacha20.ChaCha20.new
  simp only [ha, hb, hs, bind_ok]
  step with words_spec 8#usize key (by simp) as ⟨k, hk⟩
  step with words_spec 4#usize counter_nonce (by simp) as ⟨cn, hcn⟩
  have e1 := vg.wordBytes_of_words _ _ 8 (by simp [bvs]) hk
  have e2 := vg.wordBytes_of_words _ _ 4 (by simp [bvs]) hcn
  rcases a with _ | a <;> rcases b with _ | b <;> simp [e1, e2]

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
  all_goals simp only [h1, UScalar.cast_val_eq, UScalar.ofNatCore_val_eq] at *
  all_goals simp only [hm] at *
  all_goals have h4 : i4.val = 2 ^ 32 := by rw [i4_post]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
  all_goals split_ifs <;> first | rfl | (exfalso; scalar_tac)

end rind.x86_64
