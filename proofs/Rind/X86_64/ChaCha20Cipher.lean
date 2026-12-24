module
public import Rind.X86_64.VgChaCha20
public import Rind.X86_64.ChaCha20Generic
public import Rind.X86_64.LinuxBuild
import Rind.X86_64.Generated.ChaCha20Ssse3
import Rind.X86_64.HolBindings
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# `cipher::ChaCha20` on x86_64, at every length

`ChaCha20::cipher` picks a routine by the CPU and the buffer's
length: where `new` picked a VG routine (the CPU-feature checks found AVX2 or
AVX-512 VL), pyca/verified-garbage's (VG's) path handles buffers from 65 bytes;
where it picked none but found SSSE3, aws-lc's `ChaCha20_ctr32_ssse3_4x` from
129 bytes; and HACL*'s rounds, in rind's loop, otherwise.
`Rind.X86_64.VgChaCha20` proves VG's path
from VG's checked executions (`StreamRuns`) through the shared ABI rule, `Rind.X86_64.ChaCha20Generic` HACL*'s loop, and this file `cipher` and the
API's `apply_keystream`, at every length.

`ChaCha20Ssse3Proof.lean` proves the Linux routine computes RFC 8439
encryption in place for every nonempty length, including counter wrap.
It also proves the System V frame and equal branch and address traces.
`admin/prove` matches the instructions, relocations and aligned table
prefixes to the release object. The generated binding follows the wrapper's
two uses of the same buffer pointer, its byte length, key and counter/nonce.
The mutable slice is disjoint from the statics and the call's frame, which
extends from 328 bytes below RSP through the eight-byte return address.
The routine writes only the first 320 bytes of scratch before releasing all
328. The ABI aligns RSP plus eight to 16 bytes at entry.

The proof is of the `x86_64-unknown-linux-gnu` build's object only. Apple's build assembles its own
copy, `ChaCha20_ctr32_ssse3_4x.apple.s`, which lacks the entry's `.align 32`,
so its branches can land at other offsets. The generated theorem and
`RunsCipher` take `LinuxBuild`, that rind's build assembled the Linux object,
as a hypothesis, which no axiom states; `cipher_all_spec` and `RunsCipher` take
it only where `new` picks no VG routine and finds SSSE3, so a CPU that runs
VG's routines keeps its proof on any OS.
-/

namespace rind.x86_64
open rind.x86_64.chacha20

/-! ## The dispatch, `ChaCha20::cipher` -/

/-- aws-lc's
`ChaCha20_ctr32_ssse3_4x`, as `cipher_ssse3_4x` calls it, XORs RFC 8439's
keystream into a nonempty buffer in place, the block counter wrapping, in
rind's Linux build: the proof is of that object only. -/
@[step]
theorem chacha20_ctr32_ssse3_4x_spec (t : low.x86_64.cpu.HaveSsse3) (key : Std.Array U32 8#usize)
    (counter_nonce : Std.Array U32 4#usize) (buffer : Slice U8) (hlinux : LinuxBuild)
    (hn : 0 < buffer.length) (hobj : buffer.length < 2 ^ 63) :
    low.x86_64.chacha20.cipher_ssse3_4x t key counter_nonce buffer ⦃ r =>
      bvs r.val = chacha20.encrypt (wordBytes key.val) counter_nonce.val[0]!.bv
        (wordBytes (counter_nonce.val.drop 1)) (bvs buffer.val) ⦄ := by
  exact WP.spec_mono (chacha20_ctr32_ssse3_4x_generated t key counter_nonce buffer hlinux hobj hn
    (length_lt_word buffer)) fun _ h => h.2

/-- `cipher` runs VG's routine where `new` picked one, aws-lc's SSSE3 routine
where it did not and found SSSE3, and HACL*'s rounds otherwise or below their
lengths. If the first two encrypt, so does it, and it moves the block counter,
wrapping, past every block. -/
theorem cipher_spec_of (c : low.x86_64.chacha20.ChaCha20) (buffer : Slice U8)
    (hvg : ∀ v, 65 ≤ buffer.length → low.x86_64.chacha20.cipher_vg v c.key c.counter_nonce buffer ⦃ r =>
      bvs r.val = chacha20.encrypt (wordBytes c.key.val) c.counter_nonce.val[0]!.bv
        (wordBytes (c.counter_nonce.val.drop 1)) (bvs buffer.val) ⦄)
    (hssse3 : ∀ t, c.vg = none → c.ssse3 = some t → 129 ≤ buffer.length →
      low.x86_64.chacha20.cipher_ssse3_4x t c.key c.counter_nonce buffer ⦃ r =>
        bvs r.val = chacha20.encrypt (wordBytes c.key.val) c.counter_nonce.val[0]!.bv
        (wordBytes (c.counter_nonce.val.drop 1)) (bvs buffer.val) ⦄) :
    low.x86_64.chacha20.ChaCha20.cipher c buffer ⦃ c' r =>
      bvs r.val = chacha20.encrypt (wordBytes c.key.val) c.counter_nonce.val[0]!.bv
        (wordBytes (c.counter_nonce.val.drop 1)) (bvs buffer.val) ∧
      c'.key = c.key ∧ c'.vg = c.vg ∧ c'.ssse3 = c.ssse3 ∧
      c'.counter_nonce = c.counter_nonce.set 0#usize
        ⟨c.counter_nonce.val[0]!.bv + BitVec.ofNat 32 ((buffer.length + 63) / 64)⟩ ⦄ := by
  unfold low.x86_64.chacha20.ChaCha20.cipher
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
  rcases hv : c.vg with _ | v
  · rcases hs : c.ssse3 with _ | t
    · exact generic.cipher_spec _ _ _
    · simp only
      split
      · exact hssse3 t hv hs (by scalar_tac)
      · exact generic.cipher_spec _ _ _
  · simp only
    split
    · exact hvg v (by scalar_tac)
    · exact generic.cipher_spec _ _ _

/-- `cipher` XORs RFC 8439's keystream into the buffer, for as many blocks as
remain before the block counter wraps, on whichever routine it picks, and moves
the counter past them. The SSSE3 routine takes `LinuxBuild`: the proof is of the
Linux object. -/
theorem cipher_all_spec (runs : StreamRuns)
    (c : low.x86_64.chacha20.ChaCha20) (hlinux : c.vg = none → c.ssse3.isSome → LinuxBuild)
    (buffer : Slice U8)
    (hl : c.counter_nonce.val[0]!.val + (buffer.length + 63) / 64 ≤ 2 ^ 32) :
    low.x86_64.chacha20.ChaCha20.cipher c buffer ⦃ c' r =>
      bvs r.val = chacha20.encrypt (wordBytes c.key.val) c.counter_nonce.val[0]!.bv
        (wordBytes (c.counter_nonce.val.drop 1)) (bvs buffer.val) ∧
      c'.key = c.key ∧ c'.vg = c.vg ∧ c'.ssse3 = c.ssse3 ∧
      c'.counter_nonce = c.counter_nonce.set 0#usize
        ⟨c.counter_nonce.val[0]!.bv + BitVec.ofNat 32 ((buffer.length + 63) / 64)⟩ ⦄ :=
  cipher_spec_of c buffer
    (fun v _ => WP.spec_mono (cipher_vg_spec runs v c.key c.counter_nonce buffer hl) fun _ h => h.2)
    (fun t hv hs _ => chacha20_ctr32_ssse3_4x_spec t _ _ _ (hlinux hv (by simp [hs])) (by omega)
      (by omega))

/-- Below the 65-byte accelerated-path threshold, every arm runs HACL*'s rounds.
The 32-byte Poly1305 key advances counter 0 to 1. -/
theorem cipher_short_spec (c : low.x86_64.chacha20.ChaCha20) (buffer : Slice U8)
    (hshort : buffer.length < 65) :
    low.x86_64.chacha20.ChaCha20.cipher c buffer ⦃ c' r =>
      bvs r.val = chacha20.encrypt (wordBytes c.key.val) c.counter_nonce.val[0]!.bv
        (wordBytes (c.counter_nonce.val.drop 1)) (bvs buffer.val) ∧
      c'.key = c.key ∧ c'.vg = c.vg ∧ c'.ssse3 = c.ssse3 ∧
      c'.counter_nonce = c.counter_nonce.set 0#usize
        ⟨c.counter_nonce.val[0]!.bv + BitVec.ofNat 32 ((buffer.length + 63) / 64)⟩ ⦄ :=
  cipher_spec_of c buffer (fun _ _ => by omega) (fun _ _ _ _ => by omega)

/-! ## The API, `mid::chacha20` -/

/-- rind runs ChaCha20 on this CPU: the entry guard admits the call, the
CPU-feature checks return, whatever they find, and, where `new` picks no VG
routine and finds SSSE3, so that `cipher` can run aws-lc's SSSE3 routine, the
build assembled the Linux object (`LinuxBuild`). A CPU where either VG feature
check returns a token (AVX2 with BMI2, which they require) needs no such
premise. None reads an input. -/
def RunsCipher : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧
  ∃ a b s, low.x86_64.cpu.HaveAvx512Vl.check = ok a ∧ low.x86_64.cpu.HaveAvx2.check = ok b ∧
    low.x86_64.cpu.HaveSsse3.check = ok s ∧ (¬ (a.isSome ∨ b.isSome) → s.isSome → LinuxBuild)

/-- The entry guard admits a call, and the CPU-feature checks that pick
ChaCha20's routine return, whatever they find: `RunsCipher` on any build. -/
def CipherChecks : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ (∃ a, low.x86_64.cpu.HaveAvx512Vl.check = ok a) ∧
  (∃ b, low.x86_64.cpu.HaveAvx2.check = ok b) ∧ ∃ s, low.x86_64.cpu.HaveSsse3.check = ok s

/-- On Linux, whichever routine runs. -/
theorem RunsCipher.linux : CipherChecks → LinuxBuild → RunsCipher
  | ⟨he, ⟨a, ha⟩, ⟨b, hb⟩, s, hs⟩, hl => ⟨he, a, b, s, ha, hb, hs, fun _ _ => hl⟩

/-- On any build where the CPU has AVX2, which picks a VG routine. -/
theorem RunsCipher.avx2 : CipherChecks → (∃ t, low.x86_64.cpu.HaveAvx2.check = ok (some t)) → RunsCipher
  | ⟨he, ⟨a, ha⟩, _, s, hs⟩, ⟨t, ht⟩ => ⟨he, a, some t, s, ha, ht, hs, by simp⟩

/-- On any build where the CPU lacks SSSE3. -/
theorem RunsCipher.no_ssse3 : CipherChecks → low.x86_64.cpu.HaveSsse3.check = ok none → RunsCipher
  | ⟨he, ⟨a, ha⟩, ⟨b, hb⟩, _⟩, hs => ⟨he, a, b, none, ha, hb, hs, by simp⟩

/-- ChaCha20: RFC 8439's encryption of the buffer under the key, the block
counter, and the nonce, if the counter covers it before it wraps; otherwise
`WrongLength`, with the buffer unchanged. -/
theorem apply_keystream_spec (runs : StreamRuns) (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (va : Option low.x86_64.cpu.HaveAvx512Vl) (vb : Option low.x86_64.cpu.HaveAvx2)
    (vs : Option low.x86_64.cpu.HaveSsse3) (ha : low.x86_64.cpu.HaveAvx512Vl.check = ok va)
    (hb : low.x86_64.cpu.HaveAvx2.check = ok vb) (hs : low.x86_64.cpu.HaveSsse3.check = ok vs)
    (hlinux : ¬ (va.isSome ∨ vb.isSome) → vs.isSome → LinuxBuild) (k : mid.chacha20.ChaCha20)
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
      have hsc : cc.ssse3.isSome → vs.isSome := by
        rw [‹cc.ssse3 = vs›]
        exact id
      have hvg : cc.vg = none → ¬ (va.isSome ∨ vb.isSome) := by
        intro hv h
        have := cc_post2.mpr h
        simp [hv] at this
      step with cipher_all_spec runs cc (fun hv hs' => hlinux (hvg hv) (hsc hs')) inout
        (by rw [hcv]; exact hc) as ⟨c', inout1, h1, _⟩
      step*
    · subst r_post
      simp_all
  · rw [Slice.len_val] at r_post
    split_ifs at r_post ⊢ <;> subst r_post <;> simp_all

/-- ChaCha20 on any x86_64 CPU: RFC 8439's encryption of the buffer under the
key, the block counter, and the nonce, if the counter covers it before it
wraps; otherwise `WrongLength`, with the buffer unchanged. Where `new` picks no
VG routine and finds SSSE3, this holds of rind's `x86_64-unknown-linux-gnu`
build (`LinuxBuild`); an x86_64 Mac's SSSE3 routine is Apple's copy, which no
proof covers. -/
theorem chacha20_apply_keystream_of_runs (runs : StreamRuns) (h : RunsCipher) (k : mid.chacha20.ChaCha20)
    (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8) :
    k.apply_keystream nonce counter inout ⦃ r inout' =>
      if counter.val + (inout.length + 63) / 64 ≤ 2 ^ 32 then
        r = .Ok () ∧
          bvs inout'.val = chacha20.encrypt (bvs k.key.val) counter.bv (bvs nonce.val) (bvs inout.val)
      else r = .Err .WrongLength ∧ inout' = inout ⦄ :=
  let ⟨he, a, b, s, ha, hb, hs, hlinux⟩ := h
  apply_keystream_spec runs he a b s ha hb hs hlinux k nonce counter inout

end rind.x86_64
