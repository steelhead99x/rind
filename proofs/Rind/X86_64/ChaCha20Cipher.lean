module
public import Rind.X86_64.ChaCha20Avx2
public import Rind.X86_64.ChaCha20Generic
public import Rind.X86_64.LinuxBuild
import Rind.X86_64.Generated.S2nBignum
import Rind.X86_64.HolBindings
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# `cipher::ChaCha20` on x86_64, at every length

`ChaCha20::cipher` picks one of four routines by the CPU and the buffer's
length: where `new` picked a VG routine (the CPU-feature checks found AVX2 or
AVX-512 VL), pyca/verified-garbage's (VG's) from 256 bytes, with rind's
two-block kernel over a remainder of 65 to 255 bytes after the last whole
512-byte group, and the kernel alone from 65 bytes; where it picked none but
found SSSE3, aws-lc's `ChaCha20_ctr32_ssse3_4x` from 129 bytes; and HACL*'s
rounds, in rind's loop, otherwise. `Rind.X86_64.VgChaCha20` proves VG's path
over axioms restating VG's theorems, `Rind.X86_64.ChaCha20Avx2` the kernel,
`Rind.X86_64.ChaCha20Generic` HACL*'s loop, and this file `cipher` and the
API's `apply_keystream`, at every length.

For aws-lc's SSSE3 routine, rind proves the routine itself: its HOL Light
proof `CHACHA20_CTR32_SSSE3_4X_SUBROUTINE_CORRECT`, in
`proofs/hol-light/x86_64/chacha20_ctr32_ssse3_4x.ml` at rind's commit, that
rind's naked function, as rind's Linux build emits it, computes s2n-bignum's
`chacha20_encrypt` in place on a nonempty buffer, gives the generated
axiom from which `chacha20_ctr32_ssse3_4x_spec` follows. `admin/prove` checks the HOL Light proof against the object code
rind's release build emits, its instructions, relocations, and the table they
read, on s2n-bignum's x86 model with the instructions rind adds to it, which
`admin/prove cosim` checks against the CPU, but for the `rep ret` (`F3 C3`) the
routine returns with, which the proof steps as `RET` and cosimulation omits
because the return leaves its harness. The safety contract itself
asks only for a nonempty buffer; the theorem's other hypotheses hold of every
call under the generator's platform assumptions. In particular, the buffer is a live
`&mut [u8]` allocation, so it overlaps neither the code, the table, nor the
336 bytes from the 328 below the stack pointer, where the routine keeps its
frame, through the return address (the call's own frame, which the buffer
predates), and it ends at or below 2^64, as x86_64's user addresses do; the
ABI aligns the stack pointer to 16 bytes before the call; and the linker
places the table, which its type aligns to 16 bytes, within the reach of the
five instructions that address it. The 32-bit block counter wraps, in the
routine and in the spec alike. The generator checks the key, counter, nonce,
and buffer arguments against the wrapper.

The proof is of the `x86_64-unknown-linux-gnu` build's object only. Apple's build assembles its own
copy, `ChaCha20_ctr32_ssse3_4x.apple.s`, which lacks the entry's `.align 32`,
so its branches can land at other offsets, and whose two tables are separate
statics, not one section, so nothing here covers an x86_64 Mac's SSSE3 routine. The axiom and
`RunsCipher` take `LinuxBuild`, that rind's build assembled the Linux object,
as a hypothesis, which no axiom states; `cipher_all_spec` and `RunsCipher` take
it only where `new` picks no VG routine and finds SSSE3, so a CPU that runs
VG's routines keeps its proof on any OS.
-/

namespace rind.x86_64

open low.x86_64.chacha20 (VgState)

/-! ## The dispatch, `ChaCha20::cipher` -/

/-- `CHACHA20_CTR32_SSSE3_4X_SUBROUTINE_CORRECT`: aws-lc's
`ChaCha20_ctr32_ssse3_4x`, as `cipher_ssse3_4x` calls it, XORs RFC 8439's
keystream into a nonempty buffer in place, the block counter wrapping, in
rind's Linux build: the proof is of that object only. -/
@[step]
theorem chacha20_ctr32_ssse3_4x_spec (t : low.x86_64.cpu.HaveSsse3) (key : Std.Array U32 8#usize)
    (counter_nonce : Std.Array U32 4#usize) (buffer : Slice U8) (hlinux : LinuxBuild)
    (hn : 0 < buffer.length) :
    low.x86_64.chacha20.cipher_ssse3_4x t key counter_nonce buffer ⦃ r =>
      bvs r.val = chacha20.encrypt (wordBytes key.val) counter_nonce.val[0]!.bv
        (wordBytes (counter_nonce.val.drop 1)) (bvs buffer.val) ⦄ := by
  exact WP.spec_mono (chacha20_ctr32_ssse3_4x_generated t key counter_nonce buffer hlinux hn
    (length_lt_word buffer)) fun _ h => h.2

/-- `cipher` XORs RFC 8439's keystream into the buffer, for as many blocks as
remain before the block counter wraps, on whichever routine it picks: VG's
and the kernel where `new` picked a VG routine, aws-lc's SSSE3 routine where
it did not and found SSSE3 (which takes `LinuxBuild`: the proof is of the
Linux object), and HACL*'s rounds otherwise. -/
theorem cipher_all_spec (hu : ∃ s, VgState.uninit = ok s)
    (c : low.x86_64.chacha20.ChaCha20) (hlinux : c.vg = none → c.ssse3.isSome → LinuxBuild)
    (buffer : Slice U8)
    (hl : c.counter_nonce.val[0]!.val + (buffer.length + 63) / 64 ≤ 2 ^ 32) :
    low.x86_64.chacha20.ChaCha20.cipher c buffer ⦃ _ r =>
      bvs r.val = chacha20.encrypt (wordBytes c.key.val) c.counter_nonce.val[0]!.bv
        (wordBytes (c.counter_nonce.val.drop 1)) (bvs buffer.val) ⦄ := by
  by_cases hv : c.vg.isSome ∧ 256 ≤ buffer.length
  · exact cipher_spec hu avx2.kernel c hv.1 buffer hv.2 hl
  unfold low.x86_64.chacha20.ChaCha20.cipher
  refine WP.spec_bind (Pₘ := fun b1 : Slice U8 => bvs b1.val = chacha20.encrypt (wordBytes c.key.val)
    c.counter_nonce.val[0]!.bv (wordBytes (c.counter_nonce.val.drop 1)) (bvs buffer.val)) ?_ ?_
  rotate_left
  · intro b1 hb1
    simp only [core.num.Usize.div_ceil, lift, show ¬ (64#usize : Usize).val = 0 by decide, ↓reduceDIte,
      bind_ok]
    step*
  rcases hvg : c.vg with _ | v
  · rcases hss : c.ssse3 with _ | t
    · exact generic.cipher_spec _ _ _
    · simp only
      split
      · exact chacha20_ctr32_ssse3_4x_spec t _ _ _ (hlinux hvg (by simp [hss])) (by scalar_tac)
      · exact generic.cipher_spec _ _ _
  · simp only
    have h256 : ¬ 256 ≤ buffer.length := fun h => hv ⟨by simp [hvg], h⟩
    split
    · exfalso; scalar_tac
    split
    · exact avx2.kernel _ _ _ hl
    · exact generic.cipher_spec _ _ _

/-- Below the 65-byte kernel threshold, every arm runs HACL*'s rounds.
The block counter is the wrapping add `cipher_all_spec` drops. The 32-byte
Poly1305 key advances counter 0 to 1. -/
theorem cipher_short_spec (c : low.x86_64.chacha20.ChaCha20) (buffer : Slice U8)
    (hshort : buffer.length < 65) :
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
    have hi : i = c.counter_nonce.val[0]! := by
      rw [i_post]; exact (getElem!_pos _ _ _).symm
    have hdiv : ((b1.len.val + 64 - 1) / 64) = (buffer.length + 63) / 64 := by
      have hlenv : b1.len.val = b1.length := by simp [Slice.length]
      omega
    rw [counter_nonce_post, hi]
    apply congrArg (fun x => c.counter_nonce.set 0#usize x)
    simp only [hdiv, core.num.U32.wrapping_add, UScalar.wrapping_add, UScalar.cast_bv_eq]
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val, BitVec.toNat_add, BitVec.toNat_setWidth, UScalar.ofNatCore,
      BitVec.toNat_ofFin, BitVec.toNat_ofNat, UScalarTy.U32_numBits_eq]
  rcases hvg : c.vg with _ | v
  · rcases hss : c.ssse3 with _ | t
    · exact generic.cipher_spec _ _ _
    · simp only
      split
      · exfalso; scalar_tac
      · exact generic.cipher_spec _ _ _
  · simp only
    split
    · exfalso; scalar_tac
    split
    · exfalso; scalar_tac
    · exact generic.cipher_spec _ _ _

/-! ## The API, `mid::chacha20` -/

/-- rind runs ChaCha20 on this CPU: the entry guard admits the call, a VG state
can be made, the CPU-feature checks return, whatever they find, and, where
`new` picks no VG routine and finds SSSE3, so that `cipher` can run aws-lc's
SSSE3 routine, the build assembled the Linux object (`LinuxBuild`). A CPU where
either VG feature check returns a token (AVX2 with BMI2, which they require)
needs no such premise. None reads an input. -/
def RunsCipher : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ (∃ s, VgState.uninit = ok s) ∧
  ∃ a b s, low.x86_64.cpu.HaveAvx512Vl.check = ok a ∧ low.x86_64.cpu.HaveAvx2.check = ok b ∧
    low.x86_64.cpu.HaveSsse3.check = ok s ∧ (¬ (a.isSome ∨ b.isSome) → s.isSome → LinuxBuild)

/-- ChaCha20: RFC 8439's encryption of the buffer under the key, the block
counter, and the nonce, if the counter covers it before it wraps; otherwise
`WrongLength`, with the buffer unchanged. -/
theorem apply_keystream_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hu : ∃ s, VgState.uninit = ok s)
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
      have hcn0 : cc.counter_nonce.val[0]!.bv = counter.bv := by
        rw [← wordLE_wordBytes _ (by simp), hB]
        conv_rhs => rw [← vg.wordLE_toLEBytes counter.bv]
        simp only [VG.Spec.ChaCha20.wordLE, List.getD_eq_getElem?_getD, Nat.mul_zero, Nat.zero_add]
        rw [List.getElem?_append_left (by simp [BitVec.toLEBytes_length]),
          List.getElem?_append_left (by simp [BitVec.toLEBytes_length]),
          List.getElem?_append_left (by simp [BitVec.toLEBytes_length]),
          List.getElem?_append_left (by simp [BitVec.toLEBytes_length])]
      have hcnd : wordBytes (cc.counter_nonce.val.drop 1) = bvs nonce.val := by
        rw [← wordBytes_drop_one, hB, List.drop_left' hT]
      have hcv : cc.counter_nonce.val[0]!.val = counter.val := by
        have := congrArg BitVec.toNat hcn0
        simpa only [UScalar.bv_toNat] using this
      have hsc : cc.ssse3.isSome → vs.isSome := by
        intro h
        first
          | exact h
          | (rw [← ‹cc.ssse3 = vs›]; exact h)
          | (rw [‹vs = cc.ssse3›]; exact h)
          | simp_all
      have hvg : cc.vg = none → ¬ (va.isSome ∨ vb.isSome) := by
        intro hv h
        have := cc_post2.mpr h
        simp [hv] at this
      step with cipher_all_spec hu cc (fun hv hs' => hlinux (hvg hv) (hsc hs')) inout
        (by rw [hcv]; exact hc) as ⟨c', inout1, h1⟩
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
theorem chacha20_apply_keystream (h : RunsCipher) (k : mid.chacha20.ChaCha20)
    (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8) :
    k.apply_keystream nonce counter inout ⦃ r inout' =>
      if counter.val + (inout.length + 63) / 64 ≤ 2 ^ 32 then
        r = .Ok () ∧
          bvs inout'.val = chacha20.encrypt (bvs k.key.val) counter.bv (bvs nonce.val) (bvs inout.val)
      else r = .Err .WrongLength ∧ inout' = inout ⦄ :=
  let ⟨he, hu, a, b, s, ha, hb, hs, hlinux⟩ := h
  apply_keystream_spec he hu a b s ha hb hs hlinux k nonce counter inout

end rind.x86_64
