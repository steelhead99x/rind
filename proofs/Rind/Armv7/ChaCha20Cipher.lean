module
public import Rind.Armv7.Funs
public import Rind.VgChaCha20Glue
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# armv7's ChaCha20 routines and their dispatch

`low::arm::chacha_armv4::chacha20_ctr32` runs aws-lc's `ChaCha20_ctr32_neon`
from 192 bytes on a CPU with NEON and `ChaCha20_ctr32_nohw` otherwise.
`CHACHA20_CTR32_NOHW_SUBROUTINE_CORRECT` and
`CHACHA20_CTR32_NEON_SUBROUTINE_CORRECT` in
`proofs/hol-light/armv7/chacha_armv4.ml` prove that each computes
s2n-bignum's RFC 8439 encryption in place, which `nohw_spec` and `neon_spec`
restate about the wrappers around them; `admin/prove hol-light armv7` checks
the theorems against the bytes in rind's release build.

For each routine HOL Light also proves, in
`CHACHA20_CTR32_NOHW_SUBROUTINE_SAFE` and
`CHACHA20_CTR32_NEON_SUBROUTINE_SAFE`, that the buffer's address and length,
the key and counter-and-nonce pointers, the stack pointer, and the code and
return addresses determine its branch and memory-access trace from entry to
return, the NEON routine's handoff of its last bytes to the integer loop
included.
-/

namespace rind.armv7
namespace chacha

abbrev State := Std.Array U32 16#usize

/-- The key bytes that the state's words 4 to 11 hold. -/
def key (st : Std.Array U32 16#usize) := vg.wordBytes ((st.val.drop 4).take 8)

/-- The nonce bytes that the state's words 13 to 15 hold. -/
def nonce (st : Std.Array U32 16#usize) := vg.wordBytes (st.val.drop 13)

/-- The RFC 8439 encryption selected by the state words that both assembly routines read. -/
def encrypt (st : State) (buf : Slice U8) :=
  chacha20.encrypt (key st) st.val[12]!.bv (nonce st) (bvs buf.val)

/-- `CHACHA20_CTR32_NOHW_SUBROUTINE_CORRECT`, about the in-place call in
`cipher_nohw`. The fixed array provides the aligned key and counter/nonce
words. The live borrows and the callee's own 176-byte frame are disjoint,
the writable buffer is disjoint from code, and the AAPCS call provides the
aligned stack and interworking return address. The HOL theorem and the byte
check cover the constants as well as the instructions. -/
axiom nohw_spec (st : State) (buf : Slice U8) (hn : 0 < buf.length) (hl : buf.length < 2^32) :
    low.arm.chacha_armv4.cipher_nohw st buf ⦃ r =>
      bvs r.val = s2n.chacha20Encrypt (key st) st.val[12]!.bv (nonce st) (bvs buf.val) ⦄

/-- The integer routine computes the RFC 8439 specification in `Rind.Spec`. -/
theorem cipher_nohw_spec (st : State) (buf : Slice U8) (hn : 0 < buf.length) (hl : buf.length < 2^32) :
    low.arm.chacha_armv4.cipher_nohw st buf ⦃ r => bvs r.val = encrypt st buf ⦄ := by
  have hk : (key st).length = 32 := by simp [key, vg.length_wordBytes]
  have hv : (nonce st).length = 12 := by simp [nonce, vg.length_wordBytes]
  simpa only [encrypt, s2n.chacha20Encrypt_eq _ _ _ _ hk hv] using nohw_spec st buf hn hl

/-- `CHACHA20_CTR32_NEON_SUBROUTINE_CORRECT`, about the in-place call in
`cipher_neon` from 192 bytes, under the same preconditions as `nohw_spec` with
the routine's 256-byte frame. The token is the evidence that the CPU runs the
NEON instructions the HOL Light model executes. -/
axiom neon_spec (token : low.arm.cpu.HaveNeon) (st : State) (buf : Slice U8) (hn : 192 ≤ buf.length)
    (hl : buf.length < 2^32) :
    low.arm.chacha_armv4.cipher_neon token st buf ⦃ r =>
      bvs r.val = s2n.chacha20Encrypt (key st) st.val[12]!.bv (nonce st) (bvs buf.val) ⦄

/-- The NEON routine computes the RFC 8439 specification in `Rind.Spec`. -/
theorem cipher_neon_spec (token : low.arm.cpu.HaveNeon) (st : State) (buf : Slice U8) (hn : 192 ≤ buf.length)
    (hl : buf.length < 2^32) :
    low.arm.chacha_armv4.cipher_neon token st buf ⦃ r => bvs r.val = encrypt st buf ⦄ := by
  have hk : (key st).length = 32 := by simp [key, vg.length_wordBytes]
  have hv : (nonce st).length = 12 := by simp [nonce, vg.length_wordBytes]
  simpa only [encrypt, s2n.chacha20Encrypt_eq _ _ _ _ hk hv] using neon_spec token st buf hn hl

/-- Empty input skips both leaves; NEON runs from 192 bytes, and the integer
routine otherwise. -/
theorem ctr32_spec (st : State) (buf : Slice U8) (feature : Option low.arm.cpu.HaveNeon)
    (hl : buf.length < 2^32) :
    low.arm.chacha_armv4.chacha20_ctr32 st buf feature ⦃ r => bvs r.val = encrypt st buf ⦄ := by
  unfold low.arm.chacha_armv4.chacha20_ctr32
  by_cases hz : buf.len = 0#usize
  · have hb : buf.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
    simp [hz, encrypt, hb, bvs, chacha20.encrypt]
  · have hn : 0 < buf.length := by scalar_tac
    simp only [hz, ↓reduceIte]
    cases feature with
    | none => exact cipher_nohw_spec st buf hn hl
    | some t =>
      simp only
      split
      · have hlen : 192 ≤ buf.length := by
          simp only [low.arm.chacha_armv4.NEON_MIN_LEN] at *
          scalar_tac
        exact cipher_neon_spec t st buf hlen hl
      · exact cipher_nohw_spec st buf hn hl

/-- `cipher` preserves the key, nonce, and feature token and advances the
counter modulo 2^32 by the number of blocks touched by the call. -/
theorem cipher_spec (st : low.arm.chacha20.ChaCha20) (buf : Slice U8) (hl : buf.length < 2 ^ 32) :
    st.cipher buf ⦃ r =>
      r.1.neon = st.neon ∧ r.2.length = buf.length ∧ bvs r.2.val = encrypt st.ctx buf ∧
      r.1.ctx.val.map (·.bv) = (st.ctx.val.map (·.bv)).set 12
        (st.ctx.val[12]!.bv + BitVec.ofNat 32 ((buf.length + 63) / 64)) ⦄ := by
  unfold low.arm.chacha20.ChaCha20.cipher
  step with ctr32_spec st.ctx buf st.neon hl as ⟨out, ho⟩
  have hk : (key st.ctx).length = 32 := by simp [key, vg.length_wordBytes]
  have hn : (nonce st.ctx).length = 12 := by simp [nonce, vg.length_wordBytes]
  have hlen : out.length = buf.length := by
    simpa [bvs, Slice.length, encrypt, vg.length_encrypt _ _ _ _ hk hn] using congrArg List.length ho
  step as ⟨counter, hc⟩
  have blocks : core.num.Usize.div_ceil out.len 64#usize ⦃ i =>
      i.val = (buf.length + 63) / 64 ⦄ := by
    simp [core.num.Usize.div_ceil, hlen]
  step with blocks as ⟨n, hblocks⟩
  step*
  simp_all [List.map_set, core.num.U32.wrapping_add_bv_eq, UScalar.cast_bv_eq]
  rw [← BitVec.ofNat_toNat, UScalar.bv_toNat, hblocks]

abbrev keyBuffer := (Array.repeat 32#usize 0#u8).to_slice

/-- The first call in the separate-pass AEAD produces the RFC 8439 one-time
key and leaves the cipher at counter one for the message. -/
theorem cipher_otk_spec (st : low.arm.chacha20.ChaCha20) (hc : st.ctx.val[12]!.bv = 0) :
    st.cipher keyBuffer ⦃ r =>
      r.1.neon = st.neon ∧
      r.1.ctx.val.map (·.bv) = (st.ctx.val.map (·.bv)).set 12 1 ∧
      bvs r.2.val = chacha20poly1305.otk (key st.ctx) (nonce st.ctx) ⦄ := by
  apply WP.spec_mono (cipher_spec st keyBuffer (by decide))
  rintro ⟨st', out⟩ ⟨hneon, -, hout, hstate⟩
  rw [hc] at hstate
  refine ⟨hneon, by simpa [keyBuffer] using hstate, ?_⟩
  have hk : (key st.ctx).length = 32 := by simp [key, vg.length_wordBytes]
  have hn : (nonce st.ctx).length = 12 := by simp [nonce, vg.length_wordBytes]
  rw [hout, encrypt, hc, chacha20poly1305.otk, vg.encrypt_one _ _ _ _ hk hn (by decide)]
  simp only [bvs, keyBuffer, Array.val_to_slice, Array.repeat_val, List.map_replicate]
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_zipWith, List.getElem_replicate, List.getElem_take]
  simp

end chacha
end rind.armv7
