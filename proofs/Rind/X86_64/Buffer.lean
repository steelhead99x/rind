module
public import Rind.X86_64.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# The signature modules' `Buffer`

Signatures, plaintexts, and encodings are written to a stack array and copied
into a `Buffer`, whose translated `from_slice` and `as_ref` return what they
were given.
-/

namespace rind.x86_64

/-- `Buffer`'s `AsRef<[u8]>` returns the first `len` bytes. -/
@[step]
theorem buffer_as_ref_spec {M : Usize} (w : high.signature.Buffer M) (h : w.len.val ≤ M.val) :
    high.signature.Buffer.Insts.CoreConvertAsRefSliceU8.as_ref w ⦃ s =>
      s.val = w.bytes.val.take w.len.val ⦄ := by
  unfold high.signature.Buffer.Insts.CoreConvertAsRefSliceU8.as_ref
  step*
  simp [s_post, List.slice, Array.val_to_slice]

/-- `Buffer::from_slice` holds the bytes it copies. -/
theorem buffer_from_slice_spec {N : Usize} (b : Slice U8) (hb : b.length ≤ N.val) :
    high.signature.Buffer.from_slice N b ⦃ w =>
      high.signature.Buffer.Insts.CoreConvertAsRefSliceU8.as_ref w ⦃ s => s.val = b.val ⦄ ⦄ := by
  unfold high.signature.Buffer.from_slice high.signature.Buffer.new
  simp only [bind_ok]
  apply WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat N 0#u8)
    { «end» := b.len } (by simpa [Slice.length] using hb))
  rintro ⟨s, back⟩ ⟨_, hs, hback⟩
  apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s b
    (by simp [Slice.length] at hs ⊢; omega))
  rintro _ rfl
  simp only [WP.spec_ok]
  apply WP.spec_mono (buffer_as_ref_spec _ (by simpa using hb))
  intro out hout
  simp only [Slice.length] at hb
  rw [hout, hback]
  simp [List.setSlice!, hb]

end rind.x86_64
