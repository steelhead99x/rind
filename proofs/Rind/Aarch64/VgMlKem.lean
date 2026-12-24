module
public import Rind.Aarch64.Generated.VgMlKem
public import Rind.VgOutcome
@[expose] public section
open Aeneas Aeneas.Std Result VG.Spec.MlKem rind.aarch64.mlkem

/- The Rust dispatch, argument layout and return conversion at the FFI boundary.

```rust
struct Scratch(MaybeUninit<[u64; 4096]>);

    pub(crate) fn check_ek(self, ek: &[u8; 1184]) -> bool {
        // SAFETY: `ek` is valid for reads of its size, and a Rust object, so
        // it neither overlaps the stack nor wraps around the address space.
        unsafe { vg::vg_mlkem768_check_ek::vg_mlkem768_check_ek(ek) == 1 }
    }

    pub(crate) fn encaps(
        self,
        ek: &[u8; 1184],
        h: Option<&[u8; 32]>,
        m: &[u8; 32],
    ) -> Option<([u8; 32], [u8; 1088])> {
        use vg::*;
        let mut key = [0u8; 32];
        let mut ct = [0u8; 1088];
        let mut scratch = Scratch(MaybeUninit::uninit());
        let (k, c, s) = (&mut key, &mut ct, scratch.0.as_mut_ptr());
        // SAFETY: every pointer is to a distinct Rust object valid for its
        // size, so none overlaps another, the stack, or the end of the
        // address space. The caller checked `ek` and that `h` is its hash.
        // `self` proves the CPU has the SHA-3 instructions.
        let ok = unsafe {
            match h {
                None => vg_mlkem768_encaps_x2_sha3_keccak_sha3::vg_mlkem768_encaps_x2_sha3_keccak_sha3(ek, m, k, c, s),
                Some(h) => vg_mlkem768_encaps_h_x2_sha3_keccak_sha3::vg_mlkem768_encaps_h_x2_sha3_keccak_sha3(ek, h, m, k, c, s),
            }
        };
        (ok == 1).then_some((key, ct))
    }

```
-/

namespace rind.aarch64

@[step]
theorem vg_mlkem768_check_ek_spec (self : low.aarch64.mlkem768_vg.Encaps)
    (ek : Std.Array U8 1184#usize) :
    low.aarch64.mlkem768_vg.Encaps.check_ek self ek ⦃ b =>
      b = ekCheck mlKem768 (vgBytes ek) ⦄ := by
  apply WP.spec_mono (vg_mlkem768_check_ek_ffi self ek)
  rintro r ⟨e, mem, mem', v, he, hr, post⟩
  unfold vg_mlkem768_check_ek_post at post
  rw [he] at post
  rw [hr, post]
  unfold vgBytes
  cases ekCheck mlKem768 (ek.val.map (·.bv)) <;> rfl

@[step]
theorem vg_mlkem768_encaps_spec (self : low.aarch64.mlkem768_vg.Encaps)
    (ek : Std.Array U8 1184#usize) (h : Option (Std.Array U8 32#usize))
    (m : Std.Array U8 32#usize)
    (hh : ∀ h', h = some h' → vgBytes h' = H (vgBytes ek)) :
    low.aarch64.mlkem768_vg.Encaps.encaps self ek h m ⦃ r =>
      vgOutcome (fun iters => encapsInternal mlKem768 iters (vgBytes ek) (vgBytes m))
        (fun kc => (vgBytes kc.1, vgBytes kc.2)) r ⦄ := by
  cases h with
  | none =>
    apply WP.spec_mono (vg_mlkem768_encaps_ffi self ek m)
    rintro r ⟨e, b, k, ct, s, mem, mem', v, key, out, he, hb, hk, hc, hr, post⟩
    unfold vg_mlkem768_encaps_post at post
    rw [he, hb, hk, hc] at post
    rcases post.1 with ⟨hv, ok⟩ | ⟨hv, fail⟩ <;> rw [hr, hv]
    · exact ok
    · exact fail
  | some hash =>
    apply WP.spec_mono (vg_mlkem768_encaps_h_ffi self ek hash m (by
      intro e a b k ct s mem he ha
      unfold vg_mlkem768_encaps_h_pre
      rw [he, ha]
      exact hh hash rfl))
    rintro r ⟨e, a, b, k, ct, s, mem, mem', v, key, out, he, hb, hk, hc, hr, post⟩
    unfold vg_mlkem768_encaps_h_post at post
    rw [he, hb, hk, hc] at post
    rcases post.1 with ⟨hv, ok⟩ | ⟨hv, fail⟩ <;> rw [hr, hv]
    · exact ok
    · exact fail

end rind.aarch64
