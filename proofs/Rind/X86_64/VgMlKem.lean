module
public import Rind.X86_64.Generated.VgMlKem
public import Rind.X86_64.VgMlKemAudit
public import Rind.X86_64.Abi.VgMlKem
public import Rind.VgOutcome

-- quote: rind/src/low/x86_64/mlkem768_vg.rs|struct Scratch(
-- quote: rind/src/low/x86_64/mlkem768_vg.rs|    pub(crate) fn check_ek(
-- quote: rind/src/low/x86_64/mlkem768_vg.rs|    pub(crate) fn encaps(
-- quote: rind/src/low/x86_64/mlkem768_vg.rs|    fn width(
-- quote: rind/src/low/x86_64/mlkem768_vg.rs|fn encaps(
-- quote: rind/src/low/x86_64/mlkem768_vg.rs|    pub(crate) fn keygen(
-- quote: rind/src/low/x86_64/mlkem768_vg.rs|    pub(crate) fn decaps(
-- quote: rind/src/low/x86_64/mlkem768_vg.rs|    pub(crate) fn encaps_hashed(

@[expose] public section
open Aeneas Aeneas.Std Result VG.Spec.MlKem

/- The Rust dispatch, argument layout and return conversion at the FFI boundary.

```rust
struct Scratch([u64; 4096]);

    pub(crate) fn check_ek(self, ek: &[u8; 1184]) -> bool {
        // SAFETY: `ek` is valid for reads of its size, and a Rust object, so it
        // neither overlaps the stack nor wraps around the address space;
        // `self` proves the CPU has AVX and AVX2.
        let ok = unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_mlkem768_check_ek_avx2::vg_mlkem768_check_ek_avx2)(ek))
        };
        ok == 1
    }

    pub(crate) fn encaps(self, ek: &[u8; 1184], m: &[u8; 32]) -> Option<([u8; 32], [u8; 1088])> {
        encaps(self.width(), ek, m)
    }

    fn width(self) -> Width {
        match HaveAvx512ForVgMlKem::check() {
            Some(avx512) => Width::Avx512(avx512),
            None => Width::Avx2(self.0),
        }
    }

fn encaps(width: Width, ek: &[u8; 1184], m: &[u8; 32]) -> Option<([u8; 32], [u8; 1088])> {
    use vg::*;
    let mut key = [0u8; 32];
    let mut ct = [0u8; 1088];
    let mut scratch = MaybeUninit::<Scratch>::uninit();
    let (k, c, s) = (&mut key, &mut ct, scratch.as_mut_ptr().cast());
    // SAFETY: every pointer is to a distinct Rust object valid for its size,
    // so none overlaps another, the stack, or the end of the address space.
    // The caller checked `ek`. `width` proves the CPU has its variant's
    // features: AVX-512 F, BW, and VL with AVX2 for the AVX-512 one, and AVX
    // and AVX2 for the AVX2 one.
    let ok = unsafe {
        match width {
            Width::Avx2(_) => {
                asm_call!(unsafe extern "sysv64" (vg_mlkem768_encaps_avx2::vg_mlkem768_encaps_avx2)(ek, m, k, c, s))
            }
            Width::Avx512(_) => {
                asm_call!(unsafe extern "sysv64" (vg_mlkem768_encaps_avx512::vg_mlkem768_encaps_avx512)(ek, m, k, c, s))
            }
        }
    };
    (ok == 1).then_some((key, ct))
}

    pub(crate) fn keygen(self, seed: &[u8; 64]) -> Option<[u8; 2400]> {
        let mut ek = [0u8; 1184];
        let mut dk = [0u8; 2400];
        let mut scratch = MaybeUninit::<Scratch>::uninit();
        // SAFETY: every pointer is to a distinct Rust object valid for its
        // size, so none overlaps another, the stack, or the end of the
        // address space; `self` proves the CPU has the routine's features.
        let ok = unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_mlkem768_keygen_avx512::vg_mlkem768_keygen_avx512)(
                seed,
                &mut ek,
                &mut dk,
                scratch.as_mut_ptr().cast(),
            ))
        };
        (ok == 1).then_some(dk)
    }

    pub(crate) fn decaps(self, dk: &[u8; 2400], ct: &[u8; 1088]) -> Option<[u8; 32]> {
        let mut key = [0u8; 32];
        let mut scratch = MaybeUninit::<Scratch>::uninit();
        // SAFETY: as for `keygen`, and `keygen` wrote `dk`.
        let ok = unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_mlkem768_decaps_avx512::vg_mlkem768_decaps_avx512)(
                dk,
                ct,
                &mut key,
                scratch.as_mut_ptr().cast(),
            ))
        };
        (ok == 1).then_some(key)
    }

    pub(crate) fn encaps_hashed(
        self,
        ek: &[u8; 1184],
        h: &[u8; 32],
        m: &[u8; 32],
    ) -> Option<([u8; 32], [u8; 1088])> {
        let mut key = [0u8; 32];
        let mut ct = [0u8; 1088];
        let mut scratch = MaybeUninit::<Scratch>::uninit();
        // SAFETY: as for `keygen`, and the caller checked `ek` and that `h`
        // is its hash.
        let ok = unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_mlkem768_encaps_h_avx512::vg_mlkem768_encaps_h_avx512)(
                ek,
                h,
                m,
                &mut key,
                &mut ct,
                scratch.as_mut_ptr().cast(),
            ))
        };
        (ok == 1).then_some((key, ct))
    }

```
-/

namespace rind.x86_64
open sysv

@[step]
theorem vg_mlkem768_check_ek_spec (self : low.x86_64.mlkem768_vg.Encaps)
    (ek : Std.Array U8 1184#usize) :
    low.x86_64.mlkem768_vg.Encaps.check_ek self ek ⦃ b =>
      b = ekCheck mlKem768 (vgBytes ek) ⦄ := by
  apply WP.spec_mono (vg_mlkem768_check_ek_avx2_ffi vg_mlkem768_check_ek_avx2_runs self ek
    (sysv_x86_64_call.vgmlkem (VgMlKemLinked.check_avx2 self ek)))
  rintro r ⟨e, mem, mem', v, he, hr, post⟩
  unfold vg_mlkem768_check_ek_post at post
  rw [he] at post
  rw [hr, post]
  unfold vgBytes
  cases ekCheck mlKem768 (ek.val.map (·.bv)) <;> rfl

@[step]
theorem vg_mlkem768_encaps_spec (self : low.x86_64.mlkem768_vg.Encaps)
    (ek : Std.Array U8 1184#usize) (m : Std.Array U8 32#usize) :
    low.x86_64.mlkem768_vg.Encaps.encaps self ek m ⦃ r =>
      vgOutcome (fun iters => encapsInternal mlKem768 iters (vgBytes ek) (vgBytes m))
        (fun kc => (vgBytes kc.1, vgBytes kc.2)) r ⦄ := by
  by_cases h512 : ∃ t, low.x86_64.cpu.HaveAvx512ForVgMlKem.check = ok (some t)
  · obtain ⟨t, ht⟩ := h512
    apply WP.spec_mono (vg_mlkem768_encaps_avx512_ffi vg_mlkem768_encaps_avx512_runs self ek m
      (sysv_x86_64_call.vgmlkem (VgMlKemLinked.encaps_avx512 t self ek m)))
    rintro r ⟨e, b, k, ct, s, mem, mem', v, key, out, he, hb, hk, hc, hr, post⟩
    unfold vg_mlkem768_encaps_post at post
    rw [he, hb, hk, hc] at post
    rcases post.1 with ⟨hv, ok⟩ | ⟨hv, fail⟩ <;> rw [hr, hv]
    · exact ok
    · exact fail
  · apply WP.spec_mono (vg_mlkem768_encaps_avx2_ffi vg_mlkem768_encaps_avx2_runs self ek m
      (sysv_x86_64_call.vgmlkem (VgMlKemLinked.encaps_avx2 h512 self ek m)))
    rintro r ⟨e, b, k, ct, s, mem, mem', v, key, out, he, hb, hk, hc, hr, post⟩
    unfold vg_mlkem768_encaps_post at post
    rw [he, hb, hk, hc] at post
    rcases post.1 with ⟨hv, ok⟩ | ⟨hv, fail⟩ <;> rw [hr, hv]
    · exact ok
    · exact fail

@[step]
theorem vg_mlkem768_encaps_hashed_spec (self : low.x86_64.mlkem768_vg.KeyPair)
    (ek : Std.Array U8 1184#usize) (h m : Std.Array U8 32#usize)
    (hh : vgBytes h = H (vgBytes ek)) :
    low.x86_64.mlkem768_vg.KeyPair.encaps_hashed self ek h m ⦃ r =>
      vgOutcome (fun iters => encapsInternal mlKem768 iters (vgBytes ek) (vgBytes m))
        (fun kc => (vgBytes kc.1, vgBytes kc.2)) r ⦄ := by
  apply WP.spec_mono (vg_mlkem768_encaps_h_ffi vg_mlkem768_encaps_h_avx512_runs self ek h m (by
    intro e a b k ct s mem he ha
    unfold vg_mlkem768_encaps_h_pre
    rw [he, ha]
    exact hh) (sysv_x86_64_call.vgmlkem (VgMlKemLinked.encaps_h self ek h m)))
  rintro r ⟨e, a, b, k, ct, s, mem, mem', v, key, out, he, hb, hk, hc, hr, post⟩
  unfold vg_mlkem768_encaps_h_post at post
  rw [he, hb, hk, hc] at post
  rcases post.1 with ⟨hv, ok⟩ | ⟨hv, fail⟩ <;> rw [hr, hv]
  · exact ok
  · exact fail

@[step]
theorem vg_mlkem768_keygen_spec (self : low.x86_64.mlkem768_vg.KeyPair)
    (seed : Std.Array U8 64#usize) :
    low.x86_64.mlkem768_vg.KeyPair.keygen self seed ⦃ r =>
      vgOutcome (fun iters => (keyGenInternal mlKem768 iters ((vgBytes seed).take 32)
          ((vgBytes seed).drop 32)).map Prod.snd) vgBytes r ⦄ := by
  apply WP.spec_mono (vg_mlkem768_keygen_ffi vg_mlkem768_keygen_avx512_runs self seed (sysv_x86_64_call.vgmlkem (VgMlKemLinked.keygen self seed)))
  rintro r ⟨p, e, d, s, mem, mem', v, dk, hp, hz, hd, hr, post⟩
  unfold vg_mlkem768_keygen_post at post
  rw [hp, hz, hd] at post
  rcases post.1 with ⟨hv, iters, ok⟩ | ⟨hv, fail⟩ <;> rw [hr, hv]
  · exact ⟨iters, congrArg (Option.map Prod.snd) ok⟩
  · exact congrArg (Option.map Prod.snd) fail

@[step]
theorem vg_mlkem768_decaps_spec (self : low.x86_64.mlkem768_vg.KeyPair)
    (dk : Std.Array U8 2400#usize) (c : Std.Array U8 1088#usize) :
    low.x86_64.mlkem768_vg.KeyPair.decaps self dk c ⦃ r =>
      vgOutcome (fun iters => decapsInternal mlKem768 iters (vgBytes dk) (vgBytes c)) vgBytes r ⦄ := by
  apply WP.spec_mono (vg_mlkem768_decaps_ffi vg_mlkem768_decaps_avx512_runs self dk c (sysv_x86_64_call.vgmlkem (VgMlKemLinked.decaps self dk c)))
  rintro r ⟨d, ct, k, s, mem, mem', v, key, hd, hc, hk, hr, post⟩
  unfold vg_mlkem768_decaps_post at post
  rw [hd, hc, hk] at post
  rcases post.1 with ⟨hv, ok⟩ | ⟨hv, fail⟩ <;> rw [hr, hv]
  · exact ok
  · exact fail

end rind.x86_64
