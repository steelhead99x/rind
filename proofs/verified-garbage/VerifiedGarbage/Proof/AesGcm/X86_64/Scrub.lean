module

public import VerifiedGarbage.Spec.Gcm.Contract
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubChunks
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.X86_64.Registration
public import VerifiedGarbage.Proof.AesGcm.X86_64.Frame
public import VerifiedGarbage.Proof.AesGcm.X86_64.GhashImpls
public import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
public import VerifiedGarbage.Proof.AesGcm.X86_64.ScrubStub
public import VerifiedGarbage.Impl.AesGcm.X86_64.Fn
import VerifiedGarbage.Proof.AesGcm.Scratch
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# AES-GCM's key setup on x86-64, without secret residue

`vg_aes_gcm_init` over an implementation of `vg_aes_ctr32` that needs no
working space (`Aes.X86_64.Ctr32Impl.free`), with `vg_aes_expand_key_scratch_aesni`,
which needs none either, in a frame of only the 176 bytes it writes itself
(`initF_framed`). Over the others, in a frame of 2.5 KB. Each is followed
by the clearing of its whole frame, whose 16-byte stores are aligned
(`Impl.Scrub.X86_64.scrubAll`, `X86_64.Scrub.verifiedScrubbedAllFill`). Its
postcondition reads the memory on
return only within the key context, for a key of the lengths the
precondition allows (`X86_64.Scrub.PostOut`). `vg_aes_gcm_stream_init` and
`vg_aes_gcm_stream_aad` are not here, though the analysis handles them:
`vg_aes_gcm_seal_gather_prepared` calls them by name, with their code as it is.
-/

@[expose] public section

namespace VG.Proof.AesGcm.X86_64.Scrub

open VG.X86_64 VG.X86_64.Scrub VG.Proof.AesGcm.X86_64
open VG.Proof.Aes.X86_64 (Ctr32Impl gcmInitCodeF)

/-! ## Locality -/

section

variable {m₁ m₂ : Mem} {p : Addr} {L : Nat}

theorem agree_le (h : ∀ a, Region.Contains ⟨p, L⟩ a 1 → m₁ a = m₂ a) {n : Nat} (hn : n ≤ L) :
    ∀ i < n, m₂ (p + BitVec.ofNat 64 i) = m₁ (p + BitVec.ofNat 64 i) := by
  intro i hi
  refine (h _ ?_).symm
  by_cases hw : i < 2 ^ 64
  · exact VG.Offset.contains_base _ (by omega_using [hn, hi]) hw
  · simp only [Region.Contains]
    have := (p + BitVec.ofNat 64 i - p).isLt
    omega_using [hn, hi, hw]

theorem bytesAt_of (h : ∀ a, Region.Contains ⟨p, L⟩ a 1 → m₁ a = m₂ a) {d n : Nat} (hn : d + n ≤ L) :
    Spec.Aes.bytesAt m₂ (p + BitVec.ofNat 64 d) n = Spec.Aes.bytesAt m₁ (p + BitVec.ofNat 64 d) n := by
  simp only [Spec.Aes.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  rw [VG.Offset.add_add]
  exact agree_le h hn _ (by omega_using [this])

theorem bytesAt_of0 (h : ∀ a, Region.Contains ⟨p, L⟩ a 1 → m₁ a = m₂ a) {n : Nat} (hn : n ≤ L) :
    Spec.Aes.bytesAt m₂ p n = Spec.Aes.bytesAt m₁ p n := by
  have := bytesAt_of h (d := 0) (n := n) (by omega_using [hn])
  simpa using this

end

/-! ## Postconditions -/

/-- With `vg_aes_expand_key_scratch_aesni`, which needs no working space. -/
def gcmOfF (c : Ctr32Impl) : GcmImpl := { ctr := c, key := KeyImpl.aesni, gh := GhashName.scalar.impl }

theorem init_fill (i : GcmImpl) (n : Nat) (hs : i.stitch = none) :
    Fill (i.lv .sse).level (fun _ => 0)
      (Impl.StackScratch.X86_64.withStackScratch n .rcx (Impl.AesGcm.X86_64.init (stubCallees none none false)))
      (Impl.StackScratch.X86_64.withStackScratch n .rcx (Impl.AesGcm.X86_64.init i.callees)) := by
  obtain ⟨h1, h2, h3⟩ := i.sides .sse
  simp only [GcmImpl.callees, hs, Option.map_none]
  fill_calls

/-- `vg_aes_gcm_init` over `c`: with no working space for an implementation that needs none; over
the others, in 2576 bytes, the case `initF`: its code writes the stack pointer only in its
frames and calls (the registration's `spSafe`). -/
theorem initF_spSafeFn (c : Ctr32Impl) :
    (Impl.AesGcm.X86_64.Fn.init ((gcmOfF c).lv .sse) 192 (gcmOfF c).callees).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  scrubKs_spSafe (VG.X86_64.withStackScratch_spSafe_of (init_spSafe (gcmOfF c)))

theorem streamInitOut (stack : Nat) :
    PostOut (Spec.Gcm.streamInitContract X86_64.abi stack) (Spec.Gcm.streamInitSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [ctx, np, nl, st], _ =>
      simp only [Spec.Gcm.streamInitSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size] at hb
      change ∀ ciph, Spec.Gcm.StreamRepr m₁ st ciph _ _ [] [] at h
      change ∀ ciph, Spec.Gcm.StreamRepr m₂ st ciph _ _ [] []
      exact fun ciph => Proof.AesGcm.streamRepr_congr (Proof.AesGcm.agree_of hb.2.2) (h ciph)

theorem streamAadOut (stack : Nat) :
    PostOut (Spec.Gcm.streamAadContract X86_64.abi stack) (Spec.Gcm.streamAadSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [ctx, st, al, d, ln], _ =>
      simp only [Spec.Gcm.streamAadSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size] at hb
      change ∀ ciph iv a, Spec.Gcm.StreamRepr m st ciph _ iv a [] → _ → Spec.Gcm.StreamRepr m₁ st ciph _ iv _ [] at h
      change ∀ ciph iv a, Spec.Gcm.StreamRepr m st ciph _ iv a [] → _ → Spec.Gcm.StreamRepr m₂ st ciph _ iv _ []
      exact fun ciph iv a hr hl => Proof.AesGcm.streamRepr_congr (Proof.AesGcm.agree_of hb.2.1) (h ciph iv a hr hl)

theorem streamInit_fill (i : GcmImpl) (m : Nat) (hs : i.stitch = none) :
    Fill (i.lv .sse).level (fun _ => 0)
      (Impl.StackScratch.X86_64.withStackScratch m .r8 (Impl.AesGcm.X86_64.streamInit (stubCallees none none false)))
      (Impl.StackScratch.X86_64.withStackScratch m .r8 (Impl.AesGcm.X86_64.streamInit i.callees)) := by
  obtain ⟨h1, h2, h3⟩ := i.sides .sse
  simp only [GcmImpl.callees, hs, Option.map_none]
  fill_calls

theorem streamAad_fill (i : GcmImpl) (m : Nat) (hs : i.stitch = none) :
    Fill (i.lv .sse).level (fun _ => 0)
      (Impl.StackScratch.X86_64.withStackScratch m .r9 (Impl.AesGcm.X86_64.streamAad (stubCallees none none false)))
      (Impl.StackScratch.X86_64.withStackScratch m .r9 (Impl.AesGcm.X86_64.streamAad i.callees)) := by
  obtain ⟨h1, h2, h3⟩ := i.sides .sse
  simp only [GcmImpl.callees, hs, Option.map_none]
  fill_calls

theorem streamFinishOut (stack : Nat) :
    PostOut (Spec.Gcm.streamFinishContract X86_64.abi stack) (Spec.Gcm.streamFinishSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [ctx, rounds, st, al, tl, tag], _ =>
      simp only [Spec.Gcm.streamFinishSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size] at hb
      intro key hk _ _ iv a c hr hA hT
      show Spec.Aes.bytesAt m₂ tag 16 = _
      rw [bytesAt_of0 hb.2.2 (by decide)]
      exact h key hk iv a c hr hA hT

theorem streamVerifyOut (stack : Nat) :
    PostOut (Spec.Gcm.streamVerifyContract X86_64.abi stack) (Spec.Gcm.streamVerifySig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [ctx, rounds, st, al, tl, tag, tagLen], _ => exact h

theorem streamFinish_fill (i : GcmImpl) (m : Nat) (hs : i.stitch = none) :
    Fill (i.lv .sse).level (fun _ => 0)
      (Impl.StackScratch.X86_64.withStackArgScratch m 0 (Impl.AesGcm.X86_64.streamFinish (stubCallees none none false)))
      (Impl.StackScratch.X86_64.withStackArgScratch m 0 (Impl.AesGcm.X86_64.streamFinish i.callees)) := by
  obtain ⟨h1, h2, h3⟩ := i.sides .sse
  simp only [GcmImpl.callees, hs, Option.map_none]
  fill_calls

theorem streamVerify_fill (i : GcmImpl) (m : Nat) (hs : i.stitch = none) :
    Fill (i.lv .sse).level (fun _ => 0)
      (Impl.StackScratch.X86_64.withStackArgScratch m 1 (Impl.AesGcm.X86_64.streamVerify (stubCallees none none false)))
      (Impl.StackScratch.X86_64.withStackArgScratch m 1 (Impl.AesGcm.X86_64.streamVerify i.callees)) := by
  obtain ⟨h1, h2, h3⟩ := i.sides .sse
  simp only [GcmImpl.callees, hs, Option.map_none]
  fill_calls

end VG.Proof.AesGcm.X86_64.Scrub
