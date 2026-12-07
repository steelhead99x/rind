module
public import Rind.Xmd.Refinement
public import Rind.X86_64.Sha512
@[expose] public section

/-!
# RFC 9380 over the translated SHA-2 contexts

Each Xmd instance takes the input block length and digest array size from
its concrete Rust context. The common proof in `Rind.Xmd.Refinement` uses
its constructor, update and finish contracts. `admin/prove` copies this
file for aarch64, where the existing SHA proofs select that target's
block routines.
-/

open Aeneas Aeneas.Std Result rind.spec rind.spec.xmd

namespace rind.x86_64

private def xmdOps (B : Usize) {C : Type} {L : Usize} (start : Result C)
    (update : C → Slice U8 → Result C) (finish : C → Result (Std.Array U8 L)) : rind.xmd.Ops C where
  blockSize := B.val
  digestSize := L.val
  new := start
  update := fun c bytes =>
    if h : (ofBv bytes).length ≤ Usize.max then update c (Slice.from (ofBv bytes) h)
    else fail .panic
  finish := fun c => do
    let d ← finish c
    ok (bv d.val)

private theorem bv_ofBv (bytes : Bytes) : bv (ofBv bytes) = bytes := by
  simp [bv, ofBv, List.map_map, Function.comp_def]

private theorem xmdContract {C : Type} {B L : Usize}
    {start : Result C} {update : C → Slice U8 → Result C}
    {finish : C → Result (Std.Array U8 L)} (hash : Bytes → Bytes) (maxLen : Nat)
    (absorb : List U8 → C → Prop)
    (hL : 0 < L.val) (hL64 : L.val ≤ 64) (hB : B.val ≤ 128)
    (hmin : 321 ≤ maxLen) (hmax : maxLen ≤ Usize.max)
    (hlen : ∀ m, (hash m).length = L.val)
    (hnew : start ⦃ c => absorb [] c ⦄)
    (hupdate : ∀ m c (bytes : Slice U8), absorb m c → m.length + bytes.length ≤ maxLen →
      update c bytes ⦃ c' => absorb (m ++ bytes.val) c' ⦄)
    (hfinish : ∀ m c, absorb m c → m.length ≤ maxLen →
      finish c ⦃ digest => bv digest.val = hash (bv m) ⦄) :
    rind.xmd.Contract (xmdOps B start update finish) hash maxLen (fun m c => absorb (ofBv m) c) where
  digestPos := hL
  digestBound := hL64
  blockBound := hB
  smallInput := hmin
  digestLength := hlen
  new := hnew
  update := fun m c bytes hc bound => by
    have hs : (ofBv bytes).length ≤ Usize.max := by
      simp only [ofBv, List.length_map]
      omega
    simp only [xmdOps, dite_eq_left hs]
    have := hupdate (ofBv m) c (Slice.from (ofBv bytes) hs) hc (by
      simpa [ofBv, Slice.length] using bound)
    simpa [ofBv] using this
  finish := fun m c hc bound => by
    simp only [xmdOps]
    apply WP.spec_bind (hfinish (ofBv m) c hc (by simpa [ofBv] using bound))
    intro digest hd
    simpa only [WP.spec_ok, bv_ofBv] using hd

open mid.sha2 in
@[no_expose] def sha256Xmd :=
  xmdOps Sha256Context.BLOCK_SZ Sha256Context.new Sha256Context.update Sha256Context.finish

open mid.sha2 in
@[no_expose] def sha384Xmd :=
  xmdOps Sha512Context.BLOCK_SZ Sha384Context.new Sha384Context.update Sha384Context.finish

open mid.sha2 in
@[no_expose] def sha512Xmd :=
  xmdOps Sha512Context.BLOCK_SZ Sha512Context.new Sha512Context.update Sha512Context.finish

private theorem usizeMax64 (h64 : System.Platform.numBits = 64) :
    Usize.max = 2 ^ 64 - 1 := by
  simp [Usize.max, Usize.numBits, h64]

private theorem sha256XmdContract (h64 : System.Platform.numBits = 64) (hb : Sha256Blocks) :
    rind.xmd.Contract sha256Xmd sha256.hash maxInput (fun m c => Sha256Ctx (ofBv m) c) := by
  unfold sha256Xmd
  apply xmdContract sha256.hash maxInput Sha256Ctx (by decide) (by decide)
    (by simp [mid.sha2.Sha256Context.BLOCK_SZ])
  · simp [maxInput, U64.max_eq]
  · rw [usizeMax64 h64]
    simp [maxInput, U64.max_eq]
  · exact sha256_hash_length
  · unfold mid.sha2.Sha256Context.new
    step with sha256_new_spec as ⟨s, hs⟩
    exact sha256_resume_spec [] s hs
  · exact sha256_ctx_update_spec hb
  · exact sha256_ctx_finish_spec hb

private theorem sha384XmdContract (h64 : System.Platform.numBits = 64) (h : RunsSha512) :
    rind.xmd.Contract sha384Xmd sha384Bytes (2 ^ 64 - 1)
      (fun m c => Hashed sha384Iv c.inner (ofBv m)) := by
  unfold sha384Xmd
  apply xmdContract sha384Bytes (2 ^ 64 - 1) (fun p (c : mid.sha2.Sha384Context) => Hashed sha384Iv c.inner p)
    (by decide) (by decide) (by simp [mid.sha2.Sha512Context.BLOCK_SZ]) (by decide) (by rw [usizeMax64 h64])
  · intro m
    simp [sha384Bytes, bv, sha384, sha512Words_length sha384Iv rfl]
  · simpa only [high.hash.Sha384Context.Insts.RindHighDigestVariant.NEW, Std.bind_pure] using
      sha384_variant_new
  · intro p c bytes hc bound
    unfold mid.sha2.Sha384Context.update
    step with context_update_spec h _ c.inner p bytes hc (by omega) as ⟨c', hc'⟩
    exact hc'
  · intro p c hc _
    unfold mid.sha2.Sha384Context.finish
    step with context_finish_spec h _ c.inner p hc as ⟨d, hd⟩
    step with sha384_truncate_spec d as ⟨t, ht⟩
    rw [ht, hd, sha384Bytes, ofBv_bv, sha384]

private theorem sha512XmdContract (h64 : System.Platform.numBits = 64) (h : RunsSha512) :
    rind.xmd.Contract sha512Xmd sha512Bytes (2 ^ 64 - 1)
      (fun m c => Hashed sha512Iv c (ofBv m)) := by
  unfold sha512Xmd
  apply xmdContract sha512Bytes (2 ^ 64 - 1) (fun p c => Hashed sha512Iv c p)
    (by decide) (by decide) (by simp [mid.sha2.Sha512Context.BLOCK_SZ]) (by decide) (by rw [usizeMax64 h64])
  · intro m
    simp [sha512Bytes, bv, sha512, sha512Words_length sha512Iv rfl]
  · simpa only [high.hash.Sha512Context.Insts.RindHighDigestVariant.NEW, Std.bind_pure] using
      sha512_variant_new
  · intro p c bytes hc bound
    exact context_update_spec h _ c p bytes hc (by omega)
  · intro p c hc _
    apply WP.spec_mono (context_finish_spec h _ c p hc)
    intro d hd
    rw [hd, sha512Bytes, ofBv_bv, sha512]

/-- Copies the borrowed message parts without changing their order or bytes. -/
def xmdParts (msg : Slice (Slice U8)) : List Bytes := msg.val.map (fun part => bv part.val)

theorem expand_message_xmd_sha256 (h64 : System.Platform.numBits = 64) (hb : Sha256Blocks)
    (msg : Slice (Slice U8)) (dst out : Slice U8)
    (bound : valid out.length 32 dst.length →
      rind.xmd.HashBounds sha256Xmd maxInput (xmdParts msg).flatten (bv dst.val)) :
    rind.xmd.expandMessageXmd sha256Xmd (xmdParts msg) (bv dst.val) (bv out.val) =
      ok (rind.xmd.expected sha256.hash 64 32 (xmdParts msg).flatten (bv dst.val) (bv out.val)) := by
  have result := rind.xmd.expandEq (sha256XmdContract h64 hb) (xmdParts msg) (bv dst.val) (bv out.val)
    (by simpa [bv, sha256Xmd, xmdOps] using bound)
  simpa [sha256Xmd, xmdOps, mid.sha2.Sha256Context.BLOCK_SZ] using result

theorem expand_message_xmd_sha384 (h64 : System.Platform.numBits = 64) (h : RunsSha512)
    (msg : Slice (Slice U8)) (dst out : Slice U8)
    (bound : valid out.length 48 dst.length →
      rind.xmd.HashBounds sha384Xmd (2 ^ 64 - 1) (xmdParts msg).flatten (bv dst.val)) :
    rind.xmd.expandMessageXmd sha384Xmd (xmdParts msg) (bv dst.val) (bv out.val) =
      ok (rind.xmd.expected sha384Bytes 128 48 (xmdParts msg).flatten (bv dst.val) (bv out.val)) := by
  have result := rind.xmd.expandEq (sha384XmdContract h64 h) (xmdParts msg) (bv dst.val) (bv out.val)
    (by simpa [bv, sha384Xmd, xmdOps] using bound)
  simpa [sha384Xmd, xmdOps, mid.sha2.Sha512Context.BLOCK_SZ] using result

theorem expand_message_xmd_sha512 (h64 : System.Platform.numBits = 64) (h : RunsSha512)
    (msg : Slice (Slice U8)) (dst out : Slice U8)
    (bound : valid out.length 64 dst.length →
      rind.xmd.HashBounds sha512Xmd (2 ^ 64 - 1) (xmdParts msg).flatten (bv dst.val)) :
    rind.xmd.expandMessageXmd sha512Xmd (xmdParts msg) (bv dst.val) (bv out.val) =
      ok (rind.xmd.expected sha512Bytes 128 64 (xmdParts msg).flatten (bv dst.val) (bv out.val)) := by
  have result := rind.xmd.expandEq (sha512XmdContract h64 h) (xmdParts msg) (bv dst.val) (bv out.val)
    (by simpa [bv, sha512Xmd, xmdOps] using bound)
  simpa [sha512Xmd, xmdOps, mid.sha2.Sha512Context.BLOCK_SZ] using result

/-- Project the quote-checked expansion back into the borrowed output slice.
The RFC length bound guarantees the successful output fits in the same slice. -/
theorem xmd_trait_written {C : Type} (inst : mid.hash_to_curve.Xmd C)
    (block output : Usize) (hb : inst.BLOCK = ok block) (ho : inst.OUTPUT = ok output)
    (msg : Slice (Slice U8)) (dst out : Slice U8) (bytes : Bytes)
    (run : rind.xmd.expandMessageXmd (xmdTraitOps inst block output) (xmdParts msg)
      (bv dst.val) (bv out.val) = ok (.written bytes)) (len : bytes.length = out.length) :
    mid.hash_to_curve.expand_message_xmd inst msg dst out ⦃ r => r.1 = .Ok () ∧ bv r.2.val = bytes ⦄ := by
  have fits : (ofBv bytes).length ≤ Usize.max := by
    simpa [ofBv, len] using out.property
  dsimp only [xmdParts, bv] at run
  dsimp only [ofBv] at fits
  simp only [mid.hash_to_curve.expand_message_xmd, hb, ho, bind_ok, run, dif_pos fits, WP.spec_ok]
  exact ⟨trivial, by simpa only [Slice.from_val, ofBv] using bv_ofBv bytes⟩

/-- Rejection preserves the original output slice at the translated trait boundary. -/
theorem xmd_trait_rejected {C : Type} (inst : mid.hash_to_curve.Xmd C)
    (block output : Usize) (hb : inst.BLOCK = ok block) (ho : inst.OUTPUT = ok output)
    (msg : Slice (Slice U8)) (dst out : Slice U8)
    (run : rind.xmd.expandMessageXmd (xmdTraitOps inst block output) (xmdParts msg)
      (bv dst.val) (bv out.val) = ok (.wrongLength (bv out.val))) :
    mid.hash_to_curve.expand_message_xmd inst msg dst out = ok (.Err .WrongLength, out) := by
  dsimp only [xmdParts, bv] at run
  simp only [mid.hash_to_curve.expand_message_xmd, hb, ho, bind_ok, run]


private theorem sha256_finish_prefix (c : mid.sha2.Sha256Context)
    (buf : Std.Array U8 64#usize) (d : Std.Array U8 32#usize)
    (doneHash : mid.sha2.Sha256Context.finish c = ok d) :
    mid.sha2.Sha256Context.Insts.RindMidHash_to_curveXmd.finish_into c buf ⦃ written => written.val.take 32 = d.val ⦄ := by
  unfold mid.sha2.Sha256Context.Insts.RindMidHash_to_curveXmd.finish_into
  have output : mid.sha2.Sha256Context.Insts.RindMidHash_to_curveXmd.OUTPUT = 32#usize := by decide +kernel
  rw [output]
  step as ⟨part, restore, hs, hl, back⟩
  simp only [doneHash, bind_ok, lift]
  step as ⟨copied, hc⟩
  rw [back, hc, Array.val_to_slice]
  have h := take_setSlice! buf.val d.val 0 (by simp)
  simpa using h

theorem sha256_trait_contract (h64 : System.Platform.numBits = 64)
    (h : Sha256Blocks) :
    rind.xmd.Contract (xmdTraitOps mid.sha2.Sha256Context.Insts.RindMidHash_to_curveXmd 64#usize 32#usize)
      sha256.hash maxInput (fun m c => Sha256Ctx (ofBv m) c) := by
  let base := sha256XmdContract h64 h
  refine { digestPos := by decide, digestBound := by decide, blockBound := by decide,
           smallInput := base.smallInput, digestLength := base.digestLength,
           new := base.new, update := base.update, finish := ?_ }
  intro m c hc hm
  have spec := base.finish m c hc hm
  cases e : mid.sha2.Sha256Context.finish c with
  | ret d =>
    have hd : bv d.val = sha256.hash m := by
      simpa only [sha256Xmd, xmdOps, e, bind_ok, WP.spec_ok] using spec
    change (do
      let w ← mid.sha2.Sha256Context.Insts.RindMidHash_to_curveXmd.finish_into c (Array.repeat 64#usize 0#u8)
      ok ((w.val.take 32).map (·.bv))) ⦃ out => out = _ ⦄
    apply WP.spec_bind (sha256_finish_prefix c _ d e)
    intro w hw
    simpa only [hw, WP.spec_ok, bv] using hd
  | vis _ _ | div => simp [sha256Xmd, xmdOps, e] at spec


private theorem sha384_finish_prefix (c : mid.sha2.Sha384Context)
    (buf : Std.Array U8 64#usize) (d : Std.Array U8 48#usize)
    (doneHash : mid.sha2.Sha384Context.finish c = ok d) :
    mid.sha2.Sha384Context.Insts.RindMidHash_to_curveXmd.finish_into c buf ⦃ written => written.val.take 48 = d.val ⦄ := by
  unfold mid.sha2.Sha384Context.Insts.RindMidHash_to_curveXmd.finish_into
  have output : mid.sha2.Sha384Context.Insts.RindMidHash_to_curveXmd.OUTPUT = 48#usize := by decide +kernel
  rw [output]
  step as ⟨part, restore, hs, hl, back⟩
  simp only [doneHash, bind_ok, lift]
  step as ⟨copied, hc⟩
  rw [back, hc, Array.val_to_slice]
  have h := take_setSlice! buf.val d.val 0 (by simp)
  simpa using h

theorem sha384_trait_contract (h64 : System.Platform.numBits = 64)
    (h : RunsSha512) :
    rind.xmd.Contract (xmdTraitOps mid.sha2.Sha384Context.Insts.RindMidHash_to_curveXmd 128#usize 48#usize)
      sha384Bytes (2 ^ 64 - 1) (fun m c => Hashed sha384Iv c.inner (ofBv m)) := by
  let base := sha384XmdContract h64 h
  refine { digestPos := by decide, digestBound := by decide, blockBound := by decide,
           smallInput := base.smallInput, digestLength := base.digestLength,
           new := base.new, update := base.update, finish := ?_ }
  intro m c hc hm
  have spec := base.finish m c hc hm
  cases e : mid.sha2.Sha384Context.finish c with
  | ret d =>
    have hd : bv d.val = sha384Bytes m := by
      simpa only [sha384Xmd, xmdOps, e, bind_ok, WP.spec_ok] using spec
    change (do
      let w ← mid.sha2.Sha384Context.Insts.RindMidHash_to_curveXmd.finish_into c (Array.repeat 64#usize 0#u8)
      ok ((w.val.take 48).map (·.bv))) ⦃ out => out = _ ⦄
    apply WP.spec_bind (sha384_finish_prefix c _ d e)
    intro w hw
    simpa only [hw, WP.spec_ok, bv] using hd
  | vis _ _ | div => simp [sha384Xmd, xmdOps, e] at spec


private theorem sha512_finish_prefix (c : mid.sha2.Sha512Context)
    (buf : Std.Array U8 64#usize) (d : Std.Array U8 64#usize)
    (doneHash : mid.sha2.Sha512Context.finish c = ok d) :
    mid.sha2.Sha512Context.Insts.RindMidHash_to_curveXmd.finish_into c buf ⦃ written => written.val.take 64 = d.val ⦄ := by
  simp [mid.sha2.Sha512Context.Insts.RindMidHash_to_curveXmd.finish_into, doneHash]

theorem sha512_trait_contract (h64 : System.Platform.numBits = 64)
    (h : RunsSha512) :
    rind.xmd.Contract (xmdTraitOps mid.sha2.Sha512Context.Insts.RindMidHash_to_curveXmd 128#usize 64#usize)
      sha512Bytes (2 ^ 64 - 1) (fun m c => Hashed sha512Iv c (ofBv m)) := by
  let base := sha512XmdContract h64 h
  refine { digestPos := by decide, digestBound := by decide, blockBound := by decide,
           smallInput := base.smallInput, digestLength := base.digestLength,
           new := base.new, update := base.update, finish := ?_ }
  intro m c hc hm
  have spec := base.finish m c hc hm
  cases e : mid.sha2.Sha512Context.finish c with
  | ret d =>
    have hd : bv d.val = sha512Bytes m := by
      simpa only [sha512Xmd, xmdOps, e, bind_ok, WP.spec_ok] using spec
    change (do
      let w ← mid.sha2.Sha512Context.Insts.RindMidHash_to_curveXmd.finish_into c (Array.repeat 64#usize 0#u8)
      ok ((w.val.take 64).map (·.bv))) ⦃ out => out = _ ⦄
    apply WP.spec_bind (sha512_finish_prefix c _ d e)
    intro w hw
    simpa only [hw, WP.spec_ok, bv] using hd
  | vis _ _ | div => simp [sha512Xmd, xmdOps, e] at spec

/-- The translated XMD call writes the RFC expansion or preserves the buffer
and reports WrongLength, including rejection of an empty DST. -/
theorem expand_trait_spec {C : Type} (inst : mid.hash_to_curve.Xmd C)
    (B L : Usize) (hb : inst.BLOCK = ok B) (hl : inst.OUTPUT = ok L)
    {hash : Bytes → Bytes} {maxLen : Nat} {absorbed : Bytes → C → Prop}
    (h : rind.xmd.Contract (xmdTraitOps inst B L) hash maxLen absorbed)
    (msg : Slice (Slice U8)) (dst out : Slice U8)
    (bound : valid out.length L.val dst.length →
      rind.xmd.HashBounds (xmdTraitOps inst B L) maxLen (xmdParts msg).flatten (bv dst.val)) :
    mid.hash_to_curve.expand_message_xmd inst msg dst out ⦃ r =>
      match expand hash B.val L.val (xmdParts msg).flatten (bv dst.val) out.length with
      | some b => r.1 = .Ok () ∧ r.2.val = ofBv b
      | none => r = (.Err .WrongLength, out) ⦄ := by
  have run := rind.xmd.expandEq h (xmdParts msg) (bv dst.val) (bv out.val)
    (by simpa [bv, xmdTraitOps] using bound)
  have olen : (bv out.val).length = out.length := List.length_map ..
  cases he : expand hash B.val L.val (xmdParts msg).flatten (bv dst.val) out.length with
  | none =>
    have rejected := xmd_trait_rejected inst B L hb hl msg dst out
      (by simpa only [rind.xmd.expected, xmdTraitOps, olen, he] using run)
    rw [rejected]
    simp
  | some b =>
    have written := xmd_trait_written inst B L hb hl msg dst out b
      (by simpa only [rind.xmd.expected, xmdTraitOps, olen, he] using run)
      (rind.xmd.expand_length h _ _ _ he)
    apply WP.spec_mono written
    intro r hr
    refine ⟨hr.1, ?_⟩
    simpa [ofBv, bv, List.map_map, Function.comp_def] using congrArg ofBv hr.2

/-- Reborrowing a fixed array restores all RFC output bytes on success. -/
theorem expand_array_spec {C : Type} (inst : mid.hash_to_curve.Xmd C)
    (B L : Usize) (hb : inst.BLOCK = ok B) (hl : inst.OUTPUT = ok L)
    {hash : Bytes → Bytes} {maxLen : Nat} {absorbed : Bytes → C → Prop}
    (h : rind.xmd.Contract (xmdTraitOps inst B L) hash maxLen absorbed)
    (msg : Slice (Slice U8)) (dst : Slice U8) {N : Usize} (buf : Array U8 N)
    (bound : valid N.val L.val dst.length →
      rind.xmd.HashBounds (xmdTraitOps inst B L) maxLen (xmdParts msg).flatten (bv dst.val)) :
    mid.hash_to_curve.expand_message_xmd inst msg dst buf.to_slice ⦃ r =>
      match expand hash B.val L.val (xmdParts msg).flatten (bv dst.val) N.val with
      | some b => r.1 = .Ok () ∧ (buf.from_slice r.2).val = ofBv b
      | none => r.1 = .Err .WrongLength ⦄ := by
  apply WP.spec_mono (expand_trait_spec inst B L hb hl h msg dst buf.to_slice (by simpa using bound))
  intro r hr
  simp only [Array.length_to_slice] at hr
  cases e : expand hash B.val L.val (xmdParts msg).flatten (bv dst.val) N.val with
  | none =>
    rw [e] at hr
    exact congrArg Prod.fst hr
  | some b =>
    rw [e] at hr
    have len := rind.xmd.expand_length h _ _ _ e
    exact ⟨hr.1, (Array.from_slice_val _ _ (by simp [hr.2, ofBv, len])).trans hr.2⟩

end rind.x86_64
