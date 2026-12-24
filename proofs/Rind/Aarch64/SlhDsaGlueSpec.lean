module
public import Rind.Aarch64.SlhDsa.Funs
-- BEGIN aarch64
public import Rind.Aarch64.Generated.Sha256x4
-- END aarch64
import Rind.Bytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.aarch64.slhdsa

/-! Aeneas translates SLH-DSA's eight-way SHA-256 finish: the serial loop,
and on CPUs with the SHA-256 instructions four lanes at a time, down to the
four-lane compression whose contract `Generated.Sha256x4` states. -/

namespace rind.aarch64.SlhDsaGlue

/-! ## The serial loop -/

/-- `finish_each` hashes each message from `j` on, up to eight, and leaves
the digests before `j`. -/
theorem finish_each_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (messages : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state)
    -- BEGIN aarch64
    (h63 : ∀ i < messages.length, (messages.val[i]!).length < 2 ^ 63)
    -- END aarch64
    /- armv7: (h32 : ∀ i < messages.length, (messages.val[i]!).length < 2 ^ 32) -/ :
    ∀ (n : Nat) (j : Usize) (digests : Std.Array (Std.Array U8 32#usize) 8#usize), 8 - j.val = n →
    low.generic.sha256x8.finish_each state messages length digests j ⦃ r => ∀ i < 8,
      (j.val ≤ i → i < messages.length →
        bv (r.val[i]!).val = sha256Finished P (messages.val[i]!).val length.val) ∧
      (i < j.val → r.val[i]! = digests.val[i]!) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro j digests hn
    rw [low.generic.sha256x8.finish_each]
    split
    · rw [ite_eq_right (by scalar_tac)]
      simp only [WP.spec_ok]
      exact fun i hi => ⟨fun h => by omega, by simp⟩
    · simp only [WP.spec_ok]
      exact fun i hi => ⟨fun h => by omega, by simp⟩
  | succ n ih =>
    intro j digests hn
    have hj8 : j.val < 8 := by omega
    rw [low.generic.sha256x8.finish_each]
    split
    · rename_i hjl
      have hjl' : j.val < messages.length := by scalar_tac
      rw [ite_eq_left (by scalar_tac)]
      step as ⟨message, hmsg⟩
      -- BEGIN aarch64
      have hm63 : message.length < 2 ^ 63 := by rw [hmsg, ← getElem!_pos messages.val j.val hjl']; exact h63 _ hjl'
      -- END aarch64
      step with sha256_finish_spec hb P state message length hR
        /- armv7: (by rw [hmsg, ← getElem!_pos messages.val j.val hjl']; exact h32 _ hjl') -/ as ⟨digest, hd⟩
      step as ⟨digests1, hd1⟩
      step as ⟨j1, hj1⟩
      apply WP.spec_mono (ih j1 digests1 (by omega))
      intro r hr i hi
      obtain ⟨hr1, hr2⟩ := hr i hi
      refine ⟨fun hji hil => ?_, fun hij => ?_⟩
      · by_cases hij : i = j.val
        · subst hij
          have h1 : digests1.val[j.val]! = digest := by rw [hd1]; simp [hi]
          rw [hr2 (by omega), h1, hd, hmsg, ← getElem!_pos messages.val j.val hjl']
        · exact hr1 (by omega) hil
      · rw [hr2 (by omega), hd1]
        simp [show j.val ≠ i by omega]
    · rename_i hjl
      simp only [WP.spec_ok]
      exact fun i hi => ⟨fun h hl => by scalar_tac, by simp⟩

/-- The serial `sha256_finish_x8` of up to eight messages, from a hash value
that has absorbed `P`. -/
theorem sha256FinishGeneric_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (messages : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hl : messages.length ≤ 8)
    -- BEGIN aarch64
    (h63 : ∀ i < messages.length, (messages.val[i]!).length < 2 ^ 63)
    -- END aarch64
    /- armv7: (h32 : ∀ i < messages.length, (messages.val[i]!).length < 2 ^ 32) -/ :
    low.generic.sha256x8.sha256_finish_x8 state messages length ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256Finished P (messages.val[j]!).val length.val ⦄ := by
  unfold low.generic.sha256x8.sha256_finish_x8
  apply WP.spec_mono (finish_each_spec hb P state messages length hR
    -- BEGIN aarch64
    h63
    -- END aarch64
    /- armv7: h32 -/ _ 0#usize _ rfl)
  intro r hr j hj
  exact (hr j (by omega)).1 (by simp) hj

-- BEGIN aarch64
/-- `all_of_length` holds when every message from `j` on is `len` bytes. -/
theorem all_of_length_spec (messages : Slice (Slice U8)) (len : Usize)
    (h : ∀ i < messages.length, (messages.val[i]!).length = len.val) :
    ∀ (n : Nat) (j : Usize), messages.length - j.val = n →
    low.generic.sha256x8.all_of_length messages len j ⦃ b => b = true ⦄ := by
  intro n
  induction n with
  | zero =>
    intro j hn
    rw [low.generic.sha256x8.all_of_length, ite_eq_left (by scalar_tac)]
    simp
  | succ n ih =>
    intro j hn
    have hjl : j.val < messages.length := by omega
    rw [low.generic.sha256x8.all_of_length, ite_eq_right (by scalar_tac)]
    step as ⟨s, hs⟩
    have hl : Slice.len s = len := by
      have := h j.val hjl
      rw [getElem!_pos messages.val j.val hjl, ← hs] at this
      exact UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact this)
    rw [ite_eq_left hl]
    step as ⟨j1, hj1⟩
    exact ih j1 (by omega)

/-! ## Four lanes with the SHA-256 instructions -/

open rind.vale SlhDsaShake

/-- `compress_pass` absorbs each of four blocks of one length. -/
theorem compress_pass_spec (c : low.aarch64.cpu.HaveCryptoExt) (P : Nat → List U8)
    (states : sha256x4.States) (b : Std.Array (Slice U8) 4#usize) (n : Nat)
    (hR : ∀ j < 4, Absorbed sha256.compress sha256.H0 (P j) (states.val[j]!))
    (hm : n % 64 = 0) (hs : n < 2 ^ 61) (hl : ∀ j < 4, (b.val[j]!).length = n) :
    low.aarch64.sha256x8.compress_pass c states b ⦃ r => ∀ j < 4,
      Absorbed sha256.compress sha256.H0 (P j ++ (b.val[j]!).val) (r.val[j]!) ⦄ := by
  have hb : ∀ j (hj : j < 4), b.val[j]! = b.val[j]'(by simp; omega) := fun j hj => getElem!_pos _ _ _
  have hlen : ∀ j (hj : j < 4), (Slice.len (b.val[j]!)).val = n := fun j hj => by
    rw [Slice.len_val, hl j hj]
  unfold low.aarch64.sha256x8.compress_pass
  step as ⟨s, hs⟩
  have hs' : s = b.val[0]! := by rw [hs, hb 0 (by omega)]
  subst hs'
  step as ⟨m, hm'⟩
  have hmt : m = true := by rw [hm', hlen 0 (by omega)]; simp [hm]
  subst hmt
  step
  step as ⟨s1, hs1⟩
  have hs1' : s1 = b.val[1]! := by rw [hs1, hb 1 (by omega)]
  subst hs1'
  have e1 : Slice.len (b.val[1]!) = Slice.len (b.val[0]!) :=
    UScalar.eq_of_val_eq (by rw [hlen 1 (by omega), hlen 0 (by omega)])
  step
  step as ⟨s2, hs2⟩
  have hs2' : s2 = b.val[2]! := by rw [hs2, hb 2 (by omega)]
  subst hs2'
  have e2 : Slice.len (b.val[2]!) = Slice.len (b.val[0]!) :=
    UScalar.eq_of_val_eq (by rw [hlen 2 (by omega), hlen 0 (by omega)])
  step
  step as ⟨s3, hs3⟩
  have hs3' : s3 = b.val[3]! := by rw [hs3, hb 3 (by omega)]
  subst hs3'
  have e3 : Slice.len (b.val[3]!) = Slice.len (b.val[0]!) :=
    UScalar.eq_of_val_eq (by rw [hlen 3 (by omega), hlen 0 (by omega)])
  step
  split
  · rename_i ne
    have ne : n ≠ 0 := by
      intro e
      have : Slice.len (b.val[0]!) = 0#usize := UScalar.eq_of_val_eq (by rw [hlen 0 (by omega), e]; rfl)
      rw [this] at ne
      simp at ne
    apply WP.spec_mono (sha256_compress_x4_spec_generated c states (b.val[0]!) (b.val[1]!)
      (b.val[2]!) (b.val[3]!) (by rwa [hl 0 (by decide)])
      (by rw [hl 0 (by decide),hl 1 (by decide)]) (by rw [hl 0 (by decide),hl 2 (by decide)])
      (by rw [hl 0 (by decide),hl 3 (by decide)]) (by rwa [hl 0 (by decide)])
      (by rw [hl 0 (by decide)]; omega))
    intro r hr j hj
    apply absorbed_append (hR j hj) (show (b.val[j]!).val.length % 64 = 0 by
      change (b.val[j]!).length % 64 = 0; rwa [hl j hj])
    have eq : [b.val[0]!,b.val[1]!,b.val[2]!,b.val[3]!].get ⟨j,hj⟩ = b.val[j]! := by
      interval_cases j <;> rfl
    have lane := congrFun hr (⟨j,hj⟩ : Fin 4)
    simp only [sha256x4.hashes,eq,hl 0 (by decide)] at lane
    refine lane.trans ((sha256hw.hashBlocks_congr (m := fun i =>
      rind.spec.words (((bv (b.val[j]!).val).drop (64 * i)).take 64)) _ ?_).trans ?_)
    · intro i hi; simp [hi,bv]
    · have len : (b.val[j]!).val.length = n := hl j hj
      simpa only [bv, List.length_map, len, words] using s2n.hashBlocks_eq (words (states.val[j]!).val) (by simp [words]) (bv (b.val[j]!).val)
  · rename_i e
    simp only [WP.spec_ok]
    intro j hj
    have e : n = 0 := by
      by_contra hne
      apply e
      have : Slice.len (b.val[0]!) ≠ 0#usize := fun h => hne (by rw [← hlen 0 (by omega), h]; rfl)
      simpa [bne_iff_ne] using this
    have empty : (b.val[j]!).val = [] := List.length_eq_zero_iff.mp ((hl j hj).trans e)
    simpa only [empty, List.append_nil] using hR j hj

/-- `finish_x4`: two passes, then each lane's digest. -/
theorem finish_x4_spec (c : low.aarch64.cpu.HaveCryptoExt) (P : List U8) (state : Std.Array U32 8#usize)
    (whole padded : Std.Array (Slice U8) 4#usize) (hR : Absorbed sha256.compress sha256.H0 P state)
    (w t : Nat) (hw : w % 64 = 0) (ht : t % 64 = 0) (hws : w < 2 ^ 61) (hts : t < 2 ^ 61)
    (hwl : ∀ j < 4, (whole.val[j]!).length = w) (htl : ∀ j < 4, (padded.val[j]!).length = t) :
    low.aarch64.sha256x8.finish_x4 state whole padded c ⦃ r => ∀ j < 4, bv (r.val[j]!).val =
      ((rind.spec.blocks 64 (bv (P ++ (whole.val[j]!).val ++ (padded.val[j]!).val))).foldl
        sha256.compress sha256.H0).flatMap BitVec.toBEBytes ⦄ := by
  unfold low.aarch64.sha256x8.finish_x4
  have rep (j : Nat) (hj : j < 4) : (Std.Array.repeat 4#usize state).val[j]! = state := by
    change (List.replicate 4 state)[j]! = state
    rw [getElem!_pos _ j (by simp; omega),List.getElem_replicate]
  step with compress_pass_spec c (fun _ => P) _ whole w (fun j hj => by rw [rep j hj]; exact hR)
    hw hws hwl as ⟨first,h1⟩
  step with compress_pass_spec c (fun j => P ++ (whole.val[j]!).val) first padded t h1 ht hts htl as ⟨last,h2⟩
  step as ⟨a, ha⟩
  step with sha256_digest_spec as ⟨d0,hd0⟩
  step as ⟨a2, ha2⟩
  step with sha256_digest_spec as ⟨d1,hd1⟩
  step as ⟨a4, ha4⟩
  step with sha256_digest_spec as ⟨d2,hd2⟩
  step as ⟨a6, ha6⟩
  step with sha256_digest_spec as ⟨d3,hd3⟩
  intro j hj
  rw [← (h2 j hj).1]
  interval_cases j
  · simp [hd0, ha]
  · simp [hd1, ha2]
  · simp [hd2, ha4]
  · simp [hd3, ha6]

theorem slice_zero (l : List U8) (e : Nat) : l.slice 0 e = l.take e := by simp [List.slice]

/-- `finish_group` of lanes of one length: each lane's digest is SHA-256's
of `P`, then the lane, padded and closed by `length`. -/
theorem finish_group_spec (c : low.aarch64.cpu.HaveCryptoExt) (P : List U8) (state : Std.Array U32 8#usize)
    (lanes : Std.Array (Slice U8) 4#usize) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (len : Nat) (hs : len < 2 ^ 61)
    (hl : ∀ j < 4, (lanes.val[j]!).length = len) :
    low.aarch64.sha256x8.finish_group state lanes length c ⦃ r => ∀ j < 4,
      bv (r.val[j]!).val = sha256Finished P (lanes.val[j]!).val length.val ⦄ := by
  have hb : ∀ j (hj : j < 4), lanes.val[j]! = lanes.val[j]'(by simp; omega) := fun j hj => getElem!_pos _ _ _
  unfold low.aarch64.sha256x8.finish_group
  have h0 := hl 0 (by omega)
  step as ⟨l0, hl0⟩
  have hl0' : l0 = lanes.val[0]! := by rw [hl0, hb 0 (by omega)]
  subst hl0'
  step with split_tail_spec (lanes.val[0]!) (N := 64#usize) (L := 8#usize) (by simp) (by scalar_tac)
    (by simp) as ⟨whole, rest0, hwm, hwr, hrl, hpz⟩
  have hwl : whole.length + rest0.length = len := by
    show whole.val.length + rest0.val.length = _
    rw [← List.length_append, hwr]; exact h0
  have hwlen : whole.len.val = whole.length := Slice.len_val whole
  have hwk : ∀ k < 4, whole.len.val ≤ (lanes.val[k]!).length := fun k hk => by
    rw [hwlen, hl k hk]; omega
  have hpk : ∀ (r p : Slice U8) (k : Nat), k < 4 → r.val = (lanes.val[k]!).val.drop whole.len.val →
      p.val = r.val ++ [128#u8] ++ List.replicate (padZeros 64 8 r.length) 0#u8 ++ length.val →
      p.val = (lanes.val[k]!).val.drop whole.length ++ [128#u8] ++
        List.replicate (padZeros 64 8 (len - whole.length)) 0#u8 ++ length.val := by
    intro r p k hk hr hp
    have hrl : r.length = len - whole.length := by
      show r.val.length = _
      rw [hr, List.length_drop, hwlen]
      have := hl k hk
      simp only [Slice.length] at this
      omega
    rw [hp, hrl, hr, hwlen]
  have hrk : ∀ (r : Slice U8), r.length = (lanes.val[0]!).length - whole.len.val →
      r.length + 1 + (8#usize).val ≤ 2 * (64#usize).val := fun r hr => by
    have e1 : r.length = len - whole.length := by rw [hr, hwlen, h0]
    have : r.length + 1 + 8 ≤ 2 * 64 := by omega
    simpa using this
  step as ⟨r0, hr0, hr0l⟩
  step with pad_spec r0 length (N := 64#usize) (L := 8#usize) (by simp) (by scalar_tac) (by simp)
    (hrk r0 hr0l) as ⟨p0, _, hp0⟩
  step as ⟨l1, hl1⟩
  have hl1' : l1 = lanes.val[1]! := by rw [hl1, hb 1 (by omega)]
  subst hl1'
  step as ⟨r1, hr1, hr1l⟩
  step with pad_spec r1 length (N := 64#usize) (L := 8#usize) (by simp) (by scalar_tac) (by simp)
    (hrk r1 (by rw [hr1l, hl 1 (by omega), h0])) as ⟨p1, _, hp1⟩
  step as ⟨l2, hl2⟩
  have hl2' : l2 = lanes.val[2]! := by rw [hl2, hb 2 (by omega)]
  subst hl2'
  step as ⟨r2, hr2, hr2l⟩
  step with pad_spec r2 length (N := 64#usize) (L := 8#usize) (by simp) (by scalar_tac) (by simp)
    (hrk r2 (by rw [hr2l, hl 2 (by omega), h0])) as ⟨p2, _, hp2⟩
  step as ⟨l3, hl3⟩
  have hl3' : l3 = lanes.val[3]! := by rw [hl3, hb 3 (by omega)]
  subst hl3'
  step as ⟨r3, hr3, hr3l⟩
  step with pad_spec r3 length (N := 64#usize) (L := 8#usize) (by simp) (by scalar_tac) (by simp)
    (hrk r3 (by rw [hr3l, hl 3 (by omega), h0])) as ⟨p3, _, hp3⟩
  step as ⟨w0, hw0, hw0l⟩
  step as ⟨w1, hw1, hw1l⟩
  step as ⟨w2, hw2, hw2l⟩
  step as ⟨w3, hw3, hw3l⟩
  have hpv : ∀ j < 4, ((Std.Array.make 4#usize [p0, p1, p2, p3]).val[j]!).val =
      (lanes.val[j]!).val.drop whole.length ++ [128#u8] ++
        List.replicate (padZeros 64 8 (len - whole.length)) 0#u8 ++ length.val := by
    intro j hj
    interval_cases j
    · exact hpk r0 p0 0 (by omega) hr0 hp0
    · exact hpk r1 p1 1 (by omega) hr1 hp1
    · exact hpk r2 p2 2 (by omega) hr2 hp2
    · exact hpk r3 p3 3 (by omega) hr3 hp3
  have hwv : ∀ j < 4, ((Std.Array.make 4#usize [w0, w1, w2, w3]).val[j]!).val =
      (lanes.val[j]!).val.take whole.length := by
    intro j hj
    interval_cases j
    · simpa [slice_zero, hwlen] using hw0
    · simpa [slice_zero, hwlen] using hw1
    · simpa [slice_zero, hwlen] using hw2
    · simpa [slice_zero, hwlen] using hw3
  have h8 : length.val.length = 8 := by simp
  have hpm := pad_mod (N := 64) (L := 8) (len - whole.length) (by norm_num)
  refine WP.spec_mono (finish_x4_spec c P state _ _ hR whole.length
    (len - whole.length + 1 + 8 + padZeros 64 8 (len - whole.length)) hwm (by omega) (by omega)
    (by have := padZeros_lt 64 8 (len - whole.length) (by decide); omega) ?_ ?_) ?_
  · intro j hj
    simp only [Slice.length]
    rw [hwv j hj, List.length_take]
    have := hl j hj
    simp only [Slice.length] at this hwl ⊢
    omega
  · intro j hj
    simp only [Slice.length]
    rw [hpv j hj]
    have := hl j hj
    simp only [List.length_append, List.length_drop, List.length_replicate, List.length_singleton, h8,
      Slice.length] at this hwl ⊢
    omega
  intro r hr j hj
  rw [hr j hj, hwv j hj, hpv j hj, sha256Finished]
  have hm : whole.length ≤ (lanes.val[j]!).val.length := by
    have := hl j hj; simp only [Slice.length] at this hwl ⊢; omega
  have hpz' : padZeros 64 8 (len - whole.length) = padZeros 64 8 (lanes.val[j]!).val.length := by
    rw [← hl j hj]; exact padZeros_sub hwm hm
  rw [hpz']
  simp only [List.append_assoc]
  rw [← List.append_assoc ((lanes.val[j]!).val.take whole.length), List.take_append_drop]

/-- `finish_chunk`'s lane `k`: the message at `min k last`. -/
private theorem index_min (group : Slice (Slice U8)) {last k i : Usize} {kn : Nat} {x : Slice U8}
    (hlast : last.val = group.len.val - 1) (hi : i = core.cmp.impls.OrdUsize.min k last)
    (hk : k.val = kn) {h : i.val < group.val.length} (hx : x = group.val[i.val]) :
    x = group.val[min kn (group.length - 1)]! := by
  rw [hx, ← getElem!_pos group.val i.val h, hi, core.cmp.impls.OrdUsize.min_val, hlast,
    Slice.len_val, hk]

/-- A chunk of up to four messages of one length: each digest is SHA-256's
of `P`, then the message, padded and closed by `length`. -/
theorem finish_chunk_spec (c : low.aarch64.cpu.HaveCryptoExt) (hb : Sha256Blocks) (P : List U8)
    (state : Std.Array U32 8#usize) (group : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hg : group.length ≤ 4)
    (len : Nat) (hs : len < 2 ^ 61) (heq : ∀ j < group.length, (group.val[j]!).length = len) :
    low.aarch64.sha256x8.finish_chunk state group length c ⦃ r => ∀ j < group.length,
      bv (r.val[j]!).val = sha256Finished P (group.val[j]!).val length.val ⦄ := by
  unfold low.aarch64.sha256x8.finish_chunk
  simp only [low.aarch64.sha256x8.SERIAL]
  split
  · rename_i h
    have h2 : group.length ≤ 2 := by scalar_tac
    step with sha256FinishGeneric_spec hb P state group length hR (by omega)
      (fun j hj => by rw [heq j hj]; omega) as ⟨serial, hs⟩
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    step as ⟨a3, ha3⟩
    intro j hj
    have hk : ∀ k (hk : k < 4), (Std.Array.make 4#usize [a, a1, a2, a3]).val[k]! = serial.val[k]! := by
      intro k hk
      interval_cases k
      · simp [ha]
      · simp [ha1]
      · simp [ha2]
      · simp [ha3]
    rw [hk j (by omega)]
    exact hs j hj
  · rename_i h
    have h3 : 2 < group.length := by scalar_tac
    step as ⟨last, hlast⟩
    step as ⟨s0, hs0⟩
    step as ⟨i2, hi2⟩
    step as ⟨s1, hs1⟩
    step as ⟨i3, hi3⟩
    step as ⟨s2, hs2⟩
    step as ⟨i4, hi4⟩
    step as ⟨s3, hs3⟩
    have hlanes : ∀ k (hk : k < 4), (Std.Array.make 4#usize [s0, s1, s2, s3]).val[k]! =
        group.val[min k (group.length - 1)]! := by
      intro k hk
      interval_cases k
      · simp only [Std.Array.make_val, List.getElem!_cons_zero]
        rw [hs0, Nat.min_eq_left (by omega), getElem!_pos group.val 0 (by scalar_tac)]
      · exact index_min group hlast hi2 (by simp) hs1
      · exact index_min group hlast hi3 (by simp) hs2
      · exact index_min group hlast hi4 (by simp) hs3
    apply WP.spec_mono (finish_group_spec c P state _ length hR len hs (fun k hk => by
      rw [hlanes k hk]; exact heq _ (by omega)))
    intro r hr j hj
    rw [hr j (by omega), hlanes j (by omega), Nat.min_eq_left (by omega)]

/-- `finish` of one to eight messages of one length. -/
theorem finish_spec (c : low.aarch64.cpu.HaveCryptoExt) (hb : Sha256Blocks) (P : List U8)
    (state : Std.Array U32 8#usize) (messages : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hl : 1 ≤ messages.length ∧ messages.length ≤ 8)
    (hs : (messages.val[0]!).length < 2 ^ 61)
    (heq : ∀ j < messages.length, (messages.val[j]!).length = (messages.val[0]!).length) :
    low.aarch64.sha256x8.finish state messages length c ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256Finished P (messages.val[j]!).val length.val ⦄ := by
  unfold low.aarch64.sha256x8.finish
  step as ⟨ri, hri1, hri2, hri3⟩
  have hc : core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize ri (Slice.len messages) = ok true := by
    obtain ⟨a, b, e⟩ := ri
    simp only at hri1 hri2 hri3
    subst hri1 hri2 hri3
    simp [core.ops.range.RangeInclusive.contains, core.cmp.impls.PartialOrdUsize.le, liftFun2,
      hl.1, hl.2]
  rw [hc, bind_ok]
  step
  step as ⟨m0, hm0⟩
  have hm0' : m0 = messages.val[0]! := by rw [hm0, getElem!_pos messages.val 0 (by scalar_tac)]
  step with all_of_length_spec messages m0.len (fun i hi => by
    rw [heq i hi, ← hm0', Slice.len_val]) _ 1#usize rfl as ⟨b, hb'⟩
  subst hb'
  step
  step as ⟨i2, hi2⟩
  have hi2v : i2.val = min 4 messages.length := by
    rw [hi2, core.cmp.impls.OrdUsize.min_val, Slice.len_val, low.aarch64.sha256x8.WIDTH]; rfl
  step as ⟨first, second, hfl, hsl, hfv, hsv⟩
  have hml : messages.val.length = messages.length := rfl
  step with finish_chunk_spec c hb P state first length hR (by rw [hfl, hi2v]; omega)
    (messages.val[0]!).length hs (fun j hj => by
      rw [hfv, getElem!_take_lt _ _ _ (by rw [hfl, hi2v] at hj; omega)]
      exact heq j (by rw [hfl, hi2v] at hj; omega)) as ⟨d0, hd0⟩
  step with finish_chunk_spec c hb P state second length hR (by rw [hsl, hi2v]; omega)
    (messages.val[0]!).length hs (fun j hj => by
      rw [hsv, getElem!_drop_add]
      exact heq _ (by rw [hsl, hi2v] at hj; show _ < messages.val.length; omega)) as ⟨d1, hd1⟩
  step as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  step as ⟨a2, ha2⟩
  step as ⟨a3, ha3⟩
  step as ⟨a4, ha4⟩
  step as ⟨a5, ha5⟩
  step as ⟨a6, ha6⟩
  step as ⟨a7, ha7⟩
  intro j hj
  have hk : ∀ k (hk : k < 8), (Std.Array.make 8#usize [a, a1, a2, a3, a4, a5, a6, a7]).val[k]! =
      if k < 4 then d0.val[k]! else d1.val[k - 4]! := by
    intro k hk
    interval_cases k
    · simp [ha]
    · simp [ha1]
    · simp [ha2]
    · simp [ha3]
    · simp [ha4]
    · simp [ha5]
    · simp [ha6]
    · simp [ha7]
  rw [hk j (by omega)]
  split
  · rename_i hj4
    have := hd0 j (by rw [hfl, hi2v]; omega)
    rwa [hfv, getElem!_take_lt _ _ _ (by rw [hi2v]; omega)] at this
  · rename_i hj4
    have := hd1 (j - 4) (by rw [hsl, hi2v]; omega)
    rwa [hsv, getElem!_drop_add, hi2v, show min 4 messages.length + (j - 4) = j by omega] at this

/-- `sha256_finish_x8` of one to eight messages of one length, from a hash
value that has absorbed `P`: each lane's digest is SHA-256's of `P`, then its
message, padded and closed by `length`. -/
theorem sha256FinishX8_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (messages : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hl : 1 ≤ messages.length ∧ messages.length ≤ 8)
    (heq : ∀ j < messages.length, (messages.val[j]!).length = (messages.val[0]!).length)
    (hs : (messages.val[0]!).length < 2 ^ 61) :
    low.aarch64.sha256x8.sha256_finish_x8 state messages length ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256Finished P (messages.val[j]!).val length.val ⦄ := by
  obtain ⟨c, hc⟩ := hb.crypto
  unfold low.aarch64.sha256x8.sha256_finish_x8
  rw [hc, bind_ok]
  cases c
  · exact sha256FinishGeneric_spec hb P state messages length hR hl.2 (fun j hj => by rw [heq j hj]; omega)
  · rename_i token
    exact finish_spec token hb P state messages length hR hl hs heq
-- END aarch64

/-- The eight-way SHA-256 finish needs no more of the CPU than
`Sha256Blocks` states. -/
structure Glue : Prop where

/-- `Sha256State::finish_x8` is SHA-256 of what the state has absorbed, then
each message. -/
theorem finish_x8_spec (_hg : Glue) (hb : Sha256Blocks) (_h3 : RunsSha3) (P : List U8)
    (s : mid.sha2.Sha256State) (messages : Slice (Slice U8)) (hs : Sha256Absorbed P s)
    (hl : 1 ≤ messages.length ∧ messages.length ≤ 8)
    (heq : ∀ j < messages.length, (messages.val[j]!).length = (messages.val[0]!).length)
    (hlen : 8 * (P.length + (messages.val[0]!).length) ≤ U64.max)
    /- armv7: (h32 : (messages.val[0]!).length < 2 ^ 32) -/ :
    mid.sha2.Sha256State.finish_x8 s messages ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256.hash (bv (P ++ (messages.val[j]!).val)) ⦄ := by
  obtain ⟨⟨hh, hP⟩, hn⟩ := hs
  unfold mid.sha2.Sha256State.finish_x8
  step as ⟨m0, hm0⟩
  have hm0' : m0 = messages.val[0]! := by rw [hm0, getElem!_pos messages.val 0 (by scalar_tac)]
  have hml : m0.len.val = m0.length := by simp [Slice.len]
  step with sha256_length_spec P s m0.len hn (by rw [hml, hm0']; omega) as ⟨l, bits, hbits, hlv⟩
  simp only [hb.held, bind_ok]
  apply WP.spec_mono (sha256FinishX8_spec hb P s.h messages l ⟨hh, hP⟩ hl heq /- armv7: (fun i hi => by rw [heq i hi]; exact h32) -/
    -- BEGIN aarch64
    (by scalar_tac)
    -- END aarch64
    )
  intro r hr j hj
  rw [hr j hj, sha256Finished, hlv,
    pad_bv P (messages.val[j]!).val bits hP (by rw [hbits, hml, hm0', ← heq j hj]),
    sha256.hash, rind.exec.bytesBE_eq]

end rind.aarch64.SlhDsaGlue
