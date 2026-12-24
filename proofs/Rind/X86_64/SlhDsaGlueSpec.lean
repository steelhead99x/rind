module
public import Rind.X86_64.SlhDsa.Funs
public import Rind.X86_64.Sha256x8Bridge
import Rind.Bytes
import Rind.Loop
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.slhdsa

/-! Aeneas translates SLH-DSA's eight-way SHA-256 finish: the serial loop,
and on CPUs with AVX2 but not the SHA extensions the eight-lane path down to
the compression's assembly, which `Sha256x8Proof` proves. -/

namespace rind.x86_64.SlhDsaGlue

/-! ## The serial loop -/

/-- `finish_each` hashes each message from `j` on, up to eight, and leaves
the digests before `j`. -/
theorem finish_each_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (messages : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) :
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
      step with sha256_finish_spec hb P state message length hR as ⟨digest, hd⟩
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
    (hR : Absorbed sha256.compress sha256.H0 P state) (hl : messages.length ≤ 8) :
    low.generic.sha256x8.sha256_finish_x8 state messages length ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256Finished P (messages.val[j]!).val length.val ⦄ := by
  unfold low.generic.sha256x8.sha256_finish_x8
  apply WP.spec_mono (finish_each_spec hb P state messages length hR _ 0#usize _ rfl)
  intro r hr j hj
  exact (hr j (by omega)).1 (by simp) hj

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

/-! ## Eight lanes with AVX2 -/

/-- `finish_avx2`'s lane `j`: message `j`, or the last for lanes past them. -/
def lane (messages : Slice (Slice U8)) (j : Nat) : Slice U8 :=
  messages.val[min j (messages.length - 1)]!

theorem lane_eq (messages : Slice (Slice U8)) (j : Nat) (hj : j < messages.length) :
    lane messages j = messages.val[j]! := by
  rw [lane, Nat.min_eq_left (by omega)]

theorem length_lane (messages : Slice (Slice U8)) (hl : 1 ≤ messages.length)
    (heq : ∀ j < messages.length, (messages.val[j]!).length = (messages.val[0]!).length) (j : Nat) :
    (lane messages j).length = (messages.val[0]!).length := by
  rw [lane]
  exact heq _ (by omega)

/-- `TABLE` is the table the assembly is proven against. -/
theorem table_bv : low.x86_64.sha256x8.TABLE.val.map (·.bv) = sha256x8.table := by
  unfold low.x86_64.sha256x8.TABLE
  decide +kernel

private theorem map_get! {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) {l : List α} {j : Nat}
    (hj : j < l.length) : (l.map f)[j]! = f l[j]! := by
  rw [getElem!_pos (l.map f) j (by simpa using hj), getElem!_pos l j hj, List.getElem_map]

/-- `sha256_compress_x8_avx2` compresses each lane's block into its chaining value. -/
theorem compress_x8_spec (s : Std.Array (Std.Array U32 8#usize) 8#usize)
    (b : Std.Array (Std.Array U8 64#usize) 8#usize) (token : low.x86_64.cpu.HaveAvx2) :
    low.x86_64.sha256x8.sha256_compress_x8_avx2 s b token ⦃ r => ∀ j : Fin 8,
      r.val[j.val]!.val.map UScalar.bv =
        sha256.compress ((s[j.val]'(by simp)).val.map UScalar.bv)
          ((b[j.val]'(by simp)).val.map UScalar.bv) ⦄ := by
  unfold low.x86_64.sha256x8.sha256_compress_x8_avx2
  apply WP.spec_mono (sha256x8.compress_spec s b _ table_bv)
  intro r hr j
  have h := congrArg (·[j.val]!) hr
  rw [map_get! _ (by simp), map_get! _ (by simp), getElem!_pos (List.range 8) j.val (by simp),
    List.getElem_range, map_get! _ (by simp), map_get! _ (by simp)] at h
  rw [h, getElem!_pos s.val j.val (by simp), getElem!_pos b.val j.val (by simp)]
  rfl

theorem compress_lane (s r : Std.Array (Std.Array U32 8#usize) 8#usize)
    (b : Std.Array (Std.Array U8 64#usize) 8#usize)
    (hr : ∀ j : Fin 8, r.val[j.val]!.val.map UScalar.bv =
      sha256.compress ((s[j.val]'(by simp)).val.map UScalar.bv) ((b[j.val]'(by simp)).val.map UScalar.bv))
    (j : Nat) (hj : j < 8) :
    words (r.val[j]!).val =
      (rind.spec.blocks 64 (bv (b.val[j]!).val)).foldl sha256.compress (words (s.val[j]!).val) := by
  rw [blocks_single 64 (by norm_num) _ (by simp [bv]), List.foldl_cons, List.foldl_nil]
  have := hr ⟨j, hj⟩
  simp only at this
  rw [words, this, words, bv]
  congr 2
  · rw [getElem!_pos s.val j (by simp; omega)]; rfl
  · rw [getElem!_pos b.val j (by simp; omega)]; rfl

/-- `gather` copies each lane's block at byte `start`, from lane `j` on. -/
theorem gather_spec (lanes : Std.Array (Slice U8) 8#usize) (start : Usize)
    (hs : ∀ i < 8, start.val + 64 ≤ (lanes.val[i]!).length) :
    ∀ (n : Nat) (j : Usize) (blocks : Std.Array (Std.Array U8 64#usize) 8#usize), 8 - j.val = n →
    low.x86_64.sha256x8.gather lanes start blocks j ⦃ r => ∀ i < 8,
      (j.val ≤ i → (r.val[i]!).val = ((lanes.val[i]!).val.drop start.val).take 64) ∧
      (i < j.val → r.val[i]! = blocks.val[i]!) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro j blocks hn
    rw [low.x86_64.sha256x8.gather, ite_eq_right (by scalar_tac)]
    simp only [WP.spec_ok]
    exact fun i hi => ⟨fun h => by omega, by simp⟩
  | succ n ih =>
    intro j blocks hn
    have hj8 : j.val < 8 := by omega
    rw [low.x86_64.sha256x8.gather, ite_eq_left (by scalar_tac)]
    have hlj : lanes.val[j.val]! = lanes.val[j.val]'(by simp; omega) := getElem!_pos _ _ _
    have hsj := hs j.val hj8
    step as ⟨a, back, ha, hback⟩
    step as ⟨sa, sback, hsv, hsback⟩
    step as ⟨l, hl⟩
    have hll : start.val + 64 ≤ l.length := by rw [hl, ← hlj]; exact hsj
    step as ⟨e, he⟩
    step as ⟨s2, hs2, hs2l⟩
    have hsal : sa.length = s2.length := by
      show sa.val.length = s2.val.length
      rw [hsv, ← Slice.length, hs2l, he]; simp
    step as ⟨s3, hs3⟩
    step as ⟨j1, hj1⟩
    apply WP.spec_mono (ih j1 _ (by omega))
    intro r hr i hi
    obtain ⟨hr1, hr2⟩ := hr i hi
    refine ⟨fun hji => ?_, fun hij => ?_⟩
    · by_cases hij : i = j.val
      · subst hij
        rw [hr2 (by omega), hback, Std.Array.set_val_eq, rind.Loop.getElem!_set_self _ _ _ (by simp; omega),
          hsback, Std.Array.from_slice_val _ _ (by rw [hs3, ← Slice.length, ← hsal, Slice.length, hsv]; simp),
          hs3, hs2, hl, ← hlj, he]
        simp [List.slice]
      · exact hr1 (by omega)
    · rw [hr2 (by omega), hback, Std.Array.set_val_eq, rind.Loop.getElem!_set_ne _ _ _ _ (by omega)]

/-- `compress_whole` compresses each lane's blocks from byte `start` to
`whole`. -/
theorem compress_whole_spec (P : List U8) (lanes : Std.Array (Slice U8) 8#usize)
    (token : low.x86_64.cpu.HaveAvx2) (whole : Usize)
    (hw : whole.val % 64 = 0) (hlen : ∀ j < 8, whole.val ≤ (lanes.val[j]!).length) :
    ∀ (n : Nat) (start : Usize) (states : Std.Array (Std.Array U32 8#usize) 8#usize),
    whole.val - start.val ≤ n → start.val % 64 = 0 → start.val ≤ whole.val →
    (∀ j < 8, Absorbed sha256.compress sha256.H0 (P ++ (lanes.val[j]!).val.take start.val)
      (states.val[j]!)) →
    low.x86_64.sha256x8.compress_whole states lanes start whole token ⦃ r => ∀ j < 8,
      Absorbed sha256.compress sha256.H0 (P ++ (lanes.val[j]!).val.take whole.val) (r.val[j]!) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro start states hn hs hsw hm
    rw [low.x86_64.sha256x8.compress_whole, ite_eq_right (by scalar_tac)]
    simp only [WP.spec_ok]
    have : start.val = whole.val := by omega
    rw [← this]
    exact hm
  | succ n ih =>
    intro start states hn hs hsw hm
    rw [low.x86_64.sha256x8.compress_whole]
    split
    · rename_i hlt
      have h64 : start.val + 64 ≤ whole.val := by scalar_tac
      have hc : ∀ j < 8, start.val + 64 ≤ (lanes.val[j]!).length := fun j hj => by
        have := hlen j hj; omega
      step with gather_spec lanes start hc _ 0#usize _ rfl as ⟨blocks, hblocks⟩
      step with compress_x8_spec states blocks token as ⟨states1, hs1⟩
      step as ⟨start1, hstart1⟩
      refine ih start1 states1 (by omega) (by omega) (by omega) ?_
      intro j hj
      have hb : (blocks.val[j]!).val = ((lanes.val[j]!).val.drop start.val).take 64 :=
        (hblocks j hj).1 (by simp)
      have := absorbed_append (hm j hj) (b := ((lanes.val[j]!).val.drop start.val).take 64)
        (by have := hc j hj; simp only [Slice.length] at this
            rw [List.length_take, List.length_drop]; omega)
        (by rw [compress_lane states states1 _ hs1 j hj, hb])
      rwa [List.append_assoc, ← List.take_add, ← hstart1] at this
    · rename_i hge
      simp only [WP.spec_ok]
      have : start.val = whole.val := by scalar_tac
      rw [← this]
      exact hm

/-- `as_flattened_mut` writes array `j` back from bytes `j N` on. -/
theorem flattened_back_spec {N : Usize} (s : Slice (Std.Array U8 N))
    (h : (s.val.flatMap (·.val)).length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened_mut s ⦃ f back => f.val = s.val.flatMap (·.val) ∧
      ∀ t : Slice U8, t.length = s.length * N.val → (back t).length = s.length ∧
        ∀ j < s.length, ((back t).val[j]!).val = (t.val.drop (j * N.val)).take N.val ⦄ := by
  unfold core.slice.SliceArray.as_flattened_mut
  simp only
  rw [dite_eq_left_of_eq_true (eq_true h)]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  refine ⟨by simp, fun t ht => ⟨by simp [Slice.length], fun j hj => ?_⟩⟩
  have hj' : j < s.val.length := hj
  simp only [Slice.from_val, List.getElem!_eq_getElem?_getD, List.getElem?_mapIdx,
    List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]
  rw [Std.Array.from_slice_val _ _ (by
    simp only [Slice.from_val, List.length_take, List.length_drop]
    have : t.val.length = s.val.length * N.val := ht
    have : (j + 1) * N.val ≤ s.val.length * N.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    omega)]
  simp only [Slice.from_val]

/-- `pad` leaves the padded bytes, then zeros, in its two blocks. -/
theorem pad_last_spec (rest : Slice U8) (length : Std.Array U8 8#usize)
    (hr : rest.length + 1 + 8 ≤ 2 * 64) :
    low.generic.blockwise.pad rest length (Std.Array.repeat 2#usize (Std.Array.repeat 64#usize 0#u8))
      ⦃ s l => ∀ b < 2, (l.val[b]!).val =
        ((s.val ++ List.replicate (128 - s.val.length) 0#u8).drop (b * 64)).take 64 ⦄ := by
  unfold low.generic.blockwise.pad
  have hlen : rest.len.val = rest.length := by simp [Slice.len, Slice.length]
  have hpad := padded_eq (N := 64) (L := 8) (n := rest.length) (by norm_num) (by norm_num) hr
  have hP2 := padded_le (N := 64) (L := 8) (n := rest.length) (by norm_num) (by norm_num) hr
  have hzero : (Std.Array.repeat 2#usize (Std.Array.repeat 64#usize 0#u8)).val.flatMap (·.val) =
      List.replicate 128 0#u8 := by
    simp only [Std.Array.repeat, Std.Array.from_val]
    simp [List.replicate_succ]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  apply WP.spec_bind (Pₘ := fun (padded : Usize) =>
    padded.val = rest.length + 1 + 8 + padZeros 64 8 rest.length)
  · have hd : rest.length / 64 ≤ 1 :=
      Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    have hxN : rest.length / 64 * 64 ≤ 64 :=
      (Nat.mul_le_mul_right _ hd).trans (by simp)
    split
    · rename_i hc
      have hc' : rest.length % 64 + 1 + 8 ≤ 64 := by
        have := hc; simp only [UScalar.le_equiv] at this; simp only [hlen] at *; scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      rw [hz, hy, hx, hlen, ← hpad, ite_eq_left hc']
    · rename_i hc
      have hc' : ¬ rest.length % 64 + 1 + 8 ≤ 64 := by
        have := hc; simp only [UScalar.le_equiv] at this; simp only [hlen] at *; scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨w, hw⟩
      step as ⟨z, hz⟩
      rw [hz, hy, hx, hlen, hw, ← hpad, ite_eq_right hc']
  · intro padded hP
    step as ⟨s, tsb, hs, htsb⟩
    step with flattened_back_spec s (by rw [hs, hzero]; simp; scalar_tac) as ⟨s1, afb, hs1, hafb⟩
    have hs1v : s1.val = List.replicate 128 0#u8 := by rw [hs1, hs, hzero]
    step as ⟨last1, imb, hl1, hl1l, himb⟩
    step as ⟨s2, imb1, hs2, hs2l, himb1⟩
    step as ⟨s3, hs3⟩
    step as ⟨last3, hlast3⟩
    step as ⟨i6, hi6⟩
    have hl3 : last3.length = padded.val := by
      show last3.val.length = _
      rw [hlast3, Slice.set_val_eq, List.length_set, himb1, List.length_setSlice!]
      exact hl1l
    step as ⟨s4, imb2, hs4, hs4l, himb2⟩
    step as ⟨s5, hs5⟩
    have hs5l : s5.length = 8 := by rw [hs5]; simp
    have hs45 : s4.length = s5.length := by rw [hs4l, hs5l, hl3, hi6]; omega
    step as ⟨s6, hs6⟩
    have hl4 : (imb2 s6).val.length = padded.val := by
      rw [himb2, List.length_setSlice!]; exact hl3
    intro b hb
    have hsl : s.length = 2 := by show s.val.length = 2; rw [hs]; simp
    have ht : (imb (imb2 s6)).length = s.length * 64 := by
      show (imb (imb2 s6)).val.length = _
      rw [himb, List.length_setSlice!, hs1v, hsl]; simp
    obtain ⟨hal, hae⟩ := hafb _ ht
    rw [htsb, Std.Array.from_slice_val _ _ (by show (afb _).length = 2; rw [hal, hsl]),
      hae b (by omega), himb, hs1v, rind.spec.setSlice!_zero _ _ (by simp; omega),
      List.drop_replicate]

/-- Lane `j`'s rest after `whole`, padded. -/
def padBytes (lanes : Std.Array (Slice U8) 8#usize) (whole : Nat) (length : Std.Array U8 8#usize)
    (j : Nat) : List U8 :=
  (lanes.val[j]!).val.drop whole ++ [128#u8] ++
    List.replicate (padZeros 64 8 ((lanes.val[j]!).val.drop whole).length) 0#u8 ++ length.val

/-- Two zeroed blocks. -/
abbrev zeroBlocks : Std.Array (Std.Array U8 64#usize) 2#usize :=
  Std.Array.repeat 2#usize (Std.Array.repeat 64#usize 0#u8)

/-- `pad_lanes` pads each lane's rest after `whole` into its zeroed blocks,
from lane `j` on, and returns how many blocks the padding fills. -/
theorem pad_lanes_spec (lanes : Std.Array (Slice U8) 8#usize) (whole : Usize)
    (length : Std.Array U8 8#usize) (len : Nat) (hlen : ∀ j < 8, (lanes.val[j]!).length = len)
    (hw : whole.val ≤ len) (hr : len - whole.val + 1 + 8 ≤ 2 * 64) :
    ∀ (n : Nat) (j : Usize) (padded : Std.Array (Std.Array (Std.Array U8 64#usize) 2#usize) 8#usize)
      (tails : Usize), 8 - j.val = n → (∀ i < 8, j.val ≤ i → padded.val[i]! = zeroBlocks) →
    low.x86_64.sha256x8.pad_lanes lanes whole length padded j tails ⦃ r =>
      (∀ i < 8, i < j.val → r.2.val[i]! = padded.val[i]!) ∧
      (∀ i < 8, j.val ≤ i → ∀ b < 2, ((r.2.val[i]!).val[b]!).val =
        ((padBytes lanes whole.val length i ++ List.replicate
          (128 - (padBytes lanes whole.val length i).length) 0#u8).drop (b * 64)).take 64) ∧
      ((j.val < 8 ∨ tails.val * 64 = len - whole.val + 1 + 8 + padZeros 64 8 (len - whole.val)) →
        r.1.val * 64 = len - whole.val + 1 + 8 + padZeros 64 8 (len - whole.val)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro j padded tails hn _
    rw [low.x86_64.sha256x8.pad_lanes, ite_eq_right (by scalar_tac)]
    simp only [WP.spec_ok]
    exact ⟨fun i hi _ => by simp, fun i hi hji => by omega, fun h => h.resolve_left (by omega)⟩
  | succ n ih =>
    intro j padded tails hn hz
    have hj8 : j.val < 8 := by omega
    rw [low.x86_64.sha256x8.pad_lanes, ite_eq_left (by scalar_tac)]
    have hlj : lanes.val[j.val]! = lanes.val[j.val]'(by simp; omega) := getElem!_pos _ _ _
    step as ⟨ln, hln⟩
    have hwl : whole.val ≤ ln.length := by rw [hln, ← hlj, hlen j.val hj8]; exact hw
    step as ⟨rest, hrest, hrestl⟩
    have hrl : rest.length = len - whole.val := by
      rw [hrestl, hln, ← hlj, hlen j.val hj8]
    step as ⟨a, back, ha, hback⟩
    have ha0 : a = zeroBlocks := by
      rw [ha, ← getElem!_pos padded.val j.val (by simp; omega)]
      exact hz j.val hj8 le_rfl
    subst ha0
    step with WP.spec_and (pad_spec rest length (N := 64#usize) (L := 8#usize) (by simp)
      (by scalar_tac) (by simp) (by rw [hrl]; simpa using hr))
      (pad_last_spec rest length (by rw [hrl]; omega)) as ⟨p, l, hpv, hlb⟩
    step as ⟨tails1, htails1⟩
    step as ⟨j1, hj1⟩
    have hpb : p.val = padBytes lanes whole.val length j.val := by
      rw [hpv, padBytes, hlj, ← hln, ← hrest]
    have hpl : p.val.length = len - whole.val + 1 + 8 + padZeros 64 8 (len - whole.val) := by
      have hrl' : rest.val.length = len - whole.val := hrl
      have h8 : length.val.length = 8 := by simp
      rw [hpv]
      simp only [List.length_append, List.length_replicate, List.length_singleton, Slice.length, hrl', h8]
      omega
    have ht1 : tails1.val * 64 = len - whole.val + 1 + 8 + padZeros 64 8 (len - whole.val) := by
      have hm := pad_mod (N := 64) (L := 8) (len - whole.val) (by norm_num)
      have hpl' : p.len.val = p.val.length := by simp [Slice.len]
      rw [htails1, hpl', hpl]
      omega
    apply WP.spec_mono (ih j1 (back l) tails1 (by omega) (fun i hi hji => by
      rw [hback, Std.Array.set_val_eq, rind.Loop.getElem!_set_ne _ _ _ _ (by omega)]
      exact hz i hi (by omega)))
    intro r ⟨hr1, hr2, hr3⟩
    refine ⟨fun i hi hij => ?_, fun i hi hji b hb => ?_, fun _ => hr3 (Or.inr ht1)⟩
    · rw [hr1 i hi (by omega), hback, Std.Array.set_val_eq, rind.Loop.getElem!_set_ne _ _ _ _ (by omega)]
    · by_cases hij : i = j.val
      · subst hij
        have h1 : (back l).val[j.val]! = l := by
          rw [hback, Std.Array.set_val_eq, rind.Loop.getElem!_set_self _ _ _ (by simp; omega)]
        rw [hr1 j.val hi (by omega), h1, hlb b hb, hpb]
      · exact hr2 i hi (by omega) b hb

/-- The tail loop's gather: block `block` of each lane of `padded`. -/
theorem tail_gather_spec (padded : Std.Array (Std.Array (Std.Array U8 64#usize) 2#usize) 8#usize)
    (block : Usize) (hb : block.val < 2) (blocks : Std.Array (Std.Array U8 64#usize) 8#usize) :
    low.x86_64.sha256x8.finish_padded_loop0_loop0 { start := 0#usize, «end» := 8#usize } padded block
      blocks ⦃ r => ∀ i < 8, r.val[i]! = (padded.val[i]!).val[block.val]! ⦄ := by
  unfold low.x86_64.sha256x8.finish_padded_loop0_loop0
  refine rind.Loop.range_loop 8 (fun k (bl : Std.Array (Std.Array U8 64#usize) 8#usize) =>
    ∀ i < k, bl.val[i]! = (padded.val[i]!).val[block.val]!) _ ?_ { start := 0#usize, «end» := 8#usize }
    blocks (by simp) (by simp) (fun i hi => by simp at hi)
  intro it bl he hs hinv
  unfold low.x86_64.sha256x8.finish_padded_loop0_loop0.body
  by_cases hlt : it.start.val < it.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
    subst ho
    have hs8 : it.start.val < 8 := by omega
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    step as ⟨bl1, hbl1⟩
    refine ⟨by rw [hen, he], hst, hs8, fun i hi => ?_⟩
    rw [hbl1, Std.Array.set_val_eq]
    by_cases e : i = it.start.val
    · subst e
      rw [rind.Loop.getElem!_set_self _ _ _ (by simp; omega), ha1, ha,
        ← getElem!_pos padded.val it.start.val (by simp; omega), ← getElem!_pos _ block.val (by simp; omega)]
    · rw [rind.Loop.getElem!_set_ne _ _ _ _ (Ne.symm e)]
      exact hinv i (by omega)
  · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, _⟩
    subst ho
    simp only [WP.spec_ok]
    intro i hi
    exact hinv i (by omega)

/-- `finish_padded`'s first loop compresses blocks `block` to `tails` of each
lane of `padded`. -/
theorem tail_blocks_spec (padded : Std.Array (Std.Array (Std.Array U8 64#usize) 2#usize) 8#usize)
    (token : low.x86_64.cpu.HaveAvx2) (X T : Nat → List U8) (tails : Usize) (ht2 : tails.val ≤ 2)
    (hT : ∀ j < 8, (T j).length = tails.val * 64)
    (hlast : ∀ j < 8, ∀ b < tails.val, ((padded.val[j]!).val[b]!).val = ((T j).drop (b * 64)).take 64)
    (states : Std.Array (Std.Array U32 8#usize) 8#usize)
    (hm : ∀ j < 8, Absorbed sha256.compress sha256.H0 (X j) (states.val[j]!)) :
    low.x86_64.sha256x8.finish_padded_loop0 { start := 0#usize, «end» := tails } states padded token
      ⦃ r => ∀ j < 8, Absorbed sha256.compress sha256.H0 (X j ++ T j) (r.val[j]!) ⦄ := by
  unfold low.x86_64.sha256x8.finish_padded_loop0
  have hpost : ∀ r : Std.Array (Std.Array U32 8#usize) 8#usize,
      (∀ j < 8, Absorbed sha256.compress sha256.H0 (X j ++ (T j).take (tails.val * 64)) (r.val[j]!)) →
      ∀ j < 8, Absorbed sha256.compress sha256.H0 (X j ++ T j) (r.val[j]!) := by
    intro r hr j hj
    have := hr j hj
    rwa [List.take_of_length_le (by rw [hT j hj])] at this
  apply WP.spec_mono _ hpost
  refine rind.Loop.range_loop tails.val (fun k (st : Std.Array (Std.Array U32 8#usize) 8#usize) =>
    ∀ j < 8, Absorbed sha256.compress sha256.H0 (X j ++ (T j).take (k * 64)) (st.val[j]!))
    _ ?_ { start := 0#usize, «end» := tails } states rfl (by simp) (fun j hj => by simpa using hm j hj)
  intro it st he hs hinv
  unfold low.x86_64.sha256x8.finish_padded_loop0.body
  by_cases hlt : it.start.val < it.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
    subst ho
    have hbt : it.start.val < tails.val := by omega
    step with tail_gather_spec padded it.start (by omega) _ as ⟨blocks, hblocks⟩
    step with compress_x8_spec st blocks token as ⟨st1, hst1⟩
    refine ⟨by rw [hen, he], hst, hbt, fun j hj => ?_⟩
    have hbj : (blocks.val[j]!).val = ((T j).drop (it.start.val * 64)).take 64 := by
      rw [hblocks j hj]
      exact hlast j hj it.start.val hbt
    have := absorbed_append (hinv j hj) (b := ((T j).drop (it.start.val * 64)).take 64)
      (by rw [List.length_take, List.length_drop, hT j hj]; omega)
      (by rw [compress_lane _ _ _ hst1 j hj, hbj])
    rwa [List.append_assoc, ← List.take_add, show it.start.val * 64 + 64 = (it.start.val + 1) * 64 by ring,
      ← hst] at this
  · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, _⟩
    subst ho
    simp only [WP.spec_ok]
    intro j hj
    have := hinv j hj
    rwa [show it.start.val = tails.val by omega] at this

/-- `finish_padded`'s second loop serializes each lane. -/
theorem digests_spec (states : Std.Array (Std.Array U32 8#usize) 8#usize)
    (digests : Std.Array (Std.Array U8 32#usize) 8#usize) :
    low.x86_64.sha256x8.finish_padded_loop1 { start := 0#usize, «end» := 8#usize } states digests
      ⦃ r => ∀ i < 8, bv (r.val[i]!).val = (words (states.val[i]!).val).flatMap BitVec.toBEBytes ⦄ := by
  unfold low.x86_64.sha256x8.finish_padded_loop1
  refine rind.Loop.range_loop 8 (fun k (d : Std.Array (Std.Array U8 32#usize) 8#usize) =>
    ∀ i < k, bv (d.val[i]!).val = (words (states.val[i]!).val).flatMap BitVec.toBEBytes)
    _ ?_ { start := 0#usize, «end» := 8#usize } digests (by simp) (by simp) (fun i hi => by simp at hi)
  intro it d he hs hinv
  unfold low.x86_64.sha256x8.finish_padded_loop1.body
  by_cases hlt : it.start.val < it.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
    subst ho
    have hs8 : it.start.val < 8 := by omega
    step as ⟨s, hsv⟩
    step with sha256_digest_spec s as ⟨a, ha⟩
    step as ⟨d1, hd1⟩
    refine ⟨by rw [hen, he], hst, hs8, fun i hi => ?_⟩
    rw [hd1, Std.Array.set_val_eq]
    by_cases e : i = it.start.val
    · subst e
      rw [rind.Loop.getElem!_set_self _ _ _ (by simp; omega), ha, hsv,
        ← getElem!_pos states.val it.start.val (by simp; omega)]
    · rw [rind.Loop.getElem!_set_ne _ _ _ _ (Ne.symm e)]
      exact hinv i (by omega)
  · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, _⟩
    subst ho
    simp only [WP.spec_ok]
    intro i hi
    exact hinv i (by omega)

/-- `finish_avx2`'s lane `k`: the message at `min k last`. -/
private theorem index_min (messages : Slice (Slice U8)) {last k i : Usize} {kn : Nat} {x : Slice U8}
    (hlast : last.val = messages.len.val - 1) (hi : i = core.cmp.impls.OrdUsize.min k last)
    (hk : k.val = kn) {h : i.val < messages.val.length} (hx : x = messages.val[i.val]) :
    x = lane messages kn := by
  rw [hx, ← getElem!_pos messages.val i.val h, hi, core.cmp.impls.OrdUsize.min_val, hlast,
    Slice.len_val, hk, lane]

/-- `finish_avx2` of messages of one length. -/
theorem finishAvx2_spec (P : List U8) (state : Std.Array U32 8#usize) (messages : Slice (Slice U8))
    (length : Std.Array U8 8#usize) (token : low.x86_64.cpu.HaveAvx2)
    (hR : Absorbed sha256.compress sha256.H0 P state)
    (hl : 1 ≤ messages.length ∧ messages.length ≤ 8)
    (heq : ∀ j < messages.length, (messages.val[j]!).length = (messages.val[0]!).length) :
    low.x86_64.sha256x8.finish_avx2 state messages length token ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256Finished P (messages.val[j]!).val length.val ⦄ := by
  unfold low.x86_64.sha256x8.finish_avx2
  step as ⟨m0, hm0⟩
  have hm0' : m0 = messages.val[0]! := by rw [hm0, getElem!_pos messages.val 0 (by scalar_tac)]
  step
  step with all_of_length_spec messages m0.len (fun i hi => by
    rw [heq i hi, ← hm0', Slice.len_val]) _ 1#usize rfl as ⟨b, hb⟩
  subst hb
  step
  step as ⟨last, hlast⟩
  step as ⟨i2, hi2⟩
  step as ⟨s1, hs1⟩
  step as ⟨i3, hi3⟩
  step as ⟨s2, hs2⟩
  step as ⟨i4, hi4⟩
  step as ⟨s3, hs3⟩
  step as ⟨i5, hi5⟩
  step as ⟨s4, hs4⟩
  step as ⟨i6, hi6⟩
  step as ⟨s5, hs5⟩
  step as ⟨i7, hi7⟩
  step as ⟨s6, hs6⟩
  step as ⟨i8, hi8⟩
  step as ⟨s7, hs7⟩
  set lanes : Std.Array (Slice U8) 8#usize := Std.Array.make 8#usize [m0, s1, s2, s3, s4, s5, s6, s7]
    with hlanes_def
  have hlanes : ∀ j < 8, lanes.val[j]! = lane messages j := by
    intro j hj
    rw [hlanes_def, Std.Array.make_val]
    interval_cases j
    · rw [lane, Nat.min_eq_left (by omega), ← hm0']; rfl
    · exact index_min messages hlast hi2 (by simp) hs1
    · exact index_min messages hlast hi3 (by simp) hs2
    · exact index_min messages hlast hi4 (by simp) hs3
    · exact index_min messages hlast hi5 (by simp) hs4
    · exact index_min messages hlast hi6 (by simp) hs5
    · exact index_min messages hlast hi7 (by simp) hs6
    · exact index_min messages hlast hi8 (by simp) hs7
  have hlen : ∀ j < 8, (lanes.val[j]!).length = m0.length := fun j hj => by
    rw [hlanes j hj, hm0']; exact length_lane messages hl.1 heq j
  step with split_tail_spec m0 (N := 64#usize) (L := 8#usize) (by simp) (by scalar_tac) (by simp)
    as ⟨whole, rest0, hwm, hwr, hrl, hpz⟩
  have hwl : whole.length + rest0.length = m0.length := by
    show whole.val.length + rest0.val.length = m0.val.length
    rw [← hwr, List.length_append]
  have hwlen : whole.len.val = whole.length := Slice.len_val whole
  have hrep : ∀ j < 8, (Std.Array.repeat 8#usize state).val[j]! = state := by
    intro j hj
    have : (Std.Array.repeat 8#usize state).val = List.replicate 8 state := rfl
    rw [this, getElem!_pos _ j (by simp; omega), List.getElem_replicate]
  step with compress_whole_spec P lanes token whole.len (by rw [hwlen]; exact hwm)
    (fun j hj => by rw [hlen j hj, hwlen]; omega) _ 0#usize (Std.Array.repeat 8#usize state) le_rfl
    (by simp) (by simp)
    (fun j hj => by rw [hrep j hj]; simpa using hR) as ⟨states1, hst1⟩
  step with pad_lanes_spec lanes whole.len length m0.length hlen (by rw [hwlen]; omega)
    (by rw [hwlen]; omega) _ 0#usize
    (Std.Array.repeat 8#usize (Std.Array.repeat 2#usize (Std.Array.repeat 64#usize 0#u8))) 0#usize rfl
    (fun i hi _ => by
      have : (Std.Array.repeat 8#usize zeroBlocks).val = List.replicate 8 zeroBlocks := rfl
      rw [this, getElem!_pos _ i (by simp; omega), List.getElem_replicate]) as ⟨tails, padded, hl1, hl2, hl3⟩
  have ht64 := hl3 (Or.inl (by simp))
  have ht2 : tails.val ≤ 2 := by
    have := padded_le (N := 64) (L := 8) (n := m0.length - whole.len.val) (by norm_num) (by norm_num)
      (by rw [hwlen]; omega)
    omega
  have hTl : ∀ j < 8, (padBytes lanes whole.len.val length j).length = tails.val * 64 := by
    intro j hj
    rw [ht64, padBytes]
    have h1 : (lanes.val[j]!).val.length = m0.length := hlen j hj
    have h8 : length.val.length = 8 := by simp
    simp only [List.length_append, List.length_drop, List.length_replicate, List.length_singleton,
      h1, h8]
    omega
  have hlastb : ∀ j < 8, ∀ b < tails.val, ((padded.val[j]!).val[b]!).val =
      ((padBytes lanes whole.len.val length j).drop (b * 64)).take 64 := by
    intro j hj b hb
    rw [hl2 j hj (by simp) b (by omega), List.drop_append_of_le_length (by rw [hTl j hj]; omega),
      List.take_append_of_le_length (by rw [List.length_drop, hTl j hj]; omega)]
  unfold low.x86_64.sha256x8.finish_padded
  step with tail_blocks_spec padded token (fun j => P ++ (lanes.val[j]!).val.take whole.len.val)
    (fun j => padBytes lanes whole.len.val length j) tails ht2 hTl hlastb states1 hst1
    as ⟨states2, hst2⟩
  step with digests_spec states2 _ as ⟨out, hout⟩
  rename_i j hjm
  have hj8 : j < 8 := by omega
  rw [hout j hj8, (hst2 j hj8).1]
  have hmj : lanes.val[j]! = messages.val[j]! := by rw [hlanes j hj8, lane_eq messages j hjm]
  have hm : whole.length ≤ (messages.val[j]!).val.length := by
    have := hlen j hj8; rw [hmj] at this
    show whole.val.length ≤ _
    simp only [Slice.length] at this hwl; omega
  have hpz' : padZeros 64 8 ((messages.val[j]!).val.drop whole.length).length =
      padZeros 64 8 (messages.val[j]!).val.length := by
    rw [List.length_drop]; exact padZeros_sub hwm hm
  have hlist : P ++ (lanes.val[j]!).val.take whole.len.val ++ padBytes lanes whole.len.val length j =
      P ++ (messages.val[j]!).val ++ [128#u8] ++
        List.replicate (padZeros 64 8 (messages.val[j]!).val.length) 0#u8 ++ length.val := by
    rw [padBytes, hmj, hwlen, hpz']
    simp only [List.append_assoc]
    rw [← List.append_assoc ((messages.val[j]!).val.take whole.length), List.take_append_drop]
  rw [sha256Finished, ← hlist]

/-- `sha256_finish_x8` of one to eight messages of one length, from a hash
value that has absorbed `P`: each lane's digest is SHA-256's of `P`, then its
message, padded and closed by `length`. -/
theorem sha256FinishX8_spec (hb : Sha256Blocks) (hsha : ∃ t, low.x86_64.cpu.HaveSha256.check = ok t)
    (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t) (P : List U8) (state : Std.Array U32 8#usize)
    (messages : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hl : 1 ≤ messages.length ∧ messages.length ≤ 8)
    (heq : ∀ j < messages.length, (messages.val[j]!).length = (messages.val[0]!).length) :
    low.x86_64.sha256x8.sha256_finish_x8 state messages length ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256Finished P (messages.val[j]!).val length.val ⦄ := by
  obtain ⟨a, ha⟩ := hsha
  obtain ⟨v, hv⟩ := havx
  have hgen := sha256FinishGeneric_spec hb P state messages length hR hl.2
  unfold low.x86_64.sha256x8.sha256_finish_x8
  rw [ha, bind_ok, hv, bind_ok]
  cases a <;> cases v <;> simp only
  all_goals first
    | exact hgen
    | (split <;> first | exact finishAvx2_spec P state messages length _ hR hl heq | exact hgen)

/-- The eight-way SHA-256 finish's CPU checks return. -/
structure Glue : Prop where
  sha256_check : ∃ t, low.x86_64.cpu.HaveSha256.check = ok t

/-- `Sha256State::finish_x8` is SHA-256 of what the state has absorbed, then
each message. -/
theorem finish_x8_spec (hg : Glue) (hb : Sha256Blocks) (h3 : RunsSha3) (P : List U8)
    (s : mid.sha2.Sha256State) (messages : Slice (Slice U8)) (hs : Sha256Absorbed P s)
    (hl : 1 ≤ messages.length ∧ messages.length ≤ 8)
    (heq : ∀ j < messages.length, (messages.val[j]!).length = (messages.val[0]!).length)
    (hlen : 8 * (P.length + (messages.val[0]!).length) ≤ U64.max) :
    mid.sha2.Sha256State.finish_x8 s messages ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256.hash (bv (P ++ (messages.val[j]!).val)) ⦄ := by
  obtain ⟨⟨hh, hP⟩, hn⟩ := hs
  unfold mid.sha2.Sha256State.finish_x8
  step as ⟨m0, hm0⟩
  have hm0' : m0 = messages.val[0]! := by rw [hm0, getElem!_pos messages.val 0 (by scalar_tac)]
  have hml : m0.len.val = m0.length := by simp [Slice.len]
  step with sha256_length_spec P s m0.len hn (by rw [hml, hm0']; omega) as ⟨l, bits, hbits, hlv⟩
  simp only [hb.held, bind_ok]
  apply WP.spec_mono (sha256FinishX8_spec hb hg.sha256_check h3.2.2.1 P s.h messages l ⟨hh, hP⟩ hl heq)
  intro r hr j hj
  rw [hr j hj, sha256Finished, hlv,
    pad_bv P (messages.val[j]!).val bits hP (by rw [hbits, hml, hm0', ← heq j hj]),
    sha256.hash, rind.exec.bytesBE_eq]

end rind.x86_64.SlhDsaGlue
