module
public import Rind.X86_64.SlhDsaAddress
public import Rind.X86_64.Sha
public import Rind.X86_64.Sha3
public import Rind.X86_64.KeccakDispatch
public import Rind.X86_64.Sha512Context
public import Rind.SlhDsaTree
import Rind.Bytes
import Rind.Sha2Lemmas
@[expose] public section

/-! SLH-DSA's tweakable hashes, `mid::slhdsa::Hasher`, against FIPS 205's
section 11: `F`, `H`, `T_l`, and `PRF`, one input at a time.

`Hashes` states what the algorithms above the hashes rely on: that the
hasher computes those functions under its `PK.seed` and `SK.seed`, one
input at a time and the first `lanes` of eight at once. -/

open Aeneas Aeneas.Std Result rind.spec.slhdsa

namespace rind.x86_64.SlhDsaHash

open rind.x86_64.slhdsa

open mid.slhdsa SlhDsaAddress

/-- FIPS 205's hash of `M` under `ADRS`: `F` of an `n`-byte message, which
the SHA-2 sets of categories 3 and 5 hash with SHA-256, and `T_l` of a longer
one. -/
def Th (P : Params) (pkSeed ADRS M : List Byte) : List Byte :=
  if M.length = P.n then F P pkSeed ADRS M else T P pkSeed ADRS M

/-- A node's bytes: the first `n` of its buffer. -/
def nodeBytes (n : Nat) (a : Std.Array U8 32#usize) : List Byte := (a.val.map (·.bv)).take n

/-- `hasher` computes FIPS 205's hashes for the parameter set `P` under
`PK.seed` `pkSeed` and `SK.seed` `skSeed`: one input at a time, and the
first `lanes` of eight at once, each under its own address. -/
structure Hashes {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte) : Prop where
  sk_seed : nodeBytes P.n hasher.sk_seed = skSeed
  thash1 : ∀ (input : Slice U8) (addr : Address), P.n ≤ input.length → input.length ≤ 2144 →
    mid.slhdsa.Hasher.thash1 inst hasher input addr ⦃ out =>
      nodeBytes P.n out = Th P pkSeed (bytes addr) (input.val.map (·.bv)) ⦄
  thash : ∀ {S : Usize} (inputs : Std.Array (Std.Array U8 S) 8#usize) (len lanes : Usize)
    (addrs : Std.Array Address 8#usize) (out : Std.Array (Std.Array U8 32#usize) 8#usize),
    0 < lanes.val → lanes.val ≤ 8 → P.n ≤ len.val → len.val ≤ S.val → S.val ≤ 2144 →
    mid.slhdsa.Hasher.thash inst hasher inputs len lanes addrs out ⦃ r => ∀ j < lanes.val,
      nodeBytes P.n r.val[j]! =
        Th P pkSeed (bytes addrs.val[j]!) ((inputs.val[j]!.val.take len.val).map (·.bv)) ⦄

theorem Th_two (P : Params) (hn : 0 < P.n) (pkSeed ADRS M : List Byte) (hM : M.length = 2 * P.n) :
    Th P pkSeed ADRS M = H P pkSeed ADRS M := by
  simp only [Th, show ¬ M.length = P.n by omega, ↓reduceIte]
  rfl

theorem Th_long (P : Params) (pkSeed ADRS M : List Byte) (hM : P.n < M.length) :
    Th P pkSeed ADRS M = T P pkSeed ADRS M := by
  simp only [Th, show ¬ M.length = P.n by omega, ↓reduceIte]

theorem Th_n (P : Params) (pkSeed ADRS M : List Byte) (hM : M.length = P.n) :
    Th P pkSeed ADRS M = F P pkSeed ADRS M := by
  simp only [Th, hM, ↓reduceIte]

/-! ## SHAKE256 of parts -/

/-- `absorb` takes the parts from `i` in turn. -/
theorem absorb_spec (h : RunsSha3) (parts : Slice (Slice U8)) (d : Nat) :
    ∀ (sp : mid.sha3.Sponge 136#usize 31#u8) (m : List Byte) (i : Usize),
      parts.length - i.val = d → i.val ≤ parts.length →
      SpongeAbsorbed 136 sp.s sp.used.val m →
      mid.slhdsa.absorb sp parts i ⦃ sp' =>
        SpongeAbsorbed 136 sp'.s sp'.used.val
          (m ++ (parts.val.drop i.val).flatMap fun p => bv p.val) ⦄ := by
  induction d with
  | zero =>
    intro sp m i hd hi hm
    unfold mid.slhdsa.absorb
    have hge : ¬ i < Slice.len parts := by
      have : (Slice.len parts).val = parts.length := by simp [Slice.len, Slice.length]
      intro hlt
      have := (UScalar.lt_equiv i (Slice.len parts)).mp hlt
      omega
    simp only [hge, ↓reduceIte, WP.spec_ok]
    rw [List.drop_of_length_le (by simp only [Slice.length] at hd hi ⊢; omega)]
    simpa using hm
  | succ d ih =>
    intro sp m i hd hi hm
    have hlt : i.val < parts.length := by omega
    unfold mid.slhdsa.absorb
    have hlt' : i < Slice.len parts := by
      have : (Slice.len parts).val = parts.length := by simp [Slice.len, Slice.length]
      exact (UScalar.lt_equiv i (Slice.len parts)).mpr (by omega)
    simp only [hlt', ↓reduceIte]
    step as ⟨s, hs⟩
    step with sponge_absorb_spec h (by decide) sp m hm s as ⟨sp1, hsp1⟩
    step as ⟨i2, hi2⟩
    apply WP.spec_mono (ih sp1 _ i2 (by omega) (by omega) hsp1)
    intro sp' h'
    have hdrop : parts.val.drop i.val = s :: parts.val.drop i2.val := by
      rw [hi2, List.drop_eq_getElem_cons (by simpa [Slice.length] using hlt)]
      congr 1
      rw [hs]
    rw [hdrop, List.flatMap_cons, ← List.append_assoc]
    exact h'

/-- SHAKE256 of the parts in turn, `output.length` bytes of it. -/
theorem shake256_spec (h : RunsSha3) (parts : Slice (Slice U8)) (output : Slice U8) :
    mid.slhdsa.shake256 parts output ⦃ out =>
      out.length = output.length ∧
      bv out.val = rind.spec.shake256 (parts.val.flatMap fun p => bv p.val) output.length ⦄ := by
  unfold mid.slhdsa.shake256
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hsp⟩
  step with absorb_spec h parts parts.length sp [] 0#usize (by simp) (by simp) hsp as ⟨sp1, hsp1⟩
  step with sponge_finish_spec (by decide) sp1 _ hsp1 as ⟨ss, hss⟩
  step with squeezing_squeeze_spec h (by decide) ss _ _ 0 hss output as ⟨ss', out, hl, hout, _⟩
  refine ⟨hl, ?_⟩
  rw [hout, rind.spec.shake256, ← shake_pad_bv]
  simp

/-! ## SHA-2 -/

/-- `PK.seed || toByte(0, b - n)`, the block that SHA-2's hashes start with. -/
def seedBlock (n b : Nat) (seed : Std.Array U8 32#usize) : List U8 :=
  seed.val.take n ++ List.replicate (b - n) 0#u8

theorem bv_seedBlock (n b : Nat) (seed : Std.Array U8 32#usize) :
    bv (seedBlock n b seed) = nodeBytes n seed ++ toByte 0 (b - n) := by
  simp [seedBlock, bv, nodeBytes, List.map_take, toByte_zero]

/-- The hasher's SHA-2 states: SHA-256, and for `n >= 24` SHA-512, after
the block `PK.seed || 0`. -/
structure Keyed {X PK SK : Type} (P : Params) (hasher : mid.slhdsa.Hasher X PK SK) : Prop where
  sha256 : P.family = .sha2 → Sha256Absorbed (seedBlock P.n 64 hasher.pk_seed) hasher.sha256
  sha512 : P.family = .sha2 → 24 ≤ P.n →
    Sha512Absorbed rind.spec.sha512Iv (seedBlock P.n 128 hasher.pk_seed) hasher.sha512

/-- `ADRSc || M`, as `sha2_one` and `sha2_lanes` lay it out in a buffer. -/
theorem buffer_eq (CAP : Nat) (c inp : List U8) (hc : c.length = 22)
    (h : 22 + inp.length ≤ CAP) :
    (((List.replicate CAP 0#u8).setSlice! 0 c).setSlice! 22 inp).slice 0 (22 + inp.length) =
      c ++ inp := by
  have h1 : (List.replicate CAP 0#u8).setSlice! 0 c =
      c ++ List.replicate inp.length 0#u8 ++ List.replicate (CAP - 22 - inp.length) 0#u8 := by
    rw [rind.spec.setSlice!_zero _ _ (by simp; omega), List.drop_replicate, hc, List.append_assoc,
      List.replicate_append_replicate]
    congr 2
    omega
  have h2 := rind.spec.setSlice!_append c (List.replicate inp.length 0#u8)
    (List.replicate (CAP - 22 - inp.length) 0#u8) inp (by simp)
  rw [hc] at h2
  rw [h1, h2, List.slice, List.drop_zero, Nat.sub_zero, List.take_left' (by simp [hc])]

/-- The first `n` bytes of `out` after `out[..n].copy_from_slice(&d[..n])`. -/
private theorem nodeBytes_copy (n : Nat) (hn : n ≤ 32) (out o : Std.Array U8 32#usize)
    (d : List U8) (hd : n ≤ d.length) (ho : o.val = out.val.setSlice! 0 (d.slice 0 n)) :
    nodeBytes n o = (bv d).take n := by
  have hl : (d.slice 0 n).length = n := by simp [List.slice]; omega
  have hout : out.val.length = 32 := out.property
  have := rind.spec.take_setSlice! out.val (d.slice 0 n) 0 (by rw [hl, hout]; omega)
  rw [Nat.zero_add, hl] at this
  rw [nodeBytes, ← List.map_take, ho, this]
  simp [List.slice, bv, List.map_take]

/-- SHA-512 from the state after `B`, a whole block, is SHA-512 of `B ++ m`. -/
theorem sha512_after (st : mid.sha2.Sha512State) (B m : List U8)
    (hs : Sha512Absorbed rind.spec.sha512Iv B st) (hB : B.length = 128) :
    (rind.spec.compress st.h.val (rind.spec.padAfter (128 * st.nblocks.val) m)).flatMap spec.beBytes =
      rind.spec.sha512 (B ++ m) := by
  obtain ⟨hh, hn⟩ := hs
  rw [hh, hn, ← rind.spec.compress_append _ _ _ (by omega), ← rind.spec.pad_append _ _ (by omega)]
  rfl

theorem bv_sha512 (p : List U8) :
    bv (rind.spec.sha512 p) = rind.spec.slhdsa.sha512 (bv p) :=
  rind.spec.sha512_bv p

/-- `out[..n]` after `sha2_one`'s SHA-256 tail: the first `n` bytes of
SHA-256 of `B || buffer[..total]`, where `B` is what `st` has absorbed. -/
private theorem sha256_tail (hb : Sha256Blocks) (st : mid.sha2.Sha256State) (B : List U8)
    (hs : Sha256Absorbed B st) (hB : B.length = 64) (n total CAP : Usize) (hn : n.val ≤ 32)
    (buffer : Std.Array U8 CAP) (htot : total.val ≤ CAP.val) (hcap : CAP.val ≤ 2166)
    (out : Std.Array U8 32#usize) :
    (do
      let (s5, index_mut_back2) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) out { «end» := n }
      let s6 ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) buffer { «end» := total }
      let a1 ← mid.sha2.Sha256State.finish_with st s6
      let s7 ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a1 { «end» := n }
      let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 s7
      ok (index_mut_back2 s8)) ⦃ out' =>
      nodeBytes n.val out' =
        (rind.spec.sha256.hash (bv (B ++ buffer.val.slice 0 total.val))).take n.val ⦄ := by
  step as ⟨s5, back2, hs5, hsl5, hback2⟩
  step as ⟨s6, hs6, hsl6⟩
  step with sha256_finish_with_spec hb B st s6 hs /- armv7: (by rw [hsl6]; show total.val < _; omega) -/
    (by rw [hB, hsl6]; scalar_tac) as ⟨a1, ha1⟩
  step as ⟨s7, hs7, hsl7⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s5 s7 (by rw [hsl5, hsl7]) as ⟨s8, hs8⟩
  subst s8
  have ha1l : n.val ≤ a1.val.length := by rw [a1.property]; simpa using hn
  have hv := nodeBytes_copy n.val hn out (back2 s7) a1.val ha1l
    (by rw [hback2, hs7, Array.val_to_slice])
  rw [hv, ha1, hs6, Array.val_to_slice]

/-- `out[..n]` after `sha2_one`'s SHA-512 tail. -/
private theorem sha512_tail (h512 : RunsSha512) (st : mid.sha2.Sha512State) (B : List U8)
    (hs : Sha512Absorbed rind.spec.sha512Iv B st) (hB : B.length = 128) (n total CAP : Usize)
    (hn : n.val ≤ 32) (buffer : Std.Array U8 CAP) (htot : total.val ≤ CAP.val)
    /- armv7: (hcap : CAP.val ≤ 2166) -/ (out : Std.Array U8 32#usize) :
    (do
      let (s5, index_mut_back2) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) out { «end» := n }
      let s6 ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) buffer { «end» := total }
      let a1 ← mid.sha2.Sha512State.finish_with st s6
      let s7 ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a1 { «end» := n }
      let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 s7
      ok (index_mut_back2 s8)) ⦃ out' =>
      nodeBytes n.val out' = (sha512 (bv (B ++ buffer.val.slice 0 total.val))).take n.val ⦄ := by
  step as ⟨s5, back2, hs5, hsl5, hback2⟩
  step as ⟨s6, hs6, hsl6⟩
  step with finish_with_spec h512 st s6 /- armv7: (by rw [hsl6]; show total.val < _; omega) -/ as ⟨a1, ha1⟩
  step as ⟨s7, hs7, hsl7⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s5 s7 (by rw [hsl5, hsl7]) as ⟨s8, hs8⟩
  subst s8
  have ha1l : n.val ≤ a1.val.length := by rw [a1.property]; simp; omega
  have hv := nodeBytes_copy n.val hn out (back2 s7) a1.val ha1l
    (by rw [hback2, hs7, Array.val_to_slice])
  rw [hv, ha1, sha512_after _ _ _ hs hB, hs6, Array.val_to_slice, bv_sha512]

/-- One input's `F`, `H`, or `T_l` under SHA-2, from the hasher's states. -/
theorem sha2_one_spec (hb : Sha256Blocks) (h512 : RunsSha512) {X PK SK : Type}
    (inst : mid.slhdsa.Params X PK SK) (P : Params) (hasher : mid.slhdsa.Hasher X PK SK)
    (hk : Keyed P hasher) (hfam : P.family = .sha2) (n : Usize) (hN : inst.N = ok n)
    (hn : n.val = P.n) (hP : P.n = 16 ∨ P.n = 24 ∨ P.n = 32) (CAP : Usize) (hCAP : CAP.val ≤ 2166)
    (input : Slice U8) (hin : P.n ≤ input.length) (hcap : 22 + input.length ≤ CAP.val)
    (addr : Address) (out : Std.Array U8 32#usize) :
    mid.slhdsa.Hasher.sha2_one CAP inst hasher input addr out ⦃ out' =>
      nodeBytes P.n out' = Th P (nodeBytes P.n hasher.pk_seed) (bytes addr) (bv input.val) ⦄ := by
  have hn32 : P.n ≤ 32 := by omega
  have hil : (Slice.len input).val = input.length := by simp [Slice.len, Slice.length]
  have hbvl : (bv input.val).length = input.length := by simp [bv, Slice.length]
  unfold mid.slhdsa.Hasher.sha2_one
  simp only [hN, bind_ok]
  step as ⟨total, htotal⟩
  step as ⟨s, back, hs, hsl, hback⟩
  step with compressed_spec addr as ⟨a, ha⟩
  step as ⟨s1, hs1⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s s1
    (by rw [hsl, hs1]; simp [Slice.length]) as ⟨s2, hs2⟩
  step as ⟨s3, back1, hs3, hsl3, hback1⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s3 input
    (by rw [hsl3, htotal, hil]; omega) as ⟨s4, hs4⟩
  subst s4
  -- The buffer holds `ADRSc || M`.
  have hbuf : (back1 input).val.slice 0 total.val = a.val ++ input.val := by
    rw [hback1, hback, hs2, hs1, Array.val_to_slice, Array.repeat_val, htotal, hil]
    exact buffer_eq CAP.val a.val input.val a.property (by omega)
  have hmsg : bv (a.val ++ input.val) = compress (bytes addr) ++ bv input.val := by
    simp only [bv, List.map_append] at ha ⊢
    rw [ha]
  have htot : total.val ≤ CAP.val := by rw [htotal, hil]; omega
  have hn32' : n.val ≤ 32 := by omega
  split
  · rename_i h24
    have h24' : 24 ≤ P.n := by rw [← hn]; scalar_tac
    have hc : P.cat1 = false := by simp [Params.cat1]; omega
    split
    · rename_i hlt
      have hlt' : P.n < input.length := by rw [← hn, ← hil]; scalar_tac
      apply WP.spec_mono (sha512_tail h512 hasher.sha512 _ (hk.sha512 hfam h24')
        (by simp [seedBlock]; omega) n total CAP hn32' (back1 input) htot /- armv7: hCAP -/ out)
      intro out' h'
      rw [← hn, h', hn, hbuf, Th_long P _ _ _ (by omega)]
      simp only [T, hfam, hc, bv, List.map_append] at hmsg ⊢
      rw [hmsg]
      have := bv_seedBlock P.n 128 hasher.pk_seed
      simp only [bv] at this
      rw [this]
      simp only [List.append_assoc]
    · rename_i hle
      have hle' : input.length ≤ P.n := by rw [← hn, ← hil]; scalar_tac
      apply WP.spec_mono (sha256_tail hb hasher.sha256 _ (hk.sha256 hfam)
        (by simp [seedBlock]; omega) n total CAP hn32' (back1 input) htot hCAP out)
      intro out' h'
      rw [← hn, h', hn, hbuf, Th_n P _ _ _ (by omega)]
      simp only [F, hfam, bv, List.map_append] at hmsg ⊢
      rw [hmsg]
      have := bv_seedBlock P.n 64 hasher.pk_seed
      simp only [bv] at this
      rw [this]
      simp only [List.append_assoc]
  · rename_i h24
    have h24' : P.n < 24 := by rw [← hn]; scalar_tac
    have hc : P.cat1 = true := by simp [Params.cat1]; omega
    apply WP.spec_mono (sha256_tail hb hasher.sha256 _ (hk.sha256 hfam)
      (by simp [seedBlock]; omega) n total CAP hn32' (back1 input) htot hCAP out)
    intro out' h'
    rw [← hn, h', hn, hbuf]
    have hT : Th P (nodeBytes P.n hasher.pk_seed) (bytes addr) (bv input.val) =
        (rind.spec.sha256.hash (nodeBytes P.n hasher.pk_seed ++ toByte 0 (64 - P.n) ++
          compress (bytes addr) ++ bv input.val)).take P.n := by
      unfold Th
      split_ifs
      · simp [F, hfam]
      · simp [T, hfam, hc]
    rw [hT]
    simp only [bv, List.map_append] at hmsg ⊢
    rw [hmsg]
    have := bv_seedBlock P.n 64 hasher.pk_seed
    simp only [bv] at this
    rw [this]
    simp only [List.append_assoc]

/-! ## One input -/

theorem thash1_spec (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3) {X PK SK : Type}
    (inst : mid.slhdsa.Params X PK SK) (P : Params) (hasher : mid.slhdsa.Hasher X PK SK)
    (hk : Keyed P hasher) (n : Usize) (hN : inst.N = ok n) (hn : n.val = P.n)
    (hP : P.n = 16 ∨ P.n = 24 ∨ P.n = 32) (hS : inst.SHAKE = ok (P.family == .shake))
    (input : Slice U8) (addr : Address) (hin : P.n ≤ input.length) (hmax : input.length ≤ 2144) :
    mid.slhdsa.Hasher.thash1 inst hasher input addr ⦃ out =>
      nodeBytes P.n out = Th P (nodeBytes P.n hasher.pk_seed) (bytes addr) (bv input.val) ⦄ := by
  have hn32 : P.n ≤ 32 := by omega
  unfold mid.slhdsa.Hasher.thash1
  simp only [hN, hS, bind_ok]
  cases hfam : P.family with
  | shake =>
    simp only [beq_self_eq_true, ↓reduceIte]
    step as ⟨s, hs⟩
    step as ⟨s1, s1', hl1, _, hs1, _⟩
    step as ⟨s2, hs2⟩
    step as ⟨s3, hs3⟩
    step as ⟨s4, back, hs4, hback⟩
    step as ⟨s5, s6, back1, hl5, hl6, hs5, hs6, hback1⟩
    step with shake256_spec h3 s3 s5 as ⟨s7, hl7, hs7⟩
    have hs4l : s4.length = 32 := by simp [Slice.length, hs4]
    obtain ⟨hv, hvl⟩ := hback1 s7 s6 (by rw [hl7, hl5]) (by rw [hl6])
    have hlen : (back1 (s7, s6)).val.length = 32 := by rw [hs4l] at hvl; exact hvl
    rw [hback, nodeBytes, Array.from_slice_val _ _ hlen, hv, List.map_append,
      List.take_left' (by simp [Slice.length] at hl7 hl5 ⊢; omega)]
    simp only [bv] at hs7
    rw [hs7, hl5, hn]
    have hparts : (s3.val.flatMap fun p => p.val.map (·.bv)) =
        nodeBytes P.n hasher.pk_seed ++ bytes addr ++ bv input.val := by
      rw [hs3, Array.val_to_slice, Array.make_val]
      simp [hs1, hs, hs2, Array.val_to_slice, bv, nodeBytes, bytes, List.map_take, hn]
    rw [hparts]
    unfold Th
    split_ifs <;> simp [F, T, hfam]
  | sha2 =>
    simp only [show ((Family.sha2 : Family) == .shake) = false by rfl, Bool.false_eq_true, ↓reduceIte]
    simp only [mid.slhdsa.MAX_N]
    step as ⟨i1, hi1⟩
    split
    · exact sha2_one_spec hb h512 inst P hasher hk hfam n hN hn hP _ (by simp) input hin
        (by rename_i h; simp [Slice.len, Slice.length] at h ⊢; omega) addr _
    · exact sha2_one_spec hb h512 inst P hasher hk hfam n hN hn hP _ (by simp) input hin
        (by simp [Slice.length] at hmax ⊢; omega) addr _

/-! ## The hasher -/

private theorem take_pad (l : List U8) (k a b : Nat) (hl : l.length = k) (hb : b ≤ a) (hk : k ≤ b) :
    (l ++ List.replicate (a - k) 0#u8).take b = l ++ List.replicate (b - k) 0#u8 := by
  rw [List.take_append, List.take_of_length_le (by omega), hl, List.take_replicate]
  congr 2
  omega

theorem new_spec (hb : Sha256Blocks) (h512 : RunsSha512) {X PK SK : Type}
    (inst : mid.slhdsa.Params X PK SK) (P : Params) (n : Usize) (hN : inst.N = ok n)
    (hn : n.val = P.n) (hP : P.n = 16 ∨ P.n = 24 ∨ P.n = 32)
    (hS : inst.SHAKE = ok (P.family == .shake)) (pk_seed sk_seed : Slice U8)
    (hpk : pk_seed.length = P.n) (hsk : sk_seed.length = P.n) :
    mid.slhdsa.Hasher.new inst pk_seed sk_seed ⦃ hasher =>
      nodeBytes P.n hasher.pk_seed = bv pk_seed.val ∧
      nodeBytes P.n hasher.sk_seed = bv sk_seed.val ∧ Keyed P hasher ⦄ := by
  have hn32 : P.n ≤ 32 := by omega
  unfold mid.slhdsa.Hasher.new
  simp only [hN, bind_ok]
  step with sha256_new_spec as ⟨ss, hss⟩
  step with sha512_initial_spec as ⟨ss1, hss1h, hss1n⟩
  step with Std.Array.to_slice_mut_spec as ⟨s, back, hs, hback⟩
  step with core.slice.Slice.split_at_mut.spec s n (by simp [Slice.length, hs]; omega)
    as ⟨s1, s2, back1, hl1, hl2, hs1, hs2, hback1⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s1 pk_seed (by rw [hl1, hpk, hn])
    as ⟨s3, hs3⟩
  step with Std.Array.to_slice_mut_spec as ⟨s4, back2, hs4, hback2⟩
  step with core.slice.Slice.split_at_mut.spec s4 n (by simp [Slice.length, hs4]; omega)
    as ⟨s5, s6, back3, hl5, hl6, hs5, hs6, hback3⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s5 sk_seed (by rw [hl5, hsk, hn])
    as ⟨s7, hs7⟩
  -- The seeds' arrays: each seed, then zeros.
  have hseed : ∀ (src s' s'' : Slice U8) (bk : Slice U8 × Slice U8 → Slice U8),
      src.length = P.n → s'.val = src.val → s''.val = (List.replicate 32 0#u8).drop P.n →
      (∀ a b, a.length = n.val → b.length = 32 - n.val → (bk (a, b)).val = a.val ++ b.val ∧
        (bk (a, b)).length = 32) →
      nodeBytes P.n (Array.from_slice (Std.Array.repeat 32#usize 0#u8) (bk (s', s''))) =
        bv src.val ∧
      (Array.from_slice (Std.Array.repeat 32#usize 0#u8) (bk (s', s''))).val.take P.n = src.val := by
    intro src s' s'' bk hl hs' hs'' hbk
    have hl' : s'.length = n.val := by simp [Slice.length, hs', hn] at hl ⊢; omega
    have hl'' : s''.length = 32 - n.val := by simp [Slice.length, hs'', hn]
    obtain ⟨hv, hvl⟩ := hbk s' s'' hl' hl''
    have hv32 : (bk (s', s'')).val.length = 32 := by simpa [Slice.length] using hvl
    have htake : (Array.from_slice (Std.Array.repeat 32#usize 0#u8) (bk (s', s''))).val.take P.n =
        src.val := by
      rw [Array.from_slice_val _ _ hv32, hv, List.take_left' (by simp [hs'] ; simpa [Slice.length] using hl), hs']
    refine ⟨?_, htake⟩
    rw [nodeBytes, ← List.map_take, htake]
    rfl
  have hsl : s.length = 32 := by simp [Slice.length, hs]
  have hs4l : s4.length = 32 := by simp [Slice.length, hs4]
  have hpk' := hseed pk_seed s3 s2 back1 hpk (by rw [hs3])
    (by rw [hs2, hs, Array.repeat_val, ← hn]; rfl)
    (fun a b ha hb' => by rw [← hsl]; exact hback1 a b ha (by rw [hsl]; exact hb'))
  have hsk' := hseed sk_seed s7 s6 back3 hsk (by rw [hs7])
    (by rw [hs6, hs4, Array.repeat_val, ← hn]; rfl)
    (fun a b ha hb' => by rw [← hs4l]; exact hback3 a b ha (by rw [hs4l]; exact hb'))
  cases hfam : P.family with
  | shake =>
    simp only [hS, hfam, beq_self_eq_true, ↓reduceIte, bind_ok, WP.spec_ok]
    rw [hback, hback2]
    exact ⟨hpk'.1, hsk'.1, ⟨fun h => by simp [hfam] at h, fun h => by simp [hfam] at h⟩⟩
  | sha2 =>
    simp only [hS, hfam, show ((Family.sha2 : Family) == .shake) = false by rfl, Bool.false_eq_true,
      ↓reduceIte, bind_ok]
    step with Std.Array.to_slice_mut_spec as ⟨s8, back4, hs8, hback4⟩
    step with core.slice.Slice.split_at_mut.spec s8 n (by simp [Slice.length, hs8]; omega)
      as ⟨s9, s10, back5, hl9, hl10, hs9, hs10, hback5⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s9 pk_seed (by rw [hl9, hpk, hn])
      as ⟨s11, hs11⟩
    subst hback4
    -- `block`: `PK.seed`, then zeros.
    have hblock : (Array.from_slice (Std.Array.repeat 128#usize 0#u8) (back5 (s11, s10))).val =
        pk_seed.val ++ List.replicate (128 - P.n) 0#u8 := by
      have hl11 : s11.length = n.val := by rw [hs11]; simp [Slice.length] at hpk ⊢; omega
      obtain ⟨hv, hvl⟩ := hback5 s11 s10 hl11 (by rw [hl10])
      rw [Array.from_slice_val _ _ (by simpa [Slice.length, hs8] using hvl), hv, hs11, hs10, hs8,
        Array.repeat_val, List.drop_replicate, hn]
      rfl
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 64#usize }
      (Array.from_slice (Std.Array.repeat 128#usize 0#u8) (back5 (s11, s10))).to_slice
      (by simp) as ⟨s13, hs13, hsl13⟩
    have hsl13' : s13.length = 64 := by simpa using hsl13
    have h64 : s13.val = seedBlock P.n 64 (Array.from_slice (Std.Array.repeat 32#usize 0#u8) (back1 (s3, s2))) := by
      rw [hs13, Array.val_to_slice, hblock, seedBlock, hpk'.2]
      simp only [List.slice, List.drop_zero, Nat.sub_zero]
      exact take_pad pk_seed.val P.n 128 64 hpk (by norm_num) (by omega)
    step with sha256_update_blocks_spec hb [] ss s13 hss (by rw [hsl13'])
      /- armv7: (by rw [hsl13']; decide) -/
      (by rw [List.length_nil, hsl13']; scalar_tac) as ⟨ss2, hss2⟩
    split
    · rename_i h24
      step as ⟨s14, hs14⟩
      step with sha512_update_blocks_spec h512 rind.spec.sha512Iv [] ss1 s14
        ⟨by rw [hss1h]; simp, by simp [hss1n]⟩
        (by simp [hs14]) (by simp [hs14]) /- armv7: (by simp [hs14]) -/ as ⟨ss3, hss3⟩
      rw [hback, hback2]
      refine ⟨hpk'.1, hsk'.1, ⟨fun _ => by simpa [h64] using hss2, fun _ _ => ?_⟩⟩
      have : s14.val = seedBlock P.n 128
          (Array.from_slice (Std.Array.repeat 32#usize 0#u8) (back1 (s3, s2))) := by
        rw [hs14, Array.val_to_slice, hblock, seedBlock, hpk'.2]
      simpa [this] using hss3
    · rename_i h24
      simp only [WP.spec_ok]
      rw [hback, hback2]
      refine ⟨hpk'.1, hsk'.1, ⟨fun _ => by simpa [h64] using hss2, fun _ h => ?_⟩⟩
      simp at h24
      omega

end rind.x86_64.SlhDsaHash
