module
public import Rind.GcmSpec
public import Rind.AesModesBytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# What incremental GCM keeps between pieces

A seal in pieces has returned ciphertext `c`. Its GHASH state covers every
whole block of `c` after the AAD, and its saved block holds the ciphertext of
a partial last block followed by exactly the keystream that block has not used.
Each target's `GcmState` proves the translated steps keep this invariant,
`Ready`, from the facts below. They are about byte lists alone, and take what
each CTR and GHASH call returned as a hypothesis.
-/

namespace rind.gcm

abbrev Block := Std.Array U8 16#usize
abbrev Bytes := List U8

local notation "P" => Polynomial (ZMod 2)

/-- The inputs fixed when a message starts. -/
structure Spec where
  alg : Algorithm
  key : List (BitVec 8)
  nonce : Std.Array U8 12#usize
  aad : Bytes

abbrev Spec.kw (d : Spec) := seqNat8ToSeqNat32LE d.key
abbrev Spec.h (d : Spec) := aesEncrypt d.alg d.kw (mkfour 0 0 0 0)
noncomputable abbrev Spec.j (d : Spec) := computeIvBE d.h (d.nonce.val.map (·.bv))
noncomputable abbrev Spec.H (d : Spec) := polyLE d.h

/-- Offset in bytes relative to J₀. The mask starts at zero, the message at 16. -/
def Output (d : Spec) (off : Nat) (input out : Bytes) : Prop :=
  out.length = input.length ∧ ∀ i < input.length,
    out[i]!.bv = input[i]!.bv ^^^ ksByte d.alg d.kw d.j (off + i)

def Stream (d : Spec) (off : Nat) (stream : Bytes) : Prop :=
  ∀ i < stream.length, stream[i]!.bv = ksByte d.alg d.kw d.j (off + i)

noncomputable def hash (d : Spec) (xi : P) (bytes : Bytes) : P :=
  ghashPoly d.H xi ((padBlocks bytes).map toPoly)

noncomputable def digest (d : Spec) (bytes : Bytes) := hash d (hash d 0 d.aad) bytes

noncomputable abbrev poly (xi : Block) := toPoly (blockBE xi.val)

/-- What the invariant reads of a seal's state: the next counter, GHASH's
state, and the saved block. -/
structure Cursor where
  counter : Nat
  xi : Block
  block : Bytes

def zeros : Bytes := List.replicate 16 0#u8

def pad (tail : Bytes) : Bytes := tail ++ List.replicate (16 - tail.length) 0#u8

/-- Both the input bytes and the corresponding stream bytes receive this XOR. -/
def xorBytes (input stream : Bytes) : Bytes :=
  List.zipWith (fun a b => ⟨a.bv ^^^ b.bv⟩) input stream

/-- The most message bytes a seal takes, `MAX_LEN` in the Rust. -/
def limit : Nat := 2^36 - 32

/-- Big-endian bit lengths from the two byte counts. -/
def lengths (a m : Nat) : Block :=
  core.num.U128.to_be_bytes ⟨(BitVec.ofNat 128 a <<< 67) ||| (BitVec.ofNat 128 m <<< 3)⟩

/-- What the steps need of the key's two translated methods under the
message's nonce. Every CTR call is at most one chunk. Every GHASH call is under
`cap` bytes, which leaves room for a chunk: only the AAD can be longer. -/
structure Correct (d : Spec) (cap : Nat) (ctr : U32 → Slice U8 → Result (Slice U8))
    (ghash : Block → Slice Block → Result Block) : Prop where
  chunk : 192 * 16 < cap
  ctr : ∀ m (c : U32) (input : Slice U8), c.val = (1 + m) % 2^32 → input.length ≤ 192 * 16 →
    ctr c input ⦃ out => Output d (16 * m) input.val out.val ⦄
  ghash : ∀ xi (blocks : Slice Block), (blocks.val.flatMap (·.val)).length ≤ Usize.max →
    (blocks.val.flatMap (·.val)).length < cap →
    ghash xi blocks ⦃ out => poly out = hash d (poly xi) (blocks.val.flatMap (·.val)) ⦄

variable {d : Spec} {cap : Nat} {s : Cursor} {c a b x y : Bytes} {off : Nat}

theorem Output.append (hx : Output d off a x) (hy : Output d (off + a.length) b y) :
    Output d off (a ++ b) (x ++ y) := by
  obtain ⟨hl, hx⟩ := hx
  refine ⟨by simp [hl, hy.1], fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases h : i < a.length
  · rw [getElem!_append_of_lt _ _ (by omega), getElem!_append_of_lt _ _ h, hx i h]
  · rw [getElem!_append_of_ge _ _ (by omega), getElem!_append_of_ge _ _ (by omega),
      hl, hy.2 _ (by omega), show off + a.length + (i - a.length) = off + i by omega]

theorem Output.nil : Output d off [] [] := ⟨rfl, by simp⟩

theorem Output.gctr (hx : Output d (16 * off) a x) :
    x.map (·.bv) = gctrEncrypt (inc32 d.j off) (a.map (·.bv)) d.alg d.kw := by
  apply eq_gctr _ _ _ _ _ (by simp [hx.1])
  intro i hi
  rw [List.length_map] at hi
  rw [modes.getElem!_bvs _ (by rwa [hx.1]), modes.getElem!_bvs _ hi, hx.2 i hi, ksByte_inc]

theorem Stream.consume (h : Stream d off b) (ha : a.length ≤ b.length) :
    Output d off a (xorBytes a b) ∧ Stream d (off + a.length) (b.drop a.length) := by
  have hl : (xorBytes a b).length = a.length := by simp [xorBytes, ha]
  refine ⟨⟨hl, fun i hi => ?_⟩, fun i hi => ?_⟩
  · rw [getElem!_pos (xorBytes a b) i (by omega), getElem!_pos a i hi,
      ← h i (by omega), getElem!_pos b i (by omega)]
    simp only [xorBytes, List.getElem_zipWith]
  · rw [List.length_drop] at hi
    rw [getElem!_pos (b.drop a.length) i (by simpa using hi),
      List.getElem_drop, ← getElem!_pos b _ (by omega), h _ (by omega), Nat.add_assoc]

theorem hash_nil (z : P) : hash d z [] = z := by
  simp [hash, padBlocks_nil, ghashPoly_nil]

theorem hash_append (d : Spec) (z : P) (a b : Bytes) (ha : a.length % 16 = 0) :
    hash d z (a ++ b) = hash d (hash d z a) b := by
  have hj : a.length = 16 * (a.length / 16) := by omega
  have hr : chunksRest 16 a = [] := List.eq_nil_of_length_eq_zero (by rw [chunksRest_length]; omega)
  simp only [hash, padBlocks, chunksOf_append (by omega) _ _ _ hj, chunksRest_append (by omega) _ _ _ hj,
    hr, ite_true, List.append_nil, List.map_append, List.append_assoc, ghashPoly_append]

private theorem pad_one (h : a.length = 16) : padBlocks a = [blockBE a] := by
  have hr : chunksRest 16 a = [] := List.eq_nil_of_length_eq_zero (by rw [chunksRest_length, h])
  rw [padBlocks, chunksOf_16 _ h, ite_eq_left hr, List.append_nil, List.map_singleton]

/-- Whole blocks hash as they are. -/
theorem hash_blocks (d : Spec) (z : P) (blocks : List Block) :
    hash d z (blocks.flatMap (·.val)) = ghashPoly d.H z (blocks.map fun b => toPoly (blockBE b.val)) := by
  induction blocks generalizing z with
  | nil => simp [hash_nil, ghashPoly_nil]
  | cons b rest ih =>
    rw [List.flatMap_cons, hash_append d z _ _ (by simp), ih, List.map_cons, ghashPoly_cons, hash,
      pad_one b.property, List.map_singleton, ghashPoly_cons, ghashPoly_nil]

private theorem pad_short (h : a.length < 16) (hne : a ≠ []) : padBlocks (pad a) = padBlocks a := by
  rw [pad_one (by simp [pad]; omega), padBlocks, chunksOf_of_lt h, chunksRest_of_lt h, ite_eq_right hne]
  rfl

theorem length_pad (h : a.length ≤ 16) : (pad a).length = 16 := by
  simp only [pad, List.length_append, List.length_replicate]; omega

/-- A short piece hashes as its padded block. -/
theorem hash_pad (z : P) (h : a.length < 16) (hne : a ≠ []) : hash d z (pad a) = hash d z a := by
  simp only [hash, pad_short h hne]

/-- Whole blocks from `as_chunks` are the slice when it is whole blocks. -/
theorem as_blocks (s : Slice U8) (hl : s.val.length % 16 = 0) :
    core.slice.Slice.as_chunks 16#usize s ⦃ p =>
      p.1.val.flatMap (·.val) = s.val ∧ p.2.val = [] ⦄ := by
  simp only [core.slice.Slice.as_chunks, show (16#usize).val = 16 from rfl,
    show ¬ (16 = 0) by decide, ite_false, WP.spec_ok]
  have he : s.val.length / 16 * 16 = s.val.length := by omega
  refine ⟨?_, by simp [Slice.from_val, Slice.length, he]⟩
  rw [modes.flatMap_chunks s.val _ (by simp [Slice.from_val, Slice.length]) (by
    intro i hi; simp [Slice.from_val, Std.Array.from_val]), he, List.take_length]

/-- `as_chunks`'s leading blocks and the tail under a block. -/
theorem as_chunks_split (s : Slice U8) :
    core.slice.Slice.as_chunks 16#usize s ⦃ p =>
      p.1.val.flatMap (·.val) = s.val.take (16 * (s.length / 16)) ∧
      p.2.val = s.val.drop (16 * (s.length / 16)) ⦄ := by
  simp only [core.slice.Slice.as_chunks, show (16#usize).val = 16 from rfl,
    show ¬ (16 = 0) by decide, ite_false, WP.spec_ok]
  refine ⟨?_, by simp [Slice.from_val, Slice.length, Nat.mul_comm]⟩
  rw [modes.flatMap_chunks s.val _ (by simp [Slice.from_val, Slice.length]) (by
    intro i hi; simp [Slice.from_val, Std.Array.from_val]), Nat.mul_comm]

/-- All ciphertext has entered GHASH and no stream bytes are live. -/
structure Boundary (d : Spec) (s : Cursor) (c : Bytes) : Prop where
  aligned : c.length % 16 = 0
  count : s.counter = (2 + c.length / 16) % 2^32
  hashed : poly s.xi = digest d c

/-- A live block holds the ciphertext prefix followed by exactly the unused keystream. -/
inductive Ready (d : Spec) (s : Cursor) : Bytes → Prop
  | whole {c : Bytes} (h : Boundary d s c) : Ready d s c
  | part {full pending unused : Bytes}
      (aligned : full.length % 16 = 0) (pos : 0 < pending.length) (short : pending.length < 16)
      (count : s.counter = (2 + full.length / 16 + 1) % 2^32) (hashed : poly s.xi = digest d full)
      (block : s.block = pending ++ unused) (size : pending.length + unused.length = 16)
      (stream : Stream d (16 + (full ++ pending).length) unused) : Ready d s (full ++ pending)

/-- The AAD's whole blocks, then its padded tail if any, start the message. -/
theorem start (b : Bytes) {xi xi' : Block}
    (hx : poly xi = hash d 0 (d.aad.take (16 * (d.aad.length / 16))))
    (hy : if d.aad.drop (16 * (d.aad.length / 16)) = [] then xi' = xi
      else poly xi' = hash d (poly xi) (pad (d.aad.drop (16 * (d.aad.length / 16))))) :
    Ready d ⟨2, xi', b⟩ [] := by
  let n := 16 * (d.aad.length / 16)
  have hal : (d.aad.take n).length % 16 = 0 := by
    rw [List.length_take_of_le (by omega)]; omega
  have ht : (d.aad.drop n).length < 16 := by rw [List.length_drop]; omega
  have he : hash d 0 d.aad = hash d (poly xi) (d.aad.drop n) := by
    rw [hx, ← hash_append _ _ _ _ hal, List.take_append_drop]
  refine .whole ⟨rfl, rfl, ?_⟩
  simp only [digest, hash_nil, he]
  split at hy
  · rename_i e; rw [hy, e, hash_nil]
  · rename_i e; rw [hy, hash_pad _ ht e]

/-- A message at a block boundary keeps no live stream. -/
theorem Ready.boundary (hs : Ready d s c) (h : c.length % 16 = 0) : Boundary d s c := by
  cases hs with
  | whole hs => exact hs
  | part ha hp hshort => rw [List.length_append] at h; omega

theorem Boundary.ctr {ctr : U32 → Slice U8 → Result (Slice U8)} {ghash}
    (hs : Boundary d s c) (h : Correct d cap ctr ghash) (cu : U32) (hc : cu.val = s.counter)
    (input : Slice U8) (hl : input.length ≤ 192 * 16) :
    ctr cu input ⦃ out => Output d (16 + c.length) input.val out.val ⦄ := by
  have ha := hs.aligned
  have := h.ctr (1 + c.length / 16) cu input (by rw [hc, hs.count]; congr 1; omega) hl
  rwa [show 16 * (1 + c.length / 16) = 16 + c.length by omega] at this

/-- Whole blocks of ciphertext and their hash advance the counter together. -/
theorem Boundary.extend (hs : Boundary d s c) (out : Bytes) (n : Nat)
    (hl : out.length = 16 * n) (xi : Block) (hx : poly xi = hash d (poly s.xi) out) (b : Bytes) :
    Boundary d ⟨(s.counter + n) % 2^32, xi, b⟩ (c ++ out) := by
  have ha := hs.aligned
  constructor
  · rw [List.length_append]; omega
  · simp only [hs.count, List.length_append, Nat.mod_add_mod]; congr 1; omega
  · simp only [digest, hash_append _ _ _ _ ha, hx, hs.hashed]

/-- The first bytes of a piece use the saved stream. They either complete
the block, which then enters GHASH, or end the piece short of it. -/
theorem Ready.resume (hs : Ready d s c) (hp : c.length % 16 ≠ 0) (input : Bytes) :
    let pos := c.length % 16
    let n := min ((16 - pos) % 16) input.length
    let out := xorBytes (input.take n) (s.block.drop pos)
    let block := s.block.take pos ++ out ++ s.block.drop (pos + n)
    pos + n ≤ 16 ∧ (input.take n).length = n ∧ Output d (16 + c.length) (input.take n) out ∧
      block.length = 16 ∧
      (pos + n = 16 → ∀ xi, poly xi = hash d (poly s.xi) block →
        Boundary d ⟨s.counter, xi, block⟩ (c ++ out)) ∧
      (pos + n ≠ 16 → n = input.length ∧ Ready d ⟨s.counter, s.xi, block⟩ (c ++ out)) := by
  cases hs with
  | whole hs => exact absurd hs.aligned hp
  | @part full p u ha hpos hshort hc hx hb hl hu =>
    intro pos n out block
    have hpl : pos = p.length := by
      change (full ++ p).length % 16 = p.length; rw [List.length_append]; omega
    have hn : n = min u.length input.length := by
      change min ((16 - pos) % 16) input.length = _; rw [hpl]; congr 1; omega
    have he : (input.take n).length = n := List.length_take_of_le (by omega)
    have hdrop : s.block.drop pos = u := by rw [hb, hpl, List.drop_left]
    have htake : s.block.take pos = p := by rw [hb, hpl, List.take_left]
    have hrest : s.block.drop (pos + n) = u.drop n := by rw [← List.drop_drop, hdrop]
    obtain ⟨ho, hs'⟩ := hu.consume (a := input.take n) (by rw [he]; omega)
    have hout : out = xorBytes (input.take n) u := by simp only [out, hdrop]
    have hol : out.length = n := by rw [hout, ho.1, he]
    have hblock : block = p ++ out ++ u.drop n := by simp only [block, htake, hrest]
    refine ⟨by omega, he, by rw [hout]; exact ho, by rw [hblock]; simp [hol]; omega, ?_, ?_⟩
    · intro hfull xi hy
      have hun : u.drop n = [] := List.drop_eq_nil_of_le (by omega)
      rw [hblock, hun, List.append_nil] at hy ⊢
      constructor
      · simp only [List.length_append, hol]; omega
      · simp only [List.length_append, hc, hol]; congr 1; omega
      · simp only [digest, List.append_assoc, hash_append _ _ _ _ ha, hy, hx]
    · intro hshort'
      have hsmall : input.length < u.length := by omega
      refine ⟨by omega, ?_⟩
      rw [List.append_assoc full, hblock]
      refine .part (unused := u.drop n) ha (by rw [List.length_append]; omega)
        (by rw [List.length_append]; omega) hc hx rfl (by rw [List.length_append, List.length_drop]; omega) ?_
      rw [he] at hs'
      simpa only [List.length_append, Nat.add_assoc, hol] using hs'

/-- A short last piece reserves one counter for its block. The block's
unused stream is saved, and the piece does not enter GHASH yet. -/
theorem Boundary.tail (hs : Boundary d s c) (input stream : Bytes) (hp : 0 < input.length)
    (hshort : input.length < 16) (hstream : Output d (16 + c.length) zeros stream) :
    Output d (16 + c.length) input (xorBytes input stream) ∧ stream.length = 16 ∧
      Ready d ⟨(s.counter + 1) % 2^32, s.xi, xorBytes input stream ++ stream.drop input.length⟩
        (c ++ xorBytes input stream) := by
  have hl : stream.length = 16 := by simpa [zeros] using hstream.1
  have hks : Stream d (16 + c.length) stream := by
    intro i hi
    have hz : zeros[i]! = 0#u8 := by
      rw [getElem!_pos zeros i (by simpa [zeros] using show i < 16 by omega)]
      exact List.getElem_replicate ..
    rw [hstream.2 i (by rw [← hstream.1]; exact hi), hz]
    exact BitVec.zero_xor
  obtain ⟨ho, ht⟩ := hks.consume (a := input) (by omega)
  refine ⟨ho, hl, .part (unused := stream.drop input.length) hs.aligned
    (by rw [ho.1]; omega) (by rw [ho.1]; omega) ?_ hs.hashed rfl ?_ ?_⟩
  · simp only [hs.count, Nat.mod_add_mod]
  · rw [ho.1, List.length_drop]; omega
  · rw [List.length_append, ho.1, ← Nat.add_assoc]; exact ht

/-- The pending ciphertext is padded exactly once, and only when nonempty. -/
theorem Ready.flush (hs : Ready d s c) (xi : Block)
    (hx : c.length % 16 ≠ 0 → poly xi = hash d (poly s.xi) (pad (s.block.take (c.length % 16))))
    (hz : c.length % 16 = 0 → xi = s.xi) :
    poly xi = digest d c ∧ (c.length % 16 ≠ 0 → (s.block.take (c.length % 16)).length < 16) := by
  cases hs with
  | whole hs =>
    have := hs.aligned
    exact ⟨by rw [hz this]; exact hs.hashed, fun h => absurd this h⟩
  | @part full p u ha hp hshort _ hxi hb _ _ =>
    have hpos : (full ++ p).length % 16 = p.length := by rw [List.length_append]; omega
    rw [hpos, hb, List.take_left] at hx ⊢
    refine ⟨?_, fun _ => hshort⟩
    rw [hx (by omega), digest, hash_append _ _ _ _ ha, hxi, hash_pad _ hshort (List.ne_nil_of_length_pos hp)]
    rfl

private theorem length_block (a m : Nat) (hm : m ≤ limit) :
    padBlocks (lengths a m).val =
      [insertNat64 (insertNat64 (mkfour 0 0 0 0) (8 * a) 1) (8 * m) 0] := by
  rw [pad_one (by simp), lengths, blockBE_to_be, ← lengths_eq _ _ (by unfold limit at hm; omega)]
  have e (n : Nat) : BitVec.ofNat 128 (8 * n) = BitVec.ofNat 128 n <<< 3 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm, BitVec.ofNat_mul]; rfl
  rw [e, e, ← BitVec.shiftLeft_add]

/-- Hashing the lengths after the message, then masking with counter one,
gives one-shot GCM's tag. -/
theorem tag (hm : c.length ≤ limit) {xi y : Block} {out : Bytes} (hx : poly xi = digest d c)
    (hy : poly y = hash d (poly xi) (lengths d.aad.length c.length).val) (ho : Output d 0 y.val out) :
    out.map (·.bv) =
      gctrEncrypt d.j (leQuad32ToBytes (gcmHash d.h (d.aad.map (·.bv)) (c.map (·.bv)))) d.alg d.kw := by
  have he : reverseBytesQuad32 (blockBE y.val) = gcmHash d.h (d.aad.map (·.bv)) (c.map (·.bv)) := by
    apply gcmHash_eq
    change poly y = _
    rw [hy, hx]
    simp only [digest, hash, length_block _ _ hm, List.map_singleton, ghashPoly_cons, ghashPoly_nil,
      List.map_append, ghashPoly_append]
  rw [blockBE, reverseBytesQuad32_involutive] at he
  rw [Output.gctr (off := 0) ho, inc32_zero, ← he, loadBytes,
    leQuad32ToBytes_leBytesToQuad32' _ (by simp)]

end rind.gcm
