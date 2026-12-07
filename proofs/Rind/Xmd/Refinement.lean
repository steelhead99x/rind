module
public import Rind.Xmd.Model
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec.xmd

namespace rind.xmd

/-- The contracts of the operations the three Rust Xmd instances call. -/
structure Contract (op : Ops C) (hash : Bytes → Bytes) (maxInput : Nat)
    (absorbed : Bytes → C → Prop) : Prop where
  digestPos : 0 < op.digestSize
  digestBound : op.digestSize ≤ 64
  blockBound : op.blockSize ≤ 128
  smallInput : 321 ≤ maxInput
  digestLength : ∀ m, (hash m).length = op.digestSize
  new : op.new ⦃ c => absorbed [] c ⦄
  update : ∀ m c bytes, absorbed m c → m.length + bytes.length ≤ maxInput →
    op.update c bytes ⦃ c' => absorbed (m ++ bytes) c' ⦄
  finish : ∀ m c, absorbed m c → m.length ≤ maxInput → op.finish c ⦃ digest => digest = hash m ⦄

/-- The two variable-sized hash inputs fit the translated context's length
bound. The later blocks have at most 64 + 1 + 255 + 1 bytes. -/
def HashBounds (op : Ops C) (maxInput : Nat) (msg dst : Bytes) : Prop :=
  (255 < dst.length → oversizeLabel.length + dst.length ≤ maxInput) ∧
  op.blockSize + msg.length + 4 + (if dst.length ≤ 255 then dst.length else op.digestSize) ≤ maxInput

variable {C : Type} {op : Ops C} {hash : Bytes → Bytes} {maxInput : Nat}
  {absorbed : Bytes → C → Prop}

private theorem absorbParts (h : Contract op hash maxInput absorbed) (parts : List Bytes)
    (m : Bytes) (c : C) (hc : absorbed m c) (bound : m.length + parts.flatten.length ≤ maxInput) :
    parts.foldlM op.update c ⦃ c' => absorbed (m ++ parts.flatten) c' ⦄ := by
  induction parts generalizing m c with
  | nil =>
    show (ok c : Result C) ⦃ c' => absorbed (m ++ []) c' ⦄
    simpa using hc
  | cons part parts ih =>
    simp only [List.foldlM_cons, List.flatten_cons, List.length_append] at bound ⊢
    step with h.update m c part hc (by omega) as ⟨c', hc'⟩
    apply WP.spec_mono (ih (m ++ part) c' hc' (by simp only [List.length_append]; omega))
    intro r hr
    simpa only [List.append_assoc] using hr

private theorem hashEq (h : Contract op hash maxInput absorbed) (parts : List Bytes)
    (bound : parts.flatten.length ≤ maxInput) :
    op.hash parts = ok (hash parts.flatten) := by
  have hs : op.hash parts ⦃ digest => digest = hash parts.flatten ⦄ := by
    unfold Ops.hash
    apply WP.spec_bind h.new
    intro c hc
    step with absorbParts h parts [] c hc (by simpa using bound) as ⟨c', hc'⟩
    exact h.finish parts.flatten c' (by simpa using hc') bound
  cases he : op.hash parts <;> simp_all

private theorem hashIntoEq (h : Contract op hash maxInput absorbed) (parts : List Bytes)
    (buf : Bytes) (bufBound : op.digestSize ≤ buf.length) (bound : parts.flatten.length ≤ maxInput) :
    op.hashInto parts buf = ok (hash parts.flatten ++ buf.drop op.digestSize) := by
  simp [Ops.hashInto, hashEq h parts bound, bufBound]

private theorem digestPrefix (h : Contract op hash maxInput absorbed) (m buf : Bytes)
    (n : Nat) (hn : n ≤ op.digestSize) :
    (hash m ++ buf.drop op.digestSize).take n = (hash m).take n := by
  apply List.take_append_of_le_length
  simpa only [h.digestLength] using hn

private theorem zipZeros (b : Bytes) :
    List.zipWith (· ^^^ ·) (List.replicate b.length 0#8) b = b := by
  induction b with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ, ih]

private def liveBlock (hash : Bytes → Bytes) (digestSize : Nat) (b₀ dst' : Bytes) : Nat → Bytes
  | 0 => List.replicate digestSize 0#8
  | i + 1 => block hash b₀ dst' i

private theorem liveHash (hash : Bytes → Bytes) (d : Nat) (b₀ dst : Bytes)
    (hb₀ : b₀.length = d) (i : Nat) :
    hash (List.zipWith (· ^^^ ·) (liveBlock hash d b₀ (dstPrime dst) i) b₀ ++
      [octet (i + 1)] ++ dstPrime dst) = block hash b₀ (dstPrime dst) i := by
  cases i with
  | zero => simp [liveBlock, ← hb₀, zipZeros, block]
  | succ k =>
    simp only [liveBlock, block]
    congr 1
    rw [List.zipWith_comm_of_comm BitVec.xor_comm]

private theorem takeBlocks (hash : Bytes → Bytes) (d : Nat) (b₀ dst' : Bytes) (i count n : Nat)
    (h : ∀ m, (hash m).length = d) :
    (blocks hash b₀ dst' i (count + 1)).take n =
      (block hash b₀ dst' i).take (min d n) ++
        (blocks hash b₀ dst' (i + 1) count).take (n - d) := by
  have hlen : (block hash b₀ dst' i).length = d := by cases i <;> simp [block, h]
  rw [blocks, List.take_append, hlen]
  congr 1
  by_cases hn : d ≤ n
  · rw [min_eq_left hn, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  · rw [min_eq_right (by omega)]

/-- At chunk i+1 the live digest prefix is zero or b_i. The written prefix
is carried through verbatim, and each step appends the next RFC block
truncated to the current chunk's size. When the counter has room for the
remaining chunks, the loop overwrites the full remaining slice. -/
private theorem loopEq (h : Contract op hash maxInput absorbed)
    (b0buf dst b₀ : Bytes) (hb0len : b0buf.length = 64) (hb₀ : b0buf.take op.digestSize = b₀)
    (hdst : dst.length ≤ 255)
    (count i : Nat) (previous written remaining : Bytes)
    (hprevLen : previous.length = 64)
    (hprev : previous.take op.digestSize = liveBlock hash op.digestSize b₀ (dstPrime dst) i)
    (capacity : remaining.length ≤ op.digestSize * count) (counter : i + count ≤ 255) :
    expandLoop op b0buf dst [octet dst.length] i previous written remaining =
      ok (written ++ (blocks hash b₀ (dstPrime dst) i count).take remaining.length) := by
  induction count generalizing i previous written remaining with
  | zero =>
    have hempty : remaining = [] := by simpa using capacity
    subst remaining
    simp [expandLoop]
  | succ count ih =>
    by_cases hempty : remaining = []
    · subst remaining
      simp [expandLoop]
    have hnonempty : 0 < remaining.length := by simpa [Nat.pos_iff_ne_zero] using hempty
    have hi : i < 255 := by omega
    rw [expandLoop, dite_eq_left ⟨h.digestPos, hnonempty, hi⟩]
    let x := List.zipWith (· ^^^ ·) previous b0buf
    let parts := [x.take op.digestSize, [octet (i + 1)], dst, [octet dst.length]]
    have hxlen : x.length = 64 := by simp [x, hprevLen, hb0len]
    have hparts : parts.flatten.length ≤ maxInput := by
      simp [parts, List.length_take]
      have := h.digestBound
      have := h.smallInput
      omega
    change (do
      let next ← op.hashInto parts x
      expandLoop op b0buf dst [octet dst.length] (i + 1) next
        (written ++ next.take (min op.digestSize remaining.length)) (remaining.drop op.digestSize)) = _
    rw [hashIntoEq h parts x (by simpa [hxlen] using h.digestBound) hparts]
    simp only [bind_tc_eq, bind_ok]
    have hb₀len : b₀.length = op.digestSize := by
      rw [← hb₀, List.length_take, hb0len, min_eq_left h.digestBound]
    have hblock : hash parts.flatten = block hash b₀ (dstPrime dst) i := by
      simp only [parts, List.flatten_cons, List.flatten_nil, List.append_nil, x,
        List.take_zipWith, hprev, hb₀, dstPrime]
      simpa only [dstPrime, List.append_assoc, List.cons_append, List.nil_append] using
        liveHash hash op.digestSize b₀ dst hb₀len i
    rw [ih (i + 1) (hash parts.flatten ++ x.drop op.digestSize) _ _
      (by simp [h.digestLength, hxlen]; have := h.digestBound; omega)
      (by rw [digestPrefix h _ _ _ (Nat.le_refl _), List.take_of_length_le (by rw [h.digestLength]),
        hblock, liveBlock])
      (by simp only [List.length_drop, Nat.mul_succ] at capacity ⊢; omega)
      (by omega)]
    rw [digestPrefix h _ _ _ (Nat.min_le_left ..), hblock, takeBlocks hash _ _ _ _ _ _ h.digestLength]
    simp only [List.length_drop, List.append_assoc]

/-- With a positive digest size, the ceiling fits in count blocks
exactly when count blocks can hold the requested length. -/
private theorem countFits (n d count : Nat) (hd : 0 < d) :
    blockCount n d ≤ count ↔ n ≤ d * count := by
  have hdiv := Nat.div_lt_iff_lt_mul (x := n + d - 1) (y := count + 1) hd
  rw [Nat.succ_mul, Nat.mul_comm count d] at hdiv
  unfold blockCount
  omega

/-- The RFC expansion writes exactly the requested number of bytes on success. -/
theorem expand_length (h : Contract op hash maxInput absorbed) (msg dst : Bytes) (n : Nat)
    {bytes : Bytes} (e : expand hash op.blockSize op.digestSize msg dst n = some bytes) :
    bytes.length = n := by
  have blocksLen (b₀ dst' : Bytes) (i k : Nat) :
      (blocks hash b₀ dst' i k).length = op.digestSize * k := by
    induction k generalizing i with
    | zero => simp [blocks]
    | succ k ih =>
      have hb : (block hash b₀ dst' i).length = op.digestSize := by
        cases i <;> simp [block, h.digestLength]
      simp [blocks, hb, ih, Nat.mul_succ, Nat.add_comm]
  unfold expand at e
  split at e
  · cases e
    rw [List.length_take, blocksLen, min_eq_left]
    exact (countFits _ _ _ h.digestPos).mp (Nat.le_refl _)
  · contradiction

private theorem lengthBytesEq {len : Nat} (hl : len < 65536) :
    (BitVec.ofNat 16 len).toBEBytes = lengthBytes len := by
  rw [BitVec.toBEBytes, BitVec.toLEBytes, ite_eq_left (by decide : 0 < 16)]
  rw [show 16 - 8 = 8 by decide, BitVec.toLEBytes, ite_eq_left (by decide : 0 < 8)]
  rw [show 8 - 8 = 0 by decide, BitVec.toLEBytes, ite_eq_right (by decide : ¬ 0 < 0)]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    lengthBytes, List.cons.injEq, and_true]
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp [octet, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hl, Nat.shiftRight_eq_div_pow]

private theorem prepareDstEq (h : Contract op hash maxInput absorbed) (dst : Bytes)
    (bound : 255 < dst.length → oversizeLabel.length + dst.length ≤ maxInput) :
    op.prepareDst dst = ok (shortDst hash dst) := by
  by_cases hlen : dst.length ≤ 255
  · simp [Ops.prepareDst, shortDst, hlen, Nat.not_lt_of_ge hlen]
  have hlong : 255 < dst.length := by omega
  simp only [Ops.prepareDst, ite_eq_right hlen, shortDst, ite_eq_left hlong]
  rw [hashIntoEq h _ workBuffer (by simpa [workBuffer] using h.digestBound)
    (by simpa using bound hlong), bind_ok]
  simp [digestPrefix h _ _ _ (Nat.le_refl _), h.digestLength]

/-- Relates RFC success or rejection to the caller's overwritten or unchanged
buffer, respectively. -/
def expected (hash : Bytes → Bytes) (blockSize digestSize : Nat) (msg dst out : Bytes) : Outcome :=
  match expand hash blockSize digestSize msg dst out.length with
  | some bytes => .written bytes
  | none => .wrongLength out

/-- The Rust model returns the RFC expansion of the concatenated parts.
A rejected call preserves every byte of the output. A valid zero-byte
request writes the empty list and uses the same framing as other lengths. -/
theorem expandEq (h : Contract op hash maxInput absorbed) (msg : List Bytes) (dst out : Bytes)
    (bound : valid out.length op.digestSize dst.length → HashBounds op maxInput msg.flatten dst) :
    expandMessageXmd op msg dst out =
      ok (expected hash op.blockSize op.digestSize msg.flatten dst out) := by
  by_cases hlen : out.length < 65536
  · by_cases hdst : dst = []
    · subst dst
      simp [expandMessageXmd, expected, expand, valid, hlen, Nat.not_le_of_lt hlen]
    · have hdstLen : dst.length ≠ 0 := by simpa using hdst
      have hdstBool : dst.isEmpty = false := by simpa using hdst
      have hsize : op.digestSize ≠ 0 := Nat.ne_of_gt h.digestPos
      by_cases hcount : blockCount out.length op.digestSize ≤ 255
      · have hcapacity := (countFits _ _ _ h.digestPos).mp hcount
        have hvalid : valid out.length op.digestSize dst.length := ⟨hlen, hdstLen, hcount⟩
        obtain ⟨hlarge, hframe⟩ := bound hvalid
        have hshortLen : (shortDst hash dst).length =
            if dst.length ≤ 255 then dst.length else op.digestSize := by
          by_cases hdstLen : dst.length ≤ 255
          · simp [shortDst, hdstLen, Nat.not_lt_of_ge hdstLen]
          · simp [shortDst, hdstLen, Nat.lt_of_not_ge hdstLen, h.digestLength]
        have hshort : (shortDst hash dst).length ≤ 255 := by
          rw [hshortLen]
          split <;> have := h.digestBound <;> omega
        simp only [expandMessageXmd, ite_eq_right (Nat.not_le_of_lt hlen), hdstBool, Bool.false_eq_true,
          ite_false, ite_eq_right hsize, ite_eq_right (by omega : ¬ 255 * op.digestSize < out.length), prepareDstEq h dst hlarge,
          bind_ok, ite_eq_right (not_or_intro (Nat.not_lt_of_ge hshort) (Nat.not_lt_of_ge h.blockBound)),
          lengthBytesEq hlen, List.take_replicate, min_eq_left h.blockBound]
        let d := shortDst hash dst
        let parts := [List.replicate op.blockSize 0] ++ msg ++ [lengthBytes out.length, [0], d, [octet d.length]]
        have hparts : parts.flatten = msgPrime op.blockSize msg.flatten (dstPrime d) out.length := by
          simp [parts, List.flatten_append, msgPrime, dstPrime, List.append_assoc]
        have hinput : parts.flatten.length ≤ maxInput := by
          simp only [hparts, msgPrime, dstPrime, lengthBytes, List.length_append, List.length_replicate,
            List.length_cons, List.length_nil, d, hshortLen]
          omega
        change (do
          let b₀ ← op.hashInto parts workBuffer
          let result ← expandLoop op b₀ d [octet d.length] 0 workBuffer [] out
          ok (Outcome.written result)) = _
        rw [hashIntoEq h parts workBuffer (by simpa [workBuffer] using h.digestBound) hinput]
        simp only [bind_tc_eq, bind_ok]
        rw [loopEq h _ d (hash parts.flatten)
          (by simp [workBuffer, h.digestLength]; have := h.digestBound; omega)
          (by rw [digestPrefix h _ _ _ (Nat.le_refl _), List.take_of_length_le (by rw [h.digestLength])])
          hshort _ 0 workBuffer [] out (by simp [workBuffer])
          (by simp only [liveBlock, workBuffer, List.take_replicate, min_eq_left h.digestBound])
          ((countFits _ _ _ h.digestPos).mp (Nat.le_refl _)) (by simpa using hcount)]
        simp [expected, expand, hvalid, hparts, d]
      · have hover : 255 * op.digestSize < out.length := by
          by_contra! fits
          exact hcount ((countFits _ _ _ h.digestPos).mpr (by omega))
        simp [expandMessageXmd, expected, expand, valid, hlen, Nat.not_le_of_lt hlen,
          hdstLen, hdstBool, hsize, hcount, hover]
  · simp [expandMessageXmd, expected, expand, valid, hlen, Nat.le_of_not_gt hlen]

end rind.xmd
