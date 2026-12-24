module
public import Rind.VgChaCha20
@[expose] public section

/-! A streaming cursor retains only the unused suffix of the saved block.
Its invariant quantifies over the rest of the message, so feeding a piece
can never change the keystream assigned to any later byte. -/

namespace rind.spec.cursor
open chacha20 (encrypt block Word)
abbrev Bytes := List (BitVec 8)

def xorBytes (x y : Bytes) := List.zipWith (· ^^^ ·) x y

theorem zeros (n : Nat) (xs : Bytes) : xorBytes (List.replicate n 0) xs = xs.take n := by
  unfold xorBytes
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.replicate_succ,List.zipWith,List.take_succ_cons,ih]
      change (0#8 ^^^ x) :: _ = _
      rw [BitVec.zero_xor]

theorem short (k n x : Bytes) (c : Word) (h : x.length ≤ 64) :
    encrypt k c n x = xorBytes x (block k c n) := by
  by_cases he : x = []
  · subst x; rfl
  have := List.length_pos_of_ne_nil he
  rw [encrypt,show (x.length + 63)/64 = 1 by omega,show List.range 1 = [0] by decide]
  simp [List.take_of_length_le h,xorBytes]

structure Cursor where
  counter : Word
  unused : Bytes

def future (k n : Bytes) (s : Cursor) (x : Bytes) :=
  xorBytes x s.unused ++ encrypt k s.counter n (x.drop s.unused.length)

theorem consume (k n x y : Bytes) (s : Cursor) (h : x.length ≤ s.unused.length) :
    future k n s (x ++ y) = xorBytes x s.unused ++
      future k n {s with unused := s.unused.drop x.length} y := by
  unfold future xorBytes
  simp only [List.drop_append,List.drop_eq_nil_of_le h,List.nil_append,List.length_drop]
  conv_lhs => lhs; rhs; rw [← List.take_append_drop x.length s.unused]
  rw [List.zipWith_append (by simp [h]),vg.zipWith_take_length,List.append_assoc]

theorem drain (k n x y : Bytes) (s : Cursor) (h : s.unused.length ≤ x.length) :
    future k n s (x ++ y) = xorBytes (x.take s.unused.length) s.unused ++
      encrypt k s.counter n (x.drop s.unused.length ++ y) := by
  rw [← List.take_append_drop s.unused.length x,List.append_assoc,consume _ _ _ _ _ (by simp),
    List.length_take,min_eq_left h,List.drop_length,future]
  simp [xorBytes]

theorem first (k n x : Bytes) (c : Word) (hk : k.length = 32) (hn : n.length = 12) :
    encrypt k c n x = future k n ⟨c + 1,block k c n⟩ x := by
  have hb := s2n.length_block k c n hk hn
  unfold future
  simp only [hb]
  by_cases hx : x.length ≤ 64
  · rw [short _ _ _ _ hx,List.drop_eq_nil_of_le hx]
    change _ = _ ++ []
    rw [List.append_nil]
  have he := vg.encrypt_append k c n (x.take 64) (x.drop 64) 1 (by simp; omega)
  rw [List.take_append_drop,short k n (x.take 64) c (by simp)] at he
  rw [he]
  have ht : xorBytes (x.take 64) (block k c n) = xorBytes x (block k c n) := by
    unfold xorBytes
    conv_lhs => rhs; rw [← List.take_of_length_le (show (block k c n).length ≤ 64 by omega)]
    rw [← List.take_zipWith,List.take_of_length_le (by simp [hb])]
  rw [ht]; rfl

/-- An aligned call advances the counter by the number of whole blocks.
An optional partial call consumes one block and saves its unused bytes. -/
def next (k n : Bytes) (c : Word) (x : Bytes) : Cursor :=
  let i := x.length / 64 * 64
  let t := x.drop i
  let left := if t.isEmpty then [] else (block k (c + BitVec.ofNat 32 (x.length/64)) n).drop t.length
  ⟨c + BitVec.ofNat 32 ((x.length+63)/64),left⟩

theorem resume (k n x y : Bytes) (c : Word) (hk : k.length = 32) (hn : n.length = 12) :
    encrypt k c n (x ++ y) = encrypt k c n x ++ future k n (next k n c x) y := by
  let i := x.length / 64 * 64
  let t := x.drop i
  let d := c + BitVec.ofNat 32 (x.length/64)
  have ht : t.length < 64 := by simp only [t,List.length_drop,i]; omega
  have hal : (x.take i).length = 64 * (x.length/64) := by simp only [List.length_take,i]; omega
  have split (z : Bytes) : encrypt k c n (x.take i ++ z) =
      encrypt k c n (x.take i) ++ encrypt k d n z := vg.encrypt_append _ _ _ _ _ _ hal
  have he : encrypt k c n x = encrypt k c n (x.take i) ++ encrypt k d n t := by
    simpa only [t,List.take_append_drop] using split t
  have he' := split (t ++ y)
  rw [← List.append_assoc,show x.take i ++ t = x from List.take_append_drop _ _] at he'
  rw [he',he,List.append_assoc]
  congr 1
  by_cases hz : t = []
  · have hl := congrArg List.length hz
    simp only [t,i,List.length_drop,List.length_nil] at hl
    have hx : (x.length+63)/64 = x.length/64 := by omega
    have empty : x.drop (x.length/64*64) = [] := hz
    rw [hz, List.nil_append,show encrypt k d n [] = [] by rfl,List.nil_append]
    simp [next,empty,hx,future,xorBytes,d]
  · have hpos := List.length_pos_of_ne_nil hz
    simp only [t,List.length_drop,i] at hpos
    have hc : c + BitVec.ofNat 32 ((x.length+63)/64) = d + 1 := by
      rw [show (x.length+63)/64 = x.length/64+1 by omega,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
    have hb := s2n.length_block k d n hk hn
    rw [first k n (t ++ y) d hk hn,consume _ _ _ _ _ (by simp only [hb]; omega),short _ _ _ _ ht.le]
    simp [next,hc,show x.drop (x.length/64*64) = t from rfl,hz,d]

/-- Encrypting zeros after `t`, to the end of its last block, encrypts `t` and
gives the keystream `next` keeps. -/
theorem padded (k n : Bytes) (c : BitVec 32) (t : Bytes) (hk : k.length = 32) (hn : n.length = 12) :
    chacha20.encrypt k c n (t ++ List.replicate ((t.length+63)/64*64 - t.length) 0) =
      chacha20.encrypt k c n t ++ (next k n c t).unused := by
  have h := resume k n t (List.replicate ((t.length+63)/64*64 - t.length) 0) c hk hn
  have hu : (next k n c t).unused.length = (t.length+63)/64*64 - t.length := by
    simp only [next]
    split
    · rename_i hz
      simp only [List.isEmpty_iff,List.drop_eq_nil_iff] at hz
      simp only [List.length_nil]; omega
    · rename_i hz
      simp only [List.isEmpty_iff,List.drop_eq_nil_iff] at hz
      rw [List.length_drop,s2n.length_block _ _ _ hk hn,List.length_drop]
      omega
  rw [h,future,zeros,List.take_of_length_le hu.le,
    List.drop_eq_nil_of_le (by rw [List.length_replicate]; exact hu.ge)]
  exact congrArg (chacha20.encrypt k c n t ++ ·) (List.append_nil _)

/-- Counter wrap is harmless after the final block. The unused bytes may
still be consumed, but there is no space left for another block. -/
def Ready (s : Cursor) (len : Nat) : Prop :=
  s.unused.length < 64 ∧ ∃ i, len + s.unused.length = i*64 ∧ s.counter.toNat ≤ 1+i

def Valid (k n msg ct : Bytes) (s : Cursor) : Prop :=
  Ready s msg.length ∧ ∀ y, encrypt k 1 n (msg ++ y) = ct ++ future k n s y

def limit := 2^38 - 64

theorem start (k n : Bytes) : Valid k n [] [] ⟨1,[]⟩ := by
  refine ⟨⟨by decide,0,rfl,by decide⟩,?_⟩
  intro y
  simp [future,xorBytes]

theorem output {k n msg ct s} (h : Valid k n msg ct s) : encrypt k 1 n msg = ct := by
  simpa [future,xorBytes,show ∀ c, encrypt k c n [] = [] from fun _ => rfl] using h.2 []

theorem buffered {k n msg ct s} (h : Valid k n msg ct s) (x : Bytes)
    (hx : x.length ≤ s.unused.length) :
    Valid k n (msg ++ x) (ct ++ xorBytes x s.unused)
      {s with unused := s.unused.drop x.length} := by
  obtain ⟨⟨hu,i,hi,hc⟩,he⟩ := h
  refine ⟨⟨?_,i,?_,hc⟩,?_⟩
  · simp only [List.length_drop]; omega
  · simp only [List.length_append,List.length_drop]; omega
  · intro y
    rw [List.append_assoc,he,consume _ _ _ _ _ hx,List.append_assoc]

theorem room {s len} (h : Ready s len) (x : Bytes) (hl : len + x.length ≤ limit)
    (hx : s.unused.length < x.length) :
    s.counter.toNat + ((x.drop s.unused.length).length + 63)/64 ≤ 2^32 := by
  obtain ⟨_,i,hi,hc⟩ := h
  rw [List.length_drop]
  unfold limit at hl
  omega

theorem advanced {k n msg ct s} (h : Valid k n msg ct s) (x : Bytes)
    (hx : s.unused.length < x.length) (hk : k.length = 32) (hn : n.length = 12) :
    let r := x.drop s.unused.length
    Valid k n (msg ++ x)
      (ct ++ (xorBytes (x.take s.unused.length) s.unused ++ encrypt k s.counter n r))
      (next k n s.counter r) := by
  intro r
  obtain ⟨⟨_,i,hi,hc⟩,he⟩ := h
  constructor
  · have hr : r.length = x.length - s.unused.length := List.length_drop
    have left : (next k n s.counter r).unused.length = (r.length+63)/64*64 - r.length := by
      simp only [next]
      split
      · rename_i hz
        simp at hz
        simp only [List.length_nil]; omega
      · rename_i hz
        simp at hz
        rw [List.length_drop,s2n.length_block _ _ _ hk hn,List.length_drop]
        omega
    refine ⟨by omega,i+(r.length+63)/64,by rw [List.length_append]; omega,?_⟩
    simp only [next,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro y
    rw [List.append_assoc,he,drain _ _ _ _ _ hx.le,resume k n _ y _ hk hn]
    simp only [r,List.append_assoc]

end rind.spec.cursor
