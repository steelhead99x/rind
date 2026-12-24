module
public import Rind.CallDesc
@[expose] public section

/-! How many bytes a Rust value occupies, and that any bytes of that size are a
value. `Operands` needs both to show that its call can happen and return. -/

open Aeneas.Std
namespace rind.abi

theorem word_onto {k : Nat} (bs : List (BitVec 8)) (len : bs.length = k) :
    ∃ w : BitVec (8 * k), w.toLEBytes = bs := by
  subst len
  refine ⟨BitVec.fromLEBytes bs, ?_⟩
  apply List.ext_getElem (by rw [BitVec.toLEBytes_length]; omega)
  intro i h1 h2
  apply BitVec.eq_of_getElem_eq
  intro j hj
  rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ (by omega) hj (by omega), BitVec.fromLEBytes_getElem]
  simp [show (8 * i + j) / 8 = i by omega, Nat.mod_eq_of_lt hj, BitVec.getElem_eq_testBit_toNat]

/-- Values that are exactly the strings of `size` bytes. -/
class Fixed (β : Type) [Layout β] where
  size : Nat
  length : ∀ x : β, (bytes x).length = size
  onto : ∀ bs : List (BitVec 8), bs.length = size → ∃ x : β, bytes x = bs

instance : Fixed U8 :=
  ⟨1, fun _ => BitVec.toLEBytes_length _, fun bs h => (word_onto bs h).imp' (⟨·⟩) fun _ => id⟩
instance : Fixed U32 :=
  ⟨4, fun _ => BitVec.toLEBytes_length _, fun bs h => (word_onto bs h).imp' (⟨·⟩) fun _ => id⟩
instance : Fixed U64 :=
  ⟨8, fun _ => BitVec.toLEBytes_length _, fun bs h => (word_onto bs h).imp' (⟨·⟩) fun _ => id⟩
instance : Fixed I32 :=
  ⟨4, fun _ => BitVec.toLEBytes_length _, fun bs h => (word_onto bs h).imp' (⟨·⟩) fun _ => id⟩
instance {n} : Fixed (Vector (BitVec 8) n) :=
  ⟨n, fun x => x.length_toList, fun bs h => ⟨⟨bs.toArray, by simpa using h⟩, rfl⟩⟩

section
variable {β : Type} [Layout β] [Fixed β] {n : Usize}

private theorem list_length (xs : List β) : (xs.flatMap bytes).length = Fixed.size β * xs.length := by
  rw [List.length_flatMap, List.map_congr_left fun x _ => Fixed.length x, List.map_const', List.sum_replicate,
    smul_eq_mul, Nat.mul_comm]

private theorem list_onto : ∀ (n : Nat) (bs : List (BitVec 8)), bs.length = Fixed.size β * n →
    ∃ xs : List β, xs.length = n ∧ xs.flatMap bytes = bs
  | 0, bs, h => ⟨[], rfl, (List.eq_nil_of_length_eq_zero h).symm⟩
  | n + 1, bs, h => by
    rw [Nat.mul_succ] at h
    obtain ⟨x, hx⟩ := Fixed.onto (β := β) (bs.take (Fixed.size β)) (by rw [List.length_take]; omega)
    obtain ⟨xs, len, eq⟩ := list_onto n (bs.drop (Fixed.size β)) (by rw [List.length_drop]; omega)
    exact ⟨x :: xs, by rw [List.length_cons, len], by rw [List.flatMap_cons, hx, eq, List.take_append_drop]⟩

instance : Fixed (Aeneas.Std.Array β n) where
  size := Fixed.size β * n.val
  length x := by rw [← x.property]; exact list_length x.val
  onto bs h := by
    obtain ⟨xs, len, eq⟩ := list_onto n.val bs h
    exact ⟨.from xs len, (congrArg (List.flatMap bytes) (Array.from_val xs len)).trans eq⟩

instance {α : Type} [Layout α] [Fixed α] : Fixed (α × β) where
  size := Fixed.size α + Fixed.size β
  length x := (List.length_append ..).trans (congrArg₂ (· + ·) (Fixed.length x.1) (Fixed.length x.2))
  onto bs h := by
    obtain ⟨x, hx⟩ := Fixed.onto (β := α) (bs.take (Fixed.size α)) (by rw [List.length_take]; omega)
    obtain ⟨y, hy⟩ := Fixed.onto (β := β) (bs.drop (Fixed.size α)) (by rw [List.length_drop]; omega)
    exact ⟨(x, y), (congrArg₂ (· ++ ·) hx hy).trans (List.take_append_drop ..)⟩

@[simp] theorem size_u8 : Fixed.size U8 = 1 := rfl
@[simp] theorem size_u32 : Fixed.size U32 = 4 := rfl
@[simp] theorem size_vector {n : Nat} : Fixed.size (Vector (BitVec 8) n) = n := rfl
@[simp] theorem size_prod {α : Type} [Layout α] [Fixed α] : Fixed.size (α × β) = Fixed.size α + Fixed.size β := rfl
@[simp] theorem size_u64 : Fixed.size U64 = 8 := rfl
@[simp] theorem size_i32 : Fixed.size I32 = 4 := rfl
@[simp] theorem size_array : Fixed.size (Aeneas.Std.Array β n) = Fixed.size β * n.val := rfl
@[simp] theorem bytes_length (x : β) : (bytes x).length = Fixed.size β := Fixed.length x
@[simp] theorem slice_length (x : Slice β) : (bytes x).length = Fixed.size β * x.val.length := list_length x.val

/-- Any bytes as long as a slice are some slice of its length. -/
theorem slice_onto (x : Slice β) (bs : List (BitVec 8)) (h : bs.length = Fixed.size β * x.val.length) :
    ∃ y : Slice β, bytes y = bs := by
  obtain ⟨xs, len, eq⟩ := list_onto x.val.length bs h
  exact ⟨.from xs (len ▸ x.property), (congrArg (List.flatMap bytes) (Slice.from_val xs _)).trans eq⟩

/-- Any bytes as long as a slice and then a buffer of known size are some slice of its length and that buffer. -/
theorem slice_fixed_onto {γ : Type} [Layout γ] [Fixed γ] (x : Slice β) (bs : List (BitVec 8))
    (h : bs.length = Fixed.size β * x.val.length + Fixed.size γ) : ∃ y : Slice β × γ, bytes y = bs := by
  obtain ⟨y, hy⟩ := slice_onto x (bs.take (Fixed.size β * x.val.length)) (by rw [List.length_take]; omega)
  obtain ⟨z, hz⟩ := Fixed.onto (β := γ) (bs.drop (Fixed.size β * x.val.length)) (by rw [List.length_drop]; omega)
  exact ⟨(y, z), (congrArg₂ (· ++ ·) hy hz).trans (List.take_append_drop ..)⟩

/-- As `slice_fixed_onto`, for a buffer of known size and then a slice. -/
theorem fixed_slice_onto {γ : Type} [Layout γ] [Fixed γ] (x : Slice β) (bs : List (BitVec 8))
    (h : bs.length = Fixed.size γ + Fixed.size β * x.val.length) : ∃ y : γ × Slice β, bytes y = bs := by
  obtain ⟨z, hz⟩ := Fixed.onto (β := γ) (bs.take (Fixed.size γ)) (by rw [List.length_take]; omega)
  obtain ⟨y, hy⟩ := slice_onto x (bs.drop (Fixed.size γ)) (by rw [List.length_drop]; omega)
  exact ⟨(z, y), (congrArg₂ (· ++ ·) hz hy).trans (List.take_append_drop ..)⟩
end

theorem memoryBytes_length (m : VG.Mem) (p : VG.Addr) (n : Nat) : (memoryBytes m p n).length = n := by
  simp [memoryBytes]

/-- `Operands.onto` asks for a result with as many bytes as the mutable buffers. -/
theorem contents_length (m : VG.Mem) (rs : List VG.Region) : (contents m rs).length = (rs.map (·.len)).sum := by
  simp [contents, List.length_flatMap, memoryBytes_length]

/-- The first buffer's contents, and the others'. -/
theorem contents_pair {α β : Type} [Layout α] [Layout β] {x : α × β} {m : VG.Mem} {r : VG.Region}
    {rs : List VG.Region} (h : bytes x = contents m (r :: rs))
    (len : (bytes x.1).length = r.len ∨ (bytes x.2).length = (rs.map (·.len)).sum) :
    bytes x.1 = memoryBytes m r.base r.len ∧ bytes x.2 = contents m rs := by
  have split : bytes x.1 ++ bytes x.2 = memoryBytes m r.base r.len ++ contents m rs := h
  rcases len with len | len
  · exact List.append_inj split (by rw [len, memoryBytes_length])
  · exact List.append_inj' split (by rw [len, contents_length])

/-- As `contents_pair`, for the last buffer. -/
theorem contents_one {bs : List (BitVec 8)} {m : VG.Mem} {r : VG.Region} (h : bs = contents m [r]) :
    bs = memoryBytes m r.base r.len := h.trans (List.append_nil _)

end rind.abi
