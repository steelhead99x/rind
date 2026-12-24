module
public import Rind.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# What the translation calls outside rind and Aeneas's library

Models of the standard-library items rind's translation and theorems use that
Aeneas's library lacks, each following the Rust standard library, and opaque
declarations for the random source and assertion formatting, both outside
the functional spec.
`Rind.X86_64.Simd` models intrinsics.
-/

/-- `Option::and_then`. -/
def core.option.Option.and_then {T U F : Type _}
    (inst : core.ops.function.FnOnce F T (Option U)) : Option T → F → Result (Option U)
  | none, _ => ok none
  | some x, f => inst.call_once f x

/-- `Option::ok_or_else`. -/
def core.option.Option.ok_or_else {T E F : Type _}
    (inst : core.ops.function.FnOnce F Unit E) : Option T → F → Result (core.result.Result T E)
  | some x, _ => ok (.Ok x)
  | none, f => do
    let e ← inst.call_once f ()
    ok (.Err e)

/-- `Option::unwrap_or_else`. -/
def core.option.Option.unwrap_or_else {T F : Type _}
    (inst : core.ops.function.FnOnce F Unit T) : Option T → F → Result T
  | some x, _ => ok x
  | none, f => inst.call_once f ()

/-- `Result::ok`. -/
def core.result.Result.ok {T E : Type _} :
    core.result.Result T E → Result (Option T)
  | .Ok x => Std.Result.ok (some x)
  | .Err _ => Std.Result.ok none

/-- Only the error variant is observed, not the error value. -/
def core.result.Result.is_err {T E : Type _} : core.result.Result T E → Result Bool
  | .Err _ => Std.Result.ok true
  | .Ok _ => Std.Result.ok false

/-- `Vec::try_reserve_exact` preserves the elements on either outcome. The caller
supplies the allocator decision and observes only the error discriminant. -/
def alloc.vec.Vec.try_reserve_exact {T : Type _} (granted : Nat → Nat → Bool)
    (_A : Type _) (v : alloc.vec.Vec T) (n : Usize) :
    Result (core.result.Result Unit Unit × alloc.vec.Vec T) :=
  Std.Result.ok (if granted v.val.length n.val then .Ok () else .Err (), v)

/-- `Result::map`. -/
def core.result.Result.map {T E U F : Type _} (inst : core.ops.function.FnOnce F T U) :
    core.result.Result T E → F → Result (core.result.Result U E)
  | .Ok x, f => do
    let y ← inst.call_once f x
    Std.Result.ok (.Ok y)
  | .Err e, _ => Std.Result.ok (.Err e)

/-- `<[T]>::first`. -/
def core.slice.Slice.first {T : Type _} (s : Slice T) : Result (Option T) :=
  Std.Result.ok s.val.head?

/-- `Option::as_ref`, whose reference Aeneas erases. -/
def core.option.Option.as_ref {T : Type _} (o : Option T) : Result (Option T) :=
  Std.Result.ok o

/-- `Option<&T>::copied`, of a value Aeneas passes by copy already. -/
def core.option.OptionShared0T.copied {T : Type _} (_ : core.marker.Copy T) (o : Option T) :
    Result (Option T) :=
  Std.Result.ok o

/-- `<[T]>::split_first`. -/
def core.slice.Slice.split_first {T : Type _} (s : Slice T) : Result (Option (T × Slice T)) :=
  match h : s.val with
  | [] => Std.Result.ok none
  | x :: rest => Std.Result.ok (some (x, .from rest (by have := s.property; simp [h] at this; omega)))

/-- `<[T]>::split_last`: the last element, then the ones before it. -/
def core.slice.Slice.split_last {T : Type _} (s : Slice T) : Result (Option (T × Slice T)) :=
  match s.val.getLast? with
  | none => Std.Result.ok none
  | some x => Std.Result.ok (some (x, .from s.val.dropLast (by
      have := s.property; simp only [List.length_dropLast]; omega)))

/-- `Option::as_deref` borrows the contents through `Deref`. -/
def core.option.Option.as_deref {T U : Type _} (inst : core.ops.deref.Deref T U) :
    Option T → Result (Option U)
  | none => Std.Result.ok none
  | some x => do
    let y ← inst.deref x
    Std.Result.ok (some y)

/-- `Option::as_deref_mut`: the contents' `deref_mut` borrow. Its write-back
keeps the variant, which the borrow cannot change. -/
def core.option.Option.as_deref_mut {T Target : Type _} (inst : core.ops.deref.DerefMut T Target) :
    Option T → Result (Option Target × (Option Target → Option T))
  | none => Std.Result.ok (none, fun _ => none)
  | some x => do
    let (y, back) ← inst.deref_mut x
    Std.Result.ok (some y, fun o => some (match o with | some y' => back y' | none => x))

/-- `<&[T]>::default` is the empty slice. -/
def Shared0Slice.Insts.CoreDefaultDefault.default (T : Type _) : Result (Slice T) :=
  Std.Result.ok (Slice.new T)

/-- `<&mut [T]>::default`: the empty slice. -/
def Mut0Slice.Insts.CoreDefaultDefault.default (T : Type _) : Result (Slice T) :=
  Std.Result.ok (Slice.new T)

/-- A shared borrow has no write-back. -/
def core.option.Option.unwrap_or_default_shared {T : Type _} (inst : core.default.Default T) :
    Option T → Result T
  | some x => Std.Result.ok x
  | none => inst.default

/-- `Option::unwrap_or_default` of a mutable borrow returns the contents,
or the default, whose write-back leaves `None`. -/
def core.option.Option.unwrap_or_default {T : Type _} (inst : core.default.Default T) :
    Option T → Result (T × (T → Option T))
  | some x => Std.Result.ok (x, fun y => some y)
  | none => do
    let d ← inst.default
    Std.Result.ok (d, fun _ => none)

/-- `Option`'s `?`: continue with the value, or break with `None`. -/
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | some x => ok (.Continue x)
  | none => ok (.Break none)

/-- `Option`'s `?` returning a `None` residual. -/
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (T : Type _) (_ : Option Never) : Result (Option T) :=
  ok none

/-- `<[T]>::first_chunk::<N>`: the first `N` elements, if there are that many. -/
def core.slice.Slice.first_chunk {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option (Array T N)) :=
  if h : N.val ≤ s.length then
    Std.Result.ok (some (Array.from (s.val.take N.val) (by simp [Slice.length] at h; simp [h])))
  else Std.Result.ok none

/-- `<[T]>::first_chunk_mut::<N>`: the first `N` elements and a write-back. -/
def core.slice.Slice.first_chunk_mut {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result ((Option (Array T N)) × (Option (Array T N) → Slice T)) :=
  if h : N.val ≤ s.length then
    Std.Result.ok (some (Array.from (s.val.take N.val) (by simp [Slice.length] at h; simp [h])), fun o =>
      match o with
      | none => s
      | some a => Slice.from (s.val.setSlice! 0 a.val) (by
          simp only [List.length_setSlice!]
          exact s.property))
  else Std.Result.ok (none, fun _ => s)

/-- `<[[T; N]]>::as_flattened_mut`: the arrays' elements in order, which write
back to them `N` at a time. Rust's length never overflows for an element with
a size, so the failure is unreachable. -/
def core.slice.SliceArray.as_flattened_mut {T : Type _} {N : Std.Usize} (s : Slice (Array T N)) :
    Result ((Slice T) × (Slice T → Slice (Array T N))) :=
  let flat := s.val.flatMap (·.val)
  if h : flat.length ≤ Usize.max then
    Std.Result.ok (Slice.from flat h, fun t =>
      Slice.from (s.val.mapIdx fun i a =>
        a.from_slice (Slice.from ((t.val.drop (i * N.val)).take N.val)
          (by have := t.property; simp only [List.length_take, List.length_drop]; omega)))
        (by simp))
  else Std.Result.fail .panic

/-- `<[[T; N]]>::as_flattened`: the arrays' elements in order. Rust's length
never overflows for an element with a size, so the failure is unreachable. -/
def core.slice.SliceArray.as_flattened {T : Type _} {N : Std.Usize} (s : Slice (Array T N)) :
    Result (Slice T) :=
  let flat := s.val.flatMap (·.val)
  if h : flat.length ≤ Usize.max then Std.Result.ok (Slice.from flat h)
  else Std.Result.fail .panic

/-- `<Option<T> as Clone>::clone`: the value's own clone, if there is one. -/
def core.option.Option.Insts.CoreCloneClone.clone {T : Type _} (inst : core.clone.Clone T) :
    Option T → Result (Option T)
  | none => Std.Result.ok none
  | some x => do
    let y ← inst.clone x
    Std.Result.ok (some y)

/-- `<[T; N]>::map`: `f` called on each element in order. -/
def core.array.Array.map {T F U : Type _} {N : Std.Usize} (inst : core.ops.function.FnMut F T U)
    (a : Array T N) (f : F) : Result (Array U N) := do
  let (l, _) ← a.val.foldlM (fun (acc, f) x => do
    let (y, f) ← inst.call_mut f x
    ok (acc ++ [y], f)) ([], f)
  if h : l.length = N.val then ok (Array.from l h) else fail .panic

/-- `usize::div_ceil`, which panics on a zero divisor. -/
def core.num.Usize.div_ceil (a b : Std.Usize) : Result Std.Usize :=
  if h : b.val = 0 then fail .panic
  else ok (UScalar.ofNatCore ((a.val + b.val - 1) / b.val) (by
    have ha := a.hBounds
    apply Nat.div_lt_of_lt_mul
    obtain ⟨c, hc⟩ : ∃ c, b.val = c + 1 := ⟨b.val - 1, by omega⟩
    generalize (2 : Nat) ^ UScalarTy.Usize.numBits = N at ha ⊢
    rw [hc, show a.val + (c + 1) - 1 = a.val + c by omega]
    nlinarith [Nat.mul_le_mul_left c (show 1 ≤ N by omega)]))

/-- `u32::div_ceil`, which panics on a zero divisor. -/
def core.num.U32.div_ceil (a b : Std.U32) : Result Std.U32 :=
  if h : b.val = 0 then fail .panic
  else ok (UScalar.ofNatCore ((a.val + b.val - 1) / b.val) (by
    have ha := a.hBounds
    apply Nat.div_lt_of_lt_mul
    obtain ⟨c, hc⟩ : ∃ c, b.val = c + 1 := ⟨b.val - 1, by omega⟩
    generalize (2 : Nat) ^ UScalarTy.U32.numBits = N at ha ⊢
    rw [hc, show a.val + (c + 1) - 1 = a.val + c by omega]
    nlinarith [Nat.mul_le_mul_left c (show 1 ≤ N by omega)]))

/-- `usize::ilog2`, the floor of the base-2 logarithm, which panics on zero. -/
def core.num.Usize.ilog2 (a : Std.Usize) : Result Std.U32 :=
  if h : a.val = 0 then fail .panic
  else ok (UScalar.ofNatCore (Nat.log2 a.val) (by
    have ha := a.hBounds
    have h64 : a.val < 2 ^ 64 := by
      rcases System.Platform.numBits_eq with h' | h' <;>
        simp only [UScalarTy.numBits, h'] at ha <;> omega
    have : Nat.log2 a.val < 64 := (Nat.log2_lt h).mpr h64
    simp only [UScalarTy.numBits]
    omega))

/-- `bool::then_some`. -/
def core.bool.Bool.then_some {T : Type _} (b : Bool) (t : T) : Result (Option T) :=
  Std.Result.ok (if b then some t else none)

/-- `<&[T] as PartialEq<[U; N]>>::eq`: the slice compared with the whole
array, as slices. -/
def Shared0Slice.Insts.CoreCmpPartialEqArray.eq {T U : Type _} {N : Std.Usize}
    (inst : core.cmp.PartialEq T U) (s : Slice T) (a : Array U N) : Result Bool :=
  core.slice.cmp.PartialEqSlice.eq inst s a.to_slice

/-- `i16::wrapping_neg`: the negation modulo 2^16. -/
def core.num.I16.wrapping_neg (x : Std.I16) : Result Std.I16 :=
  Std.Result.ok ⟨-x.bv⟩

/-- `i32::wrapping_neg`: the negation modulo 2^32. -/
def core.num.I32.wrapping_neg (x : Std.I32) : Result Std.I32 :=
  Std.Result.ok ⟨-x.bv⟩

/-- `u8::wrapping_neg` computes negation modulo 2^8. -/
def core.num.U8.wrapping_neg (x : Std.U8) : Result Std.U8 :=
  Std.Result.ok ⟨-x.bv⟩

/-- `u32::wrapping_neg` computes negation modulo 2^32. -/
def core.num.U32.wrapping_neg (x : Std.U32) : Result Std.U32 :=
  Std.Result.ok ⟨-x.bv⟩

/-- `u64::wrapping_neg`: the negation modulo 2^64. -/
def core.num.U64.wrapping_neg (x : Std.U64) : Result Std.U64 :=
  Std.Result.ok ⟨-x.bv⟩

/-- `usize::wrapping_neg` negates modulo the machine word size. -/
def core.num.Usize.wrapping_neg (x : Std.Usize) : Result Std.Usize :=
  ok ⟨-x.bv⟩

/-- `i8::unsigned_abs`. -/
def core.num.I8.unsigned_abs (x : Std.I8) : Result Std.U8 :=
  Std.Result.ok ⟨BitVec.ofNat 8 x.val.natAbs⟩

/-- `<[T]>::as_chunks::<N>`: the slice's leading `N`-element chunks, and what
is left. It panics for `N` of zero. -/
def core.slice.Slice.as_chunks {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result ((Slice (Array T N)) × (Slice T)) :=
  if N.val = 0 then Std.Result.fail .panic
  else
    let k := s.length / N.val
    have hk : k * N.val ≤ s.length := Nat.div_mul_le_self _ _
    Std.Result.ok
      (Slice.from (List.ofFn fun i : Fin k =>
          Array.from ((s.val.drop (i.val * N.val)).take N.val) (by
            have : (i.val + 1) * N.val ≤ k * N.val := Nat.mul_le_mul_right _ i.isLt
            simp only [List.length_take, List.length_drop, Slice.length] at hk ⊢
            rw [Nat.add_mul, Nat.one_mul] at this
            omega))
        (by have := s.property; simp only [List.length_ofFn]
            exact le_trans (Nat.div_le_self _ _) this),
       Slice.from (s.val.drop (k * N.val)) (by have := s.property; simp; omega))

/-- `core::slice::Chunks`: what is left of the slice, and the chunk size. -/
structure core.slice.iter.Chunks (T : Type _) where
  rest : Slice T
  size : Std.Usize

/-- `<[T]>::chunks`: the slice in pieces of `size` elements, the last shorter.
It panics for a size of zero. -/
def core.slice.Slice.chunks {T : Type _} (s : Slice T) (size : Std.Usize) :
    Result (core.slice.iter.Chunks T) :=
  if size.val = 0 then Std.Result.fail .panic else Std.Result.ok ⟨s, size⟩

/-- `Chunks::next`: the next `size` elements, or all that is left if fewer,
and none once nothing is. -/
def core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next {T : Type _}
    (c : core.slice.iter.Chunks T) : Result (Option (Slice T) × core.slice.iter.Chunks T) :=
  if c.rest.length = 0 then Std.Result.ok (none, c)
  else
    let head := Slice.from (c.rest.val.take c.size.val) (by
      have := c.rest.property; simp only [List.length_take]; omega)
    let tail := Slice.from (c.rest.val.drop c.size.val) (by
      have := c.rest.property; simp only [List.length_drop]; omega)
    Std.Result.ok (some head, { rest := tail, size := c.size })

/-- `<[T]>::as_chunks_mut::<N>`: `as_chunks`'s views, which write back to the
slice the chunks in order, then what is left. -/
def core.slice.Slice.as_chunks_mut {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (((Slice (Array T N)) × (Slice T)) × ((Slice (Array T N)) × (Slice T) → Slice T)) := do
  let views ← core.slice.Slice.as_chunks N s
  ok (views, fun (chunks, rest) =>
    let l := chunks.val.flatMap (·.val) ++ rest.val
    if h : l.length ≤ Usize.max then Slice.from l h else s)

/-- `core::hint::black_box`: the value itself. -/
def core.hint.black_box {T : Type _} (x : T) : Result T := Std.Result.ok x

/-- `usize::try_from(u64)`, which fails for a value past `usize::MAX`. -/
def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : Std.U64) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .Usize x

/-- `<[T]>::split_first_chunk::<N>`: the first `N` elements and the rest, if
there are that many. -/
def core.slice.Slice.split_first_chunk {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option ((Array T N) × (Slice T))) :=
  if h : N.val ≤ s.length then
    Std.Result.ok (some (Array.from (s.val.take N.val) (by simp [Slice.length] at h; simp [h]),
      Slice.from (s.val.drop N.val) (by have := s.property; simp; omega)))
  else Std.Result.ok none

/-- `<[T]>::split_at_checked`: the first `mid` elements and the rest, if
there are that many. -/
def core.slice.Slice.split_at_checked {T : Type _} (s : Slice T) (mid : Std.Usize) :
    Result (Option ((Slice T) × (Slice T))) :=
  if mid.val ≤ s.length then
    Std.Result.ok (some (Slice.from (s.val.take mid.val)
        (by have := s.property; simp only [List.length_take]; omega),
      Slice.from (s.val.drop mid.val)
        (by have := s.property; simp only [List.length_drop]; omega)))
  else Std.Result.ok none

/-- `core::slice::from_mut`: the one-element slice, which writes back to it. -/
def core.slice.raw.from_mut {T : Type _} (x : T) : Result ((Slice T) × (Slice T → T)) :=
  Std.Result.ok (Slice.from [x] (by simp; scalar_tac), fun s => s.val.headD x)

/-- `<[T]>::last_chunk::<N>`: the last `N` elements, if there are that many. -/
def core.slice.Slice.last_chunk {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option (Array T N)) :=
  if h : N.val ≤ s.length then
    Std.Result.ok (some (Array.from (s.val.drop (s.length - N.val)) (by
      simp [Slice.length] at h ⊢; omega)))
  else Std.Result.ok none

/-- `usize::next_multiple_of`: the least multiple of `b` at least `a`, which
panics for a zero `b` and, as Aeneas's arithmetic does, on overflow. -/
def core.num.Usize.next_multiple_of (a b : Std.Usize) : Result Std.Usize := do
  let r ← a % b
  if r = 0#usize then Std.Result.ok a
  else
    let d ← b - r
    a + d

/-- Write-only storage starts with arbitrary contents. The caller must prove
every word is written before reading the result. -/
abbrev core.mem.maybe_uninit.MaybeUninit (T : Type _) : Type _ := T

/-- `ManuallyDrop<T>`, which only keeps `T`'s drop from running: the value it
wraps. -/
abbrev core.mem.manually_drop.ManuallyDrop (T : Type _) : Type _ := T

/-- `<ManuallyDrop<T> as DerefMut>::deref_mut`: the wrapped value, which the
borrow writes back whole. -/
def core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDerefMut.deref_mut {T : Type _} (x : T) :
    Result (T × (T → T)) :=
  Std.Result.ok (x, fun y => y)

/-- `ManuallyDrop::new`, which Aeneas translates as the value it wraps. -/
def core.mem.manually_drop.ManuallyDrop.new {T : Type _} (x : T) : Result T :=
  Std.Result.ok x

/-- `<ManuallyDrop<T> as Deref>::deref`: the wrapped value. -/
def core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref {T : Type _} (x : T) :
    Result T :=
  Std.Result.ok x

/-- `<[T]>::last`. -/
def core.slice.Slice.last {T : Type _} (s : Slice T) : Result (Option T) :=
  Std.Result.ok s.val.getLast?

/-- `<&u64 as Shr<usize>>::shr`, which overflows for a shift of 64 or more,
as `u64`'s own does. -/
def Shared0U64.Insts.CoreOpsBitShrUsizeU64.shr (x : Std.U64) (y : Std.Usize) : Result Std.U64 :=
  x >>> y

/-- The borrowed-byte shift used to extract the high signed-radix nibble. -/
def Shared0U8.Insts.CoreOpsBitShrI32U8.shr (x : Std.U8) (y : Std.I32) : Result Std.U8 :=
  x >>> y

/-- `<&u8 as BitAnd<u8>>::bitand`. -/
def Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand (x y : Std.U8) : Result Std.U8 :=
  Std.Result.ok (x &&& y)

/-- `<&u64 as BitAnd<u64>>::bitand`. -/
def Shared0U64.Insts.CoreOpsBitBitAndU64U64.bitand (x y : Std.U64) : Result Std.U64 :=
  Std.Result.ok (x &&& y)

/-- The boxed byte slice owns the same bytes. Only instantiated at u8. -/
def BoxSlice.Insts.CoreConvertFromShared0Slice.from {T : Type} (_ : core.clone.Clone T)
    (xs : Slice T) : Result (Slice T) := ok xs

/-- `<Vec<T> as AsMut<[T]>>::as_mut`: the whole vector, which writes back to it. -/
def alloc.vec.Vec.Insts.CoreConvertAsMutSlice.as_mut {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) :
    Result ((Slice T) × (Slice T → alloc.vec.Vec T)) :=
  ok (alloc.vec.Vec.deref_mut v)

/-- `impl AsMut<[T]> for Vec<T>`, as Aeneas translates it. -/
@[reducible]
def alloc.vec.Vec.Insts.CoreConvertAsMutSlice (T : Type _) (A : Type _) :
    core.convert.AsMut (alloc.vec.Vec T) (Slice T) := {
  as_mut := alloc.vec.Vec.Insts.CoreConvertAsMutSlice.as_mut A
}

/-- `<Vec<T> as Extend<&T>>::extend`: the elements the iterator yields, copied
and appended in order. It panics past `usize::MAX` elements, as Aeneas's
`extend_from_slice` does. -/
def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend {T : Type _} (_A : Type _)
    {I : Type _} {IntoIter : Type _} (_ : core.marker.Copy T)
    (inst : core.iter.traits.collect.IntoIterator I T IntoIter) (v : alloc.vec.Vec T) (i : I) :
    Result (alloc.vec.Vec T) := do
  let it ← inst.into_iter i
  let l ← alloc.vec.FromIteratorVec.iterToList inst.iteratorInst it []
  if h : v.length + l.length ≤ Usize.max then
    ok (alloc.vec.Vec.from (v.val ++ l) (by simpa [alloc.vec.Vec.length] using h))
  else fail .panic

/-- `impl Extend<&T> for Vec<T>`, as Aeneas translates it. -/
@[reducible]
def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT {T : Type _} (A : Type _)
    (copyInst : core.marker.Copy T) : core.iter.traits.collect.Extend (alloc.vec.Vec T) T := {
  extend := fun {I IntoIter} inst =>
    alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend A copyInst (I := I)
      (IntoIter := IntoIter) inst
}

/-- `u64::ilog2`, which panics for zero. -/
def core.num.U64.ilog2 (x : Std.U64) : Result Std.U32 :=
  if x.val = 0 then Std.Result.fail .panic
  else Std.Result.ok ⟨BitVec.ofNat 32 x.val.log2⟩

/-- `RangeInclusive::contains`, through `RangeBounds::contains`: the start
at most the item, and the item at most the end, or below it once the range
is exhausted. -/
def core.ops.range.RangeInclusive.contains {Idx U : Type _}
    (_ : core.cmp.PartialOrd Idx Idx) (startInst : core.cmp.PartialOrd Idx U)
    (endInst : core.cmp.PartialOrd U Idx) (r : core.ops.range.RangeInclusive Idx) (item : U) :
    Result Bool := do
  let above ← startInst.le r.start item
  if above then
    if r.exhausted then endInst.lt item r.«end» else endInst.le item r.«end»
  else Std.Result.ok false

/-- `Option`'s `PartialEq`: both `None`, or both `Some` of equal values. -/
def core.option.Option.Insts.CoreCmpPartialEqOption.eq {T : Type _}
    (inst : core.cmp.PartialEq T T) : Option T → Option T → Result Bool
  | none, none => Std.Result.ok true
  | some a, some b => inst.eq a b
  | _, _ => Std.Result.ok false

/-- `<&mut A as PartialEq<&mut B>>::eq`: `A`'s `PartialEq<B>`. -/
def Mut1A.Insts.CoreCmpPartialEqMut0B.eq {A B : Type _} (inst : core.cmp.PartialEq A B)
    (a : A) (b : B) : Result Bool :=
  inst.eq a b

/-- `getrandom::fill` projected to the mutable-slice signature Aeneas translates. -/
def getrandom.fill (s : Slice Std.U8) :
    Result (core.result.Result Unit getrandom.error.Error × Slice Std.U8) := do
  let (r, out) ← getrandom.fillBorrowed s
  ok (r, out.val)

/-- A returned borrow has the original length, including on a system error. -/
theorem getrandom.fill_length {s out : Slice Std.U8} {r}
    (h : getrandom.fill s = ok (r, out)) : out.length = s.length := by
  unfold getrandom.fill at h
  cases hr : getrandom.fillBorrowed s with
  | ret p =>
    rcases p with ⟨status, bytes⟩
    simp [hr] at h
    exact h.2 ▸ bytes.property
  | vis e k => simp [hr] at h
  | div => simp [hr] at h

/-- The system source returns on the zeroed buffer a caller passes. -/
def getrandom.Returns (n : Std.Usize) : Prop :=
  ∃ p, getrandom.fillBorrowed (Array.repeat n 0#u8).to_slice = ok p

theorem getrandom.fill_returns {n} (h : getrandom.Returns n) :
    ∃ r out, getrandom.fill (Array.repeat n 0#u8).to_slice = ok (r, out) := by
  obtain ⟨⟨r, out⟩, hr⟩ := h
  exact ⟨r, out.val, by simp [getrandom.fill, hr]⟩

/-- `core::array::from_fn`: `f` called on each index in order. -/
def core.array.from_fn {T F : Type _} (N : Std.Usize)
    (inst : core.ops.function.FnMut F Std.Usize T) (f : F) : Result (Array T N) := do
  let (l, _) ← (List.range N.val).attach.foldlM (fun (acc, f) ⟨i, hi⟩ => do
    let (y, f) ← inst.call_mut f (UScalar.ofNatCore i (Nat.lt_trans (List.mem_range.mp hi) N.hBounds))
    ok (acc ++ [y], f)) ([], f)
  if h : l.length = N.val then ok (Array.from l h) else fail .panic

/-- `u32::swap_bytes`: the four bytes in the other order. -/
def core.num.U32.swap_bytes (x : Std.U32) : Result Std.U32 :=
  Std.Result.ok ⟨x.bv.extractLsb' 0 8 ++ x.bv.extractLsb' 8 8 ++ x.bv.extractLsb' 16 8 ++ x.bv.extractLsb' 24 8⟩

/-- `u32::count_ones`: how many of its bits are set. -/
def core.num.U32.count_ones (x : Std.U32) : Result Std.U32 :=
  Std.Result.ok ⟨BitVec.ofNat 32 ((List.range 32).filter fun i => x.bv.getLsbD i).length⟩

/-- `[T]::fmt` is only needed to construct the Debug instance for
`assert_eq!`. Leave it opaque. The order proofs establish equality before
any failure formatting could run. -/
opaque Slice.Insts.CoreFmtDebug.fmt {T : Type} (inst : core.fmt.Debug T) :
  Slice T → core.fmt.Formatter → Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

/-- `Formatter::debug_c_like_enum_write_str`, which `derive(Debug)` calls for a
fieldless enum with the names of all its variants and the offset of this one's:
written as Aeneas's library writes `Formatter::write_str`, a formatter that
records nothing. -/
def core.fmt.Formatter.debug_c_like_enum_write_str (fmt : core.fmt.Formatter) (_names : Str)
    (_offset : Std.Usize) : Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  Std.Result.ok (.Ok (), fmt)

/-- `NonZeroU32Inner`: the `u32` a `NonZeroU32` holds. -/
abbrev core.num.niche_types.NonZeroU32Inner : Type := Std.U32

/-- `NonZero<T>`: its `T`, which Rust keeps nonzero and no proof relies on. -/
abbrev core.num.nonzero.NonZero (T : Type) (_Inner : Type) : Type := T

/-- `NonZeroU32Inner`'s `Clone`. -/
def core.num.niche_types.NonZeroU32Inner.Insts.CoreCloneClone.clone
    (x : core.num.niche_types.NonZeroU32Inner) : Result core.num.niche_types.NonZeroU32Inner :=
  ok x

/-- `NonZero::get`. The unused `ZeroablePrimitive` dictionary is generated
separately inside each target's namespace. -/
def core.num.nonzero.NonZero.get {T Dictionary : Type}
    (_ : Dictionary) (x : T) :
    Result T :=
  ok x

-- Aeneas supplies the conversion functions but omits these two trait records.
def core.convert.FromU64Bool : Aeneas.Std.core.convert.From U64 Bool :=
  ⟨fun b => ok (Aeneas.Std.core.convert.num.FromU64Bool.from b)⟩

def core.convert.FromU8Bool : Aeneas.Std.core.convert.From U8 Bool :=
  ⟨fun b => ok (Aeneas.Std.core.convert.num.FromU8Bool.from b)⟩

/-- `core::array::IntoIter<T, N>`: the elements not yet yielded, in order. -/
structure core.array.iter.IntoIter (T : Type _) (N : Std.Usize) where
  rest : List T

/-- `<[T; N] as IntoIterator>::into_iter`: every element, in order. -/
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T : Type _} {N : Std.Usize}
    (a : Array T N) : Result (core.array.iter.IntoIter T N) :=
  Std.Result.ok ⟨a.val⟩

/-- `array::IntoIter::next`: the first element not yet yielded, and `None`
from then on once there is none. -/
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type _} {N : Std.Usize}
    (it : core.array.iter.IntoIter T N) : Result (Option T × core.array.iter.IntoIter T N) :=
  match it.rest with
  | [] => Std.Result.ok (none, it)
  | x :: xs => Std.Result.ok (some x, ⟨xs⟩)

/-- `Chain` stops polling its first iterator once it yields `None`. -/
structure core.iter.adapters.chain.Chain (A B : Type _) where
  first : Option A
  second : B

/-- `Iterator::chain` converts the second input immediately. -/
def core.iter.traits.iterator.Iterator.chain.default {A U T B : Type _}
    (_ : core.iter.traits.iterator.Iterator A T) (inst : core.iter.traits.collect.IntoIterator U T B)
    (a : A) (u : U) : Result (core.iter.adapters.chain.Chain A B) := do
  let b ← inst.into_iter u
  ok ⟨some a, b⟩

/-- `Chain::next` switches to the second iterator on the same call. -/
def core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next {A B T : Type _}
    (left : core.iter.traits.iterator.Iterator A T) (right : core.iter.traits.iterator.Iterator B T)
    (it : core.iter.adapters.chain.Chain A B) : Result (Option T × core.iter.adapters.chain.Chain A B) := do
  let first ← match it.first with
    | some a => do
      let (t, a') ← left.next a
      ok (t.map (·, a'))
    | none => ok none
  match first with
  | some (t, a') => ok (some t, ⟨some a', it.second⟩)
  | none =>
    let (t, b') ← right.next it.second
    ok (t, ⟨none, b'⟩)

/-- `<&Vec<T> as IntoIterator>::into_iter`: the iterator over its slice. -/
def SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter {T : Type _}
    (_A : Type _) (v : alloc.vec.Vec T) : Result (core.slice.iter.Iter T) :=
  core.slice.Slice.iter (alloc.vec.Vec.deref v)

/-- `<[T] as PartialEq<[U; N]>>::eq`: the slice compared with the whole
array, as slices. -/
def Slice.Insts.CoreCmpPartialEqArray.eq {T U : Type _} {N : Std.Usize}
    (inst : core.cmp.PartialEq T U) (s : Slice T) (a : Array U N) : Result Bool :=
  core.slice.cmp.PartialEqSlice.eq inst s a.to_slice

/-- `Iterator::find_map`: `f` on each item in order until it gives `Some`,
which it returns, or `None` once the items run out. -/
def core.iter.traits.iterator.Iterator.find_map.default {Self B F Item : Type _}
    (inst : core.iter.traits.iterator.Iterator Self Item)
    (fnInst : core.ops.function.FnMut F Item (Option B)) (self : Self) (f : F) :
    Result (Option B × Self) := do
  let (o, self) ← inst.next self
  match o with
  | none => Std.Result.ok (none, self)
  | some x =>
    let (r, f) ← fnInst.call_mut f x
    match r with
    | some b => Std.Result.ok (some b, self)
    | none => core.iter.traits.iterator.Iterator.find_map.default inst fnInst self f
partial_fixpoint

/-- `slice::Iter::all`: whether `f` holds of every item not yet yielded,
stopping after the first that fails it. -/
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all {T F : Type _}
    (inst : core.ops.function.FnMut F T Bool) (it : core.slice.iter.Iter T) (f : F) :
    Result (Bool × core.slice.iter.Iter T) := do
  let (o, it) ← core.slice.iter.IteratorSliceIter.next it
  match o with
  | none => Std.Result.ok (true, it)
  | some x =>
    let (b, f) ← inst.call_mut f x
    if b then core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all inst it f
    else Std.Result.ok (false, it)
partial_fixpoint

/-- `slice::Iter::any`: whether `f` holds of some item not yet yielded,
stopping after the first that does. -/
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any {T F : Type _}
    (inst : core.ops.function.FnMut F T Bool) (it : core.slice.iter.Iter T) (f : F) :
    Result (Bool × core.slice.iter.Iter T) := do
  let (o, it) ← core.slice.iter.IteratorSliceIter.next it
  match o with
  | none => Std.Result.ok (false, it)
  | some x =>
    let (b, f) ← inst.call_mut f x
    if b then Std.Result.ok (true, it)
    else core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any inst it f
partial_fixpoint

/-- `<i32 as From<u8>>::from`: the byte, zero-extended. -/
def I32.Insts.CoreConvertFromU8.from (x : Std.U8) : Result Std.I32 :=
  ok ⟨x.bv.setWidth _⟩

/-- `<i64 as From<u32>>::from` zero-extends the word. -/
def I64.Insts.CoreConvertFromU32.from (x : Std.U32) : Result Std.I64 :=
  ok ⟨x.bv.setWidth _⟩

/-- `u8::try_from(usize)`, used to validate ML-DSA's context length. -/
def U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (i : Usize) :
    Result (core.result.Result U8 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U8 i

/-- `u16::try_from(usize)`, used to encode HPKE's `LabeledExpand` length. -/
def U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (i : Usize) :
    Result (core.result.Result U16 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U16 i

/-- `<Option<T> as Default>::default`: `None`. -/
def core.option.Option.Insts.CoreDefaultDefault.default (T : Type _) : Result (Option T) :=
  ok none

/-- `Vec::into_boxed_slice`: the vector's elements, as a boxed slice. -/
def alloc.vec.Vec.into_boxed_slice {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) :
    Result (Slice T) :=
  ok (alloc.vec.Vec.deref v)

/-- Unsigned wrapping division and remainder use the ordinary operations.
A zero divisor fails, where Rust panics. -/
def core.num.U32.wrapping_div (x y : Std.U32) : Result Std.U32 := x / y

def core.num.U32.wrapping_rem (x y : Std.U32) : Result Std.U32 := x % y

def core.num.U64.wrapping_rem (x y : Std.U64) : Result Std.U64 := x % y

/-- `<&T as AsRef<U>>::as_ref`: `T`'s, since Aeneas erases the reference. -/
def Shared0T.Insts.CoreConvertAsRef.as_ref {T U : Type _} (inst : core.convert.AsRef T U) (x : T) :
    Result U :=
  inst.as_ref x

/-- `<[T] as AsRef<[T]>>::as_ref`: the slice itself. -/
def Slice.Insts.CoreConvertAsRefSlice.as_ref {T : Type _} (s : Slice T) : Result (Slice T) :=
  ok s

/-- A loop whose every turn keeps `inv` meets `post` if it returns: no
termination argument. -/
theorem loop_dspec {α β : Type} (inv : α → Prop) (post : β → Prop)
    (body : α → Result (ControlFlow α β))
    (hBody : ∀ x, inv x → body x ⦃ r => match r with
      | .done y => post y
      | .cont x' => inv x' ⦄div) :
    ∀ x, inv x → loop body x ⦃ post ⦄div := by
  suffices h : ∀ x : {x // inv x}, loop body x.1 ⦃ post ⦄div from fun x hx => h ⟨x, hx⟩
  dspec_induction loop
  intro loop' ih x
  apply WP.dspec_bind (hBody x.1 x.2)
  intro r hr
  cases r with
  | cont x' => exact ih ⟨x', hr⟩
  | done y => simpa using hr

/-- `range_loop'` without termination: if the loop returns, it meets `post`. -/
theorem range_loop_dspec {σ τ : Type} (n : ℕ) (inv : ℕ → σ → Prop) (post : τ → Prop)
    (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) τ))
    (hbody : ∀ (it : core.ops.range.Range Usize) (s : σ), it.end.val = n → it.start.val ≤ n →
      inv it.start.val s →
      body (it, s) ⦃ r => match r with
        | .done y => post y
        | .cont x => x.1.end.val = n ∧ x.1.start.val = it.start.val + 1 ∧ it.start.val < n ∧
            inv x.1.start.val x.2 ⦄div)
    (it : core.ops.range.Range Usize) (s : σ) (he : it.end.val = n) (hs : it.start.val ≤ n)
    (hinv : inv it.start.val s) :
    loop body (it, s) ⦃ post ⦄div := by
  refine loop_dspec (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧ inv x.1.start.val x.2) post body ?_
    (it, s) ⟨he, hs, hinv⟩
  rintro ⟨it, s⟩ ⟨he, hs, hinv⟩
  apply WP.dspec_mono (hbody it s he hs hinv)
  rintro (x | y) h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, by omega, h4⟩
  · exact h

/-- If `e` never fails and every return establishes `H`, then `¬ H` forces `e`
to diverge without failing or panicking. -/
theorem dspec_false_of_not {α : Type} {e : Result α} {H : Prop}
    (hdiv : e ⦃ fun _ => H ⦄div) (hn : ¬ H) : e ⦃ _ => False ⦄div :=
  WP.dspec_mono hdiv (fun _ h => hn h)

/-- If `e` returns a value meeting `P` whenever `H` holds, and never fails while
establishing `H` on return, then every return satisfies `H ∧ P`. -/
theorem dspec_of_spec_and_halts {α : Type} {e : Result α} {H : Prop} {P : α → Prop}
    (hspec : H → e ⦃ P ⦄) (hdiv : e ⦃ fun _ => H ⦄div) :
    e ⦃ fun r => H ∧ P r ⦄div := by
  by_cases hH : H
  · exact WP.dspec_mono (WP.spec_dspec _ _ _ (hspec hH)) (fun _ hr => ⟨hH, hr⟩)
  · exact WP.dspec_mono hdiv (fun _ h => absurd h hH)
