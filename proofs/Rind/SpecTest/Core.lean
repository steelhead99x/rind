module
public import Rind.Core
@[expose] public section

/-! The core-model requests instantiate generic models with bytes and
observe mutable operations both before mutation and after writeback. -/

open Aeneas Aeneas.Std
open Std.Result

namespace rind.spec.coreModel

def encode {T : Type} (render : T → String) (r : Std.Result T) : Except String String :=
  match r.match with
  | .ok v => .ok (render v)
  | .vis (.fail .panic) _
  | .vis (.fail .integerOverflow) _
  | .vis (.fail .divisionByZero) _ => .ok "panic"
  | .vis (.fail e) _ => .error s!"unexpected core model failure {repr e}"
  | .div => .error "core model diverged"

def number (n : Nat) : String := toString n
def flag (b : Bool) : String := if b then "1" else "0"
def optional {T : Type} (render : T → String) (v : Option T) : String :=
  v.elim "none" render

def pair (a b : String) : String := a ++ " " ++ b

def asSlice {T : Type} (xs : List T) : Except String (Slice T) :=
  if h : xs.length ≤ Usize.max then .ok (Slice.from xs h)
  else .error "slice too long"

def asVec {T : Type} (xs : Slice T) : alloc.vec.Vec T :=
  alloc.vec.Vec.from xs.val xs.property

def byte (n : Nat) : U8 := ⟨BitVec.ofNat 8 n⟩

def array (n : Usize) (xs : List U8) : Std.Array U8 n :=
  Std.Array.from (List.ofFn (fun i : Fin n.val => xs[i.val]?.getD 0#u8)) (by simp)

def changed (b : U8) : U8 := ⟨b.bv ^^^ (BitVec.ofNat 8 0xa5)⟩

def changedSlice (s : Slice U8) : Slice U8 :=
  Slice.from (s.val.map changed) (by simp)

def changedRows {n : Usize} (s : Slice (Std.Array U8 n)) :
    Slice (Std.Array U8 n) :=
  Slice.from (s.val.map fun a => Std.Array.from (a.val.map changed)
    (by simp)) (by simp)

def rows (a : Slice U8) : Slice (Std.Array U8 2#usize) :=
  let xs := List.ofFn fun (i : Fin (a.val.length / 2)) =>
    array 2#usize (a.val.drop (2 * i.val))
  Slice.from xs (by simpa [xs] using Nat.le_trans (Nat.div_le_self _ 2) a.property)

def mapState {Arg : Type} (value : Arg → Nat) (step : Nat) :
    core.ops.function.FnMut U8 Arg U8 where
  FnOnceInst := ⟨fun state arg => .ok (byte (state.val + value arg))⟩
  call_mut := fun state arg =>
    .ok (byte (state.val + value arg), byte (state.val + step))

def cloneByte : core.clone.Clone U8 where
  clone := fun x => .ok (byte (x.val + 1))
  clone_from := fun _ x => .ok (byte (x.val + 1))

def renderChunks (bytes : List U8 → String) (n : Nat) (c : core.slice.iter.Chunks U8) :
    Std.Result String := do
  let (items, _) ← (List.range n).foldlM (fun (items, c) _ => do
    let (head, next) ←
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next c
    pure (optional (fun s => bytes s.val) head :: items, next)) ([], c)
  pure (String.intercalate " " items.reverse)

def renderResult {T E : Type} (showOk : T → String) (showErr : E → String) :
    core.result.Result T E → String
  | .Ok x => pair "1" (showOk x)
  | .Err x => pair "0" (showErr x)

/-- A stateful closure mirroring the Rust oracle's `step`: it panics once its
state reaches 255, and otherwise maps `x` to `x + state` and bumps the state. -/
def stepFn {B : Type} (out : U8 → B) : core.ops.function.FnMut U8 U8 B where
  FnOnceInst := ⟨fun state x =>
    if state.val == 255 then .fail .panic else .ok (out (byte (x.val + state.val)))⟩
  call_mut := fun state x =>
    if state.val == 255 then .fail .panic
    else .ok (out (byte (x.val + state.val)), byte (state.val + 1))

def drain {S T : Type} (next : S → Std.Result (Option T × S)) (render : T → String)
    (n : Nat) (s : S) : Std.Result String := do
  let (items, _) ← (List.range n).foldlM (fun (items, s) _ => do
    let (head, s) ← next s
    pure (optional render head :: items, s)) ([], s)
  pure (String.intercalate " " items.reverse)

def remaining (bytes : List U8 → String) (it : core.slice.iter.Iter U8) : String :=
  bytes (it.slice.val.drop it.i)

def renderAsMut (bytes : List U8 → String)
    (views : Slice U8 × (Slice U8 → alloc.vec.Vec U8)) : String :=
  pair (bytes views.1.val) (bytes (views.2 (changedSlice views.1)).val)

def answer (hex : List (BitVec 8) → String)
    (op : String) (aBytes bBytes : List U8) (x y : Nat) : Except String String := do
  let a ← asSlice aBytes
  let b ← asSlice bBytes
  let bytes := fun (l : List U8) => hex (l.map (·.bv))
  let optionalBytes := optional (fun (s : Slice U8) => bytes s.val)
  let split := fun (head, tail) => pair (number ((head : U8).val)) (bytes (Slice.val tail))
  let u8n := fun (v : U8) => number v.val
  let sx : Usize := ⟨BitVec.ofNat _ x⟩
  let sy : Usize := ⟨BitVec.ofNat _ y⟩
  let x64 : U64 := ⟨BitVec.ofNat 64 x⟩
  let y64 : U64 := ⟨BitVec.ofNat 64 y⟩
  let x32 : U32 := ⟨BitVec.ofNat 32 x⟩
  let y32 : U32 := ⟨BitVec.ofNat 32 y⟩
  let y8 := byte y
  let width : Usize := ⟨BitVec.ofNat _ (x % 3)⟩
  let bit := x % 2 == 1
  let result : core.result.Result U8 U8 := match aBytes.head? with
    | some v => .Ok v
    | none => .Err y8
  let i32 : I32 := ⟨BitVec.ofNat 32 y⟩
  let v := asVec a
  let copy := core.marker.CopyU8
  let iter := core.iter.traits.collect.IntoIteratorVec U8
  let chunks : Slice (Std.Array U8 width) × Slice U8 → String := fun (c, s) =>
    pair (bytes (c.val.flatMap Std.Array.val)) (bytes s.val)
  match op with
  | "core.option.Option.and_then" =>
    let f : core.ops.function.FnOnce U8 U8 (Option U8) :=
      ⟨fun y x => if y.val == 255 then .fail .panic else
        .ok (if x.val + y.val < 256 then some (byte (x.val + y.val)) else none)⟩
    encode (optional u8n) (core.option.Option.and_then f aBytes.head? y8)
  | "core.result.Result.ok" => encode (optional u8n) (core.result.Result.ok result)
  | "core.result.Result.is_err" => encode flag (core.result.Result.is_err result)
  | "alloc.vec.Vec.try_reserve_exact" =>
    let n : Usize := if bit then ⟨BitVec.allOnes _⟩ else Slice.len b
    let fits := fun (len extra : Nat) => decide (len + extra ≤ Usize.max / 2)
    encode (fun (r, w) => pair (match r with | .Ok _ => "1" | .Err _ => "0") (bytes w.val))
      (alloc.vec.Vec.try_reserve_exact fits Unit v n)
  | "core.result.Result.map" =>
    let f : core.ops.function.FnOnce U8 U8 U8 := ⟨fun y x => x + y⟩
    encode (renderResult u8n u8n) (core.result.Result.map f result y8)
  | "core.slice.Slice.first" => encode (optional u8n) (core.slice.Slice.first a)
  | "core.option.OptionShared0T.copied" =>
    encode (optional u8n) (core.option.OptionShared0T.copied copy aBytes.head?)
  | "core.slice.Slice.split_first" => encode (optional split) (core.slice.Slice.split_first a)
  | "core.slice.Slice.split_last" => encode (optional split) (core.slice.Slice.split_last a)
  | "core.option.Option.as_deref" =>
    let value := if bit then some v else none
    encode optionalBytes (core.option.Option.as_deref core.ops.deref.DerefVec value)
  | "core.option.Option.as_deref_mut" =>
    let value := if bit then some v else none
    encode (fun (view, put) => pair (optionalBytes view)
      (optional (fun (result : alloc.vec.Vec U8) => bytes result.val)
        (put (view.map changedSlice))))
      (core.option.Option.as_deref_mut core.ops.deref.DerefMutVec value)
  | "Shared0Slice.Insts.CoreDefaultDefault.default" =>
    encode (fun s => bytes s.val) (Shared0Slice.Insts.CoreDefaultDefault.default U8)
  | "core.option.Option.unwrap_or_default_shared" =>
    let default : core.default.Default (Slice U8) :=
      ⟨Shared0Slice.Insts.CoreDefaultDefault.default U8⟩
    let value := if bit then some a else none
    encode (fun s => bytes s.val) (core.option.Option.unwrap_or_default_shared default value)
  | "Mut0Slice.Insts.CoreDefaultDefault.default" =>
    encode (fun s => bytes s.val) (Mut0Slice.Insts.CoreDefaultDefault.default U8)
  | "core.option.Option.unwrap_or_default" =>
    let default : core.default.Default (Slice U8) :=
      ⟨Mut0Slice.Insts.CoreDefaultDefault.default U8⟩
    let value := if bit then some a else none
    encode (fun (view, put) => pair (bytes view.val) (optionalBytes (put (changedSlice view))))
      (core.option.Option.unwrap_or_default default value)
  | "core.option.Option.Insts.CoreOpsTry_traitTry.branch" =>
    encode (fun
      | .Continue v => u8n v
      | .Break none => "none"
      | .Break (some impossible) => nomatch impossible)
      (core.option.Option.Insts.CoreOpsTry_traitTry.branch aBytes.head?)
  | "core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual" =>
    encode (optional u8n)
      (core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual U8 none)
  | "core.slice.Slice.first_chunk" =>
    encode (optional (fun c => bytes c.val)) (core.slice.Slice.first_chunk width a)
  | "core.slice.Slice.first_chunk_mut" =>
    encode (fun (view, put) => pair (optional (fun c => bytes c.val) view)
      (bytes (put (view.map fun c => Std.Array.from (c.val.map changed) (by simp))).val))
      (core.slice.Slice.first_chunk_mut width a)
  | "core.slice.SliceArray.as_flattened_mut" =>
    encode (fun (view, put) =>
      pair (bytes view.val) (bytes ((put (changedSlice view)).val.flatMap Std.Array.val)))
      (core.slice.SliceArray.as_flattened_mut (rows a))
  | "core.slice.SliceArray.as_flattened" =>
    encode (fun s => bytes s.val) (core.slice.SliceArray.as_flattened (rows a))
  | "core.option.Option.Insts.CoreCloneClone.clone" =>
    encode (optional u8n)
      (core.option.Option.Insts.CoreCloneClone.clone cloneByte aBytes.head?)
  | "core.array.Array.map" =>
    encode (fun arr => bytes arr.val)
      (core.array.Array.map (mapState (fun (u : U8) => u.val) 1) (array 4#usize bBytes) y8)
  | "core.num.Usize.div_ceil" =>
    encode (fun u => number u.val) (core.num.Usize.div_ceil sx sy)
  | "core.num.U32.div_ceil" =>
    encode (fun u => number u.val) (core.num.U32.div_ceil x32 y32)
  | "core.num.Usize.ilog2" => encode (fun u => number u.val) (core.num.Usize.ilog2 sx)
  | "core.bool.Bool.then_some" =>
    encode (optional u8n) (core.bool.Bool.then_some bit y8)
  | "Shared0Slice.Insts.CoreCmpPartialEqArray.eq" =>
    encode flag (Shared0Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 a
      (array 2#usize bBytes))
  | "core.num.I16.wrapping_neg" =>
    encode (fun u => number u.bv.toNat) (core.num.I16.wrapping_neg ⟨BitVec.ofNat 16 x⟩)
  | "core.num.I32.wrapping_neg" =>
    encode (fun u => number u.bv.toNat) (core.num.I32.wrapping_neg ⟨BitVec.ofNat 32 x⟩)
  | "core.num.U8.wrapping_neg" => encode u8n (core.num.U8.wrapping_neg (byte x))
  | "core.num.U32.wrapping_neg" => encode (fun u => number u.val) (core.num.U32.wrapping_neg x32)
  | "core.num.U64.wrapping_neg" => encode (fun u => number u.val) (core.num.U64.wrapping_neg x64)
  | "core.num.Usize.wrapping_neg" => encode (fun u => number u.val) (core.num.Usize.wrapping_neg sx)
  | "core.num.I8.unsigned_abs" => encode u8n (core.num.I8.unsigned_abs ⟨BitVec.ofNat 8 x⟩)
  | "core.slice.Slice.as_chunks" => encode chunks (core.slice.Slice.as_chunks width a)
  | "core.slice.Slice.chunks" =>
    encode id (core.slice.Slice.chunks a sy >>= renderChunks bytes (a.val.length + 2))
  | "core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next" =>
    let size := if sy == 0#usize then 1#usize else sy
    encode id (renderChunks bytes (a.val.length + 2) ⟨a, size⟩)
  | "core.slice.Slice.as_chunks_mut" =>
    encode (fun ((c, s), put) => pair (chunks (c, s))
      (bytes (put (changedRows c, changedSlice s)).val))
      (core.slice.Slice.as_chunks_mut width a)
  | "core.hint.black_box" => encode (fun u => number u.val) (core.hint.black_box x64)
  | "Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from" =>
    encode (fun
      | .Ok u => number u.val
      | .Err _ => "none") (Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x64)
  | "core.slice.Slice.split_first_chunk" =>
    encode (optional (fun (c, s) => pair (bytes c.val) (bytes s.val)))
      (core.slice.Slice.split_first_chunk width a)
  | "core.slice.raw.from_mut" =>
    encode (fun (s, put) => pair (bytes s.val) (u8n (put (changedSlice s))))
      (core.slice.raw.from_mut (byte x))
  | "core.slice.Slice.last_chunk" =>
    encode (optional (fun c => bytes c.val)) (core.slice.Slice.last_chunk width a)
  | "core.num.Usize.next_multiple_of" =>
    encode (fun u => number u.val) (core.num.Usize.next_multiple_of sx sy)
  | "core.mem.manually_drop.ManuallyDrop.new" =>
    encode (fun u => number u.val) (core.mem.manually_drop.ManuallyDrop.new x64)
  | "core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref" =>
    encode (fun u => number u.val) (core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref x64)
  | "core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDerefMut.deref_mut" =>
    encode (fun (view, put) => pair (u8n view) (u8n (put (changed view))))
      (core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDerefMut.deref_mut (byte x))
  | "BoxSlice.Insts.CoreConvertFromShared0Slice.from" =>
    encode (fun s => bytes s.val) (BoxSlice.Insts.CoreConvertFromShared0Slice.from core.clone.CloneU8 a)
  | "core.slice.Slice.last" => encode (optional u8n) (core.slice.Slice.last a)
  | "Shared0U64.Insts.CoreOpsBitShrUsizeU64.shr" =>
    encode (fun u => number u.val) (Shared0U64.Insts.CoreOpsBitShrUsizeU64.shr x64 sy)
  | "Shared0U8.Insts.CoreOpsBitShrI32U8.shr" =>
    encode u8n (Shared0U8.Insts.CoreOpsBitShrI32U8.shr (byte x) i32)
  | "Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand" =>
    encode u8n (Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand (byte x) y8)
  | "Shared0U64.Insts.CoreOpsBitBitAndU64U64.bitand" =>
    encode (fun u => number u.val) (Shared0U64.Insts.CoreOpsBitBitAndU64U64.bitand x64 y64)
  | "alloc.vec.Vec.Insts.CoreConvertAsMutSlice.as_mut" =>
    encode (renderAsMut bytes) (alloc.vec.Vec.Insts.CoreConvertAsMutSlice.as_mut Unit v)
  | "alloc.vec.Vec.Insts.CoreConvertAsMutSlice" =>
    encode (renderAsMut bytes) ((alloc.vec.Vec.Insts.CoreConvertAsMutSlice U8 Unit).as_mut v)
  | "alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend" =>
    encode (fun v => bytes v.val)
      (alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend Unit copy iter v (asVec b))
  | "alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT" =>
    encode (fun v => bytes v.val)
      ((alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT Unit copy).extend iter v (asVec b))
  | "core.num.U64.ilog2" => encode (fun u => number u.val) (core.num.U64.ilog2 x64)
  | "core.ops.range.RangeInclusive.contains" =>
    let start := byte x
    let exhausted := start.val ≤ y8.val && (bBytes.headD 0#u8).val % 2 == 1
    let range : core.ops.range.RangeInclusive U8 := ⟨if exhausted then y8 else start, y8, exhausted⟩
    let ord := core.cmp.PartialOrdU8
    encode flag (core.ops.range.RangeInclusive.contains ord ord ord range (aBytes.headD 0#u8))
  | "core.option.Option.Insts.CoreCmpPartialEqOption.eq" =>
    encode flag (core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8
      aBytes.head? bBytes.head?)
  | "Mut1A.Insts.CoreCmpPartialEqMut0B.eq" =>
    encode flag (Mut1A.Insts.CoreCmpPartialEqMut0B.eq core.cmp.PartialEqU64 x64 y64)
  | "core.array.from_fn" =>
    encode (fun arr => bytes arr.val) (core.array.from_fn width (mapState (fun (u : Usize) => u.val) 2) y8)
  | "core.num.U32.swap_bytes" => encode (fun u => number u.val) (core.num.U32.swap_bytes x32)
  | "core.num.U32.count_ones" => encode (fun u => number u.val) (core.num.U32.count_ones x32)
  | "core.num.nonzero.NonZero.get" =>
    encode (fun u => number u.val) (core.num.nonzero.NonZero.get
      () (if x32 == 0#u32 then 1#u32 else x32))
  | "core.convert.FromU64Bool" =>
    encode (fun u => number u.val) (core.convert.FromU64Bool.«from» bit)
  | "core.convert.FromU8Bool" =>
    encode u8n (core.convert.FromU8Bool.«from» bit)
  | "I32.Insts.CoreConvertFromU8.from" =>
    encode (fun u => toString u.val) (I32.Insts.CoreConvertFromU8.from y8)
  | "I64.Insts.CoreConvertFromU32.from" =>
    encode (fun u => toString u.val) (I64.Insts.CoreConvertFromU32.from y32)
  | "U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from" =>
    encode (fun
      | .Ok u => u8n u
      | .Err _ => "none") (U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from sy)
  | "U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from" =>
    encode (fun
      | .Ok u => number u.val
      | .Err _ => "none") (U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from sy)
  | "core.option.Option.Insts.CoreDefaultDefault.default" =>
    encode (optional u8n) (core.option.Option.Insts.CoreDefaultDefault.default U8)
  | "alloc.vec.Vec.into_boxed_slice" =>
    encode (fun s => bytes s.val) (alloc.vec.Vec.into_boxed_slice Unit v)
  | "core.num.U32.wrapping_div" =>
    encode (fun u => number u.val) (core.num.U32.wrapping_div x32 y32)
  | "core.num.U32.wrapping_rem" =>
    encode (fun u => number u.val) (core.num.U32.wrapping_rem x32 y32)
  | "core.num.U64.wrapping_rem" =>
    encode (fun u => number u.val) (core.num.U64.wrapping_rem x64 y64)
  | "core.option.Option.ok_or_else" =>
    let f : core.ops.function.FnOnce U8 Unit U8 :=
      ⟨fun y _ => if y.val == 255 then .fail .panic else .ok y⟩
    encode (renderResult u8n u8n) (core.option.Option.ok_or_else f aBytes.head? y8)
  | "core.option.Option.unwrap_or_else" =>
    let f : core.ops.function.FnOnce U8 Unit U8 :=
      ⟨fun y _ => if y.val == 255 then .fail .panic else .ok y⟩
    encode u8n (core.option.Option.unwrap_or_else f aBytes.head? y8)
  | "core.option.Option.as_ref" =>
    encode (optional u8n) (core.option.Option.as_ref aBytes.head?)
  | "core.slice.Slice.split_at_checked" =>
    encode (optional (fun (l, r) => pair (bytes l.val) (bytes r.val)))
      (core.slice.Slice.split_at_checked a sy)
  | "Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter" =>
    encode id (do
      let it ← Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
        (array 2#usize bBytes)
      drain core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next u8n 4 it)
  | "core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next" =>
    encode id (do
      let it ← Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
        (array 4#usize bBytes)
      drain core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next u8n 6 it)
  | "core.iter.traits.iterator.Iterator.chain.default"
  | "core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next" =>
    encode id (do
      let first ← iter.into_iter v
      let it ← core.iter.traits.iterator.Iterator.chain.default iter.iteratorInst iter first (asVec b)
      drain (core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next
        iter.iteratorInst iter.iteratorInst) u8n (aBytes.length + bBytes.length + 2) it)
  | "SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter" =>
    encode id (do
      let it ← SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter Unit v
      drain core.slice.iter.IteratorSliceIter.next u8n (aBytes.length + 2) it)
  | "Slice.Insts.CoreCmpPartialEqArray.eq" =>
    encode flag (Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 a
      (array 2#usize bBytes))
  | "core.iter.traits.iterator.Iterator.find_map.default" =>
    let f := stepFn fun (o : U8) => if o.val % 3 == 0 then some o else none
    encode (fun (r, it) => pair (optional u8n r) (remaining bytes it))
      (do
        let it ← core.slice.Slice.iter a
        core.iter.traits.iterator.Iterator.find_map.default
          (core.iter.traits.iterator.IteratorSliceIter U8) f it y8)
  | "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all" =>
    encode (fun (r, it) => pair (flag r) (remaining bytes it))
      (do
        let it ← core.slice.Slice.iter a
        core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
          (stepFn fun (o : U8) => decide (o.val < 200)) it y8)
  | "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any" =>
    encode (fun (r, it) => pair (flag r) (remaining bytes it))
      (do
        let it ← core.slice.Slice.iter a
        core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
          (stepFn fun (o : U8) => decide (200 ≤ o.val)) it y8)
  | "Shared0T.Insts.CoreConvertAsRef.as_ref" =>
    let inner : core.convert.AsRef (Slice U8) (Slice U8) :=
      ⟨Slice.Insts.CoreConvertAsRefSlice.as_ref⟩
    encode (fun s => bytes s.val) (Shared0T.Insts.CoreConvertAsRef.as_ref inner a)
  | "Slice.Insts.CoreConvertAsRefSlice.as_ref" =>
    encode (fun s => bytes s.val) (Slice.Insts.CoreConvertAsRefSlice.as_ref a)
  | _ => .error s!"unknown core model {op}"

end rind.spec.coreModel
