module
public import Rind.HashSpec
public import Rind.Sha2Lemmas
@[expose] public section

/-!
# SHA-2 on machine words

The compression functions in `Rind.HashSpec` and `Rind.Sha2` use lists of
`BitVec`s. The spec server runs these twins, whose round arithmetic uses
`UInt32` or `UInt64` and whose schedules and states use arrays. Padding,
block parsing, and digest encoding still use the original definitions.
The compression proof maps each schedule and round step back to the specs.
-/

open Aeneas Aeneas.Std

namespace rind.spec

@[inline] private def scheduleStep [Inhabited α] [Add α] (small0 small1 : α → α)
    (W : Array α) (t : Nat) : Array α :=
  W.push (small1 W[t + 14]! + W[t + 9]! + small0 W[t + 1]! + W[t]!)

@[inline] private def roundStep [Inhabited α] [Add α] (big0 big1 : α → α)
    (ch maj : α → α → α → α) (K W s : Array α) (t : Nat) : Array α :=
  let T1 := s[7]! + big1 s[4]! + ch s[4]! s[5]! s[6]! + K[t]! + W[t]!
  let T2 := big0 s[0]! + maj s[0]! s[1]! s[2]!
  #[T1 + T2, s[0]!, s[1]!, s[2]!, s[3]! + T1, s[4]!, s[5]!, s[6]!]

@[inline] private def compressWords [Inhabited α] [Add α] (small0 small1 big0 big1 : α → α)
    (ch maj : α → α → α → α) (extra : Nat) (K H M : Array α) : Array α :=
  let W := (List.range extra).foldl (scheduleStep small0 small1) M
  let s := (List.range (extra + 16)).foldl (roundStep big0 big1 ch maj K W) H
  s.zipWith (· + ·) H

private theorem map_getElem! [Inhabited α] [Inhabited β] (f : α → β)
    (h : f default = default) (a : Array α) (i : Nat) :
    (a.toList.map f)[i]! = f a[i]! := by
  rw [← Array.getElem!_toList, List.getElem!_eq_getElem?_getD, List.getElem?_map,
    List.getElem!_eq_getElem?_getD]
  cases a.toList[i]? <;> simp [h]

private theorem compressWords_eq [Inhabited α] [Add α] [Inhabited β] [Add β]
    (view : α → β) (hDefault : view default = default) (hAdd : ∀ x y, view (x + y) = view x + view y)
    (small0 small1 big0 big1 : α → α) (small0' small1' big0' big1' : β → β)
    (ch maj : α → α → α → α) (ch' maj' : β → β → β → β)
    (hsmall0 : ∀ x, view (small0 x) = small0' (view x)) (hsmall1 : ∀ x, view (small1 x) = small1' (view x))
    (hbig0 : ∀ x, view (big0 x) = big0' (view x)) (hbig1 : ∀ x, view (big1 x) = big1' (view x))
    (hCh : ∀ x y z, view (ch x y z) = ch' (view x) (view y) (view z))
    (hMaj : ∀ x y z, view (maj x y z) = maj' (view x) (view y) (view z))
    (extra : Nat) (K H M : Array α) :
    (compressWords small0 small1 big0 big1 ch maj extra K H M).toList.map view =
      let W := (List.range extra).foldl
        (fun W t => W ++ [small1' W[t + 14]! + W[t + 9]! + small0' W[t + 1]! + W[t]!]) (M.toList.map view)
      let K := K.toList.map view
      let H := H.toList.map view
      let step := fun (s : List β) t =>
        let T1 := s[7]! + big1' s[4]! + ch' s[4]! s[5]! s[6]! + K[t]! + W[t]!
        let T2 := big0' s[0]! + maj' s[0]! s[1]! s[2]!
        [T1 + T2, s[0]!, s[1]!, s[2]!, s[3]! + T1, s[4]!, s[5]!, s[6]!]
      List.zipWith (· + ·) ((List.range (extra + 16)).foldl step H) H := by
  let project := fun a : Array α => a.toList.map view
  have hGet (a : Array α) (i : Nat) : (project a)[i]! = view a[i]! :=
    map_getElem! view hDefault a i
  have hSchedule := List.foldl_hom project (l := List.range extra) (init := M)
    (g₁ := scheduleStep small0 small1)
    (g₂ := fun W t => W ++ [small1' W[t + 14]! + W[t + 9]! + small0' W[t + 1]! + W[t]!])
    (by intro W t; simp only [scheduleStep, project, Array.toList_push, List.map_append,
      List.map_cons, List.map_nil, hAdd, hsmall0, hsmall1, ← hGet])
  have hRounds (W : Array α) := List.foldl_hom project (l := List.range (extra + 16)) (init := H)
    (g₁ := roundStep big0 big1 ch maj K W)
    (g₂ := fun s t =>
      let T1 := s[7]! + big1' s[4]! + ch' s[4]! s[5]! s[6]! + (project K)[t]! + (project W)[t]!
      let T2 := big0' s[0]! + maj' s[0]! s[1]! s[2]!
      [T1 + T2, s[0]!, s[1]!, s[2]!, s[3]! + T1, s[4]!, s[5]!, s[6]!])
    (by intro s t; simp [roundStep, hGet, hAdd, hbig0, hbig1, hCh, hMaj, project])
  have hZip (s : Array α) :
      (s.zipWith (· + ·) H).toList.map view = List.zipWith (· + ·) (project s) (project H) := by
    simp [project, List.zipWith_map_left, List.zipWith_map_right, hAdd]
  unfold compressWords
  rw [hZip, ← hRounds, ← hSchedule]

namespace sha256

@[inline] private def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
@[inline] private def small0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ x >>> 3
@[inline] private def small1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ x >>> 10
@[inline] private def big0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
@[inline] private def big1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
@[inline] private def choose (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (~~~x &&& z)
@[inline] private def majority (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

private def constants : Array UInt32 := K.toArray.map UInt32.ofBitVec

private def compressC (H : Array UInt32) (block : List Byte) : Array UInt32 :=
  compressWords small0 small1 big0 big1 choose majority 48 constants H ((words block).toArray.map UInt32.ofBitVec)

private theorem compressC_eq (H : Array UInt32) (block : List Byte) :
    (compressC H block).toList.map UInt32.toBitVec = compress (H.toList.map UInt32.toBitVec) block := by
  unfold compressC compress schedule
  rw [compressWords_eq UInt32.toBitVec rfl (fun _ _ => rfl)
    small0 small1 big0 big1 smallSigma0 smallSigma1 bigSigma0 bigSigma1 choose majority ch maj
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
  simp [constants, List.map_map, Function.comp_def]

/-- SHA-256 with machine-word compression. -/
@[no_expose] def hashC (m : List Byte) : List Byte :=
  ((blocks 64 (pad m)).foldl compressC (H0.toArray.map UInt32.ofBitVec)).toList.flatMap
    fun w => w.toBitVec.toBEBytes

/-- The SHA-256 twin agrees with the spec for every message. -/
theorem hashC_eq (m : List Byte) : hashC m = hash m := by
  rw [hashC, hash, ← List.flatMap_map UInt32.toBitVec BitVec.toBEBytes]
  rw [← List.foldl_hom (fun a : Array UInt32 => a.toList.map UInt32.toBitVec)
    (fun a b => (compressC_eq a b).symm)]
  simp [List.map_map, Function.comp_def]

end sha256

namespace fips512

@[inline] private def rotr (x n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))
@[inline] private def small0 (x : UInt64) : UInt64 := rotr x 1 ^^^ rotr x 8 ^^^ x >>> 7
@[inline] private def small1 (x : UInt64) : UInt64 := rotr x 19 ^^^ rotr x 61 ^^^ x >>> 6
@[inline] private def big0 (x : UInt64) : UInt64 := rotr x 28 ^^^ rotr x 34 ^^^ rotr x 39
@[inline] private def big1 (x : UInt64) : UInt64 := rotr x 14 ^^^ rotr x 18 ^^^ rotr x 41
@[inline] private def choose (x y z : UInt64) : UInt64 := (x &&& y) ^^^ (~~~x &&& z)
@[inline] private def majority (x y z : UInt64) : UInt64 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

private def constants : Array UInt64 := K.toArray.map UInt64.ofBitVec

private def compressC (H M : Array UInt64) : Array UInt64 :=
  compressWords small0 small1 big0 big1 choose majority 64 constants H M

private theorem compressC_eq (H M : Array UInt64) :
    (compressC H M).toList.map UInt64.toBitVec =
      compressBlock (H.toList.map UInt64.toBitVec) (M.toList.map UInt64.toBitVec) := by
  unfold compressC compressBlock schedule
  rw [compressWords_eq UInt64.toBitVec rfl (fun _ _ => rfl)
    small0 small1 big0 big1 smallSigma0 smallSigma1 bigSigma0 bigSigma1 choose majority ch maj
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
  simp [constants, List.map_map, Function.comp_def]

end fips512

private def toWord (w : U64) : UInt64 := UInt64.ofBitVec w.bv
private def fromWord (w : UInt64) : U64 := ⟨w.toBitVec⟩

private def compress512C (h : Array UInt64) (bytes : List U8) : Array UInt64 :=
  if 128 ≤ bytes.length then
    compress512C (fips512.compressC h ((blockWords (bytes.take 128)).toArray.map toWord)) (bytes.drop 128)
  else h
termination_by bytes.length

private theorem processBlockC_eq (h : Array UInt64) (w : List U64) :
    (fips512.compressC h (w.toArray.map toWord)).toList.map fromWord =
      processBlock (h.toList.map fromWord) w := by
  rw [processBlock]
  change _ = (fips512.compressBlock (h.toList.map fromWord |>.map (·.bv)) (w.map (·.bv))).map _
  rw [show fromWord = (@UScalar.mk UScalarTy.U64) ∘ UInt64.toBitVec from rfl, ← List.map_map,
    fips512.compressC_eq]
  simp [List.map_map, Function.comp_def, toWord]

private theorem compress512C_eq (h : Array UInt64) (bytes : List U8) :
    (compress512C h bytes).toList.map fromWord = compress (h.toList.map fromWord) bytes := by
  rw [compress512C]
  by_cases hb : 128 ≤ bytes.length
  · rw [ite_eq_left hb, compress_block _ _ hb, compress512C_eq, processBlockC_eq]
  · rw [ite_eq_right hb, compress_short _ _ (by omega)]
termination_by bytes.length
decreasing_by simp; omega

private def sha512WordsC (iv : List U64) (m : List U8) : List U8 :=
  (compress512C (iv.toArray.map toWord) (sha512Pad m)).toList.flatMap fun w => beBytes (fromWord w)

private theorem sha512WordsC_eq (iv : List U64) (m : List U8) :
    sha512WordsC iv m = sha512Words iv m := by
  rw [sha512WordsC, sha512Words, ← List.flatMap_map fromWord beBytes, compress512C_eq]
  simp [List.map_map, Function.comp_def, fromWord, toWord]

/-- SHA-384 with machine-word compression. -/
@[no_expose] def sha384C (m : List U8) : List U8 := (sha512WordsC sha384Iv m).take 48

/-- SHA-512 with machine-word compression. -/
@[no_expose] def sha512C (m : List U8) : List U8 := sha512WordsC sha512Iv m

/-- The SHA-384 twin agrees with the spec for every message. -/
theorem sha384C_eq (m : List U8) : sha384C m = sha384 m := by
  simp only [sha384C, sha384, sha512WordsC_eq]

/-- The SHA-512 twin agrees with the spec for every message. -/
theorem sha512C_eq (m : List U8) : sha512C m = sha512 m := sha512WordsC_eq sha512Iv m

end rind.spec
