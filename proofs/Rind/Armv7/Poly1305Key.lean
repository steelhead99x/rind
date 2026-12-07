module
public import Rind.Armv7.Poly1305Asm
public import Rind.ArrayFromFn
public import Rind.Armv7.Poly1305Bytes
@[expose] public section

open Aeneas Aeneas.Std Result

namespace rind.armv7.poly1305
open low.arm.poly1305_arm

/-- The final sixteen key bytes are the additive pad in little-endian order. -/
theorem pad_key (key : Std.Array U8 32#usize) :
    core.array.from_fn 16#usize
      Poly1305Neon.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8 key ⦃ pad =>
      pad.val = key.val.drop 16 ⦄ := by
  have len : key.val.length = 32 := key.property
  have call (i : Usize) (hi : i.val < (16#usize).val) :
      Poly1305Neon.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut key i
        ⦃ r => r.2 = key ∧ r.1 = key.val[16+i.val]! ⦄ := by
    unfold Poly1305Neon.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
    step as ⟨j,hj⟩
    step as ⟨v,hv⟩
    have bound : 16+i.val < key.val.length := by scalar_tac
    change v = key.val[16+i.val]!
    rw [getElem!_pos key.val _ bound]
    simpa only [hj] using hv
  refine WP.spec_mono (rind.from_fn_spec 16#usize 16 (by simp)
    Poly1305Neon.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8 key
    (fun k v => v = key.val[16+k]!) call) ?_
  intro pad hp
  have plen : pad.val.length = 16 := pad.property
  apply List.ext_getElem (by simp [len, plen])
  intro i hi hj
  have eq := hp i (by omega)
  rw [getElem!_pos pad.val i hi, getElem!_pos key.val (16+i) (by omega)] at eq
  simpa only [List.getElem_drop] using eq

def copies (initial v : Std.Array U32 12#usize) (n : Nat) : Prop :=
  (∀ i < 5, v.val[2*i]! = initial.val[2*i]!) ∧
  ∀ i < n, v.val[2*i+1]! = initial.val[2*i]!

private theorem at_set (v : Std.Array U32 12#usize) (i : Usize) (x : U32) (k : Nat)
    (hk : k < 12) : (v.set i x).val[k]! = if k = i.val then x else v.val[k]! := by
  have len : v.val.length = 12 := v.property
  rw [Std.Array.set_val_eq, getElem!_pos _ _ (by simp [len,hk]), List.getElem_set,
    getElem!_pos _ _ (by omega)]
  split <;> split <;> first | rfl | omega

/-- Copying even words into odd words initializes both lanes with the same clamped key. -/
theorem copy_key (key : Std.Array U32 12#usize) :
    Poly1305Neon.new_loop { start := 0#usize, «end» := 5#usize } key ⦃ v => copies key v 5 ⦄ := by
  unfold Poly1305Neon.new_loop
  apply loop.spec_decr_nat (fun x : core.ops.range.Range Usize × Std.Array U32 12#usize => 5-x.1.start.val)
    (fun x => x.1.start.val ≤ 5 ∧ x.1.end.val = 5 ∧ copies key x.2 x.1.start.val)
  · rintro ⟨it,v⟩ ⟨hs,he,even,odd⟩
    simp only at hs he even odd ⊢
    unfold Poly1305Neon.new_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o,it',ho,hst,hen⟩
      subst ho
      step as ⟨index,hi⟩
      step as ⟨value,hv⟩
      step as ⟨dest,hd⟩
      step as ⟨out,hout⟩
      have hindex : index.val = 2*it.start.val := by scalar_tac
      have hdest : dest.val = 2*it.start.val+1 := by scalar_tac
      have hnext : it'.start.val = it.start.val+1 := by scalar_tac
      refine ⟨by omega, by rw [hen]; exact he, ⟨?_, ?_⟩, by omega⟩
      · intro k hk
        rw [hout, at_set _ _ _ _ (by omega), ite_eq_right (by omega), even k hk]
      · intro k hk
        rw [hout, at_set _ _ _ _ (by omega)]
        split
        · have hki : k = it.start.val := by omega
          rw [hki, ← even _ (by omega), ← hindex, getElem!_pos]
          exact hv
        · exact odd k (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o,it',ho,hit⟩
      subst ho
      simpa only [copies, WP.spec_ok, show it.start.val = 5 by omega] using And.intro even odd
  · simp [copies]

private def keyWords (k : List U8) : Words :=
  let digit (i shift : Nat) (mask : BitVec 32) : U32 := ⟨mask &&& ((wordAt k i).bv >>> shift)⟩
  (digit 0 0 0x3ffffff, digit 3 2 0x3ffff03, digit 6 4 0x3ffc0ff,
    digit 9 6 0x3f03fff, digit 12 8 0x00fffff)

open rind.spec.poly1305 in
/-- The constructor's five unaligned loads and masks implement the RFC clamp. -/
private theorem keyWords_spec (k : List U8) (hk : k.length = 32) :
    (digits (keyWords k)).Bounded 26 ∧
    (digits (keyWords k)).value = clamp (leNum ((k.take 16).map U8.bv)) := by
  let packed := BitVec.ofNat 256 (leNum (k.map U8.bv))
  have atWord (i : Nat) (hi : i+4 ≤ 32) := atBits k 256 i (by rw [hk]; decide) (by omega)
  have low : (packed.setWidth 128).toNat = leNum ((k.take 16).map U8.bv) := by
    have le := le_window (k.map U8.bv) 0 16 (by simp [hk])
    have lt := leNum_lt (k.map U8.bv)
    change (leNum (k.map U8.bv) % 2^256) % 2^128 = _
    rw [Nat.mod_eq_of_lt (show leNum (k.map U8.bv) < 2^256 by simpa [hk] using lt)]
    simpa [List.map_take] using le.symm
  constructor
  · simp only [keyWords,digits,Limbs.Bounded,UScalar.val]
    generalize (wordAt k 0).bv = a
    generalize (wordAt k 3).bv = b
    generalize (wordAt k 6).bv = c
    generalize (wordAt k 9).bv = d
    generalize (wordAt k 12).bv = e
    change ((0x3ffffff : BitVec 32) &&& (a >>> 0)) < 67108864 ∧
      ((0x3ffff03 : BitVec 32) &&& (b >>> 2)) < 67108864 ∧
      ((0x3ffc0ff : BitVec 32) &&& (c >>> 4)) < 67108864 ∧
      ((0x3f03fff : BitVec 32) &&& (d >>> 6)) < 67108864 ∧
      ((0x00fffff : BitVec 32) &&& (e >>> 8)) < 67108864
    bv_decide
  · rw [← packWide_val, ← low]
    have repr : packWide (keyWords k) =
        ((packed.setWidth 128) &&& 0x0ffffffc0ffffffc0ffffffc0fffffff).setWidth 160 := by
      dsimp only [keyWords,packWide,packed]
      rw [atWord 0 (by decide), atWord 3 (by decide), atWord 6 (by decide),
        atWord 9 (by decide), atWord 12 (by decide)]
      generalize BitVec.ofNat 256 (leNum (k.map U8.bv)) = bits
      bv_decide
    rw [repr, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_and]
    rfl

private theorem copy_lanes (key out : Std.Array U32 12#usize) (hc : copies key out 5) :
    ∀ i, lane ⟨out⟩ i = digits (evenWords ⟨key⟩) := by
  have len : key.val.length = 12 := key.property
  rcases hc with ⟨even, odd⟩
  intro i
  have olen : out.val.length = 12 := out.property
  have he (j : Nat) (hj : j < 5) : (out.val[2*j]'(by omega)).val =
      (key.val[2*j]'(by omega)).val := by
    have := even j hj
    simpa only [getElem!_pos out.val (2*j) (by omega), getElem!_pos key.val (2*j) (by omega)]
      using congrArg (fun w : U32 => w.val) this
  have ho (j : Nat) (hj : j < 5) : (out.val[2*j+1]'(by omega)).val =
      (key.val[2*j]'(by omega)).val := by
    have := odd j hj
    simpa only [getElem!_pos out.val (2*j+1) (by omega), getElem!_pos key.val (2*j) (by omega)]
      using congrArg (fun w : U32 => w.val) this
  fin_cases i <;> simp [lane, digits, evenWords]
  · exact ⟨he 0 (by decide), he 1 (by decide), he 2 (by decide), he 3 (by decide), he 4 (by decide)⟩
  · exact ⟨ho 0 (by decide), ho 1 (by decide), ho 2 (by decide), ho 3 (by decide), ho 4 (by decide)⟩

/-- The key word shared by both lanes of the backend. -/
def multiplier (key : List U8) : Nat :=
  rind.spec.poly1305.clamp (rind.spec.poly1305.leNum ((key.take 16).map U8.bv))

/-- Key setup duplicates the clamped multiplier, squares it twice, and
initializes an empty accumulator with the second key half as its pad. -/
theorem new_spec (key : Std.Array U8 32#usize) (hn : low.arm.cpu.HaveNeon) :
    Poly1305Neon.new key hn ⦃ st =>
      (∀ i, (lane st.r i).Bounded 26 ∧ (lane st.r i).value = multiplier key.val) ∧
      powers st.precomp (multiplier key.val) ∧ st.key.val = key.val.drop 16 ∧
      st.h = ZERO ∧ st.buf_used.val = 0 ⦄ := by
  have hk : key.val.length = 32 := key.property
  unfold Poly1305Neon.new
  have shift2 (w : U32) : (w >>> 2#i32) = ok (⟨w.bv >>> (2 : Nat)⟩ : U32) := rfl
  have shift4 (w : U32) : (w >>> 4#i32) = ok (⟨w.bv >>> (4 : Nat)⟩ : U32) := rfl
  have shift6 (w : U32) : (w >>> 6#i32) = ok (⟨w.bv >>> (6 : Nat)⟩ : U32) := rfl
  have shift8 (w : U32) : (w >>> 8#i32) = ok (⟨w.bv >>> (8 : Nat)⟩ : U32) := rfl
  simp only [shift2, shift4, shift6, shift8, lift, bind_ok]
  step as ⟨s0,hs0,_⟩
  step with loaded_word s0 key.val 0 (by simpa [Std.Array.to_slice] using hs0) (by omega) as ⟨w0,hw0⟩
  step as ⟨a0,ha0⟩
  step as ⟨s3,hs3,_⟩
  step with loaded_word s3 key.val 3 (by simpa [Std.Array.to_slice] using hs3) (by omega) as ⟨w3,hw3⟩
  step as ⟨a3,ha3⟩
  step as ⟨s6,hs6,_⟩
  step with loaded_word s6 key.val 6 (by simpa [Std.Array.to_slice] using hs6) (by omega) as ⟨w6,hw6⟩
  step as ⟨a6,ha6⟩
  step as ⟨s9,hs9,_⟩
  step with loaded_word s9 key.val 9 (by simpa [Std.Array.to_slice] using hs9) (by omega) as ⟨w9,hw9⟩
  step as ⟨a9,ha9⟩
  step as ⟨s12,hs12,_⟩
  step with loaded_word s12 key.val 12 (by simpa [Std.Array.to_slice] using hs12) (by omega) as ⟨w12,hw12⟩
  step as ⟨a12,ha12⟩
  step with copy_key a12 as ⟨r,hr⟩
  have hd : evenWords ⟨a12⟩ = keyWords key.val := by
    rw [ha12,ha9,ha6,ha3,ha0, even_set, hw0,hw3,hw6,hw9,hw12]
    rfl
  have keyLane (i : Fin 2) : lane ⟨r⟩ i = digits (keyWords key.val) := by
    rw [copy_lanes a12 r hr, hd]
  have kval (i : Fin 2) : (lane ⟨r⟩ i).Bounded 26 ∧ (lane ⟨r⟩ i).value = multiplier key.val := by
    rw [keyLane]
    exact keyWords_spec key.val hk
  have rbound (i : Fin 2) : (lane ⟨r⟩ i).Bounded 27 := by
    obtain ⟨a,b,c,d,e⟩ := (kval i).1
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  step with pad_key key as ⟨pad,hpad⟩
  simp only [Std.Array.to_slice_mut]
  step as ⟨fst,snd,back,lf,ls,hf,hs,hback⟩
  step as ⟨z,bf,hz,hbf⟩
  step with square_spec z ⟨r⟩ rbound as ⟨r2,hr2⟩
  step as ⟨z',bs,hz',hbs⟩
  step with Slice.index_usize_spec (bf r2) 0#usize (by simp [hbf, lf]) as ⟨r2',hr2'⟩
  have eq2 : r2' = r2 := by simpa [hbf, Slice.set_val_eq, lf, Slice.length] using hr2'
  rw [eq2]
  step with square_spec z' r2 (fun i => (hr2 i).1) as ⟨r4,hr4⟩
  have hlist := hback (bf r2) (bs r4) (by simp [hbf, lf]) (by simp [hbs, ls])
  have first : (bf r2).val = [r2] := by
    rw [hbf, Slice.set_val_eq, hf]
    rfl
  have second : (bs r4).val = [r4] := by
    rw [hbs, Slice.set_val_eq, hs]
    rfl
  have table : (back (bf r2,bs r4)).val = [r2,r4] := by rw [hlist.1,first,second]; rfl
  simp only [hpad, eq_self, and_true, kval, implies_true, true_and]
  refine ⟨?_,rfl⟩
  intro i
  simp [Std.Array.from_slice, table]
  refine ⟨(hr2 i).1, (hr4 i).1, ?_, ?_⟩
  · simpa only [(kval i).2] using (hr2 i).2
  · have sq := ((hr2 i).2.pow 2)
    rw [(kval i).2, ← Nat.pow_mul] at sq
    exact (hr4 i).2.trans sq

end rind.armv7.poly1305
