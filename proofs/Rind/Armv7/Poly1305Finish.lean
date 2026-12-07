module
public import Rind.Armv7.Poly1305State
@[expose] public section

open Aeneas Aeneas.Std Result
namespace rind.armv7.poly1305
open low.arm.poly1305_arm

/-- The common suffix of the three translated finalization branches. -/
private def finishTag (h c : Fe1305x2) (pad : Std.Array U8 16#usize) := do
  let a ← Poly1305Neon.finish_loop0 ⟨0#usize,5#usize⟩ h
  let a ← freeze a
  let s ← lift (Std.Array.to_slice pad)
  let p ← fe1305x2_frombytearray c s
  let bit ← 1#u32 <<< 24#i32
  let w ← Std.Array.index_usize p.v 8#usize
  let w ← lift (w ^^^ bit)
  let p' ← Std.Array.update p.v 8#usize w
  let z ← add_pad a ⟨p'⟩
  fe1305x2_tobytearray (Std.Array.repeat 16#usize 0#u8) z

private theorem finishTag_spec (h c : Fe1305x2) (pad : Std.Array U8 16#usize)
    (key msg : List U8) (hp : pad.val = key.drop 16) (hb : ∀ i, (lane h i).Bounded 27)
    (acc : (lane h 0).value + (lane h 1).value ≡
      spec.s2n.poly1305Acc (multiplier key) (msg.map U8.bv) ((msg.length+15)/16) [MOD spec.poly1305.p]) :
    finishTag h c pad ⦃ tag => tag.val.map U8.bv = spec.poly1305.mac (key.map U8.bv) (msg.map U8.bv) ⦄ := by
  unfold finishTag
  step with combine_spec h (fun i => (hb i).weaken (by decide)) as ⟨a,ha⟩
  have bound : (digits (evenWords a)).Bounded 28 := by
    rw [even_digits,ha]; exact Limbs.plus_bound (hb 0) (hb 1)
  step with freeze_spec a bound as ⟨z,hz,zval⟩
  rw [even_digits] at hz zval
  rw [even_digits,ha,Limbs.plus_value] at zval
  have plen : pad.val.length = 16 := pad.property
  let pn := spec.poly1305.leNum (pad.val.map U8.bv)
  have small : pn < 2^128 := by simpa [pn,plen] using spec.poly1305.leNum_lt (pad.val.map U8.bv)
  simp only [lift]
  step with decode_slice c pad.to_slice (by simp [Std.Array.to_slice,plen]) as ⟨p,b,pe,_⟩
  have pval : (lane p 0).value = pn+2^128 := by
    simpa [block,Std.Array.to_slice,plen,pn,List.take_of_length_le] using pe
  have rem := remove_pad_bit p pn small (b 0) pval
  have bit : (1#u32 <<< 24#i32) = ok 16777216#u32 := rfl
  simp only [bit]
  step as ⟨w,hw⟩
  step as ⟨v,hv⟩
  have len : p.v.val.length = 12 := p.v.property
  dsimp only at rem
  rw [getElem!_pos p.v.val 8 (by omega), ← hw, ← hv] at rem
  step with add_pad_spec z ⟨v⟩ (hz.weaken (by decide)) (rem.1.weaken (by decide)) as ⟨out,hout⟩
  have bd : (digits (evenWords out)).Bounded 28 := by
    rw [even_digits,hout]
    exact Limbs.plus_bound (hz.weaken (by decide)) (rem.1.weaken (by decide))
  step with tag_bytes _ out bd as ⟨tag,htag⟩
  rw [htag,even_digits,hout,Limbs.plus_value,zval,rem.2]
  have eq := encode_tag (key.map U8.bv) (msg.map U8.bv) _
    (by simpa [multiplier,List.map_take] using acc)
  simpa [pn,hp,List.map_drop] using eq


/-- Finishing any valid streaming state returns the RFC 8439 tag. -/
theorem finish_spec (key msg : List U8) (s : Poly1305Neon) (hs : StateFor key msg s) :
    s.finish ⦃ tag => tag.val.map U8.bv = spec.poly1305.mac (key.map U8.bv) (msg.map U8.bv) ⦄ := by
  let n := bufferedPairs msg.length
  let r := multiplier key
  have used : s.buf_used.val = msg.length-32*n := hs.used
  have lim : s.buf_used.val ≤ 32 := by dsimp [n,bufferedPairs] at used; omega
  have plen : s.precomp.val.length = 2 := s.precomp.property
  have blen : s.buf.val.length = 32 := s.buf.property
  unfold Poly1305Neon.finish
  step as ⟨y,hy⟩
  have yspec := square_table s key msg hs y hy
  step with mul_square s.h y r hs.bound yspec as ⟨h,mul⟩
  split
  · rename_i large
    have more : 16 < s.buf_used.val := by scalar_tac
    step as ⟨bytes,hbytes,hsize⟩
    have vals : bytes.val = msg.drop (32*n) := (show bytes.val = s.buf.val.take s.buf_used.val by simpa using hbytes).trans hs.buf
    have len : bytes.val.length = s.buf_used.val := by rw [vals,List.length_drop,used]
    step with decode_slice s.c bytes (by omega) as ⟨c,cb,c0,c1⟩
    simp only [vals,List.map_drop,block_drop,Nat.add_zero] at c0
    rw [ite_eq_right (by omega),vals,List.map_drop,block_drop] at c1
    step as ⟨y',back,eqy,hback⟩
    have same : y' = y := eqy.trans hy.symm
    step with copy_odd_spec y' s.r as ⟨yc,ev,od⟩
    step as ⟨mix,hmix⟩
    have eqmix : mix = yc := by simpa [hback,Std.Array.set_val_eq,plen] using hmix
    rw [same] at ev
    have mixb (i : Fin 2) : (lane mix i).Bounded 27 := by
      rw [eqmix]
      fin_cases i
      · change (lane yc 0).Bounded 27; rw [ev]; exact (yspec 0).1
      · change (lane yc 1).Bounded 27; rw [od]; exact (hs.keyLane 1).1.weaken (by decide)
    step with addmulmod_spec h mix c (fun i => Limbs.plus_bound (mul i).1 ((cb i).weaken (by decide)))
      mixb as ⟨a,ha⟩
    have last := finish_two hs.lanes
      (((ha 0).2.trans (((mul 0).2.add (congrArg (· % spec.poly1305.p) c0)).mul
        (by simpa only [eqmix,ev] using (yspec 0).2 : (lane mix 0).value ≡ r^2 [MOD spec.poly1305.p]))))
      (((ha 1).2.trans (((mul 1).2.add (congrArg (· % spec.poly1305.p) c1)).mul
        (by rw [eqmix,od,(hs.keyLane 1).2] : (lane mix 1).value ≡ r [MOD spec.poly1305.p]))))
    change finishTag a c s.key ⦃ _ => _ ⦄
    apply finishTag_spec _ _ _ _ _ hs.pad (fun i => (ha i).1)
    simpa only [show (msg.length+15)/16 = 2*n+2 by dsimp [n,bufferedPairs] at *; omega] using last
  · rename_i short
    have small : s.buf_used.val ≤ 16 := by scalar_tac
    split
    · rename_i nonempty
      have pos : 0 < s.buf_used.val := by scalar_tac
      step as ⟨bytes,hbytes,hsize⟩
      have vals : bytes.val = msg.drop (32*n) := (show bytes.val = s.buf.val.take s.buf_used.val by simpa using hbytes).trans hs.buf
      have len : bytes.val.length = s.buf_used.val := by rw [vals,List.length_drop,used]
      step with decode_slice s.c bytes (by omega) as ⟨c,cb,c0,c1⟩
      simp only [vals,List.map_drop,block_drop,Nat.add_zero] at c0
      rw [ite_eq_left (by omega)] at c1
      step as ⟨v,hv⟩
      rw [hv]
      step with odd_one s.r as ⟨v',ev,od⟩
      have mb (i : Fin 2) : (lane ⟨v'⟩ i).Bounded 27 := by
        fin_cases i
        · change (lane ⟨v'⟩ 0).Bounded 27; rw [ev]; exact (hs.keyLane 0).1.weaken (by decide)
        · change (lane ⟨v'⟩ 1).Bounded 27; simp [od,Limbs.Bounded]
      step with addmulmod_spec h ⟨v'⟩ c (fun i => Limbs.plus_bound (mul i).1 ((cb i).weaken (by decide)))
        mb as ⟨a,ha⟩
      have even := (ha 0).2
      rw [ev,(hs.keyLane 0).2] at even
      have odd := (ha 1).2
      rw [c1,od] at odd
      change (lane a 1).value ≡ ((lane h 1).value + 0)*1 [MOD spec.poly1305.p] at odd
      simp only [Nat.add_zero,Nat.mul_one] at odd
      have last := finish_one hs.lanes (even.trans (((mul 0).2.add (congrArg (· % spec.poly1305.p) c0)).mul_right r))
        (odd.trans (mul 1).2)
      change finishTag a c s.key ⦃ _ => _ ⦄
      apply finishTag_spec _ _ _ _ _ hs.pad (fun i => (ha i).1)
      simpa only [show (msg.length+15)/16 = 2*n+1 by dsimp [n,bufferedPairs] at *; omega] using last
    · have zero : s.buf_used.val = 0 := by scalar_tac
      have empty : msg = [] := List.length_eq_zero_iff.mp (by dsimp [n,bufferedPairs] at used; omega)
      have e := hs.empty empty
      change finishTag h s.c s.key ⦃ _ => _ ⦄
      apply finishTag_spec _ _ _ _ _ hs.pad (fun i => (mul i).1)
      simpa [empty,e,zero_lane,Limbs.value,spec.s2n.poly1305Acc] using ((mul 0).2.add (mul 1).2)

end rind.armv7.poly1305
