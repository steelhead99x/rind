module
public import Rind.X86_64.Ristretto255
public import Rind.X86_64.Ed25519Msm
public import Rind.X86_64.RistrettoRadix
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec curve25519

namespace rind.x86_64.RistrettoMul

private abbrev Pt := mid.edwards25519.Point
private abbrev Table := Array Pt 9#usize
private abbrev zero := Array.repeat 16#usize 0#u64
private abbrev ones : U64 := ⟨-1#64⟩

private theorem merge_miss (p row : Pt) :
    mid.edwards25519.merge_row p row 0#u64 = ok p := by
  apply congrArg ok
  apply Std.Array.ext
  simp only [Std.Array.from_val]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  change (List.zipWith (fun a b : U64 => a ||| (b &&& 0#u64)) p.val row.val)[i]'h₁ = _
  rw [List.getElem_zipWith]
  apply congrArg UScalar.mk
  simp

private theorem merge_hit (row : Pt) :
    mid.edwards25519.merge_row zero row ones = ok row := by
  apply congrArg ok
  apply Std.Array.ext
  simp only [Std.Array.from_val, Std.Array.repeat_val]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  change (List.zipWith (fun a b : U64 => a ||| (b &&& ones)) (List.replicate 16 0#u64) row.val)[i]'h₁ = _
  rw [List.getElem_zipWith, List.getElem_replicate]
  apply congrArg UScalar.mk
  simp [ones]

private def rowMask (i m : U64) : U64 :=
  ⟨-((core.num.U64.wrapping_sub (i ^^^ m) 1#u64).bv >>> 63)⟩

private theorem mask_spec (i m : U64) (hi : i.val < 9) (hm : m.val < 9) :
    rowMask i m = (if i.val = m.val then ones else 0#u64) := by
  let idx (j : Fin 9) : U64 := UScalar.ofNat j.val (Nat.le_trans j.isLt.le (by decide))
  have finite : ∀ j k : Fin 9, rowMask (idx j) (idx k) =
      (if j.val = k.val then ones else 0#u64) := by dsimp only [idx]; decide +kernel
  have ieq : idx ⟨i.val,hi⟩ = i := UScalar.eq_of_val_eq rfl
  have meq : idx ⟨m.val,hm⟩ = m := UScalar.eq_of_val_eq rfl
  simpa only [ieq, meq] using finite ⟨i.val,hi⟩ ⟨m.val,hm⟩

private theorem scan (m : U64) (hm : m.val < 9) (table : Table)
    (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Pt)) (p : Pt)
    (t : it.iter.slice.val = table.val) (i : it.iter.i = it.count.val) (h : it.count.val ≤ 9)
    (acc : p = if m.val < it.count.val then table.val[m.val]! else zero) :
    mid.edwards25519.Point.select_loop it m p ⦃ q => q = table.val[m.val]! ⦄ := by
  unfold mid.edwards25519.Point.select_loop
  apply loop.spec_decr_nat (fun x => 9 - x.1.count.val)
    (fun x => x.1.iter.slice.val = table.val ∧ x.1.iter.i = x.1.count.val ∧ x.1.count.val ≤ 9 ∧
      x.2 = if m.val < x.1.count.val then table.val[m.val]! else zero)
  · rintro ⟨it,p⟩ ⟨t,i,h,acc⟩
    simp only at t i h acc ⊢
    unfold mid.edwards25519.Point.select_loop.body
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next, core.slice.iter.IteratorSliceIter.next]
    have l : it.iter.slice.len.val = 9 := by simp [Slice.len, t]
    split
    · rename_i lt
      have hc : it.count.val < 9 := by omega
      step as ⟨next, nextVal⟩
      simp only [lift, bind_ok]
      have cv : (UScalar.cast .U64 it.count).val = it.count.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      have mask := mask_spec (UScalar.cast .U64 it.count) m (by omega) hm
      rw [cv] at mask
      have sh (w : U64) : (w >>> 63#i32) = ok (⟨w.bv >>> 63⟩ : U64) := by rfl
      simp only [sh, core.hint.black_box, core.num.U64.wrapping_neg, bind_ok]
      dsimp only [rowMask] at mask
      rw [mask]
      by_cases hit : it.count.val = m.val
      · have p0 : p = zero := by simpa [hit] using acc
        rw [ite_eq_left hit, p0, merge_hit, bind_ok, WP.spec_ok]
        dsimp only
        have row : it.iter.slice[it.iter.i] = table.val[m.val]! := by
          rw [getElem!_pos table.val m.val (by simp; omega)]
          change it.iter.slice.val[it.iter.i] = _
          simp only [t, i, hit]
        exact ⟨t, by omega, by omega, by simp [row, nextVal, hit], by omega⟩
      · rw [ite_eq_right hit, merge_miss, bind_ok, WP.spec_ok]
        dsimp only
        refine ⟨t, by omega, by omega, ?_, by omega⟩
        simpa only [nextVal, show m.val < it.count.val + 1 ↔ m.val < it.count.val by omega] using acc
    · have hend : it.count.val = 9 := by omega
      simpa [hend, hm] using acc
  · exact ⟨t,i,h,acc⟩

private abbrev Rep (g : EdG) (q : Pt) := Msm.Rep g q.val

private theorem add (h : Runs) (a b : Pt) (g k : EdG) (ha : Rep g a) (hb : Rep k b) :
    mid.edwards25519.Point.add a b ⦃ out => Rep (g*k) out ⦄ := by
  unfold mid.edwards25519.Point.add
  step with Msm.epadd_spec h _ _ _ g k ha hb as ⟨r,hr⟩
  exact hr

private theorem project (q : Pt) :
    mid.edwards25519.Point.projective q ⦃ r => r.val = q.val.take 12 ⦄ := by
  exact Msm.projective_spec q

private theorem double (h : Runs) (q : Pt) (g : EdG) (hq : Rep g q) :
    mid.edwards25519.Point.double q ⦃ r => Rep (g^2) r ⦄ := by
  unfold mid.edwards25519.Point.double
  step with project q as ⟨s,hs⟩
  step with Msm.epdouble_spec h _ s g (by rw [hs, Msm.prep_take]; exact hq.1) as ⟨r,hr⟩
  simpa only [pow_two] using hr

private theorem by16 (h : Runs) (q : Pt) (g : EdG) (hq : Rep g q) :
    mid.edwards25519.Point.mul_by_16 q ⦃ r => Rep (g^16) r ⦄ := by
  unfold mid.edwards25519.Point.mul_by_16
  step with project q as ⟨s,hs⟩
  step with Msm.pdouble_spec h _ s g (by rw [hs, Msm.prep_take]; exact hq.1) as ⟨p,hp⟩
  step with Msm.pdouble_spec h _ p _ hp as ⟨t,ht⟩
  step with Msm.pdouble_spec h _ t _ ht as ⟨u,hu⟩
  step with Msm.epdouble_spec h _ u _ hu as ⟨v,hv⟩
  exact (show (g * g * (g * g) * (g * g * (g * g))) * (g * g * (g * g) * (g * g * (g * g))) = g^16 by norm_num [pow_succ, mul_assoc]) ▸ hv

private theorem negate (g : EdG) (q : Pt) (hq : Rep g q) (b : Bool) :
    (do
      let coords ← mid.edwards25519.Point.coordinates q
      let x ← coords.index_usize 0#usize
      let y ← coords.index_usize 1#usize
      let z ← coords.index_usize 2#usize
      let t ← coords.index_usize 3#usize
      let X ← mid.edwards25519.Fe.negate_if x (if b then 1#u64 else 0#u64)
      let T ← mid.edwards25519.Fe.negate_if t (if b then 1#u64 else 0#u64)
      mid.edwards25519.Point.from_coordinates X y z T) ⦃ r => Rep (if b then g⁻¹ else g) r ⦄ := by
  obtain ⟨P, hP⟩ := exists_ofDalek g.2
  obtain ⟨z,hz,eq⟩ := pack_of_exProjective P q (hP ▸ hq)
  rw [eq, Fe25519.coordinates, bind_ok]
  have ix (x y z t : mid.edwards25519.Fe) :
      (Array.make 4#usize [x,y,z,t]).index_usize 0#usize = ok x := by rfl
  have iy (x y z t : mid.edwards25519.Fe) :
      (Array.make 4#usize [x,y,z,t]).index_usize 1#usize = ok y := by rfl
  have iz (x y z t : mid.edwards25519.Fe) :
      (Array.make 4#usize [x,y,z,t]).index_usize 2#usize = ok z := by rfl
  have it (x y z t : mid.edwards25519.Fe) :
      (Array.make 4#usize [x,y,z,t]).index_usize 3#usize = ok t := by rfl
  simp only [ix,iy,iz,it,bind_ok,mid.edwards25519.Fe.negate_if,Fe25519.neg,
    Fe25519.select b,Fe25519.from_coordinates,WP.spec_ok]
  cases b
  · simpa only [Bool.false_eq_true, ite_false] using eq ▸ hq
  · change ExProjective (edNeg g.1) _
    rw [← hP, ← ofDalek_neg]
    simpa [TwistedEdwardsModel.neg_x, TwistedEdwardsModel.neg_y, mul_comm] using
      exProjective_pack (-P) z hz

private def TableRep (g : EdG) (table : Table) (n : Nat) :=
  ∀ i < n, Rep (g^i) table.val[i]!

private theorem select (g : EdG) (t : Table) (tab : TableRep g t 9)
    (d : I8) (lo : -8 ≤ d.val) (hi : d.val ≤ 8) :
    mid.edwards25519.Point.select t d ⦃ r => Rep (g^d.val) r ⦄ := by
  let sign : I8 := ⟨d.bv.sshiftRight 7⟩
  let neg := IScalar.hcast .U64 (sign &&& 1#i8)
  let mag := IScalar.hcast .U64 (core.num.I8.wrapping_sub (d ^^^ sign) sign)
  have values : ∀ v : BitVec 8,
      let d : I8 := ⟨v⟩
      let s : I8 := ⟨v.sshiftRight 7⟩
      (-8 : Int) ≤ d.val → d.val ≤ 8 → IScalar.hcast .U64 (s &&& 1#i8) = (if decide (d.val < 0) then 1#u64 else 0#u64) ∧
      (IScalar.hcast .U64 (core.num.I8.wrapping_sub (d ^^^ s) s)).val = d.val.natAbs := by decide
  obtain ⟨hn,hm⟩ := values d.bv lo hi
  change neg = _ at hn
  change mag.val = d.val.natAbs at hm
  have bound : mag.val < 9 := by omega
  have shift : (d >>> 7#i32) = ok sign := by rfl
  unfold mid.edwards25519.Point.select
  simp only [shift, lift, bind_ok, core.slice.Slice.iter]
  step as ⟨it,hc,hs⟩
  step with scan mag bound t it zero (by simp_all) (by simp_all) (by simp_all) (by simp_all) as ⟨p,eq⟩
  have hp : Rep (g^mag.val) p := eq ▸ tab mag.val bound
  change (do let a ← mid.edwards25519.Point.coordinates p; _) ⦃ _ ⦄
  dsimp only [neg] at hn
  rw [hn]
  apply WP.spec_mono (negate _ p hp (decide (d.val < 0)))
  intro r hr
  rw [hm] at hr
  by_cases h : d.val < 0
  · simp only [decide_eq_true_eq, ite_eq_left h, ← zpow_natCast, ← zpow_neg] at hr
    rwa [show -(d.val.natAbs : Int) = d.val by omega] at hr
  · simpa [h, ← zpow_natCast, show (d.val.natAbs : Int) = d.val by omega] using hr


private theorem extend (g : EdG) (t : Table) (n : Usize) (v : Pt)
    (tab : TableRep g t n.val) (vRep : Rep (g^n.val) v) (bound : n.val < 9) :
    TableRep g (t.set n v) (n.val+1) := by
  intro j hj
  have h : j < t.val.length := by simp; omega
  rw [Std.Array.set_val_eq, getElem!_pos (t.val.set n.val v) j (by simpa only [List.length_set] using h), List.getElem_set]
  by_cases eq : n.val = j
  · subst j
    simpa using vRep
  · simpa [eq, getElem!_pos t.val j h] using tab j (by omega)

private theorem table_loop (h : Runs) (g : EdG) (p : Pt) (hp : Rep g p)
    (it : core.ops.range.Range Usize) (t : Table) (lo : 2 ≤ it.start.val)
    (hi : it.start.val ≤ 9) (end' : it.end.val = 9) (tab : TableRep g t it.start.val) :
    mid.edwards25519.Point.mul_s2n_bignum_loop0 it p t ⦃ out => TableRep g out 9 ⦄ := by
  unfold mid.edwards25519.Point.mul_s2n_bignum_loop0
  apply loop.spec_decr_nat (fun x => 9-x.1.start.val)
    (fun x => 2 ≤ x.1.start.val ∧ x.1.start.val ≤ 9 ∧ x.1.end.val = 9 ∧ TableRep g x.2 x.1.start.val)
  · rintro ⟨it,t⟩ ⟨lo,hi,he,tab⟩
    simp only at lo hi he tab ⊢
    unfold mid.edwards25519.Point.mul_s2n_bignum_loop0.body
    step as ⟨o,nxt,ho,hn⟩
    split_ifs at ho with lt
    · obtain ⟨rfl,inc⟩ := ho
      simp only
      step as ⟨rem,rv⟩
      have atIndex (j : Usize) (hj : j.val < it.start.val) :
          mid.edwards25519.Point.add (t.val[j.val]!) p ⦃ r => Rep (g^(j.val+1)) r ⦄ := by
        simpa only [pow_succ] using add h _ _ _ _ (tab _ hj) hp
      split
      · rename_i isZero
        step as ⟨half,hhalf⟩
        step as ⟨row,eq⟩
        have pick := tab half.val (by omega)
        rw [getElem!_pos t.val half.val (by simp; omega), ← eq] at pick
        step with double h row _ pick as ⟨v,hv⟩
        step as ⟨out,hout⟩
        have twice : (g^half.val)^2 = g^it.start.val := by rw [← pow_mul]; congr 1; omega
        exact ⟨by omega,by omega,hn ▸ he,by rw [hout,inc]; exact extend g t it.start v tab (twice ▸ hv) (by omega),by omega⟩
      · rename_i notEven
        step as ⟨prev,hprev⟩
        step as ⟨row,eq⟩
        have pick := atIndex prev (by omega)
        rw [getElem!_pos t.val prev.val (by simp; omega), ← eq] at pick
        step with pick as ⟨v,hv⟩
        step as ⟨out,hout⟩
        rw [show prev.val+1 = it.start.val by omega] at hv
        exact ⟨by omega,by omega,hn ▸ he,by rw [hout,inc]; exact extend g t it.start v tab hv (by omega),by omega⟩
    · obtain ⟨rfl,_⟩ := ho
      simpa [show it.start.val = 9 by omega] using tab
  · exact ⟨lo,hi,end',tab⟩

private theorem horner (h : Runs) (g : EdG) (t : Table) (tab : TableRep g t 9)
    (it : core.iter.adapters.rev.Rev (core.slice.iter.Iter I8)) (q : Pt) (k : Int)
    (head : it.iter.i = 0) (hq : Rep (g^k) q)
    (digits : ∀ d ∈ it.iter.slice.val, -8 ≤ d.val ∧ d.val ≤ 8) :
    mid.edwards25519.Point.mul_s2n_bignum_loop1 it t q ⦃ r =>
      Rep (g^(Radix16.value it.iter.slice.val + 16^it.iter.slice.length * k)) r ⦄ := by
  let total := Radix16.value it.iter.slice.val + 16^it.iter.slice.length * k
  unfold mid.edwards25519.Point.mul_s2n_bignum_loop1
  apply loop.spec_decr_nat (fun x => x.1.iter.slice.length)
    (fun x => x.1.iter.i = 0 ∧ (∀ d ∈ x.1.iter.slice.val, -8 ≤ d.val ∧ d.val ≤ 8) ∧
      ∃ a : Int, Rep (g^a) x.2 ∧ Radix16.value x.1.iter.slice.val + 16^x.1.iter.slice.length * a = total)
  · rintro ⟨it,q⟩ ⟨head,digits,a,hq,eq⟩
    simp only at head digits hq eq ⊢
    unfold mid.edwards25519.Point.mul_s2n_bignum_loop1.body
    simp only [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
      core.slice.iter.IteratorSliceIter.next_back]
    split
    · rename_i lt
      let l := it.iter.slice.val
      let n := l.length-1
      have hn : n < l.length := by dsimp [n,l]; omega
      let d := l[n]
      have bound := digits d (List.getElem_mem hn)
      simp only [bind_ok]
      step with by16 h q _ hq as ⟨q16,h16⟩
      step with select g t tab d bound.1 bound.2 as ⟨qd,hd⟩
      step with add h _ _ _ _ h16 hd as ⟨out,ho⟩
      have split : l = l.take n ++ [d] := by
        calc l = l.take (n+1) := (List.take_of_length_le (by dsimp [n]; omega)).symm
             _ = _ := List.take_succ_eq_append_getElem hn
      have v := congrArg Radix16.value split
      have len : (l.take n).length = n := by simp [hn.le]
      simp only [Radix16.value_append, len, Radix16.value, mul_zero, add_zero] at v
      simp only [Slice.from_val, Slice.length]
      refine ⟨head,fun w hw => digits _ (List.mem_of_mem_take hw),⟨16*a+d.val,?_,?_⟩,?_⟩
      · have part : (g^a)^16 * g^d.val = g^(16*a+d.val) := by
          rw [zpow_add, ← zpow_natCast, ← zpow_mul]; congr 2; ring
        exact part ▸ ho
      · change Radix16.value (l.take n) + 16^(l.take n).length * (16*a+d.val) = total
        change Radix16.value l + 16^l.length * a = total at eq
        rw [← eq, v, len, show l.length = n+1 by dsimp [n]; omega, pow_succ]
        ring
      · change (l.take n).length < l.length
        rwa [len]
    · rename_i halt
      have len : it.iter.slice.val.length = 0 := by omega
      have nil := List.length_eq_zero_iff.mp len
      have done' : a = total := by simpa [nil, Slice.length, Radix16.value] using eq
      simp [bind_ok, WP.spec_ok]
      change Rep (g^total) q
      exact done' ▸ hq
  · exact ⟨head,digits,k,hq,rfl⟩

/-- Signed-window multiplication using the translated s2n-bignum point operations. -/
theorem mul_s2n (h : Runs) (p : mid.edwards25519.Point) (s : mid.edwards25519.Scalar)
    (g : EdG) (hp : Msm.Rep g p.val) (hs : wordsNat s.val < n25519) :
    mid.edwards25519.Point.mul_s2n_bignum p s ⦃ r => Msm.Rep (g^wordsNat s.val) r.val ⦄ := by
  have id : Rep 1 mid.edwards25519.Point.IDENTITY := by
    simp [Rep, Msm.Rep, ExProjective, Projective, mid.edwards25519.Point.IDENTITY,
      wordsNat, Nat.ofDigits, edId, Int.ModEq, p25519]
  unfold mid.edwards25519.Point.mul_s2n_bignum
  step as ⟨t,ht⟩
  have start : TableRep g t 2 := by
    intro j hj
    interval_cases j
    · simpa [ht, Std.Array.set_val_eq, Std.Array.repeat_val] using id
    · simpa [ht, Std.Array.set_val_eq, Std.Array.repeat_val] using hp
  simp only [lift, bind_ok]
  step with table_loop h g p hp ⟨2#usize,t.to_slice.len⟩ t (by change 2 ≤ 2; decide) (by change 2 ≤ 9; decide) (by simp [Slice.len]) start as ⟨table,rows⟩
  step with Radix16.recode s hs as ⟨ds,eq,bound⟩
  step as ⟨top,htop⟩
  have len : ds.val.length = 64 := ds.property
  have topEq : ds.val[63]! = top := by rw [getElem!_pos ds.val 63 (by omega)]; exact htop.symm
  have lastBounds := bound 63 (by decide)
  rw [topEq] at lastBounds
  step with select g table rows top lastBounds.1 lastBounds.2 as ⟨q,hq⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨63#usize⟩ ds.to_slice (by simp [Slice.length]) as ⟨slice,hsl,hlen⟩
  simp only [core.slice.Slice.iter, bind_ok, core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default]
  have first63 : slice.val = ds.val.take 63 := by simpa [List.slice] using hsl
  have split : ds.val = ds.val.take 63 ++ [top] := by
    calc ds.val = ds.val.take (63+1) := (List.take_of_length_le (by omega)).symm
         _ = _ := by rw [List.take_succ_eq_append_getElem (show 63 < ds.val.length by omega)]; simp [htop]
  have bounds : ∀ d ∈ slice.val, -8 ≤ d.val ∧ d.val ≤ 8 := by
    intro d hd
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take (first63 ▸ hd) : d ∈ ds.val)
    simpa [getElem!_pos ds.val j hj] using bound j (by omega)
  apply WP.spec_mono (horner h g table rows _ q top.val rfl hq bounds)
  intro r hr
  have v := congrArg Radix16.value split
  simp only [Radix16.value_append, Radix16.value, mul_zero, add_zero] at v
  rw [eq] at v
  simpa only [Slice.length, first63, ← v, zpow_natCast] using hr

/-- `mid::edwards25519`'s constant-time multiplication of a point by a reduced
scalar. -/
theorem edwards_mul (h : Runs)
    (p : mid.edwards25519.Point) (s : mid.edwards25519.Scalar) (g : EdG)
    (hp : Msm.Rep g p.val) (hs : wordsNat s.val < n25519)
    -- BEGIN mux
    (available : Option low.x86_64.cpu.HaveAvx2)
    (check : low.x86_64.cpu.HaveAvx2.check_edwards25519 = ok available)
    (avx : ∀ token, available = some token → ∀ ds : Array I8 64#usize,
      (∀ j < 64, -8 ≤ ds.val[j]!.val ∧ ds.val[j]!.val ≤ 8) →
      low.x86_64.edwards25519_msm_avx2.edwards25519_mul (Array.repeat 16#usize 0#u64) ds p token
        ⦃ r => Msm.Rep (g ^ Radix16.value ds.val) r.val ⦄)
    -- END mux
    : mid.edwards25519.Point.mul p s ⦃ r => Msm.Rep (g^wordsNat s.val) r.val ⦄ := by
  unfold mid.edwards25519.Point.mul
  -- BEGIN mux
  step with Radix16.recode s hs as ⟨ds,eq,bounds⟩
  unfold low.x86_64.adx_mux.edwards25519_mul_avx2
  simp only [check, bind_ok]
  cases available
  case some tok =>
    simp only [core.option.Option.map,
      low.x86_64.adx_mux.edwards25519_mul_avx2.closure.Insts.CoreOpsFunctionFnOnceTupleHaveAvx2ArrayU6416.call_once,
      low.x86_64.adx_mux.edwards25519_mul]
    simp only [bind_tc_eq, Std.bind_assoc, bind_ok]
    step with avx tok rfl ds bounds as ⟨r,hr⟩
    simpa only [eq, zpow_natCast] using hr
  simp only [core.option.Option.map, bind_ok]
  -- END mux
  step with mul_s2n h p s g hp hs as ⟨r,hr⟩
  exact hr

/-- The group element returned by the translated public multiplication entry point. -/
theorem mul (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (p : mid.ristretto255.Element) (s : mid.edwards25519.Scalar) (g : EdG)
    (hp : Msm.Rep g p.val) (hs : wordsNat s.val < n25519)
    -- BEGIN mux
    (available : Option low.x86_64.cpu.HaveAvx2)
    (check : low.x86_64.cpu.HaveAvx2.check_edwards25519 = ok available)
    (avx : ∀ token, available = some token → ∀ ds : Array I8 64#usize,
      (∀ j < 64, -8 ≤ ds.val[j]!.val ∧ ds.val[j]!.val ≤ 8) →
      low.x86_64.edwards25519_msm_avx2.edwards25519_mul (Array.repeat 16#usize 0#u64) ds p token
        ⦃ r => Msm.Rep (g ^ Radix16.value ds.val) r.val ⦄)
    -- END mux
    : mid.ristretto255.Element.mul p s ⦃ r => Msm.Rep (g^wordsNat s.val) r.val ⦄ := by
  unfold mid.ristretto255.Element.mul
  simp only [held, bind_ok]
  apply WP.spec_bind (edwards_mul h p s g hp hs
    -- BEGIN mux
    available check avx
    -- END mux
    )
  intro r hr
  exact (WP.spec_ok r).mpr hr

end rind.x86_64.RistrettoMul
