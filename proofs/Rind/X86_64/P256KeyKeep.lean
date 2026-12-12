module
public import Rind.X86_64.P256Signature
public import Rind.X86_64.Ed25519
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# x86_64's key check keeps the key's own encoding

`SigningKey::is_public_key` on x86_64 stores an X9.62 uncompressed encoding
it has checked, `Rind.X86_64.P256KeyCheck`, as the key's public key, through
a build other than the key's own. `Rind.ReuseCache`'s invariant survives
that store: the checked encoding is the one the key's own build returns, so
every state the store leaves still owns the key's build, as `SigningKeyOf`
needs.
-/

namespace rind.x86_64

namespace P256

/-- Two X9.62 uncompressed encodings of one point are the same bytes. -/
theorem x962_eq (a b : List U8) (ha : a.length = 65) (hb : b.length = 65) (h4a : a.head? = some 4#u8)
    (h4b : b.head? = some 4#u8) (h : x962Coords a = x962Coords b) : a = b := by
  have split : ∀ l : List U8, l.length = 65 → l = l.take 1 ++ l.slice 1 33 ++ l.slice 33 65 := by
    intro l hl
    have h3 : (l.drop 33).take 32 = l.drop 33 := List.take_of_length_le (by simp [hl])
    simp only [List.slice, show 33 - 1 = 32 from rfl, h3]
    conv_lhs => rw [← List.take_append_drop 1 l, ← List.take_append_drop 32 (l.drop 1)]
    simp
  have be_inj : ∀ x y : List U8, x.length = y.length → beNat x = beNat y → x = y := fun x y hl hxy => by
    simpa using leNat_inj x.reverse y.reverse (by simp [hl]) hxy
  have hx := be_inj _ _ (by simp [List.slice, ha, hb]) (congrArg Prod.fst h)
  have hy := be_inj _ _ (by simp [List.slice, ha, hb]) (congrArg Prod.snd h)
  have h1 : a.take 1 = b.take 1 := by
    rw [List.take_one, List.take_one, h4a, h4b]
  rw [split a ha, split b hb, h1, hx, hy]

/-- A use that returns under a triple returns a value. -/
private theorem eq_ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  revert h
  refine Result.cases (motive := fun m => m ⦃ P ⦄ → ∃ v, m = ok v ∧ P v) m ?_ ?_ ?_
  · exact fun r h => ⟨r, rfl, (WP.spec_ok r).1 h⟩
  · exact fun i k h => ((WP.spec_vis i k).1 h).elim
  · exact fun h => (WP.spec_div.1 h).elim

/-- The encoding `is_public_key` stores, once it has checked it encodes the
key's scalar times G, is what the key's own build returns. -/
theorem key_check_build_eq (h : Runs) (hvg : RunsP256) (key : P256SigningKey) (d : Nat)
    (hs : SigningKeyOf key d) (enc : Slice U8) (hl : enc.length = 65) (h4 : enc.val.head? = some 4#u8)
    (hq : p256Pow p256G d = some (x962Coords enc.val)) (v : high.ecdsa.EncodedPoint)
    (hv : high.ecdsa.SigningKey.is_public_key.closure.Insts.CoreOpsFunctionFnOnceTupleEncodedPoint.call_once
      P256C enc () = ok v) :
    high.ecdsa.SigningKey.public_key_uncompressed.closure.Insts.CoreOpsFunctionFnOnceTupleEncodedPoint.call_once
      P256C key () = ok v := by
  have hc := key_check_build_spec enc hl
  rw [hv, WP.spec_ok] at hc
  obtain ⟨ep, hep, hlen, hpk, hdrop⟩ := eq_ok_of_spec (point_build_spec h hvg key d hs)
  rw [hep]
  have hB := x962_eq _ _ hpk.1 hl hpk.2.1 h4 (Option.some.inj (hpk.2.2.symm.trans hq))
  have hbytes : ep.bytes = v.bytes := by
    apply Std.Array.ext
    rw [hc.2, ← hB, ← hdrop, List.take_append_drop]
  have hlen' : ep.len = v.len := UScalar.eq_of_val_eq (hlen.trans hc.1.symm)
  cases ep; cases v
  simp only at hbytes hlen'
  rw [hbytes, hlen']

/-- Every state `is_public_key`'s store of a checked encoding leaves its key's
cache in still owns the key's own build. -/
theorem key_check_owns (h : Runs) (hvg : RunsP256) (key : P256SigningKey) (d : Nat)
    (hs : SigningKeyOf key d) (enc : Slice U8) (hl : enc.length = 65) (h4 : enc.val.head? = some 4#u8)
    (hq : p256Pow p256G d = some (x962Coords enc.val)) (c' : low.generic.reuse_cache.ReuseCache high.ecdsa.EncodedPoint)
    (hc' : rind.reuseCache.GetOrBuildNowLeaves
      (high.ecdsa.SigningKey.is_public_key.closure.Insts.CoreOpsFunctionFnOnceTupleEncodedPoint P256C)
      key.public_key enc c') :
    rind.reuseCache.Owns c'
      (high.ecdsa.SigningKey.public_key_uncompressed.closure.Insts.CoreOpsFunctionFnOnceTupleEncodedPoint.call_once
        P256C key ()) :=
  rind.reuseCache.get_or_build_now_leaves_owns _ _ _ _ _ hs.2.2.2
    (fun v hv => key_check_build_eq h hvg key d hs enc hl h4 hq v hv) hc'

/-- The key `is_public_key`'s store leaves is still `SigningKeyOf` its scalar:
the key's build reads only its private key. -/
theorem key_check_keeps (h : Runs) (hvg : RunsP256) (key : P256SigningKey) (d : Nat)
    (hs : SigningKeyOf key d) (enc : Slice U8) (hl : enc.length = 65) (h4 : enc.val.head? = some 4#u8)
    (hq : p256Pow p256G d = some (x962Coords enc.val)) (c' : low.generic.reuse_cache.ReuseCache high.ecdsa.EncodedPoint)
    (hc' : rind.reuseCache.GetOrBuildNowLeaves
      (high.ecdsa.SigningKey.is_public_key.closure.Insts.CoreOpsFunctionFnOnceTupleEncodedPoint P256C)
      key.public_key enc c') :
    SigningKeyOf { key with public_key := c' } d :=
  ⟨hs.1, hs.2.1, hs.2.2.1, key_check_owns h hvg key d hs enc hl h4 hq c' hc'⟩

end P256

end rind.x86_64
