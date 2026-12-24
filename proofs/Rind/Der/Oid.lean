module
public import Rind.Der.EcdsaSig
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Object identifiers

rind keeps an OBJECT IDENTIFIER as `ObjectId`: its content octets, at most
16, padded with zeros. `from_path`, which builds the identifiers rind names,
such as `oid::id_prime256v1`, from their components, writes X.690's encoding
of them (`oidEnc`), so each names exactly the identifier its components do.
-/

namespace rind.der

deriving instance DecidableEq for high.asn1.ObjectId

/-- Content octets `W`, padded with zeros to `ObjectId`'s 16. -/
def pad (W : List U8) : List U8 := W ++ List.replicate (16 - W.length) 0#u8

/-- The `ObjectId` rind keeps for content octets `c`, at most 16 of them:
`c` padded with zeros, and its length. -/
def mkOid (c : List U8) : high.asn1.ObjectId :=
  { buf := Array.from ((c ++ List.replicate 16 0#u8).take 16) (by simp)
    used := UScalar.ofNat (min c.length 16) (by simp [UScalar.cMax, UScalar.rMax]; right; decide) }

theorem mkOid_eq {c : List U8} (hc : c.length ≤ 16) (b : Std.Array U8 16#usize) (u : Usize)
    (hb : b.val = pad c) (hu : u.val = c.length) :
    mkOid c = { buf := b, used := u } := by
  simp only [mkOid, high.asn1.ObjectId.mk.injEq]
  constructor
  · apply Std.Array.ext
    rw [Array.from_val, hb, pad, List.take_append, List.take_of_length_le hc, List.take_replicate,
      Nat.min_eq_left (by omega)]
  · apply UScalar.eq_of_val_eq
    simp [hu, Nat.min_eq_left hc]

theorem setSlice_zeros {c : List U8} (hc : c.length ≤ 16) :
    (List.replicate 16 0#u8).setSlice! 0 c = pad c := by
  simp only [List.setSlice!, List.take_zero, List.nil_append, List.length_replicate, Nat.sub_zero,
    Nat.min_eq_left hc, List.take_of_length_le (le_refl _), Nat.zero_add, List.drop_replicate, pad]

/-- An `ObjectId`'s content octets. -/
def oidBytes (o : high.asn1.ObjectId) : List U8 := o.buf.val.take o.used.val

theorem oidBytes_mkOid {c : List U8} (hc : c.length ≤ 16) : oidBytes (mkOid c) = c := by
  simp only [oidBytes, mkOid, Array.from_val, UScalar.ofNat, UScalar.ofNatCore_val_eq]
  simp [List.take_take, Nat.min_eq_left hc]

theorem mkOid_inj {c d : List U8} (hc : c.length ≤ 16) (hd : d.length ≤ 16) :
    mkOid c = mkOid d ↔ c = d := by
  constructor
  · intro h
    rw [← oidBytes_mkOid hc, ← oidBytes_mkOid hd, h]
  · rintro rfl; rfl

theorem pad_set {W : List U8} {b : U8} (h : W.length < 16) :
    (pad W).set W.length b = pad (W ++ [b]) := by
  obtain ⟨k, hk⟩ : ∃ k, 16 - W.length = k + 1 := ⟨15 - W.length, by omega⟩
  have hk' : 16 - (W.length + 1) = k := by omega
  simp only [pad, hk, List.replicate_succ, List.length_append, List.length_singleton, hk']
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self, List.set_cons_zero]
  simp

/-! ## `from_path` -/

/-- `from_path`'s `n` high groups of `x`, above its low 7 bits, most
significant first, each with its continuation bit set. -/
def hiBytes (x : Nat) : Nat → List U8
  | 0 => []
  | n + 1 => byte ((x >>> (7 * (n + 1))) % 256 ||| 128) :: hiBytes x n

theorem hiBytes_length (x n : Nat) : (hiBytes x n).length = n := by
  induction n <;> simp [hiBytes, *]

/-- X.690's base-128 encoding of a component `x` after the first two, as
`from_path` writes it: one octet below 127, otherwise its 7-bit groups. -/
def arcBytes (x : Nat) : List U8 :=
  if x < 127 then [byte x]
  else hiBytes x ((Nat.log2 x + 1 + 7 - 1) / 7 - 1) ++ [byte (x % 128)]

/-- X.690's encoding of an OBJECT IDENTIFIER's components, as `from_path`
writes it: the first two as one octet, then each of the rest. -/
def oidEnc : List Nat → List U8
  | [] => []
  | [a] => [byte a]
  | a :: b :: rest => byte (a % 256 * 40 + b % 256) :: rest.flatMap arcBytes

theorem byte_eq {b : U8} {n : Nat} (h : b.val = n) (hn : n < 256) : b = byte n :=
  UScalar.eq_of_val_eq (by simp [h, Nat.mod_eq_of_lt hn])

theorem path_inner_spec (W : List U8) (a : Std.Array U8 16#usize) (i item : Usize) (chunks : U32)
    (ha : a.val = pad W) (hi : i.val = W.length) (hc1 : 1 ≤ chunks.val)
    (hs : 7 * (chunks.val - 1) < Usize.numBits) (hl : W.length + (chunks.val - 1) ≤ 16) :
    high.asn1.ObjectId.from_path_loop0_loop0 a i item chunks ⦃ r =>
      r.1.val = pad (W ++ hiBytes item.val (chunks.val - 1)) ∧
        r.2.val = W.length + (chunks.val - 1) ⦄ := by
  unfold high.asn1.ObjectId.from_path_loop0_loop0
  apply loop.spec_decr_nat (fun x => x.2.2.val)
    (fun x => 1 ≤ x.2.2.val ∧ x.2.2.val ≤ chunks.val ∧ ∃ P,
      P ++ hiBytes item.val (x.2.2.val - 1) = hiBytes item.val (chunks.val - 1) ∧
      x.1.val = pad (W ++ P) ∧ x.2.1.val = (W ++ P).length)
  · rintro ⟨a', i', ch⟩ ⟨hc, hcc, P, hP, ha', hi'⟩
    simp only at hc hcc hP ha' hi' ⊢
    have hPl : P.length + (ch.val - 1) = chunks.val - 1 := by
      have := congrArg List.length hP; simpa [hiBytes_length] using this
    unfold high.asn1.ObjectId.from_path_loop0_loop0.body
    by_cases h1 : 1 < ch.val
    · have hgt : ch > 1#u32 := by scalar_tac
      simp only [hgt, ↓reduceIte]
      step*
      have hb : i4 = byte ((item.val >>> (7 * (ch.val - 1))) % 256 ||| 128) := by
        apply byte_eq
        · rw [i4_post, UScalar.val_or, i3_post, UScalar.cast_val_eq, i2_post, i1_post, chunks1_post]
          simp [Nat.mul_comm]
        · exact Nat.or_lt_two_pow (Nat.mod_lt _ (by norm_num)) (by norm_num) (n := 8)
      have hsplit : hiBytes item.val (ch.val - 1) =
          byte ((item.val >>> (7 * (ch.val - 1))) % 256 ||| 128) :: hiBytes item.val (chunks1.val - 1) := by
        obtain ⟨m, hm⟩ : ∃ m, ch.val - 1 = m + 1 := ⟨ch.val - 2, by omega⟩
        have : chunks1.val - 1 = m := by omega
        rw [hm, hiBytes, this]
      refine ⟨by omega, by omega, ⟨P ++ [i4], ?_, ?_, ?_⟩, by omega⟩
      · rw [List.append_assoc, List.singleton_append, hb, ← hsplit, hP]
      · rw [a1_post, Std.Array.set_val_eq, ha', hi', ← List.append_assoc]
        exact pad_set (by simp; omega)
      · simp [i5_post, hi']; omega
    · have hch : ch.val = 1 := by omega
      have hngt : ¬ ch > 1#u32 := by scalar_tac
      simp only [hngt, ↓reduceIte, WP.spec_ok]
      rw [hch] at hP
      simp only [Nat.sub_self, hiBytes, List.append_nil] at hP
      subst hP
      refine ⟨ha', ?_⟩
      simp [hi', hiBytes_length]
  · exact ⟨hc1, le_refl _, [], by simp, by simp [ha], by simp [hi]⟩

theorem ilog2_spec (a : Usize) (h : a.val ≠ 0) :
    core.num.Usize.ilog2 a ⦃ r => r.val = Nat.log2 a.val ⦄ := by
  unfold core.num.Usize.ilog2
  simp [h]

theorem u32_div_ceil_spec (a b : U32) (h : b.val ≠ 0) :
    core.num.U32.div_ceil a b ⦃ r => r.val = (a.val + b.val - 1) / b.val ⦄ := by
  unfold core.num.U32.div_ceil
  simp [h]

theorem arcBytes_length_pos (x : Nat) : 0 < (arcBytes x).length := by
  unfold arcBytes; split <;> simp

theorem path_outer_spec (path : Slice Usize) (W : List U8) (a : Std.Array U8 16#usize) (i k : Usize)
    (ha : a.val = pad W) (hi : i.val = W.length) (hk : k.val ≤ path.val.length)
    (hl : (W ++ (path.val.drop k.val).flatMap (fun x => arcBytes x.val)).length ≤ 16) :
    high.asn1.ObjectId.from_path_loop0 path a i k ⦃ r =>
      r.1.val = pad (W ++ (path.val.drop k.val).flatMap (fun x => arcBytes x.val)) ∧
        r.2.val = (W ++ (path.val.drop k.val).flatMap (fun x => arcBytes x.val)).length ⦄ := by
  unfold high.asn1.ObjectId.from_path_loop0
  generalize hF : W ++ (path.val.drop k.val).flatMap (fun x => arcBytes x.val) = F at hl ⊢
  apply loop.spec_decr_nat (fun x => path.val.length - x.2.2.val)
    (fun x => x.2.2.val ≤ path.val.length ∧ ∃ V,
      V ++ (path.val.drop x.2.2.val).flatMap (fun x => arcBytes x.val) = F ∧
      x.1.val = pad V ∧ x.2.1.val = V.length)
  · rintro ⟨a', i', k'⟩ ⟨hk', V, hV, ha', hi'⟩
    simp only at hk' hV ha' hi' ⊢
    unfold high.asn1.ObjectId.from_path_loop0.body
    by_cases he : k'.val = path.val.length
    · have he' : k' = Slice.len path := UScalar.eq_of_val_eq (by simp [he])
      simp only [he', ↓reduceIte, WP.spec_ok]
      rw [he, List.drop_length, List.flatMap_nil, List.append_nil] at hV
      subst hV
      exact ⟨ha', hi'⟩
    · have he' : ¬ k' = Slice.len path := fun h => he (by rw [h]; simp)
      simp only [he', ↓reduceIte]
      have hlt : k'.val < path.val.length := by omega
      have hdrop : path.val.drop k'.val = path.val[k'.val] :: path.val.drop (k'.val + 1) :=
        List.drop_eq_getElem_cons hlt
      rw [hdrop, List.flatMap_cons, ← List.append_assoc] at hV
      have hlen := congrArg List.length hV
      simp only [List.length_append] at hlen
      have hpos := arcBytes_length_pos (path.val[k'.val]).val
      step as ⟨item, item_post⟩
      step as ⟨i3, i3_post⟩
      subst item_post
      split
      · rename_i hsm
        have hsm' : (path.val[k'.val]).val < 127 := by scalar_tac
        have harc : arcBytes (path.val[k'.val]).val = [byte (path.val[k'.val]).val] := by
          simp [arcBytes, hsm']
        rw [harc] at hV hlen
        step*
        have hb : i4 = byte (path.val[k'.val]).val :=
          UScalar.eq_of_val_eq (by rw [i4_post, UScalar.cast_val_eq]; simp)
        refine ⟨by omega, ⟨V ++ [i4], ?_, ?_, ?_⟩, by omega⟩
        · rw [i3_post, hb, ← hV]
        · rw [a1_post, Std.Array.set_val_eq, ha', hi']
          exact pad_set (by simp at hlen; omega)
        · simp [i5_post, hi']
      · rename_i hbig
        have hbig' : ¬ (path.val[k'.val]).val < 127 := by scalar_tac
        have hne : (path.val[k'.val]).val ≠ 0 := by omega
        step with ilog2_spec _ hne as ⟨l2, hl2⟩
        generalize hx : (path.val[k'.val]).val = x at *
        have hxb : x < 2 ^ Usize.numBits := by
          have := (path.val[k'.val]).hBounds; rw [hx] at this; simpa [Usize.numBits] using this
        have hlog : Nat.log2 x < Usize.numBits := (Nat.log2_lt hne).mpr hxb
        have h64 : Usize.numBits ≤ 64 := by
          cases System.Platform.numBits_eq <;> simp [Usize.numBits, UScalarTy.numBits, *]
        have hl2' : l2.val < 64 := by omega
        step as ⟨l3, hl3⟩
        step with u32_div_ceil_spec l3 7#u32 (by simp) as ⟨ch, hch⟩
        have hcv : ch.val = (Nat.log2 x + 1 + 7 - 1) / 7 := by rw [hch, hl3, hl2]
        have harc : arcBytes x = hiBytes x (ch.val - 1) ++ [byte (x % 128)] := by
          simp only [arcBytes, show ¬ x < 127 by omega, ↓reduceIte, hcv]
        rw [harc] at hV hlen
        simp only [List.length_append, hiBytes_length, List.length_singleton] at hlen
        step with path_inner_spec V a' i' _ ch ha' hi' (by rw [hcv]; omega) (by rw [hcv]; omega)
          (by omega) as ⟨a1, i6, hr1, hr2⟩
        step*
        rw [hx] at hr1
        have hand : x &&& 127 = x % 128 := Nat.and_two_pow_sub_one_eq_mod x 7
        have hb : i8 = byte (x % 128) := by
          apply UScalar.eq_of_val_eq
          rw [i8_post, UScalar.cast_val_eq, i7_post, UScalar.val_and, hx]
          simp [hand]
        refine ⟨by omega, ⟨V ++ hiBytes x (ch.val - 1) ++ [i8], ?_, ?_, ?_⟩, by omega⟩
        · rw [i3_post, hb, ← hV]; simp
        · rw [a2_post, Std.Array.set_val_eq, hr1, hr2]
          have : V.length + (ch.val - 1) = (V ++ hiBytes x (ch.val - 1)).length := by
            simp [hiBytes_length]
          rw [this]
          exact pad_set (by simp [hiBytes_length]; omega)
        · simp [i9_post, hr2, hiBytes_length]; omega
  · exact ⟨hk, W, hF, ha, hi⟩

theorem from_path_spec (path : Slice Usize)
    (h0 : ∀ a b rest, path.val = a :: b :: rest → a.val % 256 * 40 + b.val % 256 < 256)
    (hl : (oidEnc (path.val.map (·.val))).length ≤ 16) :
    high.asn1.ObjectId.from_path path ⦃ o => o = mkOid (oidEnc (path.val.map (·.val))) ⦄ := by
  unfold high.asn1.ObjectId.from_path
  dsimp only
  split
  · rename_i h
    have hp : path.val = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    simp only [hp, List.map_nil, oidEnc, WP.spec_ok]
    exact (mkOid_eq (by simp) _ _ (by simp [pad]) (by simp)).symm
  · rename_i h
    obtain ⟨a, hp⟩ : ∃ a, path.val = [a] := List.length_eq_one_iff.mp (by simpa using h)
    simp only [hp, List.map_cons, List.map_nil, oidEnc] at hl ⊢
    step*
    have hi1 : i1 = a := by rw [i1_post]; simp [hp]
    have hb : i2 = byte a.val :=
      UScalar.eq_of_val_eq (by rw [i2_post, UScalar.cast_val_eq, hi1]; simp)
    refine (mkOid_eq (by simp) a1 i3 ?_ (by simp [i3_post])).symm
    rw [a1_post, Std.Array.set_val_eq, Array.repeat_val, hb]
    simp [pad]
  · rename_i h0' h1'
    obtain ⟨a, b, rest, hp⟩ : ∃ a b rest, path.val = a :: b :: rest := by
      rcases hp : path.val with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · exact absurd (by simp [hp]) h0'
      · exact absurd (by simp [hp]) h1'
      · exact ⟨a, b, rest, rfl⟩
    have hab := h0 a b rest hp
    simp only [hp, List.map_cons, oidEnc] at hl ⊢
    step*
    case hmax =>
      have hi1 : i1 = a := by rw [i1_post]; simp [hp]
      have hi4 : i4 = b := by rw [i4_post]; simp [hp]
      rw [i3_post, i5_post, i2_post, UScalar.cast_val_eq, UScalar.cast_val_eq, hi1, hi4]
      norm_num [UScalarTy.numBits, U8.max, U8.numBits]; omega
    have hi1 : i1 = a := by rw [i1_post]; simp [hp]
    have hi4 : i4 = b := by rw [i4_post]; simp [hp]
    have hi6 : i6 = byte (a.val % 256 * 40 + b.val % 256) := by
      apply byte_eq _ hab
      rw [i6_post, i3_post, i5_post, i2_post, UScalar.cast_val_eq, UScalar.cast_val_eq, hi1, hi4]
      simp
    have ha1 : a1.val = pad [i6] := by
      rw [a1_post, Std.Array.set_val_eq, Array.repeat_val]
      simp [pad]
    have hlist : [i6] ++ (path.val.drop 2).flatMap (fun x => arcBytes x.val) =
        byte (a.val % 256 * 40 + b.val % 256) :: (rest.map (·.val)).flatMap arcBytes := by
      simp [hi6, hp, List.flatMap_map]
    step with path_outer_spec path [i6] a1 i7 2#usize ha1 (by simp [i7_post]) (by simp [hp])
      (by simp only [show (2#usize).val = 2 from rfl]; rw [hlist]; exact hl) as ⟨a2, i8, h1, h2⟩
    rw [hlist] at h1 h2
    exact (mkOid_eq hl a2 i8 h1 h2).symm

end rind.der

namespace rind.der

theorem oid_const_spec (n : Usize) (l : List Usize) (h : l.length = n.val) (c : List U8)
    (hc : oidEnc (l.map (·.val)) = c) (hcl : c.length ≤ 16)
    (h0 : ∀ a b rest, l = a :: b :: rest → a.val % 256 * 40 + b.val % 256 < 256) :
    (do let s ← lift (Array.to_slice (Array.make n l h)); high.asn1.ObjectId.from_path s)
      ⦃ o => o = mkOid c ⦄ := by
  simp only [lift, bind_ok]
  have hv : (Array.to_slice (Array.make n l h)).val = l := by simp [Array.to_slice, Array.make]
  have := from_path_spec (Array.to_slice (Array.make n l h)) (by rw [hv]; exact h0)
    (by rw [hv, hc]; exact hcl)
  rwa [hv, hc] at this

/-- `1.2.840.10045.2.1`, RFC 5480's elliptic curve public key. -/
def ecPublicKeyOid : high.asn1.ObjectId := mkOid [0x2a#u8, 0x86#u8, 0x48#u8, 0xce#u8, 0x3d#u8, 0x02#u8, 0x01#u8]

theorem id_ecPublicKey_spec : high.asn1.oid.id_ecPublicKey ⦃ o => o = ecPublicKeyOid ⦄ := by
  unfold high.asn1.oid.id_ecPublicKey
  exact oid_const_spec _ _ _ _ (by decide) (by decide) (by simp)

def ed25519Oid : high.asn1.ObjectId := mkOid [0x2b#u8, 0x65#u8, 0x70#u8]

theorem id_ed25519_spec : high.asn1.oid.id_ed25519 ⦃ o => o = ed25519Oid ⦄ := by
  unfold high.asn1.oid.id_ed25519
  exact oid_const_spec _ _ _ _ (by decide) (by decide) (by simp)

def x25519Oid : high.asn1.ObjectId := mkOid [0x2b#u8, 0x65#u8, 0x6e#u8]

theorem id_X25519_spec : high.asn1.oid.id_X25519 ⦃ o => o = x25519Oid ⦄ := by
  unfold high.asn1.oid.id_X25519
  exact oid_const_spec _ _ _ _ (by decide) (by decide) (by simp)

def ecDHOid : high.asn1.ObjectId := mkOid [0x2b#u8, 0x81#u8, 0x04#u8, 0x01#u8, 0x0c#u8]

theorem id_ecDH_spec : high.asn1.oid.id_ecDH ⦃ o => o = ecDHOid ⦄ := by
  unfold high.asn1.oid.id_ecDH
  exact oid_const_spec _ _ _ _ (by decide) (by decide) (by simp)

/-- `1.2.840.10045.3.1.7`, RFC 5480's P-256. -/
def prime256v1Oid : high.asn1.ObjectId := mkOid [0x2a#u8, 0x86#u8, 0x48#u8, 0xce#u8, 0x3d#u8, 0x03#u8, 0x01#u8, 0x07#u8]

theorem id_prime256v1_spec : high.asn1.oid.id_prime256v1 ⦃ o => o = prime256v1Oid ⦄ := by
  unfold high.asn1.oid.id_prime256v1
  exact oid_const_spec _ _ _ _ (by decide) (by decide) (by simp)

/-- `1.3.132.0.34`, RFC 5480's P-384. -/
def secp384r1Oid : high.asn1.ObjectId := mkOid [0x2b#u8, 0x81#u8, 0x04#u8, 0x00#u8, 0x22#u8]

theorem secp384r1_spec : high.asn1.oid.secp384r1 ⦃ o => o = secp384r1Oid ⦄ := by
  unfold high.asn1.oid.secp384r1
  exact oid_const_spec _ _ _ _ (by decide) (by decide) (by simp)

/-- `1.3.132.0.35`, RFC 5480's P-521. -/
def secp521r1Oid : high.asn1.ObjectId := mkOid [0x2b#u8, 0x81#u8, 0x04#u8, 0x00#u8, 0x23#u8]

theorem secp521r1_spec : high.asn1.oid.secp521r1 ⦃ o => o = secp521r1Oid ⦄ := by
  unfold high.asn1.oid.secp521r1
  exact oid_const_spec _ _ _ _ (by decide) (by decide) (by simp)

/-- `1.2.840.113549.1.1.1`, RFC 8017's RSA key. -/
def rsaEncryptionOid : high.asn1.ObjectId := mkOid [0x2a#u8, 0x86#u8, 0x48#u8, 0x86#u8, 0xf7#u8, 0x0d#u8, 0x01#u8, 0x01#u8, 0x01#u8]

theorem rsaEncryption_spec : high.asn1.oid.rsaEncryption ⦃ o => o = rsaEncryptionOid ⦄ := by
  unfold high.asn1.oid.rsaEncryption
  exact oid_const_spec _ _ _ _ (by decide) (by decide) (by simp)

/-- `1.2.840.113549.1.1.7`, RFC 8017's RSAES-OAEP key. -/
def rsaesOaepOid : high.asn1.ObjectId := mkOid [0x2a#u8, 0x86#u8, 0x48#u8, 0x86#u8, 0xf7#u8, 0x0d#u8, 0x01#u8, 0x01#u8, 0x07#u8]

theorem id_RSAES_OAEP_spec : high.asn1.oid.id_RSAES_OAEP ⦃ o => o = rsaesOaepOid ⦄ := by
  unfold high.asn1.oid.id_RSAES_OAEP
  exact oid_const_spec _ _ _ _ (by decide) (by decide) (by simp)

/-- `2.5.8.1.1`, X.509's RSA key. -/
def eaRsaOid : high.asn1.ObjectId := mkOid [0x55#u8, 0x08#u8, 0x01#u8, 0x01#u8]

theorem id_ea_rsa_spec : high.asn1.oid.id_ea_rsa ⦃ o => o = eaRsaOid ⦄ := by
  unfold high.asn1.oid.id_ea_rsa
  exact oid_const_spec _ _ _ _ (by decide) (by decide) (by simp)

/-- `2.16.840.1.101.3.4.3.17`, RFC 9881's ML-DSA-44. -/
def mlDsa44Oid : high.asn1.ObjectId :=
  mkOid [0x60#u8, 0x86#u8, 0x48#u8, 1#u8, 0x65#u8, 3#u8, 4#u8, 3#u8, 17#u8]

theorem id_ml_dsa_44_spec : high.asn1.oid.id_ml_dsa_44 ⦃ o => o = mlDsa44Oid ⦄ := by
  unfold high.asn1.oid.id_ml_dsa_44
  exact oid_const_spec _ _ _ _ (by decide) (by decide) (by simp)

/-- `2.16.840.1.101.3.4.3.18`, RFC 9881's ML-DSA-65. -/
def mlDsa65Oid : high.asn1.ObjectId :=
  mkOid [0x60#u8, 0x86#u8, 0x48#u8, 1#u8, 0x65#u8, 3#u8, 4#u8, 3#u8, 18#u8]

theorem id_ml_dsa_65_spec : high.asn1.oid.id_ml_dsa_65 ⦃ o => o = mlDsa65Oid ⦄ := by
  unfold high.asn1.oid.id_ml_dsa_65
  exact oid_const_spec _ _ _ _ (by decide) (by decide) (by simp)

/-- `2.16.840.1.101.3.4.3.19`, RFC 9881's ML-DSA-87. -/
def mlDsa87Oid : high.asn1.ObjectId :=
  mkOid [0x60#u8, 0x86#u8, 0x48#u8, 1#u8, 0x65#u8, 3#u8, 4#u8, 3#u8, 19#u8]

theorem id_ml_dsa_87_spec : high.asn1.oid.id_ml_dsa_87 ⦃ o => o = mlDsa87Oid ⦄ := by
  unfold high.asn1.oid.id_ml_dsa_87
  exact oid_const_spec _ _ _ _ (by decide) (by decide) (by simp)

/-! ## Comparing identifiers -/

theorem split_first_nil {T : Type} {s : Slice T} (h : s.val = []) :
    core.slice.Slice.split_first s = ok none := by
  unfold core.slice.Slice.split_first
  split <;> rename_i h' <;> simp_all

/-- `[u8; N] == [u8; N]`. -/
theorem array_eq_u8 {N : Usize} (a b : Std.Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b ⦃ r => r ↔ a.val = b.val ⦄ := by
  have he : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.to_slice b.to_slice := by
    unfold core.array.equality.PartialEqArray.eq core.slice.cmp.PartialEqSlice.eq
    simp [Slice.length, Array.length]
  rw [he]
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ a.to_slice b.to_slice
    (fun x y => by simp [liftFun2]))
  intro r hr
  rw [hr, Slice.eq_iff]
  simp

/-- The derived `ObjectId == ObjectId`: equal octets and lengths. -/
theorem oid_eq_spec (a b : high.asn1.ObjectId) :
    high.asn1.ObjectId.Insts.CoreCmpPartialEqObjectId.eq a b ⦃ r => r = decide (a = b) ⦄ := by
  unfold high.asn1.ObjectId.Insts.CoreCmpPartialEqObjectId.eq
  step with array_eq_u8 a.buf b.buf as ⟨r, hr⟩
  rcases a with ⟨ab, au⟩
  rcases b with ⟨bb, bu⟩
  cases r
  · have hne : ab ≠ bb := fun h => by simp [h] at hr
    simp [hne]
  · have heq : ab = bb := Std.Array.ext _ _ (hr.mp rfl)
    simp [heq]

/-- `ObjectId::is_one_of`: whether `o` is among `l`. -/
theorem is_one_of_spec (o : high.asn1.ObjectId) (l : List high.asn1.ObjectId) :
    ∀ s : Slice high.asn1.ObjectId, s.val = l →
      high.asn1.ObjectId.is_one_of o s ⦃ r => r = decide (o ∈ l) ⦄ := by
  induction l with
  | nil =>
    intro s hs
    rw [high.asn1.ObjectId.is_one_of]
    simp [split_first_nil hs]
  | cons x t ih =>
    intro s hs
    rw [high.asn1.ObjectId.is_one_of]
    obtain ⟨r, hr, hrv⟩ := split_first_cons hs
    simp only [hr, bind_ok]
    step with oid_eq_spec x o as ⟨b, hb⟩
    by_cases h : x = o
    · subst h; simp [hb]
    · simp only [hb, h, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_mono (ih r hrv)
      intro r' hr'
      simp [hr', Ne.symm h]

end rind.der
