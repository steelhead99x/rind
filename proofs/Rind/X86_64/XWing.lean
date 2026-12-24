module
public import Rind.X86_64.XWingModel
public import Rind.X86_64.X25519
public import Rind.X86_64.Ed25519
public import Rind.X86_64.MlKemCbd
public import Rind.XWing
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.xwing rind.x86_64.mlkem
open scoped Spec.Notations

/-!
# X-Wing's composition

draft-connolly-cfrg-xwing-kem's key generation, encapsulation, and
decapsulation (`Rind.XWing`) of `mid::xwing` and `high::kem`'s `impl
Algorithm for XWing`, as `Rind.X86_64.XWingModel` models them, over the
translated X25519, SHA-3, and random-source calls and ML-KEM-768's
operations, `M`.

ML-KEM-768 enters as contracts in FIPS 203's terms, theorem parameters
rather than axioms, that each target's ML-KEM proofs discharge: `DkHolds dk
ek D`, that its key holds the key pair `(ek, D)`; `EkHolds ek E`, that its
encapsulation key holds `E`; `CtHolds c C`, that its ciphertext holds `C`; and
the `*Holds` definitions below, what each operation returns. The contracts
that depend on their input, key generation's, parsing's, and encapsulation's,
are taken only at the inputs X-Wing passes. Key generation and parsing have
companion `*_div` theorems that propagate divergence when ML-KEM's `SampleNTT`
does not finish; encapsulation's contract (`EncapsHolds`) is a terminating
triple, which `Rind.X86_64.XWingApi` discharges from its key invariant.

The assembly targets need `CurveIfma` for fixed-base multiplication and
`CurveIfmaLadder` for peer shares. Portable uses dalek without a CPU probe.
SHA-3's sponge needs `RunsSha3`, and the entry guards and random source
need `Runs`. `admin/prove` generates the aarch64 and portable copies.
-/

namespace rind.x86_64

namespace XWing

open MlKemCoding (toVec)
open MlKemCbd (shake256_congr toVec_toList)

variable {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma} (M : mid.xwing.MlKem768)

/-! ## Bytes -/

theorem fillLength {n : Usize} {r} {out : Slice U8}
    (h : getrandom.fill (Std.Array.repeat n 0#u8).to_slice = ok (r, out)) : out.val.length = n.val := by
  simpa [Slice.length, Std.Array.val_to_slice] using getrandom.fill_length h

/-- An array's bytes as SymCrypt's byte string. -/
abbrev arr {n : Usize} (a : Std.Array U8 n) : 𝔹 n.val := toVec n.val a.val a.length_eq

theorem arr_toList {n : Usize} (a : Std.Array U8 n) : (arr a).toList = bv a.val :=
  toVec_toList _ _ _

theorem vec_eq {n : ℕ} (a b : 𝔹 n) (h : a.toList = b.toList) : a = b := Vector.toList_inj.mp h

theorem slice_toList {n : ℕ} (v : 𝔹 n) (off len : ℕ) (h : off + len ≤ n) :
    (slice v off len h).toList = (v.toList.drop off).take len := by
  apply List.ext_getElem
  · simp only [Vector.length_toList, List.length_take, List.length_drop]; omega
  · intro i h1 h2
    simp [slice, Vector.getElem_toList]

theorem append_toList {m n : ℕ} (a : 𝔹 m) (b : 𝔹 n) : (a ‖ b).toList = a.toList ++ b.toList :=
  Vector.toList_append

theorem bv_length (l : List U8) : (bv l).length = l.length := by simp [bv]

theorem bv_append (a b : List U8) : bv (a ++ b) = bv a ++ bv b := by simp [bv]

theorem bv_take (l : List U8) (n : ℕ) : bv (l.take n) = (bv l).take n := by simp [bv, List.map_take]

theorem bv_drop (l : List U8) (n : ℕ) : bv (l.drop n) = (bv l).drop n := by simp [bv, List.map_drop]

theorem numLE_toVec (n : ℕ) (l : List U8) (h : l.length = n) : numLE (toVec n l h) = leNat l := by
  simp only [numLE, toVec_toList, bv, leNat, List.map_map]
  rfl

theorem numLE_arr {n : Usize} (a : Std.Array U8 n) : numLE (arr a) = leNat a.val := numLE_toVec _ _ _

theorem bytesLE_toList (n x : ℕ) : (bytesLE n x).toList = bv (leBytesOf n x) := by
  simp only [bytesLE, Vector.toList_ofFn, leBytesOf, bv, List.map_map]
  rw [List.ofFn_eq_map, ← map_val_finRange, List.map_map]
  rfl

/-- 32 bytes are the little-endian bytes of the number they encode. -/
theorem bytesLE_leNat (l : List U8) (h : l.length = 32) : bytesLE 32 (leNat l) = toVec 32 l h := by
  apply vec_eq
  rw [bytesLE_toList, toVec_toList, ← h, leBytesOf_leNat]

/-- X25519's output, as RFC 7748's 32 bytes. -/
theorem x25519_bytes (X : ℕ → ℕ → ℕ) (s : Std.Array U8 32#usize) (k u : 𝔹 32)
    (hs : leNat s.val = X (numLE k) (numLE u)) : arr s = x25519 X k u := by
  rw [x25519, ← hs, bytesLE_leNat _ (by simp)]; rfl

/-- X25519's output of the base point, as RFC 7748's 32 bytes. -/
theorem x25519Base_bytes (Xb : ℕ → ℕ) (s : Std.Array U8 32#usize) (k : 𝔹 32)
    (hs : leNat s.val = Xb (numLE k)) : arr s = x25519Base Xb k := by
  rw [x25519Base, ← hs, bytesLE_leNat _ (by simp)]; rfl

/-! ## The combiner -/

theorem sha3_256_congr {n n' : ℕ} (B : 𝔹 n) (C : 𝔹 n') (h : B.toList = C.toList) :
    Spec.SHA3.sha3_256 B = Spec.SHA3.sha3_256 C := by
  have hn : n = n' := by rw [← B.length_toList, ← C.length_toList, h]
  subst hn
  rw [Vector.toList_inj.mp h]

theorem label_eq : bv mid.xwing.LABEL.val = label.toList := by
  simp [mid.xwing.LABEL, label, bv, Std.Array.make]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- `Runs` makes a public entry guard, on either target's form of it. -/
theorem runs_public (h : Runs) : ∃ e, low.entry.Entry.new_public = ok e := by
  first | exact h.2.1 | exact h.2

/-- `combiner` hashes exactly `ss_M ‖ ss_X ‖ ct_X ‖ pk_X ‖ XWingLabel` with
SHA3-256: the draft's `Combiner`. -/
@[step]
theorem combiner_spec (h : RunsSha3) (ss_m ss_x ct_x pk_x : Std.Array U8 32#usize) :
    mid.xwing.combiner ss_m ss_x ct_x pk_x ⦃ s =>
      arr (n := 32#usize) s = combiner (arr ss_m) (arr ss_x) (arr ct_x) (arr pk_x) ⦄ := by
  unfold mid.xwing.combiner
  have hR : 0 < (136#usize).val ∧ (136#usize).val ≤ 200 := by decide
  step with sha3ctx_new_spec 136#usize 32#usize (by decide) (by decide) as ⟨c0, h0⟩
  simp only [lift, bind_ok]
  step with sha3ctx_update_spec h hR c0 _ h0 as ⟨c1, h1⟩
  step with sha3ctx_update_spec h hR c1 _ h1 as ⟨c2, h2⟩
  step with sha3ctx_update_spec h hR c2 _ h2 as ⟨c3, h3⟩
  step with sha3ctx_update_spec h hR c3 _ h3 as ⟨c4, h4⟩
  step with sha3ctx_update_spec h hR c4 _ h4 as ⟨c5, h5⟩
  have hR' : 8 ≤ (136#usize).val ∧ (136#usize).val < 200 ∧ (136#usize).val % 8 = 0 := by decide
  step with sha3ctx_finish_spec h hR' c5 _ h5 as ⟨d, hd⟩
  apply vec_eq
  rw [arr_toList, hd, combiner,
    sha3_256_congr _ (toB (bv (ss_m.val ++ ss_x.val ++ ct_x.val ++ pk_x.val) ++ label.toList))
      (by simp only [append_toList, arr_toList, toB, bv_append, List.append_assoc,
        Vector.toList_mk])]
  erw [← sha3_256_eq]
  simp only [rind.spec.sha3_256, Std.Array.val_to_slice, List.nil_append, bv_append, label_eq,
    List.append_assoc]

/-! ## SHAKE256's expansion of the seed -/

/-- `expand` draws `expanded(sk)`, SHAKE256's 96 bytes of the seed. -/
theorem expand_spec (h : RunsSha3) (seed : Std.Array U8 32#usize) :
    mid.xwing.expand seed ⦃ e => arr e = expanded (arr seed) ⦄ := by
  unfold mid.xwing.expand
  have hR : 0 < (136#usize).val ∧ (136#usize).val ≤ 200 := by decide
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hsp⟩
  step with sponge_absorb_spec h hR sp [] hsp _ as ⟨sp1, hsp1⟩
  unfold mid.sha3.Sponge.finish
  step with padded_state_spec (by decide) sp1 _ hsp1 as ⟨a, ha⟩
  simp only [mid.sha3.SqueezingSponge.new, bind_ok]
  step with Std.Array.to_slice_mut_spec (Std.Array.repeat 96#usize 0#u8) as ⟨sl, back, hsl, hback⟩
  step with squeeze_spec h hR { s := a } sl as ⟨ss, out, hol, hout, _⟩
  have hsll : sl.length = 96 := by simp [Slice.length, hsl]
  have hl : out.val.length = (96#usize).val := by
    simp only [Slice.length] at hol hsll; rw [hol, hsll]; rfl
  apply vec_eq
  have hs := shake256_eq (bv seed.val) 96
  rw [arr_toList, hback, Std.Array.from_slice_val _ _ hl, hout, hsll, ha, expanded,
    shake256_congr (arr seed) (toB (bv seed.val)) (by simp [arr_toList, toB])]
  erw [← hs]
  simp only [Std.Array.val_to_slice, List.nil_append, shake256, sponge]
  rfl

/-! ## Copies -/

theorem copy_arr {n : Usize} (N : Usize) (src : Std.Array U8 n) (off : ℕ) (h : off + N.val ≤ n.val) :
    arr (mid.xwing.copy N src off h) = slice (arr src) off N.val h := by
  apply vec_eq
  rw [arr_toList, slice_toList, arr_toList]
  simp [mid.xwing.copy, bv_take, bv_drop]

theorem slice_slice {n : ℕ} (v : 𝔹 n) (a b c d : ℕ) (h1 : a + b ≤ n) (h2 : c + d ≤ b) :
    slice (slice v a b h1) c d h2 = slice v (a + c) d (by omega) := by
  apply vec_eq
  simp only [slice_toList, List.drop_take, List.drop_drop, List.take_take]
  congr 1
  · omega

/-! ## ML-KEM-768's contracts -/

/-- `keygen_internal` of `s = d ‖ z` holds FIPS 203's
`ML-KEM.KeyGen_internal(d, z)`. -/
def KeygenHolds (DkHolds : M.DecapKey → 𝔹 1184 → 𝔹 2400 → Prop) (s : Std.Array U8 64#usize) : Prop :=
  M.keygen_internal s ⦃ dk =>
    DkHolds dk (KeyGen_internal .ML_KEM_768 (slice (arr s) 0 32 (by simp)) (slice (arr s) 32 32 (by simp))).1
      (KeyGen_internal .ML_KEM_768 (slice (arr s) 0 32 (by simp)) (slice (arr s) 32 32 (by simp))).2 ⦄

/-- `encapsulation_key` of a key holding `(ek, D)` holds `ek`, and `as_bytes`
of a key holding `E` is `E`. -/
def PublicHolds (DkHolds : M.DecapKey → 𝔹 1184 → 𝔹 2400 → Prop) (EkHolds : M.EncapKey → 𝔹 1184 → Prop) :
    Prop :=
  (∀ dk E D, DkHolds dk E D → M.encapsulation_key dk ⦃ ek => EkHolds ek E ⦄) ∧
    ∀ ek E, EkHolds ek E → M.as_bytes ek ⦃ b => arr b = E ⦄

/-! ## Key generation -/

/-- `key` is `expandDecapsulationKey(sk)`: ML-KEM-768's key holds `(pk_M,
sk_M)`, X25519's scalar is `sk_X`, and it keeps `pk_X`. -/
def Expands (Xb : ℕ → ℕ) (DkHolds : M.DecapKey → 𝔹 1184 → 𝔹 2400 → Prop) (key : mid.xwing.DecapKey M)
    (sk : 𝔹 32) : Prop :=
  DkHolds key.mlkem (expandDecapsulationKey Xb sk).pkM (expandDecapsulationKey Xb sk).skM ∧
    wordsNat key.x.val = numLE (expandDecapsulationKey Xb sk).skX ∧
    arr key.pk_x = (expandDecapsulationKey Xb sk).pkX

/-- `from_seed` is the draft's `expandDecapsulationKey`, given ML-KEM-768's
key generation from the seed's first 64 expanded bytes. -/
theorem from_seed_spec (h : Runs) (h3 : RunsSha3) (hi : CurveIfma o)
    (DkHolds : M.DecapKey → 𝔹 1184 → 𝔹 2400 → Prop) (seed : Std.Array U8 32#usize)
    (hkg : ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (arr seed)) 0 64 → KeygenHolds M DkHolds s) :
    mid.xwing.DecapKey.from_seed M seed ⦃ key => Expands M (cpuX25519Base o) DkHolds key (arr seed) ⦄ := by
  have he := h.1
  obtain ⟨e, he⟩ := he
  unfold mid.xwing.DecapKey.from_seed
  rw [he, bind_ok]
  step with expand_spec h3 seed as ⟨ex, hex⟩
  have hs : arr (mid.xwing.copy 64#usize ex 0 (by decide)) = slice (expanded (arr seed)) 0 64 := by
    rw [copy_arr, hex]; rfl
  have hk := hkg _ hs
  unfold KeygenHolds at hk
  step with hk as ⟨dk, hdk⟩
  step with private_from_array_spec h _ as ⟨x, hx⟩
  step with public_key_spec h hi x as ⟨pk, hpk⟩
  step with as_bytes_spec h pk as ⟨pkx, hpkx⟩
  have hx' : arr (mid.xwing.copy 32#usize ex 64 (by decide)) = slice (expanded (arr seed)) 64 32 := by
    rw [copy_arr, hex]; rfl
  simp only [Expands, expandDecapsulationKey]
  generalize expanded (arr seed) = E at hs hx' ⊢
  rw [hs] at hdk
  have h0 : slice (slice E 0 64) 0 32 = slice E 0 32 := by
    apply vec_eq; simp [slice_toList, List.take_take]
  have h1 : slice (slice E 0 64) 32 32 = slice E 32 32 := by
    apply vec_eq; simp [slice_toList, List.drop_take, List.take_take]
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, h1] at hdk
    exact hdk
  · rw [hx, ← hx', numLE_arr]
  · apply x25519Base_bytes
    rw [hpkx, hpk, hx, ← hx', numLE_arr]

/-- `from_seed` diverges without failing when ML-KEM-768's key generation on
the seed's first 64 expanded bytes does. -/
theorem from_seed_div (h : Runs) (h3 : RunsSha3) (seed : Std.Array U8 32#usize)
    (hdiv : ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (arr seed)) 0 64 →
      M.keygen_internal s ⦃ _ => False ⦄div) :
    mid.xwing.DecapKey.from_seed M seed ⦃ _ => False ⦄div := by
  obtain ⟨e, he⟩ := h.1
  unfold mid.xwing.DecapKey.from_seed
  rw [he, bind_ok]
  step with expand_spec h3 seed as ⟨ex, hex⟩
  have hs : arr (mid.xwing.copy 64#usize ex 0 (by decide)) = slice (expanded (arr seed)) 0 64 := by
    rw [copy_arr, hex]; rfl
  exact WP.dspec_bind (hdiv _ hs) (fun _ h => h.elim)

/-- A generated key's seed is the 32 bytes the random source drew, and the
key is its `expandDecapsulationKey`; a failed draw is refused. The draw itself
is outside the functional spec. -/
theorem generate_spec (h : Runs) (h3 : RunsSha3) (hi : CurveIfma o)
    (DkHolds : M.DecapKey → 𝔹 1184 → 𝔹 2400 → Prop)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (hkg : ∀ u, r = .Ok u → ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (toVec 32 out.val (fillLength hfill))) 0 64 →
      KeygenHolds M DkHolds s) :
    mid.xwing.DecapKey.generate M ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ key seed, res = .Ok (key, seed) ∧ seed.val = out.val ∧
          Expands M (cpuX25519Base o) DkHolds key (arr seed)
      | .Err _ => res = .Err .RngFailed ⦄ := by
  have hout : out.length = 32 := getrandom.fill_length hfill
  obtain ⟨e, he⟩ := h.1
  unfold mid.xwing.DecapKey.generate
  rw [he, bind_ok]
  step with Std.Array.to_slice_mut_spec (Std.Array.repeat 32#usize 0#u8) as ⟨sl, back, hsl, hback⟩
  have hs : sl = (Std.Array.repeat 32#usize 0#u8).to_slice := by
    rw [Slice.eq_iff, hsl, Std.Array.val_to_slice]
  unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  rw [hs, hfill, bind_ok]
  subst hback
  rcases r with u | err
  · simp only [core.result.Result.map_err]
    have hval : (Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) out).val = out.val :=
      Std.Array.from_slice_val _ _ hout
    have harr : arr (Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) out) = toVec 32 out.val hout := by
      apply vec_eq; rw [arr_toList, hval]; simp [toVec]
    step with from_seed_spec M h h3 hi DkHolds _ (by rw [harr]; exact hkg u rfl) as ⟨key, hkey⟩
    exact ⟨key, _, rfl, hval, hkey⟩
  · simp [core.result.Result.map_err,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]

/-- `generate` diverges without failing when the random draw succeeds and
ML-KEM-768's key generation on the drawn seed's first 64 expanded bytes does. -/
theorem generate_div (h : Runs) (h3 : RunsSha3)
    (u : Unit) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (.Ok u, out))
    (hdiv : ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (toVec 32 out.val hout)) 0 64 →
      M.keygen_internal s ⦃ _ => False ⦄div) :
    mid.xwing.DecapKey.generate M ⦃ _ => False ⦄div := by
  obtain ⟨e, he⟩ := h.1
  unfold mid.xwing.DecapKey.generate
  rw [he, bind_ok]
  step with Std.Array.to_slice_mut_spec (Std.Array.repeat 32#usize 0#u8) as ⟨sl, back, hsl, hback⟩
  have hs : sl = (Std.Array.repeat 32#usize 0#u8).to_slice := by
    rw [Slice.eq_iff, hsl, Std.Array.val_to_slice]
  unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  rw [hs, hfill, bind_ok]
  subst hback
  cases u
  simp only [core.result.Result.map_err]
  have hval : (Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) out).val = out.val :=
    Std.Array.from_slice_val _ _ hout
  have harr : arr (Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) out) = toVec 32 out.val hout := by
    apply vec_eq; rw [arr_toList, hval]; simp [toVec]
  step with from_seed_div M h h3 _ (by rw [harr]; exact hdiv) as ⟨_, h⟩

/-! ## The encapsulation key -/

theorem slice_append_left {m n : ℕ} (a : 𝔹 m) (b : 𝔹 n) : slice (a ‖ b) 0 m (by omega) = a := by
  apply vec_eq
  rw [slice_toList, append_toList]
  simp

theorem slice_append_right {m n : ℕ} (a : 𝔹 m) (b : 𝔹 n) : slice (a ‖ b) m n (by omega) = b := by
  apply vec_eq
  rw [slice_toList, append_toList]
  simp

/-- `ek` is the encapsulation key `pk`: it holds `pk`, its `pk_X`, and
ML-KEM-768's key holding `pk_M`. -/
def EncapsAs (EkHolds : M.EncapKey → 𝔹 1184 → Prop) (ek : mid.xwing.EncapKey M) (pk : 𝔹 1216) : Prop :=
  arr ek.bytes = pk ∧ arr ek.pk_x = slice pk 1184 32 ∧ EkHolds ek.mlkem (slice pk 0 1184)

/-- `encapsulation_key` of `expandDecapsulationKey(sk)` is the encapsulation
key `GenerateKeyPairDerand(sk)` returns, `pk_M ‖ pk_X`. -/
theorem encapsulation_key_spec (h : Runs) (Xb : ℕ → ℕ) (DkHolds : M.DecapKey → 𝔹 1184 → 𝔹 2400 → Prop)
    (EkHolds : M.EncapKey → 𝔹 1184 → Prop) (hp : PublicHolds M DkHolds EkHolds) (key : mid.xwing.DecapKey M)
    (sk : 𝔹 32) (hk : Expands M Xb DkHolds key sk) :
    mid.xwing.DecapKey.encapsulation_key M key ⦃ ek => EncapsAs M EkHolds ek (publicKey Xb sk) ⦄ := by
  obtain ⟨e, he⟩ := runs_public h
  unfold mid.xwing.DecapKey.encapsulation_key
  rw [he, bind_ok]
  obtain ⟨hdk, -, hpk⟩ := hk
  step with hp.1 _ _ _ hdk as ⟨ek, hek⟩
  step with hp.2 _ _ hek as ⟨b, hb⟩
  simp only [EncapsAs, publicKey]
  generalize expandDecapsulationKey Xb sk = E at hb hpk hek ⊢
  have hbytes : arr (Std.Array.make 1216#usize (b.val ++ key.pk_x.val)) = E.pkM ‖ E.pkX := by
    apply vec_eq
    rw [arr_toList, Std.Array.make_val, bv_append, append_toList, ← hb, ← hpk, arr_toList, arr_toList]
  refine ⟨hbytes, ?_, ?_⟩
  · rw [hpk, slice_append_right]
  · rw [slice_append_left]
    exact hek

/-! ## Parsing -/

/-- ML-KEM-768's `from_bytes` of `b` accepts it exactly when FIPS 203's
encapsulation key check does, and its key then holds `b`. -/
def FromBytesHolds (EkHolds : M.EncapKey → 𝔹 1184 → Prop) (b : Std.Array U8 1184#usize) : Prop :=
  M.from_bytes b ⦃ r =>
    match r with
    | .Ok ek => Encaps.KeyCheck .ML_KEM_768 (arr b) = true ∧ EkHolds ek (arr b)
    | .Err _ => Encaps.KeyCheck .ML_KEM_768 (arr b) = false ⦄

/-- `EncapKey::from_bytes` refuses all but 1,216 bytes, and of those accepts
exactly the ones whose first 1,184 pass ML-KEM-768's encapsulation key check,
whatever their last 32, X25519's. -/
theorem from_bytes_spec (h : Runs) (EkHolds : M.EncapKey → 𝔹 1184 → Prop) (input : Slice U8)
    (hfb : ∀ (_ : input.length = 1216) (b : Std.Array U8 1184#usize),
      b.val = input.val.take 1184 → FromBytesHolds M EkHolds b) :
    mid.xwing.EncapKey.from_bytes M input ⦃ r =>
      if hl : input.length = 1216 then
        match r with
        | .Ok ek => Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = true ∧
            EncapsAs M EkHolds ek (toVec 1216 input.val hl)
        | .Err _ => Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = false
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  obtain ⟨e, he⟩ := runs_public h
  unfold mid.xwing.EncapKey.from_bytes
  rw [he, bind_ok]
  by_cases hl : input.length = 1216
  · simp only [hl, ↓reduceDIte]
    have hb : arr (Std.Array.make 1216#usize input.val hl) = toVec 1216 input.val hl := by
      apply vec_eq; simp [toVec]
    have hm : arr (mid.xwing.copy 1184#usize (Std.Array.make 1216#usize input.val hl) 0 (by decide)) =
        slice (toVec 1216 input.val hl) 0 1184 := by
      rw [copy_arr, hb]; rfl
    have hf := hfb hl (mid.xwing.copy 1184#usize (Std.Array.make 1216#usize input.val hl) 0 (by decide))
      (by simp [mid.xwing.copy])
    unfold FromBytesHolds at hf
    rw [hm] at hf
    step with hf as ⟨r, hr⟩
    rcases r with ek | err
    · simp only [WP.spec_ok]
      refine ⟨hr.1, hb, ?_, hr.2⟩
      rw [copy_arr, hb]; rfl
    · simpa using hr
  · simp [hl]

/-- `EncapKey::from_bytes` diverges without failing on a 1,216-byte input when
ML-KEM-768's `from_bytes` on its first 1,184 bytes does. -/
theorem from_bytes_div (h : Runs) (input : Slice U8) (hl : input.length = 1216)
    (hdiv : ∀ b : Std.Array U8 1184#usize, b.val = input.val.take 1184 →
      M.from_bytes b ⦃ _ => False ⦄div) :
    mid.xwing.EncapKey.from_bytes M input ⦃ _ => False ⦄div := by
  obtain ⟨e, he⟩ := runs_public h
  unfold mid.xwing.EncapKey.from_bytes
  rw [he, bind_ok]
  simp only [hl, ↓reduceDIte]
  exact WP.dspec_bind
    (hdiv (mid.xwing.copy 1184#usize (Std.Array.make 1216#usize input.val hl) 0 (by decide))
      (by simp [mid.xwing.copy]))
    (fun _ h => h.elim)

/-- `Ciphertext::from_slice` refuses all but 1,120 bytes, and keeps those. -/
theorem ciphertext_from_slice_spec (s : Slice U8) :
    mid.xwing.Ciphertext.from_slice s ⦃ r =>
      if s.length = 1120 then ∃ c, r = some c ∧ c.bytes.val = s.val else r = none ⦄ := by
  unfold mid.xwing.Ciphertext.from_slice
  step with core.array.TryFromArrayCopySlice.try_from.step 1120#usize core.marker.CopyU8 s as ⟨r, hr⟩
  rcases r with a | e
  · obtain ⟨ha, hal⟩ := hr
    have hs : s.length = 1120 := by simp [Slice.length, ← ha, hal]
    simp [core.result.Result.ok, core.option.Option.map, hs,
      mid.xwing.Ciphertext.from_slice.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU81120Ciphertext.call_once, ha]
  · simp [core.result.Result.ok, core.option.Option.map, hr]

/-! ## Encapsulation -/

/-- ML-KEM-768's `encaps_internal` from a key holding `E`, of the message `m`,
is FIPS 203's `ML-KEM.Encaps_internal(E, m)`: its shared secret, and the
ciphertext's bytes as `as_ref` returns them. -/
def EncapsHolds (EkHolds : M.EncapKey → 𝔹 1184 → Prop) (E : 𝔹 1184) (m : mid.mlkem.Message) : Prop :=
  ∀ ek, EkHolds ek E → M.encaps_internal ek m ⦃ r =>
    arr (n := 32#usize) r.1 = (Encaps_internal .ML_KEM_768 E (arr (n := 32#usize) m)).1 ∧
      M.ciphertext_as_ref r.2 ⦃ s =>
        bv s.val = (Encaps_internal .ML_KEM_768 E (arr (n := 32#usize) m)).2.toList ⦄ ⦄

/-- `encaps_internal` is the draft's `EncapsulateDerand` of the key's bytes
and `eseed`, past the encapsulation key check its parsing ran, given
ML-KEM-768's encapsulation of `eseed`'s first 32 bytes. The combiner takes
`ct_X` and `pk_X` as transmitted. -/
theorem encaps_internal_spec (h : Runs) (h3 : RunsSha3) (hb : CurveIfma o) (hi : CurveIfmaLadder o)
    (EkHolds : M.EncapKey → 𝔹 1184 → Prop) (ek : mid.xwing.EncapKey M) (pk : 𝔹 1216)
    (hek : EncapsAs M EkHolds ek pk) (eseed : Std.Array U8 64#usize)
    (hen : ∀ m : mid.mlkem.Message, arr (n := 32#usize) m = slice (arr eseed) 0 32 →
      EncapsHolds M EkHolds (slice pk 0 1184) m) :
    mid.xwing.EncapKey.encaps_internal M ek eseed ⦃ r =>
      (arr (n := 32#usize) r.1, arr r.2.bytes) = encapsulateChecked (cpuX25519 o) (cpuX25519Base o) pk (arr eseed) ⦄ := by
  obtain ⟨-, hpkx, hekm⟩ := hek
  unfold mid.xwing.EncapKey.encaps_internal
  step with private_from_array_spec h _ as ⟨x, hx⟩
  step with public_key_spec h hb x as ⟨cpk, hcpk⟩
  step with as_bytes_spec h cpk as ⟨ctx, hctx⟩
  step with public_from_array_spec h _ as ⟨peer, hpeer⟩
  step with diffie_hellman_unchecked_spec h hi x peer as ⟨ssx, hssx⟩
  have hm : arr (n := 32#usize) (mid.xwing.copy 32#usize eseed 0 (by decide)) = slice (arr eseed) 0 32 := by
    rw [copy_arr]; rfl
  have hek' : arr (mid.xwing.copy 32#usize eseed 32 (by decide)) = slice (arr eseed) 32 32 (by simp) := by
    rw [copy_arr]; rfl
  step with hen _ hm ek.mlkem hekm as ⟨ssm, ctm, hr1, hr2⟩
  step with hr2 as ⟨s, hs⟩
  have hl : s.length = 1088 := by
    have := congrArg List.length hs
    rw [bv_length, Vector.length_toList] at this
    exact this
  simp only [hl, ↓reduceDIte]
  step with combiner_spec h3 ssm ssx ctx ek.pk_x as ⟨ss, hss⟩
  rw [hm] at hr1 hs
  simp only [encapsulateChecked]
  have hctx' : arr ctx = x25519Base (cpuX25519Base o) (slice (arr eseed) 32 32 (by simp)) := by
    apply x25519Base_bytes
    rw [hctx, hcpk, hx, ← numLE_arr, hek']
  have hssx' : arr ssx = x25519 (cpuX25519 o) (slice (arr eseed) 32 32 (by simp)) (slice pk 1184 32) := by
    apply x25519_bytes
    rw [hssx, hx, hpeer, ← numLE_arr, ← numLE_arr, hek', hpkx]
  refine Prod.ext ?_ ?_
  · simp only
    rw [hss, hr1, hssx', hctx', hpkx]
  · apply vec_eq
    simp only [arr_toList, Std.Array.make_val, bv_append, hs, append_toList, ← hctx']

/-- The draft's `EncapsulateDerand` of a key that passed the encapsulation key
check is `encapsulateChecked`. -/
theorem encapsulateDerand_of_check (X : ℕ → ℕ → ℕ) (Xb : ℕ → ℕ) (pk : 𝔹 1216) (eseed : 𝔹 64)
    (hc : Encaps.KeyCheck .ML_KEM_768 (slice pk 0 1184) = true) :
    encapsulateDerand X Xb pk eseed = some (encapsulateChecked X Xb pk eseed) := by
  simp [encapsulateDerand, hc]

/-- `encaps` encapsulates the 64 bytes the random source drew as `eseed`; a
failed draw is refused. The draw itself is outside the functional spec. -/
theorem encaps_spec (h : Runs) (h3 : RunsSha3) (hb : CurveIfma o) (hi : CurveIfmaLadder o)
    (EkHolds : M.EncapKey → 𝔹 1184 → Prop) (ek : mid.xwing.EncapKey M) (pk : 𝔹 1216)
    (hek : EncapsAs M EkHolds ek pk)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (r, out))
    (hen : ∀ m : mid.mlkem.Message, arr (n := 32#usize) m = slice (toVec 64 out.val (fillLength hfill)) 0 32 →
      EncapsHolds M EkHolds (slice pk 0 1184) m) :
    mid.xwing.EncapKey.encaps M ek ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ ss ct, res = .Ok (ss, ct) ∧
          (arr (n := 32#usize) ss, arr ct.bytes) = encapsulateChecked (cpuX25519 o) (cpuX25519Base o) pk (toVec 64 out.val (fillLength hfill))
      | .Err _ => res = .Err .RngFailed ⦄ := by
  have hout : out.length = 64 := getrandom.fill_length hfill
  obtain ⟨e, he⟩ := h.1
  unfold mid.xwing.EncapKey.encaps
  rw [he, bind_ok]
  step with Std.Array.to_slice_mut_spec (Std.Array.repeat 64#usize 0#u8) as ⟨sl, back, hsl, hback⟩
  have hs : sl = (Std.Array.repeat 64#usize 0#u8).to_slice := by
    rw [Slice.eq_iff, hsl, Std.Array.val_to_slice]
  unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  rw [hs, hfill, bind_ok]
  subst hback
  rcases r with _ | err
  · simp only [core.result.Result.map_err]
    have hval : (Std.Array.from_slice (Std.Array.repeat 64#usize 0#u8) out).val = out.val :=
      Std.Array.from_slice_val _ _ hout
    have harr : arr (Std.Array.from_slice (Std.Array.repeat 64#usize 0#u8) out) = toVec 64 out.val hout := by
      apply vec_eq; rw [arr_toList, hval]; simp [toVec]
    step with encaps_internal_spec M h h3 hb hi EkHolds ek pk hek _ (by rw [harr]; exact hen) as ⟨p, hp⟩
    obtain ⟨ss, ct⟩ := p
    rw [harr] at hp
    exact ⟨ss, ct, rfl, hp⟩
  · simp [core.result.Result.map_err,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]

/-! ## Decapsulation -/

/-- ML-KEM-768's `Ciphertext::from_slice` of 1,088 bytes is a ciphertext
holding them. -/
def CiphertextHolds (CtHolds : M.Ciphertext → 𝔹 1088 → Prop) : Prop :=
  ∀ (s : Slice U8) (hs : s.length = 1088), M.ciphertext_from_slice s ⦃ o =>
    ∃ c, o = some c ∧ CtHolds c (toVec 1088 s.val hs) ⦄

/-- ML-KEM-768's `decaps` of a key holding `(ek, D)` and a ciphertext holding
`C` is FIPS 203's `ML-KEM.Decaps_internal(D, C)`, implicit rejection
included. -/
def DecapsHolds (DkHolds : M.DecapKey → 𝔹 1184 → 𝔹 2400 → Prop) (CtHolds : M.Ciphertext → 𝔹 1088 → Prop) :
    Prop :=
  ∀ dk E D c C, DkHolds dk E D → CtHolds c C → M.decaps dk c ⦃ k =>
    arr (n := 32#usize) k = Decaps_internal .ML_KEM_768 D C ⦄

/-- `decaps` of every ciphertext is the draft's `Decapsulate` with the seed
`sk` the key expands, an implicitly rejected ML-KEM half and an X25519 share
of small order included. The combiner takes `ct_X` as transmitted. -/
theorem decaps_spec (h : Runs) (h3 : RunsSha3) (hi : CurveIfmaLadder o)
    (DkHolds : M.DecapKey → 𝔹 1184 → 𝔹 2400 → Prop) (CtHolds : M.Ciphertext → 𝔹 1088 → Prop)
    (hc : CiphertextHolds M CtHolds) (hd : DecapsHolds M DkHolds CtHolds) (key : mid.xwing.DecapKey M)
    (sk : 𝔹 32) (hk : Expands M (cpuX25519Base o) DkHolds key sk) (c : mid.xwing.Ciphertext) :
    mid.xwing.DecapKey.decaps M key c ⦃ ss =>
      arr (n := 32#usize) ss = decapsulate (cpuX25519 o) (cpuX25519Base o) (arr c.bytes) sk ⦄ := by
  obtain ⟨e, he⟩ := h.1
  obtain ⟨hdk, hx, hpk⟩ := hk
  unfold mid.xwing.DecapKey.decaps mid.xwing.Ciphertext.mlkem
  rw [he, bind_ok]
  have hcm : (Std.Array.to_slice (mid.xwing.copy 1088#usize c.bytes 0 (by decide))).length = 1088 := by
    simp [Slice.length, Std.Array.val_to_slice]
  step with hc _ hcm as ⟨oc, ct, hoc, hct⟩
  simp only [hoc, bind_ok]
  step with hd _ _ _ _ _ hdk hct as ⟨ssm, hssm⟩
  step with public_from_array_spec h _ as ⟨peer, hpeer⟩
  step with diffie_hellman_unchecked_spec h hi key.x peer as ⟨ssx, hssx⟩
  step with combiner_spec h3 ssm ssx _ key.pk_x as ⟨ss, hss⟩
  have hctm : toVec 1088 (Std.Array.to_slice (mid.xwing.copy 1088#usize c.bytes 0 (by decide))).val hcm =
      slice (arr c.bytes) 0 1088 := by
    apply vec_eq
    rw [slice_toList, arr_toList]
    simp [toVec, mid.xwing.copy, Std.Array.val_to_slice, bv_take]
  have hctx : arr (mid.xwing.copy 32#usize c.bytes 1088 (by decide)) = slice (arr c.bytes) 1088 32 := by
    rw [copy_arr]; rfl
  rw [hctm] at hssm
  simp only [decapsulate]
  generalize expandDecapsulationKey (cpuX25519Base o) sk = E at hssm hx hpk ⊢
  have hssx' : arr ssx = x25519 (cpuX25519 o) E.skX (slice (arr c.bytes) 1088 32) := by
    apply x25519_bytes
    rw [hssx, hx, hpeer, ← numLE_arr, hctx]
  rw [hss, hssm, hctx, hpk, hssx']

/-! ## `impl Algorithm for XWing`

What `high::kem`'s generic keys call for X-Wing, in the draft's terms. -/

/-- `XWing::generate`: a fresh seed, which the key keeps, and its
`expandDecapsulationKey`. -/
theorem xwing_generate (h : Runs) (h3 : RunsSha3) (hi : CurveIfma o)
    (DkHolds : M.DecapKey → 𝔹 1184 → 𝔹 2400 → Prop)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (hkg : ∀ u, r = .Ok u → ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (toVec 32 out.val (fillLength hfill))) 0 64 →
      KeygenHolds M DkHolds s) :
    high.kem.XWing.generate M ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ key seed, res = .Ok (key, seed) ∧ seed.val = out.val ∧
          Expands M (cpuX25519Base o) DkHolds key (arr seed)
      | .Err _ => res = .Err .RngFailed ⦄ :=
  generate_spec M h h3 hi DkHolds r out hfill hkg

theorem xwing_generate_div (h : Runs) (h3 : RunsSha3)
    (u : Unit) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (.Ok u, out))
    (hdiv : ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (toVec 32 out.val hout)) 0 64 →
      M.keygen_internal s ⦃ _ => False ⦄div) :
    high.kem.XWing.generate M ⦃ _ => False ⦄div :=
  generate_div M h h3 u out hout hfill hdiv

/-- `XWing::from_seed`: the draft's `expandDecapsulationKey`. -/
theorem xwing_from_seed (h : Runs) (h3 : RunsSha3) (hi : CurveIfma o)
    (DkHolds : M.DecapKey → 𝔹 1184 → 𝔹 2400 → Prop) (seed : Std.Array U8 32#usize)
    (hkg : ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (arr seed)) 0 64 → KeygenHolds M DkHolds s) :
    high.kem.XWing.from_seed M seed ⦃ key => Expands M (cpuX25519Base o) DkHolds key (arr seed) ⦄ :=
  from_seed_spec M h h3 hi DkHolds seed hkg

theorem xwing_from_seed_div (h : Runs) (h3 : RunsSha3) (seed : Std.Array U8 32#usize)
    (hdiv : ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (arr seed)) 0 64 →
      M.keygen_internal s ⦃ _ => False ⦄div) :
    high.kem.XWing.from_seed M seed ⦃ _ => False ⦄div :=
  from_seed_div M h h3 seed hdiv

/-- `XWing::public_key`: `GenerateKeyPairDerand`'s encapsulation key. -/
theorem xwing_public_key (h : Runs) (Xb : ℕ → ℕ) (DkHolds : M.DecapKey → 𝔹 1184 → 𝔹 2400 → Prop)
    (EkHolds : M.EncapKey → 𝔹 1184 → Prop) (hp : PublicHolds M DkHolds EkHolds) (key : mid.xwing.DecapKey M)
    (sk : 𝔹 32) (hk : Expands M Xb DkHolds key sk) :
    high.kem.XWing.public_key M key ⦃ ek => EncapsAs M EkHolds ek (publicKey Xb sk) ⦄ :=
  encapsulation_key_spec M h Xb DkHolds EkHolds hp key sk hk

/-- `XWing::encapsulation_key_bytes`: the 1,216 bytes the key holds. -/
theorem xwing_encapsulation_key_bytes (EkHolds : M.EncapKey → 𝔹 1184 → Prop) (ek : mid.xwing.EncapKey M)
    (pk : 𝔹 1216) (hek : EncapsAs M EkHolds ek pk) :
    high.kem.XWing.encapsulation_key_bytes M ek ⦃ b => bv b.val = pk.toList ⦄ := by
  simp only [high.kem.XWing.encapsulation_key_bytes, mid.xwing.EncapKey.as_bytes, bind_ok, WP.spec_ok,
    Std.Array.val_to_slice]
  rw [← hek.1, arr_toList]

/-- `XWing::parse_encapsulation_key`: 1,216 bytes whose ML-KEM-768 half
passes FIPS 203's encapsulation key check, any X25519 half. -/
theorem xwing_parse_encapsulation_key (h : Runs) (EkHolds : M.EncapKey → 𝔹 1184 → Prop) (input : Slice U8)
    (hfb : ∀ (_ : input.length = 1216) (b : Std.Array U8 1184#usize),
      b.val = input.val.take 1184 → FromBytesHolds M EkHolds b) :
    high.kem.XWing.parse_encapsulation_key M input ⦃ r =>
      if hl : input.length = 1216 then
        match r with
        | .Ok ek => Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = true ∧
            EncapsAs M EkHolds ek (toVec 1216 input.val hl)
        | .Err _ => Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = false
      else r = .Err (.KeyRejected .WrongLength) ⦄ :=
  from_bytes_spec M h EkHolds input hfb

theorem xwing_parse_encapsulation_key_div (h : Runs) (input : Slice U8) (hl : input.length = 1216)
    (hdiv : ∀ b : Std.Array U8 1184#usize, b.val = input.val.take 1184 →
      M.from_bytes b ⦃ _ => False ⦄div) :
    high.kem.XWing.parse_encapsulation_key M input ⦃ _ => False ⦄div :=
  from_bytes_div M h input hl hdiv

/-- `XWing::encapsulate`: the draft's `Encapsulate`, `EncapsulateDerand` of
the key and the 64 bytes the random source drew; a failed draw is refused. -/
theorem xwing_encapsulate (h : Runs) (h3 : RunsSha3) (hb : CurveIfma o) (hi : CurveIfmaLadder o)
    (EkHolds : M.EncapKey → 𝔹 1184 → Prop) (ek : mid.xwing.EncapKey M) (pk : 𝔹 1216)
    (hek : EncapsAs M EkHolds ek pk)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (r, out))
    (hen : ∀ m : mid.mlkem.Message, arr (n := 32#usize) m = slice (toVec 64 out.val (fillLength hfill)) 0 32 →
      EncapsHolds M EkHolds (slice pk 0 1184) m) :
    high.kem.XWing.encapsulate M ek ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ ss ct, res = .Ok (ss, ct) ∧
          (arr (n := 32#usize) ss, arr ct.bytes) = encapsulateChecked (cpuX25519 o) (cpuX25519Base o) pk (toVec 64 out.val (fillLength hfill))
      | .Err _ => res = .Err .RngFailed ⦄ :=
  encaps_spec M h h3 hb hi EkHolds ek pk hek r out hfill hen

/-- `XWing::parse_ciphertext`: any 1,120 bytes, and nothing else. -/
theorem xwing_parse_ciphertext (s : Slice U8) :
    high.kem.XWing.parse_ciphertext s ⦃ r =>
      if s.length = 1120 then ∃ c, r = some c ∧ c.bytes.val = s.val else r = none ⦄ :=
  ciphertext_from_slice_spec s

/-- `XWing::decapsulate`: the draft's `Decapsulate` of every ciphertext under
the seed the key expands. -/
theorem xwing_decapsulate (h : Runs) (h3 : RunsSha3) (hi : CurveIfmaLadder o)
    (DkHolds : M.DecapKey → 𝔹 1184 → 𝔹 2400 → Prop) (CtHolds : M.Ciphertext → 𝔹 1088 → Prop)
    (hc : CiphertextHolds M CtHolds) (hd : DecapsHolds M DkHolds CtHolds) (key : mid.xwing.DecapKey M)
    (sk : 𝔹 32) (hk : Expands M (cpuX25519Base o) DkHolds key sk) (c : mid.xwing.Ciphertext) :
    high.kem.XWing.decapsulate M key c ⦃ ss =>
      arr (n := 32#usize) ss = decapsulate (cpuX25519 o) (cpuX25519Base o) (arr c.bytes) sk ⦄ :=
  decaps_spec M h h3 hi DkHolds CtHolds hc hd key sk hk c

/-! ## The generic KEM wrappers with X-Wing

These proofs use the same component contracts and include the cached public
key that the generic constructor builds. -/

variable (DkHolds : M.DecapKey → 𝔹 1184 → 𝔹 2400 → Prop)
  (EkHolds : M.EncapKey → 𝔹 1184 → Prop)

/-- The wrapper holds the expanded key, its cached public key, and its seed.
Seed presence is independent of the seed's bytes. -/
structure KeyAs (Xb : ℕ → ℕ) (key : high.kem.Impl.DecapsulationKey (high.kem.xwing M))
    (seed : Std.Array U8 32#usize) : Prop where
  expanded : Expands M Xb DkHolds key.key (arr seed)
  cached : EncapsAs M EkHolds key.public.key (publicKey Xb (arr seed))
  seed_held : key.seed.held = 1#u64
  seed_bytes : key.seed.bytes = seed

theorem from_parts_spec (h : Runs) (Xb : ℕ → ℕ) (hp : PublicHolds M DkHolds EkHolds)
    (key : mid.xwing.DecapKey M) (seed : Std.Array U8 32#usize) (hk : Expands M Xb DkHolds key (arr seed)) :
    high.kem.DecapsulationKey.from_parts (high.kem.xwing M).inst key (some seed) ⦃ k =>
      KeyAs M DkHolds EkHolds Xb k seed ⦄ := by
  unfold high.kem.DecapsulationKey.from_parts
  simp only [high.kem.xwing, bind_ok]
  step with xwing_public_key M h Xb DkHolds EkHolds hp key _ hk as ⟨pk, hpk⟩
  simp only [core.convert.FromU64Bool, core.convert.num.FromU64Bool.from, core.option.Option.unwrap_or_else, bind_ok]
  exact (WP.spec_ok _).2 ⟨hk, hpk, rfl, rfl⟩

/-- `DecapsulationKey::generate` expands the drawn seed and builds the cached
public key, or returns the random source's failure. -/
theorem generate_api (h : Runs) (h3 : RunsSha3) (hi : CurveIfma o)
    (hp : PublicHolds M DkHolds EkHolds)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (hkg : ∀ u, r = .Ok u → ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (toVec 32 out.val hout)) 0 64 →
      KeygenHolds M DkHolds s) :
    high.kem.DecapsulationKey.generate (high.kem.xwing M).inst ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ key seed, res = .Ok key ∧ seed.val = out.val ∧
          KeyAs M DkHolds EkHolds (cpuX25519Base o) key seed
      | .Err _ => res = .Err .RngFailed ⦄ := by
  unfold high.kem.DecapsulationKey.generate
  step with xwing_generate M h h3 hi DkHolds r out hfill hkg as ⟨res, hres⟩
  rcases r with _ | err
  · obtain ⟨key, seed, rfl, hbytes, hkey⟩ := hres
    run_try
    refine WP.spec_bind (from_parts_spec M DkHolds EkHolds h _ hp key seed hkey) fun k hk => ?_
    exact (WP.spec_ok _).2 ⟨k, seed, rfl, hbytes, hk⟩
  · subst hres
    run_try
    exact (WP.spec_ok _).2 rfl

theorem generate_api_div (h : Runs) (h3 : RunsSha3)
    (u : Unit) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (.Ok u, out))
    (hdiv : ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (toVec 32 out.val hout)) 0 64 →
      M.keygen_internal s ⦃ _ => False ⦄div) :
    high.kem.DecapsulationKey.generate (high.kem.xwing M).inst ⦃ _ => False ⦄div := by
  unfold high.kem.DecapsulationKey.generate
  exact WP.dspec_bind (xwing_generate_div M h h3 u out hout hfill hdiv) (fun _ h => h.elim)

/-- `DecapsulationKey::from_seed` accepts every 32-byte seed and holds its
expansion and cached public key. -/
theorem from_seed_api (h : Runs) (h3 : RunsSha3) (hi : CurveIfma o)
    (hp : PublicHolds M DkHolds EkHolds) (input : Slice U8)
    (hkg : ∀ (seed : Std.Array U8 32#usize), seed.val = input.val →
      ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (arr seed)) 0 64 → KeygenHolds M DkHolds s) :
    high.kem.DecapsulationKey.from_seed (high.kem.xwing M).inst input ⦃ res =>
      if input.length = 32 then ∃ key seed, res = .Ok key ∧ seed.val = input.val ∧
        KeyAs M DkHolds EkHolds (cpuX25519Base o) key seed
      else res = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.kem.DecapsulationKey.from_seed
  by_cases hl : input.length = 32
  · simp only [mid.mlkem.FixedArray.array, UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, ite_true, bind_ok]
    let seed := Std.Array.make 32#usize input.val hl
    have hbytes : seed.val = input.val := Std.Array.make_val _ _ _
    run_try
    refine WP.spec_bind (xwing_from_seed M h h3 hi DkHolds seed (hkg seed hbytes)) fun key hk => ?_
    refine WP.spec_bind (from_parts_spec M DkHolds EkHolds h _ hp key seed hk) fun k hp => ?_
    exact (WP.spec_ok _).2 ⟨k, seed, rfl, hbytes, hp⟩
  · simp only [mid.mlkem.FixedArray.array, UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, bind_ok]
    run_try
    exact (WP.spec_ok _).2 rfl

theorem from_seed_api_div (h : Runs) (h3 : RunsSha3) (input : Slice U8) (hl : input.length = 32)
    (hdiv : ∀ (seed : Std.Array U8 32#usize), seed.val = input.val →
      ∀ s : Std.Array U8 64#usize, arr s = slice (expanded (arr seed)) 0 64 →
        M.keygen_internal s ⦃ _ => False ⦄div) :
    high.kem.DecapsulationKey.from_seed (high.kem.xwing M).inst input ⦃ _ => False ⦄div := by
  unfold high.kem.DecapsulationKey.from_seed
  simp only [mid.mlkem.FixedArray.array, UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, bind_ok]
  let seed := Std.Array.make 32#usize input.val hl
  have hbytes : seed.val = input.val := Std.Array.make_val _ _ _
  run_try
  exact WP.dspec_bind (xwing_from_seed_div M h h3 seed (hdiv seed hbytes)) (fun _ h => h.elim)

/-- Seed export returns the exact seed, including an all-zero one. -/
theorem to_seed_api (h : Runs) (held : low.entry.Entry.assert_secret_held = ok ()) (Xb : ℕ → ℕ)
    (key : high.kem.Impl.DecapsulationKey (high.kem.xwing M)) (seed : Std.Array U8 32#usize)
    (hk : KeyAs M DkHolds EkHolds Xb key seed) :
    high.kem.DecapsulationKey.to_seed (high.kem.xwing M).inst key = ok (some seed) := by
  obtain ⟨e, he⟩ := h.1
  simp [high.kem.DecapsulationKey.to_seed, hk.seed_held, hk.seed_bytes, high.kem.xwing,
    mid.mlkem.FixedArray.array, he, held]

/-- The public-key accessor returns the cached key's draft bytes. -/
theorem public_key_api (Xb : ℕ → ℕ)
    (key : high.kem.Impl.DecapsulationKey (high.kem.xwing M)) (seed : Std.Array U8 32#usize)
    (hk : KeyAs M DkHolds EkHolds Xb key seed) :
    (do
      let pk ← high.kem.DecapsulationKey.public_key (high.kem.xwing M).inst key
      high.kem.EncapsulationKey.Insts.CoreConvertAsRefSliceU8.as_ref (high.kem.xwing M).inst pk) ⦃ b =>
        bv b.val = (publicKey Xb (arr seed)).toList ⦄ := by
  simpa only [high.kem.DecapsulationKey.public_key, high.kem.EncapsulationKey.Insts.CoreConvertAsRefSliceU8.as_ref, high.kem.xwing, bind_ok]
    using xwing_encapsulation_key_bytes M EkHolds key.public.key _ hk.cached

/-- The generic constructor performs X-Wing's exact key length and modulus checks. -/
theorem encapsulation_key_new (h : Runs) (input : Slice U8)
    (hfb : ∀ (_ : input.length = 1216) (b : Std.Array U8 1184#usize),
      b.val = input.val.take 1184 → FromBytesHolds M EkHolds b) :
    high.kem.EncapsulationKey.new (high.kem.xwing M).inst input ⦃ r =>
      if hl : input.length = 1216 then
        match (generalizing := false) r with
        | .Ok ek => Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = true ∧
            EncapsAs M EkHolds ek.key (toVec 1216 input.val hl)
        | .Err _ => Encaps.KeyCheck .ML_KEM_768 (slice (toVec 1216 input.val hl) 0 1184) = false
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.kem.EncapsulationKey.new
  step with xwing_parse_encapsulation_key M h EkHolds input hfb as ⟨r, hr⟩
  by_cases hl : input.length = 1216
  · cases r <;> run_try <;> simpa [hl,
      high.kem.EncapsulationKey.new.closure.Insts.CoreOpsFunctionFnOnceTupleClause0_EncapKeyEncapsulationKey.call_once] using hr
  · simp only [hl, ↓reduceDIte] at hr ⊢
    subst hr
    run_try
    exact (WP.spec_ok _).2 rfl

theorem encapsulation_key_new_div (h : Runs) (input : Slice U8) (hl : input.length = 1216)
    (hdiv : ∀ b : Std.Array U8 1184#usize, b.val = input.val.take 1184 →
      M.from_bytes b ⦃ _ => False ⦄div) :
    high.kem.EncapsulationKey.new (high.kem.xwing M).inst input ⦃ _ => False ⦄div := by
  unfold high.kem.EncapsulationKey.new
  exact WP.dspec_bind (xwing_parse_encapsulation_key_div M h input hl hdiv) (fun _ h => h.elim)

/-- The X25519 prefix finishes before ML-KEM samples a received key's matrix. -/
theorem encapsulate_api_div (h : Runs) (hb : CurveIfma o) (hi : CurveIfmaLadder o)
    (ek : high.kem.Impl.EncapsulationKey (high.kem.xwing M)) (out : Slice U8)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (.Ok (), out))
    (hd : ∀ m, M.encaps_internal ek.key.mlkem m ⦃ _ => False ⦄div) :
    high.kem.EncapsulationKey.encapsulate (high.kem.xwing M).inst ek ⦃ _ => False ⦄div := by
  unfold high.kem.EncapsulationKey.encapsulate
  suffices high.kem.XWing.encapsulate M ek.key ⦃ _ => False ⦄div from
    WP.dspec_bind this (fun _ hf => hf.elim)
  change mid.xwing.EncapKey.encaps M ek.key ⦃ _ => False ⦄div
  obtain ⟨e, he⟩ := h.1
  unfold mid.xwing.EncapKey.encaps
  rw [he, bind_ok]
  step with Std.Array.to_slice_mut_spec (Std.Array.repeat 64#usize 0#u8) as ⟨sl, back, hsl, hback⟩
  have hs : sl = (Std.Array.repeat 64#usize 0#u8).to_slice := by
    rw [Slice.eq_iff, hsl, Std.Array.val_to_slice]
  unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  rw [hs, hfill, bind_ok]
  simp only [core.result.Result.map_err, mid.xwing.EncapKey.encaps_internal]
  step with private_from_array_spec h _ as ⟨x, _⟩
  step with public_key_spec h hb x as ⟨cpk, _⟩
  step with as_bytes_spec h cpk as ⟨_, _⟩
  step with public_from_array_spec h _ as ⟨peer, _⟩
  step with diffie_hellman_unchecked_spec h hi x peer as ⟨_, _⟩
  step with hd _ as ⟨_, hf⟩

theorem encapsulate_api (h : Runs) (h3 : RunsSha3) (hb : CurveIfma o) (hi : CurveIfmaLadder o)
    (ek : high.kem.Impl.EncapsulationKey (high.kem.xwing M)) (pk : 𝔹 1216) (hek : EncapsAs M EkHolds ek.key pk)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 64)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (r, out))
    (hen : ∀ m : mid.mlkem.Message, arr (n := 32#usize) m = slice (toVec 64 out.val hout) 0 32 →
      EncapsHolds M EkHolds (slice pk 0 1184) m) :
    high.kem.EncapsulationKey.encapsulate (high.kem.xwing M).inst ek ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ ct ss, res = .Ok (ct, ss) ∧
          (arr (n := 32#usize) ss, arr ct.bytes) = encapsulateChecked (cpuX25519 o) (cpuX25519Base o) pk (toVec 64 out.val hout)
      | .Err _ => res = .Err .RngFailed ⦄ := by
  unfold high.kem.EncapsulationKey.encapsulate
  step with xwing_encapsulate M h h3 hb hi EkHolds ek.key pk hek r out hfill hen as ⟨res, hres⟩
  rcases r with _ | err
  · obtain ⟨ss, ct, rfl, hss⟩ := hres
    run_try
    exact (WP.spec_ok _).2 ⟨ct, ss, rfl, hss⟩
  · subst hres
    run_try
    exact (WP.spec_ok _).2 rfl

/-- The public constructor accepts exactly 1,120 bytes and keeps them. -/
theorem ciphertext_new (s : Slice U8) : high.kem.Ciphertext.new (high.kem.xwing M).inst s ⦃ r =>
    if s.length = 1120 then ∃ c, r = .Ok c ∧ c.bytes.val = s.val else r = .Err .WrongLength ⦄ := by
  unfold high.kem.Ciphertext.new
  step with xwing_parse_ciphertext s as ⟨r, hr⟩
  by_cases hl : s.length = 1120
  · simp only [hl, ↓reduceIte] at hr ⊢
    obtain ⟨c, rfl, hc⟩ := hr
    run_try
    simp only [high.kem.Ciphertext.constructor, P.Insts.CoreOpsFunctionFnOnceTupleClause0_CiphertextCiphertext.call_once,
      bind_ok]
    run_try
    exact (WP.spec_ok _).2 ⟨c, rfl, hc⟩
  · simp only [hl, ↓reduceIte] at hr ⊢
    subst hr
    run_try
    exact (WP.spec_ok _).2 rfl

end XWing

end rind.x86_64
