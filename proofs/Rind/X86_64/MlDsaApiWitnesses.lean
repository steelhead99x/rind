module
public import Rind.HypothesisWitness
public import Rind.MlDsaSeed44
public import Rind.MlDsaSeed65
public import Rind.MlDsaSeed87
public import Rind.X86_64.MlDsaPanicFree
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec rind.spec.mldsa
namespace rind.x86_64.witness.dsa
open rind.x86_64.mldsa MlDsaParams MlDsaVerify MlDsaVerifyFips MlDsaApi MlDsaKeyPair MlDsaLoad MlDsaSignApi

private abbrev Bytes := Std.Array U8
private abbrev empty := (Array.repeat 0#usize 0#u8).to_slice

private theorem hash64 (msg : List Byte) : ∃ d : Bytes 64#usize, bv d.val = H msg 64 := by
  have hl : (H msg 64).length = 64 := by rw [H, MlDsaExpandS.length_shake256]
  refine ⟨Array.from ((H msg 64).map (@UScalar.mk UScalarTy.U8)) (by simp [hl]), ?_⟩
  simp [bv, List.map_map, Function.comp_def]

private theorem publicKey (S : Suite) :
    ∃ key : S.Public,
      MlDsaSpki.Holds S.api key.bytes.val key ∧
        Owned S.api.midmldsaOperationsInst.ParamsInst key.key.expanded key.bytes.to_slice := by
  obtain ⟨c, _, hc⟩ := Owned.new
  let pk := Array.repeat S.pk 0#u8
  obtain ⟨tr, ht⟩ := hash64 (bv pk.val)
  exact ⟨⟨pk, ⟨tr, c⟩⟩, ⟨rfl, ht, hc _ _⟩, hc _ _⟩

abbrev PublicEntry := ∃ e, low.entry.Entry.new_public = ok e
abbrev SecretEntry := ∃ e, low.entry.Entry.new_secret = ok e
abbrev Mcdt := ∃ g, low.mcdt.Mcdt.enter = ok g

theorem spki44 (h : RunsSha3) (he : PublicEntry) : hypotheses_of% MlDsaSpki.from_spki_44 :=
  ⟨h, he, empty, trivial⟩

theorem pkcs44 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaPkcs8.from_pkcs8_44 :=
  ⟨h, hm, he, empty, trivial⟩

theorem fromSeed44 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaKeyPair.from_seed_44_returns :=
  ⟨h, hm, he, (Array.repeat 32#usize 0#u8).to_slice, trivial⟩

theorem generate44 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaKeyPair.generate_44_returns := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, hm, he, r, out, getrandom.fill_length hr, hr, trivial⟩

theorem fromSecret44 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaLoad.from_secret_key_44_returns :=
  ⟨h, hm, he, empty, trivial⟩

theorem verifyMu44 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_mu_44 := by
  obtain ⟨c, _, hc⟩ := Owned.new
  exact ⟨h, hm, minBounds, empty, c, hc _ _, Array.repeat 64#usize 0#u8,
    empty, false, Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem internal44 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_internal_44 := by
  obtain ⟨c, _, hc⟩ := Owned.new
  obtain ⟨mu, hmu⟩ := hash64 (pkTr (bv empty.val) ++ [])
  exact ⟨h, hm, minBounds, empty, c, hc _ _, [], mu, hmu,
    empty, false, Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem internalReturns44 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_internal_44_returns := by
  obtain ⟨c, _, hc⟩ := Owned.new
  obtain ⟨mu, hmu⟩ := hash64 (pkTr (bv empty.val) ++ [])
  exact ⟨h, hm, empty, c, hc _ _, [], mu, hmu, empty, trivial⟩

theorem verify44 (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% MlDsaApi.verify_44 := by
  obtain ⟨key, hk, ho⟩ := publicKey .s44
  exact ⟨h, hm, he, key, hk.2.1, ho, minBounds,
    empty, empty, empty, false, fun _ _ => Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem verifyReturns44 (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% MlDsaApi.verify_44_returns := by
  obtain ⟨key, hk, ho⟩ := publicKey .s44
  exact ⟨h, hm, he, key, hk.2.1, ho, empty, empty, empty, trivial⟩

theorem streamSafe44 (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% mldsa44_stream_verify_panic_free := by
  obtain ⟨key, hk, ho⟩ := publicKey .s44
  exact ⟨h, hm, he, key, hk.2.1, ho, empty, [], empty, by decide, trivial⟩

theorem spki65 (h : RunsSha3) (he : PublicEntry) : hypotheses_of% MlDsaSpki.from_spki_65 :=
  ⟨h, he, empty, trivial⟩

theorem pkcs65 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaPkcs8.from_pkcs8_65 :=
  ⟨h, hm, he, empty, trivial⟩

theorem fromSeed65 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaKeyPair.from_seed_65_returns :=
  ⟨h, hm, he, (Array.repeat 32#usize 0#u8).to_slice, trivial⟩

theorem generate65 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaKeyPair.generate_65_returns := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, hm, he, r, out, getrandom.fill_length hr, hr, trivial⟩

theorem fromSecret65 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaLoad.from_secret_key_65_returns :=
  ⟨h, hm, he, empty, trivial⟩

theorem verifyMu65 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_mu_65 := by
  obtain ⟨c, _, hc⟩ := Owned.new
  exact ⟨h, hm, minBounds, empty, c, hc _ _, Array.repeat 64#usize 0#u8,
    empty, false, Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem internal65 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_internal_65 := by
  obtain ⟨c, _, hc⟩ := Owned.new
  obtain ⟨mu, hmu⟩ := hash64 (pkTr (bv empty.val) ++ [])
  exact ⟨h, hm, minBounds, empty, c, hc _ _, [], mu, hmu,
    empty, false, Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem internalReturns65 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_internal_65_returns := by
  obtain ⟨c, _, hc⟩ := Owned.new
  obtain ⟨mu, hmu⟩ := hash64 (pkTr (bv empty.val) ++ [])
  exact ⟨h, hm, empty, c, hc _ _, [], mu, hmu, empty, trivial⟩

theorem verify65 (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% MlDsaApi.verify_65 := by
  obtain ⟨key, hk, ho⟩ := publicKey .s65
  exact ⟨h, hm, he, key, hk.2.1, ho, minBounds,
    empty, empty, empty, false, fun _ _ => Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem verifyReturns65 (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% MlDsaApi.verify_65_returns := by
  obtain ⟨key, hk, ho⟩ := publicKey .s65
  exact ⟨h, hm, he, key, hk.2.1, ho, empty, empty, empty, trivial⟩

theorem streamSafe65 (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% mldsa65_stream_verify_panic_free := by
  obtain ⟨key, hk, ho⟩ := publicKey .s65
  exact ⟨h, hm, he, key, hk.2.1, ho, empty, [], empty, by decide, trivial⟩

theorem spki87 (h : RunsSha3) (he : PublicEntry) : hypotheses_of% MlDsaSpki.from_spki_87 :=
  ⟨h, he, empty, trivial⟩

theorem pkcs87 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaPkcs8.from_pkcs8_87 :=
  ⟨h, hm, he, empty, trivial⟩

theorem fromSeed87 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaKeyPair.from_seed_87_returns :=
  ⟨h, hm, he, (Array.repeat 32#usize 0#u8).to_slice, trivial⟩

theorem generate87 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaKeyPair.generate_87_returns := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, hm, he, r, out, getrandom.fill_length hr, hr, trivial⟩

theorem fromSecret87 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaLoad.from_secret_key_87_returns :=
  ⟨h, hm, he, empty, trivial⟩

theorem verifyMu87 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_mu_87 := by
  obtain ⟨c, _, hc⟩ := Owned.new
  exact ⟨h, hm, minBounds, empty, c, hc _ _, Array.repeat 64#usize 0#u8,
    empty, false, Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem internal87 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_internal_87 := by
  obtain ⟨c, _, hc⟩ := Owned.new
  obtain ⟨mu, hmu⟩ := hash64 (pkTr (bv empty.val) ++ [])
  exact ⟨h, hm, minBounds, empty, c, hc _ _, [], mu, hmu,
    empty, false, Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem internalReturns87 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaVerifyFips.verify_internal_87_returns := by
  obtain ⟨c, _, hc⟩ := Owned.new
  obtain ⟨mu, hmu⟩ := hash64 (pkTr (bv empty.val) ++ [])
  exact ⟨h, hm, empty, c, hc _ _, [], mu, hmu, empty, trivial⟩

theorem verify87 (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% MlDsaApi.verify_87 := by
  obtain ⟨key, hk, ho⟩ := publicKey .s87
  exact ⟨h, hm, he, key, hk.2.1, ho, minBounds,
    empty, empty, empty, false, fun _ _ => Or.inr ⟨Or.inl (by decide), rfl⟩, trivial⟩

theorem verifyReturns87 (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% MlDsaApi.verify_87_returns := by
  obtain ⟨key, hk, ho⟩ := publicKey .s87
  exact ⟨h, hm, he, key, hk.2.1, ho, empty, empty, empty, trivial⟩

theorem streamSafe87 (h : RunsSha3) (hm : Mcdt) (he : PublicEntry) :
    hypotheses_of% mldsa87_stream_verify_panic_free := by
  obtain ⟨key, hk, ho⟩ := publicKey .s87
  exact ⟨h, hm, he, key, hk.2.1, ho, empty, [], empty, by decide, trivial⟩

theorem newKey44 (h : RunsSha3) (he : PublicEntry) : hypotheses_of% MlDsaApi.new_44 :=
  ⟨h, he, empty, trivial⟩

theorem newKey65 (h : RunsSha3) (he : PublicEntry) : hypotheses_of% MlDsaApi.new_65 :=
  ⟨h, he, empty, trivial⟩

theorem newKey87 (h : RunsSha3) (he : PublicEntry) : hypotheses_of% MlDsaApi.new_87 :=
  ⟨h, he, empty, trivial⟩

theorem newPanicFree (h : RunsSha3) (he : PublicEntry) : hypotheses_of% mldsa_public_key_new_panic_free :=
  ⟨h, he, .s44, empty, trivial⟩

theorem spkiPanicFree (h : RunsSha3) (he : PublicEntry) : hypotheses_of% mldsa_public_key_from_spki_panic_free :=
  ⟨h, he, .s44, empty, trivial⟩

private abbrev pk44 := Array.repeat 1312#usize 0#u8
private abbrev spkiBytes := rind.der.encSpki ((rind.der.mlDsa44Oid, none), pk44.val)

private theorem spkiRead : (rind.der.readSpki spkiBytes).isSome := by decide +kernel

theorem loadsDer : hypotheses_of% MlDsaSpki.loads_der := by
  let parsed := (rind.der.readSpki spkiBytes).get spkiRead
  have hn : parsed.1.2.isNone := by unfold parsed; decide +kernel
  have hp : parsed.1.2 = none := Option.isNone_iff_eq_none.mp hn
  have hl : parsed.2.length = (1312#usize).val := by unfold parsed; decide +kernel
  obtain ⟨c, _, hc⟩ := Owned.new
  obtain ⟨tr, ht⟩ := hash64 (bv parsed.2)
  let key : Public44 := ⟨Array.from parsed.2 hl, ⟨tr, c⟩⟩
  refine ⟨_, _, _, _, p44, parsed.1.1, spkiBytes, key, ?_, trivial⟩
  have hd : rind.der.decodeSpki [parsed.1.1] none spkiBytes = some parsed.2 := by
    have hr : rind.der.readSpki spkiBytes = some parsed := (Option.some_get spkiRead).symm
    rw [rind.der.decodeSpki, hr]
    simp only [hp, List.mem_singleton, and_self, ↓reduceIte]
  simp only [MlDsaSpki.Loads, hd, hl, ↓reduceIte]
  exact ⟨key, rfl, by simp only [key, Array.from_val], ht, hc _ _⟩

theorem holdsVerifies : hypotheses_of% MlDsaSpki.holds_verifies := by
  obtain ⟨key, hk, _⟩ := publicKey .s44
  exact ⟨_, _, _, _, p44, _, key, hk, trivial⟩

theorem streamVerify (h : RunsSha3) (he : PublicEntry) : hypotheses_of% MlDsaStream.verify_mu := by
  obtain ⟨key, hk, _⟩ := publicKey .s44
  exact ⟨.s44, key, empty, [], empty, h, he, hk.2.1, by decide, trivial⟩

theorem streamEq (h : RunsSha3) (he : PublicEntry) : hypotheses_of% MlDsaStream.verify_eq := by
  obtain ⟨key, hk, _⟩ := publicKey .s44
  exact ⟨.s44, key, empty, [], empty, h, he, hk.2.1, empty, rfl, by decide, trivial⟩

theorem contextNew : hypotheses_of% MlDsaApi.context_new_spec :=
  ⟨empty, trivial⟩


attribute [local irreducible] keyGenInternal

private abbrev seed := Array.repeat 32#usize 0#u8
private theorem bufferLength (n : Usize) : (Array.repeat n 0#u8).to_slice.length = n.val := by
  simp [Slice.length]

private abbrev polys (k : Usize) := (Array.repeat k (Array.repeat 256#usize 0#i32)).to_slice

private theorem seedEq : bv seed.val = rind.witness.mlDsa.seed := by
  simp [bv, seed, rind.witness.mlDsa.seed]

private abbrev longCtx := (Array.repeat 256#usize 0#u8).to_slice
private theorem invalidContext : formatPure (bv longCtx.val) (bv empty.val) = none := by
  simp [formatPure, bv, longCtx]

/-! ## A key pair from FIPS 204's values

`Valid` constrains only what a pair holds, so the witness builds one from the
specified key and its expansion rather than by running rind's key generation. -/

section key
open MlDsaRoutines MlDsaKeygen MlDsaKeyPack rind.spec.s2n.mldsa Fin.CommRing

/-- The coefficients of `t`, in the routines' order. -/
private noncomputable def reduced (t : Poly) : Coeffs :=
  Array.make 256#usize ((List.range 256).map fun j => ⟨BitVec.ofInt 32 (t[layout j]!).val⟩) (by simp)

private theorem reduced_val (t : Poly) (j : ℕ) (hj : j < 256) : ((reduced t).val[j]!).val = ((t[layout j]!).val : ℤ) := by
  have lt : (t[layout j]!).val < 8380417 := (t[layout j]!).isLt
  rw [reduced, Array.make_val, getElem!_pos _ j (by simpa using hj), List.getElem_map, List.getElem_range]
  change (BitVec.ofInt 32 _).toInt = _
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]

private theorem reduced_ntt (t : Poly) : nttPoly (reduced t) = t ∧
    ∀ j < 256, |((reduced t).val[j]!).val| ≤ 75423752 := by
  refine ⟨?_, fun j hj => ?_⟩
  · ext i hi
    rw [← getElem!_pos (nttPoly (reduced t)) i hi, ← getElem!_pos t i hi, nttPoly_get _ i hi,
      reduced_val t _ (layout_lt i hi), layout_layout i hi, ofInt_eq_cast, zq_cast]
  · have lt : (t[layout j]!).val < 8380417 := (t[layout j]!).isLt
    rw [reduced_val t j hj, abs_of_nonneg (by positivity)]
    omega

private theorem holds_exists {p : Params} {b : Bounds} {sk : List Byte} {Ahat : List (List Poly)}
    (hk : p.k ≤ 8) (hl : p.ℓ ≤ 8) (hA : expandA p b (sk.take 32) = some Ahat) (hv : SkValid p Ahat sk) :
    ∃ ex : Slice Coeffs, Holds p b sk ex := by
  obtain ⟨-, bound, -⟩ := (skValid_eq p Ahat sk).mp hv
  have size : p.k * p.ℓ ≤ 64 := Nat.mul_le_mul hk hl
  let at' (r : ℕ) : Poly :=
    if r < p.k * p.ℓ then (Ahat[r / p.ℓ]!)[r % p.ℓ]!
    else if r < p.k * p.ℓ + p.ℓ then ntt (toRq ((skDecode p sk).2.2.2.1[r - p.k * p.ℓ]!))
    else if r < p.k * p.ℓ + p.ℓ + p.k then ntt (toRq ((skDecode p sk).2.2.2.2.1[r - (p.k * p.ℓ + p.ℓ)]!))
    else ntt (toRq ((skDecode p sk).2.2.2.2.2[r - (p.k * p.ℓ + p.ℓ + p.k)]!))
  let polys := (List.range (p.k * p.ℓ + p.ℓ + p.k + p.k)).map fun r => reduced (at' r)
  have get (r : ℕ) (hr : r < p.k * p.ℓ + p.ℓ + p.k + p.k) : polys[r]! = reduced (at' r) := by
    rw [getElem!_pos polys r (by simpa [polys] using hr)]
    simp [polys]
  refine ⟨Slice.from polys (by simp only [polys, List.length_map, List.length_range]; scalar_tac), ?_⟩
  intro ρ Kb tr s1 s2 t0 hd Ahat' hA'
  obtain rfl : Ahat = Ahat' := by
    have : ρ = sk.take 32 := (congrArg Prod.fst hd).symm
    exact Option.some.inj (hA.symm.trans (this ▸ hA'))
  simp only [hd] at bound at'
  simp only [Slice.length, Slice.from_val]
  refine ⟨by simp [polys], fun i hi m hm j hj => ?_, fun m hm => ?_, fun i hi => ?_, bound, fun i hi => ?_⟩
  · have row : i * p.ℓ + m < p.k * p.ℓ := by
      have := Nat.mul_le_mul_right p.ℓ (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at this
      omega
    rw [get _ (by omega), reduced_val _ _ (layout_lt j hj), layout_layout j hj]
    simp only [at', row, ite_true, Nat.mul_add_mod_of_lt hm, Nat.add_div_of_dvd_right (Dvd.intro_left _ rfl),
      Nat.mul_div_cancel _ (Nat.zero_lt_of_lt hm), Nat.div_eq_of_lt hm, Nat.add_zero]
  · rw [get _ (by omega)]
    have : at' (p.k * p.ℓ + m) = ntt (toRq (s1[m]!)) := by
      simp only [at', show ¬ p.k * p.ℓ + m < p.k * p.ℓ by omega, show p.k * p.ℓ + m < p.k * p.ℓ + p.ℓ by omega,
        ite_true, ite_false, Nat.add_sub_cancel_left, hd]
    exact this ▸ reduced_ntt _
  · rw [get _ (by omega)]
    have : at' (p.k * p.ℓ + p.ℓ + i) = ntt (toRq (s2[i]!)) := by
      simp only [at', show ¬ p.k * p.ℓ + p.ℓ + i < p.k * p.ℓ by omega,
        show ¬ p.k * p.ℓ + p.ℓ + i < p.k * p.ℓ + p.ℓ by omega,
        show p.k * p.ℓ + p.ℓ + i < p.k * p.ℓ + p.ℓ + p.k by omega, ite_true, ite_false, Nat.add_sub_cancel_left, hd]
    exact this ▸ reduced_ntt _
  · rw [get _ (by omega)]
    have : at' (p.k * p.ℓ + p.ℓ + p.k + i) = ntt (toRq (t0[i]!)) := by
      simp only [at', show ¬ p.k * p.ℓ + p.ℓ + p.k + i < p.k * p.ℓ by omega,
        show ¬ p.k * p.ℓ + p.ℓ + p.k + i < p.k * p.ℓ + p.ℓ by omega,
        show ¬ p.k * p.ℓ + p.ℓ + p.k + i < p.k * p.ℓ + p.ℓ + p.k by omega, ite_false, Nat.add_sub_cancel_left, hd]
    exact this ▸ reduced_ntt _

private theorem bytes_exists {n : Usize} (l : List Byte) (h : l.length = n.val) : ∃ a : Bytes n, bv a.val = l :=
  ⟨Array.make n (l.map fun x => ⟨x⟩) (by simpa using h), by simp [bv, Array.make, Function.comp_def]⟩

private theorem flat_length {α : Type} (xs : List α) (f : α → List Byte) (c : ℕ) (h : ∀ x, (f x).length = c) :
    (xs.flatMap f).length = xs.length * c := by
  simp [List.length_flatMap, h]

private theorem key_lengths {p : Params} {b : Bounds} (hη : p.η = 2 ∨ p.η = 4) {ξ pk sk : List Byte}
    (hg : keyGenInternal p b ξ = some (pk, sk)) :
    pk.length = 32 + 320 * p.k ∧ sk.length = 128 + 32 * bitlen (2 * p.η) * (p.ℓ + p.k) + 416 * p.k := by
  obtain ⟨Ahat, s1, s2, hA, hS, rfl, rfl⟩ := keyGenInternal_some p b ξ pk sk hg
  obtain ⟨hAl, -⟩ := expandA_lengths p b _ Ahat hA
  obtain ⟨hs1, hs2, -⟩ := expandS_facts p b hη _ s1 s2 hS
  have ht := tVec_length Ahat s1 s2 p.k hAl hs2
  have seeds : (seedH p ξ).length = 128 := by rw [seedH, H, MlDsaExpandS.length_shake256]
  constructor
  · rw [pkEncode, List.length_append, List.length_take, seeds, flat_length _ _ 320 (fun _ => simpleBitPack_length _ _),
      List.length_map, ht]
    omega
  · simp only [skEncode, List.length_append, List.length_take, List.length_drop, seeds, H, MlDsaExpandS.length_shake256,
      flat_length _ _ _ fun x => bitPack_length x p.η, hs1, hs2]
    rw [flat_length _ _ 416 (fun x => by rw [bitPack_eq, simpleBitPack_length]; decide), List.length_map, ht]
    ring_nf
    omega

private theorem valid {X : Type} {n m s : Usize} (S : high.signature.ml_dsa.ParameterSet X (Bytes n) (Bytes m) (Bytes s))
    {p : Params} {b : Bounds} (hη : p.η = 2 ∨ p.η = 4) (hk : p.k ≤ 8) (hl : p.ℓ ≤ 8)
    (hn : n.val = 32 + 320 * p.k) (hm : m.val = 128 + 32 * bitlen (2 * p.η) * (p.ℓ + p.k) + 416 * p.k)
    (ξ : Bytes 32#usize) {pk sk : List Byte} (hg : keyGenInternal p b (bv ξ.val) = some (pk, sk)) :
    ∃ kp : high.signature.ml_dsa.KeyPair X (Bytes n) (Bytes m) (Bytes s),
      MlDsaStream.Valid S kp p b (some (bv ξ.val)) pk sk := by
  obtain ⟨Ahat, hA, -, hv⟩ := keyGen_loads p b hη _ _ _ hg
  obtain ⟨ex, hex⟩ := holds_exists hk hl hA hv
  obtain ⟨hpk, hsk⟩ := key_lengths hη hg
  obtain ⟨pk', rfl⟩ := bytes_exists (n := n) pk (hpk.trans hn.symm)
  obtain ⟨sk', rfl⟩ := bytes_exists (n := m) sk (hsk.trans hm.symm)
  obtain ⟨tr, ht⟩ := hash64 (bv pk'.val)
  obtain ⟨c, _, hc⟩ := Owned.new
  exact ⟨⟨⟨.Some ξ, sk', some ex⟩, ⟨pk', ⟨tr, c⟩⟩⟩,
    MlDsaStream.valid_of_expanded hg ⟨rfl, rfl, rfl, ht, hc _ _, ex, rfl, hex⟩⟩

end key

private theorem seed44 : ∃ pk sk, keyGenInternal mlDsa44 minBounds (bv seed.val) = some (pk, sk) := by
  rw [seedEq]
  exact rind.witness.mlDsa.key44

theorem keygen44 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaKeygen.keygen_44 := by
  obtain ⟨pk, sk, hg⟩ := seed44
  exact ⟨h, hm, seed, (Array.repeat 1312#usize 0#u8).to_slice,
    (Array.repeat 2560#usize 0#u8).to_slice, polys 28#usize, bufferLength _, bufferLength _,
    by simp [polys, Slice.length], minBounds, pk, sk, hg, trivial⟩

theorem seeded44 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaKeyPair.from_seed_44 := by
  obtain ⟨pk, sk, hg⟩ := seed44
  exact ⟨h, hm, he, seed.to_slice, minBounds, pk, sk, hg, trivial⟩

private theorem valid44 :
    ∃ (kp : Pair44), ∃ pk sk,
      MlDsaStream.Valid p44 kp mlDsa44 minBounds (some (bv seed.val)) pk sk := by
  obtain ⟨pk, sk, hg⟩ := seed44
  obtain ⟨kp, hv⟩ := valid p44 (.inl rfl)
     (by decide) (by decide) (by decide) (by decide) seed hg
  exact ⟨kp, pk, sk, hv⟩

theorem generateExact44 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaKeyPair.generate_44 := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  obtain ⟨pk, sk, _⟩ := seed44
  exact ⟨h, hm, he, r, out, getrandom.fill_length hr, hr, pk, sk, trivial⟩

theorem loadSecret44 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaLoad.from_secret_key_44 := by
  obtain ⟨kp, _, _, hv⟩ := valid44
  obtain ⟨A, ha⟩ := hv.matrix
  exact ⟨h, hm, he, kp.pair.secret_key.to_slice,
    minBounds, A, by rw [Array.val_to_slice, hv.signs.1]; exact ha, trivial⟩

theorem signMuReturns44 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaSignFips.sign_mu_44_returns := by
  obtain ⟨kp, _, sk, hv⟩ := valid44
  obtain ⟨hs, ex, _, hold⟩ := hv.signs
  exact ⟨h, hm, minBounds, kp.pair.secret_key.to_slice, by simp [Slice.length],
    ex, by rw [Array.val_to_slice, hs]; exact hold, by rw [Array.val_to_slice, hs]; exact hv.matrix,
    Array.repeat 64#usize 0#u8, seed, polys 16#usize, by simp [polys, Slice.length],
    (Array.repeat 2420#usize 0#u8).to_slice, bufferLength _, trivial⟩

theorem signMuExact44 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaSignFips.sign_mu_44 := by
  obtain ⟨runs, m, b, s, hs, ex, hold, ha, mu, rnd, sc, hsc, sg, hsg, _⟩ :=
    signMuReturns44 h hm
  exact ⟨runs, m, b, s, hs, ex, hold, ha, mu, rnd, sc, hsc, sg, hsg, none, trivial⟩

theorem signReturns44 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaSignApi.sign_44_returns := by
  obtain ⟨kp, _, sk, hv⟩ := valid44
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, hm, he, kp, minBounds, sk, hv.signs, hv.matrix,
    r, out, getrandom.fill_length hr, hr, empty, empty, trivial⟩

theorem signContext44 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaSignApi.sign_44 := by
  obtain ⟨kp, _, sk, hv⟩ := valid44
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  refine ⟨h, hm, he, kp, minBounds, by decide, sk, hv.signs,
    r, out, getrandom.fill_length hr, hr, longCtx, empty, none, ?_, trivial⟩
  simp only [invalidContext, reduceCtorEq, false_implies, implies_true]

private theorem seed65 : ∃ pk sk, keyGenInternal mlDsa65 minBounds (bv seed.val) = some (pk, sk) := by
  rw [seedEq]
  exact rind.witness.mlDsa.key65

theorem keygen65 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaKeygen.keygen_65 := by
  obtain ⟨pk, sk, hg⟩ := seed65
  exact ⟨h, hm, seed, (Array.repeat 1952#usize 0#u8).to_slice,
    (Array.repeat 4032#usize 0#u8).to_slice, polys 47#usize, bufferLength _, bufferLength _,
    by simp [polys, Slice.length], minBounds, pk, sk, hg, trivial⟩

theorem seeded65 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaKeyPair.from_seed_65 := by
  obtain ⟨pk, sk, hg⟩ := seed65
  exact ⟨h, hm, he, seed.to_slice, minBounds, pk, sk, hg, trivial⟩

private theorem valid65 :
    ∃ (kp : Pair65), ∃ pk sk,
      MlDsaStream.Valid p65 kp mlDsa65 minBounds (some (bv seed.val)) pk sk := by
  obtain ⟨pk, sk, hg⟩ := seed65
  obtain ⟨kp, hv⟩ := valid p65 (.inr rfl)
     (by decide) (by decide) (by decide) (by decide) seed hg
  exact ⟨kp, pk, sk, hv⟩

theorem generateExact65 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaKeyPair.generate_65 := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  obtain ⟨pk, sk, _⟩ := seed65
  exact ⟨h, hm, he, r, out, getrandom.fill_length hr, hr, pk, sk, trivial⟩

theorem loadSecret65 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaLoad.from_secret_key_65 := by
  obtain ⟨kp, _, _, hv⟩ := valid65
  obtain ⟨A, ha⟩ := hv.matrix
  exact ⟨h, hm, he, kp.pair.secret_key.to_slice,
    minBounds, A, by rw [Array.val_to_slice, hv.signs.1]; exact ha, trivial⟩

theorem signMuReturns65 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaSignFips.sign_mu_65_returns := by
  obtain ⟨kp, _, sk, hv⟩ := valid65
  obtain ⟨hs, ex, _, hold⟩ := hv.signs
  exact ⟨h, hm, minBounds, kp.pair.secret_key.to_slice, by simp [Slice.length],
    ex, by rw [Array.val_to_slice, hs]; exact hold, by rw [Array.val_to_slice, hs]; exact hv.matrix,
    Array.repeat 64#usize 0#u8, seed, polys 22#usize, by simp [polys, Slice.length],
    (Array.repeat 3309#usize 0#u8).to_slice, bufferLength _, trivial⟩

theorem signMuExact65 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaSignFips.sign_mu_65 := by
  obtain ⟨runs, m, b, s, hs, ex, hold, ha, mu, rnd, sc, hsc, sg, hsg, _⟩ :=
    signMuReturns65 h hm
  exact ⟨runs, m, b, s, hs, ex, hold, ha, mu, rnd, sc, hsc, sg, hsg, none, trivial⟩

theorem signReturns65 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaSignApi.sign_65_returns := by
  obtain ⟨kp, _, sk, hv⟩ := valid65
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, hm, he, kp, minBounds, sk, hv.signs, hv.matrix,
    r, out, getrandom.fill_length hr, hr, empty, empty, trivial⟩

theorem signContext65 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaSignApi.sign_65 := by
  obtain ⟨kp, _, sk, hv⟩ := valid65
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  refine ⟨h, hm, he, kp, minBounds, by decide, sk, hv.signs,
    r, out, getrandom.fill_length hr, hr, longCtx, empty, none, ?_, trivial⟩
  simp only [invalidContext, reduceCtorEq, false_implies, implies_true]

private theorem seed87 : ∃ pk sk, keyGenInternal mlDsa87 minBounds (bv seed.val) = some (pk, sk) := by
  rw [seedEq]
  exact rind.witness.mlDsa.key87

theorem keygen87 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaKeygen.keygen_87 := by
  obtain ⟨pk, sk, hg⟩ := seed87
  exact ⟨h, hm, seed, (Array.repeat 2592#usize 0#u8).to_slice,
    (Array.repeat 4896#usize 0#u8).to_slice, polys 79#usize, bufferLength _, bufferLength _,
    by simp [polys, Slice.length], minBounds, pk, sk, hg, trivial⟩

theorem seeded87 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaKeyPair.from_seed_87 := by
  obtain ⟨pk, sk, hg⟩ := seed87
  exact ⟨h, hm, he, seed.to_slice, minBounds, pk, sk, hg, trivial⟩

private theorem valid87 :
    ∃ (kp : Pair87), ∃ pk sk,
      MlDsaStream.Valid p87 kp mlDsa87 minBounds (some (bv seed.val)) pk sk := by
  obtain ⟨pk, sk, hg⟩ := seed87
  obtain ⟨kp, hv⟩ := valid p87 (.inl rfl)
     (by decide) (by decide) (by decide) (by decide) seed hg
  exact ⟨kp, pk, sk, hv⟩

theorem generateExact87 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaKeyPair.generate_87 := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  obtain ⟨pk, sk, _⟩ := seed87
  exact ⟨h, hm, he, r, out, getrandom.fill_length hr, hr, pk, sk, trivial⟩

theorem loadSecret87 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry) :
    hypotheses_of% MlDsaLoad.from_secret_key_87 := by
  obtain ⟨kp, _, _, hv⟩ := valid87
  obtain ⟨A, ha⟩ := hv.matrix
  exact ⟨h, hm, he, kp.pair.secret_key.to_slice,
    minBounds, A, by rw [Array.val_to_slice, hv.signs.1]; exact ha, trivial⟩

theorem signMuReturns87 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaSignFips.sign_mu_87_returns := by
  obtain ⟨kp, _, sk, hv⟩ := valid87
  obtain ⟨hs, ex, _, hold⟩ := hv.signs
  exact ⟨h, hm, minBounds, kp.pair.secret_key.to_slice, by simp [Slice.length],
    ex, by rw [Array.val_to_slice, hs]; exact hold, by rw [Array.val_to_slice, hs]; exact hv.matrix,
    Array.repeat 64#usize 0#u8, seed, polys 30#usize, by simp [polys, Slice.length],
    (Array.repeat 4627#usize 0#u8).to_slice, bufferLength _, trivial⟩

theorem signMuExact87 (h : RunsSha3) (hm : Mcdt) :
    hypotheses_of% MlDsaSignFips.sign_mu_87 := by
  obtain ⟨runs, m, b, s, hs, ex, hold, ha, mu, rnd, sc, hsc, sg, hsg, _⟩ :=
    signMuReturns87 h hm
  exact ⟨runs, m, b, s, hs, ex, hold, ha, mu, rnd, sc, hsc, sg, hsg, none, trivial⟩

theorem signReturns87 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaSignApi.sign_87_returns := by
  obtain ⟨kp, _, sk, hv⟩ := valid87
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, hm, he, kp, minBounds, sk, hv.signs, hv.matrix,
    r, out, getrandom.fill_length hr, hr, empty, empty, trivial⟩

theorem signContext87 (h : RunsSha3) (hm : Mcdt) (he : SecretEntry)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% MlDsaSignApi.sign_87 := by
  obtain ⟨kp, _, sk, hv⟩ := valid87
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  refine ⟨h, hm, he, kp, minBounds, by decide, sk, hv.signs,
    r, out, getrandom.fill_length hr, hr, longCtx, empty, none, ?_, trivial⟩
  simp only [invalidContext, reduceCtorEq, false_implies, implies_true]

theorem loadsKey : hypotheses_of% MlDsaLoad.keyGen_loads := by
  obtain ⟨pk, sk, hg⟩ := seed44
  exact ⟨mlDsa44, minBounds, by decide, bv seed.val, pk, sk, hg, trivial⟩

theorem streamSign (h : RunsSha3) (he : SecretEntry) :
    hypotheses_of% MlDsaStream.sign_mu := by
  obtain ⟨kp, pk, sk, hv⟩ := valid44
  exact ⟨_, _, _, _, p44, kp, empty, [], h, he, _, _, _, pk, sk, hv, by decide, trivial⟩

theorem streamSignEq (h : RunsSha3) (he : SecretEntry) :
    hypotheses_of% MlDsaStream.sign_eq := by
  obtain ⟨kp, pk, sk, hv⟩ := valid44
  exact ⟨.s44, kp, empty, [], h, he, _, _, _, pk, sk, hv,
    empty, rfl, by decide, trivial⟩

end rind.x86_64.witness.dsa
