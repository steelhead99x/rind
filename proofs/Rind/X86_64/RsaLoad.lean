module
public import Rind.X86_64.RsaDispatch
public import Rind.X86_64.RsaPrivKey
public import Rind.X86_64.RsaIfma
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# RSA key pairs loaded from PKCS#8

The signature API's `rsa::KeyPair::from_pkcs8`, as `RsaDispatch.lean`
models it over the translated `SigningKey::from_pkcs8_der`: refused unless its
DER decodes, as `Rind.Der.Keys`'s `pkcs8PrivateComponents` states, which
accepts only DER's encoding of a two-prime `RSAPrivateKey` of nonnegative
integers in a PKCS#8 container, v1 (RFC 5208's) or v2 (RFC 5958's
`OneAsymmetricKey`) without its public-key field, naming `rsaEncryption`,
`id-RSAES-OAEP`, or `id-ea-rsa` with `NULL` parameters, and
otherwise, if it loads, the key those integers are, read big-endian at any
length: a private key `RsaPrivateKey::new` loaded from them, which
`rsa_private_key_new_spec` states, with them meeting RFC 8017's relations,
and its public key the `(n, e)` it holds. Loading builds no encoding of the
public key: `PublicKey::from_key` leaves its PKCS#1 encoding to its first
use.

`RsaPrivateKey::new` refuses components it cannot use, which
`rsa_private_key_new_spec` does not characterise, so neither does this:
which decoded keys load is left to it.
-/

namespace rind.x86_64

open PrivKey

/-! ## Reading the integers -/

/-- An OR of bytes is zero only if each is. -/
theorem from_secret_bytes_loop0_spec (bytes : Slice U8) (iter : core.ops.range.Range Usize)
    (hend : iter.end.val ≤ bytes.length) (hstart : iter.start.val ≤ iter.end.val) (high : U8)
    (hinv : high.val = 0 → ∀ j < iter.start.val, bytes.val[j]! = 0#u8) :
    low.posint.PosInt.from_secret_bytes_loop0 iter bytes high ⦃ h =>
      h.val = 0 → ∀ j < iter.end.val, bytes.val[j]! = 0#u8 ⦄ := by
  unfold low.posint.PosInt.from_secret_bytes_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x : core.ops.range.Range Usize × U8 => x.1.end = iter.end ∧
      x.1.start.val ≤ iter.end.val ∧
      (x.2.val = 0 → ∀ j < x.1.start.val, bytes.val[j]! = 0#u8))
  · rintro ⟨it, h1⟩ ⟨he, hs, hv⟩
    simp only at he hs hv
    unfold low.posint.PosInt.from_secret_bytes_loop0.body
    step as ⟨op, iter1, hop, hend1⟩
    cases op with
    | none =>
      have : it.start.val = iter.end.val := by
        split at hop
        · simp at hop
        · rw [he] at *; omega
      simp only [WP.spec_ok]
      rw [← this]; exact hv
    | some i =>
      have hlt : it.start.val < it.end.val := by
        by_contra hc; simp [hc] at hop
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hop
      obtain ⟨rfl, hst⟩ := hop
      have hit : it.end.val = iter.end.val := by rw [he]
      step*
      have h1e : iter1.end.val = it.end.val := by rw [hend1]
      refine ⟨by rw [hend1, he], by omega, ?_, by omega⟩
      intro h0 j hj
      have hor : (h1 ||| i1).val = 0 := by rw [← high1_post]; exact h0
      rw [UScalar.val_or] at hor
      obtain ⟨h1z, hiz⟩ := Nat.or_eq_zero_iff.mp hor
      rcases Nat.lt_or_ge j it.start.val with hj' | hj'
      · exact hv h1z j hj'
      · have hji : j = it.start.val := by omega
        subst hji
        have : bytes.val[it.start.val]! = i1 := by
          rw [i1_post, getElem!_pos]
        rw [this]; exact UScalar.eq_of_val_eq (by simpa using hiz)
  · exact ⟨rfl, hstart, hinv⟩

/-- `from_secret_bytes`'s two filling loops are the same loop. -/
theorem from_secret_bytes_loop1_eq {N : Usize} (iter : core.ops.range.Range Usize) (bytes : Slice U8)
    (r : low.posint.PosInt N) (len : Usize) :
    low.posint.PosInt.from_secret_bytes_loop1 iter bytes r len =
      low.posint.PosInt.from_secret_bytes_loop2 iter bytes r len := by
  unfold low.posint.PosInt.from_secret_bytes_loop1 low.posint.PosInt.from_secret_bytes_loop2
    low.posint.PosInt.from_secret_bytes_loop1.body low.posint.PosInt.from_secret_bytes_loop2.body
  rfl

/-- Bytes `len` long fit the `⌈len / 8⌉` words a value of them is read into,
with nothing above. -/
theorem clean_of_bytes {N : Usize} (p : low.posint.PosInt N) (b : List U8)
    (hv : wordsNat p.words.val = beNat b) (hu : p.used.val = (b.length + 7) / 8) : Clean p := by
  unfold Clean lowWords
  rw [wordsNat_take_mod, hv, hu]
  apply (Nat.mod_eq_of_lt _).symm
  calc beNat b < 256 ^ b.length := beNat_lt b
    _ = 2 ^ (8 * b.length) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ (64 * ((b.length + 7) / 8)) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A value `from_secret_bytes` filled from `b`, with its width set. -/
theorem fill_post {N : Usize} (r1 : low.posint.PosInt N) (b : List U8) (hv : wordsNat r1.words.val = beNat b)
    (u : Usize) (hu : u.val = (b.length + 7) / 8) (hle : b.length ≤ 8 * N.val) :
    u.val ≤ N.val ∧ Clean { r1 with used := u } ∧
      wordsNat (lowWords { r1 with used := u } u) = beNat b := by
  have hc : Clean { r1 with used := u } := clean_of_bytes { r1 with used := u } b hv hu
  refine ⟨by omega, hc, ?_⟩
  rw [← hv]; exact hc.symm

/-- `from_secret_bytes` returns, and a value it reads is the number its
big-endian bytes encode, in at most its `N` words, with none set above its
width. Bytes past the words are refused unless they are all zero. -/
theorem from_secret_bytes_any_spec (N : Usize) (hN : 8 * N.val ≤ Usize.max) (bytes : Slice U8) :
    low.posint.PosInt.from_secret_bytes N bytes ⦃ r => match r with
      | .Ok p => p.used.val ≤ N.val ∧ Clean p ∧ wordsNat (lowWords p p.used) = beNat bytes.val
      | .Err _ => True ⦄ := by
  unfold low.posint.PosInt.from_secret_bytes low.posint.PosInt.zero
  have hbl : bytes.length = bytes.val.length := rfl
  step as ⟨i1, hi1⟩
  split
  · rename_i hgt
    have hgt' : i1.val < bytes.length := by
      have : (Slice.len bytes).val > i1.val := hgt; simpa using this
    step as ⟨excess, hex⟩
    step with from_secret_bytes_loop0_spec bytes { start := 0#usize, «end» := excess }
      (by simp; scalar_tac) (by simp) 0#u8 (by simp) as ⟨high, hhigh⟩
    simp only [lift, core.cmp.impls.PartialEqU8.eq, low.ct.into_public, bind_ok]
    split
    · rename_i hz
      have hz' : high.val = 0 := by simp at hz; rw [hz]; rfl
      have hzero := hhigh hz'
      step as ⟨b1, hb1⟩
      have hb1v : b1.val = bytes.val.drop excess.val := by rw [hb1]
      have hb1l : b1.length = bytes.length - excess.val := by
        show b1.val.length = _; rw [hb1v, List.length_drop]
      have hb1le : b1.length ≤ 8 * N.val := by rw [hb1l]; scalar_tac
      rw [from_secret_bytes_loop1_eq]
      step with from_secret_bytes_loop2_spec b1 (Slice.len b1) (by simp) (by simp; omega)
        { start := 0#usize, «end» := Slice.len b1 } rfl (by simp)
        { words := Array.repeat N 0#u64, used := 0#usize }
        (by rw [Array.repeat_val, wordsNat_replicate_zero]; simp [beNat, leNat]) as ⟨r1, hu, hv⟩
      unfold core.num.Usize.div_ceil
      simp only [show ¬ (8#usize).val = 0 by decide, _root_.dite_false, bind_ok, WP.spec_ok]
      have hdrop : beNat b1.val = beNat bytes.val := by
        rw [hb1v]
        apply beNat_drop_zeros
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        simp only [List.length_take] at hj
        have := hzero j (by omega)
        rw [List.getElem_take, ← getElem!_pos bytes.val j (by omega)]; exact this
      rw [← hdrop]
      exact fill_post r1 b1.val hv _ (by simp [UScalar.ofNatCore_val_eq]) (by omega)
    · simp [WP.spec_ok]
  · rename_i hle
    have hle' : bytes.length ≤ i1.val := by
      have : ¬ (Slice.len bytes).val > i1.val := hle; simp at this; omega
    step with from_secret_bytes_loop2_spec bytes (Slice.len bytes) (by simp) (by simp; omega)
      { start := 0#usize, «end» := Slice.len bytes } rfl (by simp)
      { words := Array.repeat N 0#u64, used := 0#usize }
      (by rw [Array.repeat_val, wordsNat_replicate_zero]; simp [beNat, leNat]) as ⟨r1, hu, hv⟩
    unfold core.num.Usize.div_ceil
    simp only [show ¬ (8#usize).val = 0 by decide, _root_.dite_false, bind_ok, WP.spec_ok]
    exact fill_post r1 bytes.val hv _ (by simp [UScalar.ofNatCore_val_eq]) (by omega)

/-- `from_bytes` returns, refusing a number of `2^8192` or more, and a value
it reads is the number its big-endian bytes encode. -/
theorem posint_from_bytes_any_spec (bytes : Slice U8) :
    low.posint.PosInt.from_bytes 128#usize bytes ⦃ r => ∀ p, r = .Ok p →
      p.used.val ≤ 128 ∧ Clean p ∧ wordsNat (lowWords p p.used) = beNat bytes.val ∧
          (p.used.val = 0 ∨ 2 ^ (64 * (p.used.val - 1)) ≤ beNat bytes.val) ⦄ := by
  by_cases hlen : beNat bytes.val < 2 ^ 8192
  · apply WP.spec_mono (posint_from_bytes_spec bytes hlen)
    rintro r ⟨p, rfl, hu, hz, hv, htop⟩ p' hp
    simp only [core.result.Result.Ok.injEq] at hp
    subst hp
    refine ⟨hu, ?_, hv, htop⟩
    unfold Clean
    have hsplit := wordsNat_take_drop p.words.val p.used.val
    unfold lowWords at hv ⊢
    conv_lhs => rw [hsplit]
    rw [hz]; simp
  · unfold low.posint.PosInt.from_bytes low.posint.PosInt.zero
    step with trim_leading_zeroes_spec as ⟨b1, hb1v, hb1l, hb1h⟩
    have hbig : 1024 < b1.length := by
      by_contra hc
      exact hlen (hb1v ▸ beNat_lt_8192 b1.val (by simpa using hc))
    step*

/-! ## `SigningKey::from_unsigned` and `from_pkcs8_der` -/

/-- `from_unsigned`'s `secret`: `from_secret_bytes`, with its error replaced. -/
theorem secret_spec (N : Usize) (hN : 8 * N.val ≤ Usize.max) (x : Slice U8) (err : error.KeyFormatError) :
    high.rsa.SigningKey.from_unsigned.secret N x err ⦃ r => match r with
      | .Ok p => p.used.val ≤ N.val ∧ Clean p ∧ wordsNat (lowWords p p.used) = beNat x.val
      | .Err _ => True ⦄ := by
  unfold high.rsa.SigningKey.from_unsigned.secret
  step with from_secret_bytes_any_spec N hN x as ⟨r, hr⟩
  rcases r with p | _
  · simp only [WP.spec_ok]; exact hr
  · simp [WP.spec_ok]

/-- A private key's components as `Rind.Der.Keys` reads them: each slice's
bytes. -/
def privV (c : high.rsa.Components) : rind.der.RsaPrivV :=
  ⟨c.n.val, c.e.val, c.d.val, c.p.val, c.q.val, c.dp.val, c.dq.val, c.qi.val⟩

/-- `key` is the private key whose big-endian integers `k` holds: it meets
`PrivKeyInv`, which the private operation takes, holds them, and they meet
RFC 8017's relations, `CrtRelations`. -/
def PrivKeyIs (key : mid.rsa_priv.RsaPrivateKey) (k : rind.der.RsaPrivV) : Prop :=
  PrivKeyInv key ∧ wordsNat (lowWords key.public.nInt key.public.nInt.used) = beNat k.n ∧
    key.public.e.val = beNat k.e ∧
    wordsNat (lowWords key.p key.p.used) = beNat k.p ∧ wordsNat (lowWords key.q key.p.used) = beNat k.q ∧
    wordsNat (lowWords key.d key.d.used) = beNat k.d ∧
    wordsNat (lowWords key.dp key.dp.used) = beNat k.dp ∧
    wordsNat (lowWords key.dq key.dq.used) = beNat k.dq ∧
    wordsNat (lowWords key.iqmp key.p.used) = beNat k.qi ∧
    CrtRelations (beNat k.n) (beNat k.p) (beNat k.q) (beNat k.d) (beNat k.dp) (beNat k.dq) (beNat k.qi)
      (beNat k.e)

theorem eight_mul_64 : 8 * (64#usize : Usize).val ≤ Usize.max := by
  scalar_tac

theorem eight_mul_128 : 8 * (128#usize : Usize).val ≤ Usize.max := by
  scalar_tac

/-- A `?` on a `KeyFormatError` or `Error` that fails returns. -/
theorem residual_kfe {T : Type} (e : error.KeyFormatError) (P : core.result.Result T error.Error → Prop)
    (hP : ∀ e, P (.Err e)) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      error.Error.Insts.CoreConvertFromKeyFormatError (.Err e) ⦃ P ⦄ := by
  apply WP.spec_mono (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
    T _ e _ rfl)
  rintro r rfl
  exact hP _

theorem residual_err {T : Type} (e : error.Error) (P : core.result.Result T error.Error → Prop)
    (hP : ∀ e, P (.Err e)) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame error.Error) (.Err e) ⦃ P ⦄ := by
  apply WP.spec_mono (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
    T _ e _ rfl)
  rintro r rfl
  exact hP _

/-- `SigningKey::from_unsigned` returns, and a key it loads is the one its
big-endian components are. -/
theorem signing_key_from_unsigned_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns) (hfp16 : ∀ t, ∃ b, low.x86_64.cpu.HaveAvx512ForRsa.fp16 t = ok b)
    (c : high.rsa.Components) :
    high.rsa.SigningKey.from_unsigned c ⦃ r => match r with
      | .Ok key => PrivKeyIs key (privV c)
      | .Err _ => True ⦄ := by
  have hP : ∀ k, MontProducts k := by
    obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
    exact fun _ => mont_products t ht
  unfold high.rsa.SigningKey.from_unsigned
  step with posint_from_bytes_any_spec c.n as ⟨r, hr⟩
  rcases r with n | _
  swap
  · simp [error.Error.Insts.CoreConvertFromKeyFormatError.from, WP.spec_ok]
  obtain ⟨hnu, -, hnv, -⟩ := hr n rfl
  step with public_exponent_spec c.e as ⟨r1, hr1a, hr1b⟩
  by_cases he : c.e.length ≤ 8
  swap
  · obtain ⟨err, rfl⟩ := hr1b (by omega)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact residual_err _ _ (fun _ => trivial)
  obtain ⟨e, rfl, hev⟩ := hr1a he
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with secret_spec 64#usize eight_mul_64 c.p _ as ⟨r2, hr2⟩
  rcases r2 with p | _
  swap
  · simp only [bind_ok]
    exact residual_kfe _ _ (fun _ => trivial)
  obtain ⟨hpu, hpc, hpv⟩ := hr2
  simp only [bind_ok]
  step with secret_spec 64#usize eight_mul_64 c.q _ as ⟨r3, hr3⟩
  rcases r3 with q | _
  swap
  · simp only [bind_ok]
    exact residual_kfe _ _ (fun _ => trivial)
  obtain ⟨hqu, hqc, hqv⟩ := hr3
  simp only [bind_ok]
  step with secret_spec 128#usize eight_mul_128 c.d _ as ⟨r4, hr4⟩
  rcases r4 with d | _
  swap
  · simp only [bind_ok]
    exact residual_kfe _ _ (fun _ => trivial)
  obtain ⟨hdu, -, hdv⟩ := hr4
  simp only [bind_ok]
  step with secret_spec 64#usize eight_mul_64 c.dp _ as ⟨r5, hr5⟩
  rcases r5 with dp | _
  swap
  · simp only [bind_ok]
    exact residual_kfe _ _ (fun _ => trivial)
  obtain ⟨hdpu, hdpc, hdpv⟩ := hr5
  simp only [bind_ok]
  step with secret_spec 64#usize eight_mul_64 c.dq _ as ⟨r6, hr6⟩
  rcases r6 with dq | _
  swap
  · simp only [bind_ok]
    exact residual_kfe _ _ (fun _ => trivial)
  obtain ⟨hdqu, hdqc, hdqv⟩ := hr6
  simp only [bind_ok]
  step with secret_spec 64#usize eight_mul_64 c.qi _ as ⟨r7, hr7⟩
  rcases r7 with iqmp | _
  swap
  · simp only [bind_ok]
    exact residual_kfe _ _ (fun _ => trivial)
  obtain ⟨hiu, hic, hiv⟩ := hr7
  simp only [bind_ok]
  step with rsa_private_key_new_spec h hheld hifma hfp16 p q dp dq iqmp d n e hpu hqu hdpu hdqu hiu hdu hnu
    hpc hqc hdpc hdqc hic (hP _) as ⟨r8, hr8⟩
  rcases r8 with key | _
  swap
  · simp only [bind_ok]
    exact residual_err _ _ (fun _ => trivial)
  simp only [bind_ok, WP.spec_ok]
  obtain ⟨hinv, hn, he', -, hp, hq, hd, hdp, hdq, hi, hcrt⟩ := hr8
  simp only [privV]
  rw [hpv, hqv, hdv, hdpv, hdqv, hiv, hnv, hev] at hcrt
  refine ⟨hinv, hn.trans hnv, by rw [he', hev], hp.trans hpv, hq.trans hqv, hd.trans hdv, hdp.trans hdpv,
    hdq.trans hdqv, hi.trans hiv, hcrt⟩

/-- `SigningKey::from_pkcs8_der`: refused unless its DER decodes, as
`pkcs8PrivateComponents` states, and otherwise, if it loads, the key the
decoded integers are. -/
theorem signing_key_from_pkcs8_der_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns) (hfp16 : ∀ t, ∃ b, low.x86_64.cpu.HaveAvx512ForRsa.fp16 t = ok b)
    (der : Slice U8) :
    high.rsa.SigningKey.from_pkcs8_der der ⦃ r => match rind.der.pkcs8PrivateComponents der.val with
      | none => ∃ e, r = .Err e
      | some k => ∀ key, r = .Ok key → PrivKeyIs key k ⦄ := by
  unfold high.rsa.SigningKey.from_pkcs8_der
  step with new_secret_spec h
  unfold high.rsa.pkcs8_private_components
  step with rind.der.pkcs8_private_components_spec der as ⟨x, hx⟩
  rcases x with c | err
  · simp only [privateComponentsOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hx]
    apply WP.spec_mono (signing_key_from_unsigned_spec h hheld hifma hfp16 _)
    rintro r hr key rfl
    exact hr
  · simp only [privateComponentsOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hx]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl⟩

/-! ## The key pair -/

theorem rsa_public_key_clone_spec (k : mid.rsa_pub.RsaPublicKey) :
    mid.rsa_pub.RsaPublicKey.Insts.CoreCloneClone.clone k ⦃ r => r = k ⦄ := by
  unfold mid.rsa_pub.RsaPublicKey.Insts.CoreCloneClone.clone
  step with core.array.CloneArray.clone_spec core.clone.CloneU64 k.pre (fun _ _ => rfl) as ⟨a, ha⟩
  cases k
  simp_all [lift, core.clone.impls.CloneUsize.clone, core.clone.impls.CloneU64.clone, WP.spec_ok]

/-- The public key of a key that `PrivKeyIs` the integers `k` is `(n, e)`. -/
theorem public_of_priv {key : mid.rsa_priv.RsaPrivateKey} {k : rind.der.RsaPrivV} (hk : PrivKeyIs key k) :
    KeyLoaded key.public (beNat k.n) (beNat k.e) := by
  obtain ⟨hinv, hn, he, -⟩ := hk
  have hpub := hinv.1
  refine ⟨hpub, hn, he, ?_⟩
  obtain ⟨h2, hk128, hodd, -, -, -, -, -, -, htight, -⟩ := hpub
  rw [← hn]
  apply used_of_tight
  · omega
  · have := wordsNat_lt' (lowWords key.public.nInt key.public.nInt.used)
    rwa [lowWords_length _ (by simpa using hk128)] at this
  · exact Or.inr htight

/-- `KeyPair::from_pkcs8`: refused unless `der` is PKCS#8 DER of an RSA
private key, as `pkcs8PrivateComponents` decodes it, and otherwise, if it
loads, the private key its integers are, with its public key the `(n, e)` it
holds. Loading writes no encoding of the public key. -/
theorem rsa_key_pair_from_pkcs8_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns) (hfp16 : ∀ t, ∃ b, low.x86_64.cpu.HaveAvx512ForRsa.fp16 t = ok b)
    (der : Slice U8) :
    high.signature.rsa.KeyPair.from_pkcs8 der ⦃ r => match rind.der.pkcs8PrivateComponents der.val with
      | none => ∃ e, r = .Err e
      | some k => ∀ kp, r = .Ok kp →
          PrivKeyIs kp.key k ∧ KeyLoaded kp.«public».key (beNat k.n) (beNat k.e) ⦄ := by
  unfold high.signature.rsa.KeyPair.from_pkcs8
  step with signing_key_from_pkcs8_der_spec h hheld hifma hfp16 der as ⟨r, hr⟩
  rcases hdec : rind.der.pkcs8PrivateComponents der.val with _ | k <;> simp only [hdec] at hr ⊢
  · obtain ⟨e, rfl⟩ := hr
    simp [WP.spec_ok]
  · rcases r with key | err
    · unfold high.signature.rsa.KeyPair.new high.rsa.SigningKey.public_key
        mid.rsa_priv.RsaPrivateKey.public_key
      step with new_public_spec h
      step with rsa_public_key_clone_spec key.public as ⟨pk, hpk⟩
      simp only [high.signature.rsa.PublicKey.from_key, bind_ok, WP.spec_ok]
      rintro kp hkp
      simp only [core.result.Result.Ok.injEq] at hkp
      subst hkp
      have hk := hr key rfl
      refine ⟨hk, ?_⟩
      show KeyLoaded pk _ _
      rw [hpk]
      exact public_of_priv hk
    · simp [WP.spec_ok]

end rind.x86_64
