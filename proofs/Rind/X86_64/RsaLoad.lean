module
public import Rind.X86_64.RsaDispatch
public import Rind.X86_64.RsaPrivKey
public import Rind.X86_64.RsaIfma
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# RSA key pairs loaded

The signature API's `rsa::KeyPair::from_pkcs8`, `from_pkcs1`, and
`from_components`, as `RsaDispatch.lean` models them over the translated
`SigningKey::from_pkcs8_der`, `from_pkcs1_der`, and `from_components`. The
DER loaders are refused unless their DER decodes, as `Rind.Der.Keys`'s
`pkcs8PrivateComponents` or `privateComponents` states: they accept only
DER's encoding of a two-prime `RSAPrivateKey` of nonnegative integers, bare
or, for PKCS#8, in a container, v1 (RFC 5208's) or v2 (RFC 5958's
`OneAsymmetricKey`) without its public-key field, naming `rsaEncryption`,
`id-RSAES-OAEP`, or `id-ea-rsa` with `NULL` parameters, its `attributes`
opaque octets under their tag and length. Each loads exactly when the
decoded integers meet `CanLoad`. For a loaded pair, `RsaKeyPairOfV` gives
both `CanLoad` and the `RsaKeyPairOf` that `RsaDispatch.lean`'s signing
theorems take. The pair holds the decoded big-endian integers, meeting
RFC 8017's relations, and its own public key `(n, e)`.
`PublicKey::from_key` leaves that key's PKCS#1 encoding to its first use.

The exponent must fit in eight bytes. For each other integer it is the
value that must fit: leading zeroes cost no bits. `PrivKeyOk` states the
widths and arithmetic checks, including the CRT relations that guarantee
the reduced exponents and inverse fit their respective primes.
-/

namespace rind.x86_64

open PrivKey

/-! ## Reading the integers -/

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
      | .Err _ => ¬ beNat bytes.val < 2 ^ (64 * N.val) ⦄ := by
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
      have hzero := hhigh.mp hz'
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
        exact beNat_drop_zeros _ _ hzero
      rw [← hdrop]
      exact fill_post r1 b1.val hv _ (by simp [UScalar.ofNatCore_val_eq]) (by omega)
    · rename_i hnz
      simp only [WP.spec_ok]
      have hnz' : ∃ x ∈ bytes.val.take excess.val, x ≠ 0#u8 := by
        by_contra! hall
        have : high = 0#u8 := by rw [UScalar.eq_equiv]; exact hhigh.mpr hall
        simp [this] at hnz
      have hl : (bytes.val.drop excess.val).length = 8 * N.val := by
        rw [List.length_drop, ← hbl]
        scalar_tac
      have hpos := beNat_pos _ hnz'
      intro hlt
      have hsplit := beNat_append (bytes.val.take excess.val) (bytes.val.drop excess.val)
      rw [List.take_append_drop, hl, show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul,
        show 8 * (8 * N.val) = 64 * N.val by omega] at hsplit
      have := Nat.mul_le_mul_right (2 ^ (64 * N.val)) hpos
      omega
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

/-- An RSA modulus's 128 words, as a constant: a `128#usize` in a theorem's
statement leaves its bound's proof for later, so a `match` on a `PosInt 128#usize`
result would bind a variable whose type still holds that proof. -/
abbrev rsaWords : Usize := 128#usize

/-- `from_bytes` returns, refusing a number of `2^8192` or more, and a value
it reads is the number its big-endian bytes encode. -/
theorem posint_from_bytes_any_spec (bytes : Slice U8) :
    low.posint.PosInt.from_bytes rsaWords bytes ⦃ r => match r with
      | .Ok p => p.used.val ≤ 128 ∧ Clean p ∧ wordsNat (lowWords p p.used) = beNat bytes.val ∧
          (p.used.val = 0 ∨ 2 ^ (64 * (p.used.val - 1)) ≤ beNat bytes.val)
      | .Err _ => ¬ beNat bytes.val < 2 ^ 8192 ⦄ := by
  by_cases hlen : beNat bytes.val < 2 ^ 8192
  · apply WP.spec_mono (posint_from_bytes_spec bytes hlen)
    rintro r ⟨p, rfl, hu, hz, hv, htop⟩
    refine ⟨hu, ?_, hv, htop⟩
    unfold Clean
    have hsplit := wordsNat_take_drop p.words.val p.used.val
    unfold lowWords at hv ⊢
    conv_lhs => rw [hsplit]
    rw [hz]; simp
  · unfold low.posint.PosInt.from_bytes low.posint.PosInt.zero
    simp only [rsaWords]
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
      | .Err _ => ¬ beNat x.val < 2 ^ (64 * N.val) ⦄ := by
  unfold high.rsa.SigningKey.from_unsigned.secret
  step with from_secret_bytes_any_spec N hN x as ⟨r, hr⟩
  cases r <;> simp only [WP.spec_ok] <;> exact hr

/-- A private key's components as `Rind.Der.Keys` reads them: each slice's
bytes. -/
def privV (c : high.rsa.Components) : rind.der.RsaPrivV :=
  ⟨c.n.val, c.e.val, c.d.val, c.p.val, c.q.val, c.dp.val, c.dq.val, c.qi.val⟩

/-- The decoded integers that load. The exponent alone has a byte limit
independent of its value. -/
def CanLoad (k : rind.der.RsaPrivV) : Prop :=
  k.e.length ≤ 8 ∧ PrivKeyOk (beNat k.n) (beNat k.p) (beNat k.q) (beNat k.d) (beNat k.dp)
    (beNat k.dq) (beNat k.qi) (beNat k.e)

/-- `key` is the private key whose big-endian integers `k` holds: it meets
`PrivKeyInv`, which the private operation takes, holds them, works at the
wider prime's width, they meet RFC 8017's relations, `CrtRelations`, and
the public key `(n, e)` meets `KeyOk` with `e` in at most eight bytes. -/
def PrivKeyIs (key : mid.rsa_priv.RsaPrivateKey) (k : rind.der.RsaPrivV) : Prop :=
  PrivKeyInv key ∧ wordsNat (lowWords key.public.nInt key.public.nInt.used) = beNat k.n ∧
    key.public.e.val = beNat k.e ∧
    wordsNat (lowWords key.p key.p.used) = beNat k.p ∧ wordsNat (lowWords key.q key.p.used) = beNat k.q ∧
    wordsNat (lowWords key.d key.d.used) = beNat k.d ∧
    wordsNat (lowWords key.dp key.dp.used) = beNat k.dp ∧
    wordsNat (lowWords key.dq key.dq.used) = beNat k.dq ∧
    wordsNat (lowWords key.iqmp key.p.used) = beNat k.qi ∧
    key.p.used.val = keyWords (beNat k.p) (beNat k.q) ∧
    CanLoad k

/-- A private key meeting `PrivKeyInv` whose modulus and exponent are `N`
and `E` has the public key `(N, E)`. -/
theorem public_loaded {key : mid.rsa_priv.RsaPrivateKey} {N E : Nat} (hinv : PrivKeyInv key)
    (hn : wordsNat (lowWords key.public.nInt key.public.nInt.used) = N) (he : key.public.e.val = E) :
    KeyLoaded key.public N E := by
  have hpub := hinv.1
  refine ⟨hpub, hn, he, ?_⟩
  obtain ⟨h2, hk128, hodd, -, -, -, -, -, -, htight, -⟩ := hpub
  rw [← hn]
  apply used_of_tight
  · omega
  · have := wordsNat_lt' (lowWords key.public.nInt key.public.nInt.used)
    rwa [lowWords_length _ (by simpa using hk128)] at this
  · exact Or.inr htight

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

/-- `SigningKey::from_unsigned` loads exactly `CanLoad`, given Montgomery
products at the wider prime's width. -/
theorem signing_key_from_unsigned_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns)
    (c : high.rsa.Components) (hP : MontProducts (keyWords (beNat c.p.val) (beNat c.q.val))) :
    high.rsa.SigningKey.from_unsigned c ⦃ r => match r with
      | .Ok key => PrivKeyIs key (privV c)
      | .Err _ => ¬ CanLoad (privV c) ⦄ := by
  unfold high.rsa.SigningKey.from_unsigned
  step with posint_from_bytes_any_spec c.n as ⟨r, hr⟩
  rcases r with n | _
  swap
  · simp only [error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok, WP.spec_ok]
    exact fun ok => hr (Nat.size_le.mp ok.2.pub.2.2.1)
  obtain ⟨hnu, -, hnv, -⟩ := hr
  step with public_exponent_spec c.e as ⟨r1, hr1a, hr1b⟩
  by_cases he : c.e.length ≤ 8
  swap
  · obtain ⟨err, rfl⟩ := hr1b (by omega)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact residual_err _ _ (fun _ ok => he ok.1)
  obtain ⟨e, rfl, hev⟩ := hr1a he
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with secret_spec 64#usize eight_mul_64 c.p _ as ⟨r2, hr2⟩
  rcases r2 with p | _
  swap
  · simp only [bind_ok]
    exact residual_kfe _ _ (fun _ ok => hr2 (Nat.size_le.mp ok.2.pMax))
  obtain ⟨hpu, hpc, hpv⟩ := hr2
  simp only [bind_ok]
  step with secret_spec 64#usize eight_mul_64 c.q _ as ⟨r3, hr3⟩
  rcases r3 with q | _
  swap
  · simp only [bind_ok]
    exact residual_kfe _ _ (fun _ ok => hr3 (Nat.size_le.mp ok.2.qMax))
  obtain ⟨hqu, hqc, hqv⟩ := hr3
  simp only [bind_ok]
  step with secret_spec 128#usize eight_mul_128 c.d _ as ⟨r4, hr4⟩
  rcases r4 with d | _
  swap
  · simp only [bind_ok]
    exact residual_kfe _ _ (fun _ ok => hr4 (Nat.size_le.mp ok.2.dMax))
  obtain ⟨hdu, -, hdv⟩ := hr4
  simp only [bind_ok]
  step with secret_spec 64#usize eight_mul_64 c.dp _ as ⟨r5, hr5⟩
  rcases r5 with dp | _
  swap
  · simp only [bind_ok]
    exact residual_kfe _ _ (fun _ ok => hr5 (ok.2.fits.1.trans (Nat.size_le.mp ok.2.pMax)))
  obtain ⟨hdpu, hdpc, hdpv⟩ := hr5
  simp only [bind_ok]
  step with secret_spec 64#usize eight_mul_64 c.dq _ as ⟨r6, hr6⟩
  rcases r6 with dq | _
  swap
  · simp only [bind_ok]
    exact residual_kfe _ _ (fun _ ok => hr6 (ok.2.fits.2.1.trans (Nat.size_le.mp ok.2.qMax)))
  obtain ⟨hdqu, hdqc, hdqv⟩ := hr6
  simp only [bind_ok]
  step with secret_spec 64#usize eight_mul_64 c.qi _ as ⟨r7, hr7⟩
  rcases r7 with iqmp | _
  swap
  · simp only [bind_ok]
    exact residual_kfe _ _ (fun _ ok => hr7 (ok.2.fits.2.2.trans (Nat.size_le.mp ok.2.pMax)))
  obtain ⟨hiu, hic, hiv⟩ := hr7
  simp only [bind_ok]
  step with rsa_private_key_new_spec h hheld hifma p q dp dq iqmp d n e hpu hqu hdpu hdqu hiu hdu hnu
    hpc hqc hdpc hdqc hic (by rw [hpv, hqv]; exact hP) as ⟨r8, hr8⟩
  rcases r8 with key | _
  swap
  · simp only [bind_ok]
    simp only at hr8
    rw [hpv, hqv, hdv, hdpv, hdqv, hiv, hnv, hev] at hr8
    exact residual_err _ _ (fun _ ok => hr8 ok.2)
  simp only [bind_ok, WP.spec_ok]
  obtain ⟨hinv, hn, he', hpw, hp, hq, hd, hdp, hdq, hi, hok⟩ := hr8
  rw [hpv, hqv, hdv, hdpv, hdqv, hiv, hnv, hev] at hok
  rw [hpv, hqv] at hpw
  exact ⟨hinv, hn.trans hnv, by rw [he', hev]; rfl, hp.trans hpv, hq.trans hqv, hd.trans hdv, hdp.trans hdpv,
    hdq.trans hdqv, hi.trans hiv, hpw, he, hok⟩

/-- `SigningKey::from_components`: refused if `n` or `e` has a leading zero
byte, and otherwise, if it loads, the key its big-endian components are,
given Montgomery products at the wider prime's width. -/
theorem signing_key_from_components_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns)
    (c : high.rsa.Components) (hP : MontProducts (keyWords (beNat c.p.val) (beNat c.q.val))) :
    high.rsa.SigningKey.from_components c ⦃ r => ∀ key, r = .Ok key → PrivKeyIs key (privV c) ⦄ := by
  unfold high.rsa.SigningKey.from_components
  step with new_secret_spec h
  simp only [core.slice.Slice.first, core.option.Option.Insts.CoreCmpPartialEqOption.eq, bind_ok]
  apply WP.spec_bind (Pₘ := fun _ => True)
  · split <;> simp_all [core.cmp.impls.PartialEqShared.eq]
  intro b _
  split
  · simp [error.Error.Insts.CoreConvertFromKeyFormatError.from]
  apply WP.spec_bind (Pₘ := fun _ => True)
  · split <;> simp_all [core.cmp.impls.PartialEqShared.eq]
  intro b1 _
  split
  · simp [error.Error.Insts.CoreConvertFromKeyFormatError.from]
  apply WP.spec_mono (signing_key_from_unsigned_spec h hheld hifma c hP)
  rintro r hr key rfl
  exact hr

/-- What a signing-key loader returns for `der`, whose integers `decode`
reads. It loads exactly when decoding succeeds and `CanLoad` holds. -/
def SigningKeyLoad (decode : List U8 → Option rind.der.RsaPrivV) (der : List U8)
    (r : core.result.Result high.rsa.SigningKey error.Error) : Prop :=
  match decode der with
  | none => ∃ e, r = .Err e
  | some k => match r with
    | .Ok key => PrivKeyIs key k
    | .Err _ => ¬ CanLoad k

/-- The DER loaders' tail: `from_unsigned` of the components `decode` gave. -/
theorem signing_key_from_der_tail (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns) (decode : List U8 → Option rind.der.RsaPrivV) (der : List U8)
    (hP : ∀ k, decode der = some k → MontProducts (keyWords (beNat k.p) (beNat k.q)))
    (x : core.result.Result rind.der.high.rsa.Components rind.der.error.Error)
    (hx : match x with
      | .Ok c => decode der = some (rind.der.componentsV c)
      | .Err _ => decode der = none) :
    (match privateComponentsOfDer x with
      | .Ok c => high.rsa.SigningKey.from_unsigned c
      | .Err e => ok (.Err e)) ⦃ r => SigningKeyLoad decode der r ⦄ := by
  rcases x with c | err
  · let c' : high.rsa.Components := ⟨c.n, c.e, c.d, c.p, c.q, c.dp, c.dq, c.qi⟩
    have hv : rind.der.componentsV c = privV c' := rfl
    have hx' : decode der = some (privV c') := by rw [← hv]; exact hx
    have hP' : MontProducts (keyWords (beNat c'.p.val) (beNat c'.q.val)) := by
      have := hP _ hx'
      simp only [privV] at this
      exact this
    show high.rsa.SigningKey.from_unsigned c' ⦃ r => SigningKeyLoad decode der r ⦄
    apply WP.spec_mono (signing_key_from_unsigned_spec h hheld hifma c' hP')
    rintro r hr
    unfold SigningKeyLoad
    rw [hx']
    exact hr
  · have hx' : decode der = none := hx
    simp only [privateComponentsOfDer, WP.spec_ok]
    unfold SigningKeyLoad
    rw [hx']
    exact ⟨_, rfl⟩

/-- `SigningKey::from_pkcs8_der`: refused unless its DER decodes, as
`pkcs8PrivateComponents` states, and its integers meet `CanLoad`, given
Montgomery products at their wider prime's width. -/
theorem signing_key_from_pkcs8_der_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns) (der : Slice U8)
    (hP : ∀ k, rind.der.pkcs8PrivateComponents der.val = some k →
      MontProducts (keyWords (beNat k.p) (beNat k.q))) :
    high.rsa.SigningKey.from_pkcs8_der der ⦃ r =>
      SigningKeyLoad rind.der.pkcs8PrivateComponents der.val r ⦄ := by
  unfold high.rsa.SigningKey.from_pkcs8_der
  step with new_secret_spec h
  unfold high.rsa.pkcs8_private_components
  step with rind.der.pkcs8_private_components_spec der as ⟨x, hx⟩
  have := signing_key_from_der_tail h hheld hifma _ _ hP x hx
  rcases x with c | err <;>
    simpa only [privateComponentsOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok] using this

/-- `SigningKey::from_pkcs1_der` loads exactly when `privateComponents`
decodes the DER and its integers meet `CanLoad`, given Montgomery products
at their wider prime's width. -/
theorem signing_key_from_pkcs1_der_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns) (der : Slice U8)
    (hP : ∀ k, rind.der.privateComponents der.val = some k →
      MontProducts (keyWords (beNat k.p) (beNat k.q))) :
    high.rsa.SigningKey.from_pkcs1_der der ⦃ r =>
      SigningKeyLoad rind.der.privateComponents der.val r ⦄ := by
  unfold high.rsa.SigningKey.from_pkcs1_der
  step with new_secret_spec h
  unfold high.rsa.private_components
  step with rind.der.private_components_spec der as ⟨x, hx⟩
  have := signing_key_from_der_tail h hheld hifma _ _ hP x hx
  rcases x with c | err <;>
    simpa only [privateComponentsOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok] using this

/-! ## The key pair -/

theorem rsa_public_key_clone_spec (k : mid.rsa_pub.RsaPublicKey) :
    mid.rsa_pub.RsaPublicKey.Insts.CoreCloneClone.clone k ⦃ r => r = k ⦄ := by
  unfold mid.rsa_pub.RsaPublicKey.Insts.CoreCloneClone.clone
  step with core.array.CloneArray.clone_spec core.clone.CloneU64 k.pre (fun _ _ => rfl) as ⟨a, ha⟩
  cases k
  simp_all [lift, core.clone.impls.CloneUsize.clone, core.clone.impls.CloneU64.clone, WP.spec_ok]

/-- `kp` holds the big-endian integers of `k`, and `k` meets `CanLoad`. -/
abbrev RsaKeyPairOfV (kp : high.signature.rsa.KeyPair) (k : rind.der.RsaPrivV) : Prop :=
  RsaKeyPairOf kp (beNat k.n) (beNat k.e) (beNat k.d) (beNat k.p) (beNat k.q) (beNat k.dp) (beNat k.dq)
    (beNat k.qi) ∧ CanLoad k

/-- `KeyPair::new` of a key that `PrivKeyIs` the integers `k` returns the key
pair of them, with its own public key, which meets `KeyOk`. It writes no
encoding of the public key. -/
theorem rsa_key_pair_new_spec (h : Runs) (key : high.rsa.SigningKey) (k : rind.der.RsaPrivV)
    (hk : PrivKeyIs key k) :
    high.signature.rsa.KeyPair.new key ⦃ r => ∃ kp, r = .Ok kp ∧ RsaKeyPairOfV kp k ⦄ := by
  unfold high.signature.rsa.KeyPair.new high.rsa.SigningKey.public_key
    mid.rsa_priv.RsaPrivateKey.public_key
  step with new_public_spec h
  step with rsa_public_key_clone_spec key.public as ⟨pk, hpk⟩
  simp only [high.signature.rsa.PublicKey.from_key, bind_ok, WP.spec_ok]
  subst hpk
  obtain ⟨hinv, hn, he, hp, hq, hd, hdp, hdq, hi, hpw, hok⟩ := hk
  exact ⟨_, rfl, ⟨hinv, rfl, public_loaded hinv hn he, hd, hp, hq, hdp, hdq, hi, hpw, hok.2.crt⟩, hok⟩

/-- A DER key pair loads exactly when its decoding succeeds and its
integers meet `CanLoad`. It holds those integers and its own public key. -/
def KeyPairLoad (decode : List U8 → Option rind.der.RsaPrivV) (der : List U8)
    (r : core.result.Result high.signature.rsa.KeyPair error.Error) : Prop :=
  match decode der with
  | none => ∃ e, r = .Err e
  | some k => match r with
    | .Ok kp => RsaKeyPairOfV kp k
    | .Err _ => ¬ CanLoad k

/-- A key-pair loader: a signing-key loader, then `KeyPair::new`. -/
theorem rsa_key_pair_load (h : Runs) (decode : List U8 → Option rind.der.RsaPrivV) (der : List U8)
    (m : Result (core.result.Result high.rsa.SigningKey error.Error))
    (hm : m ⦃ r => SigningKeyLoad decode der r ⦄) :
    (do
      let r ← m
      match r with
      | .Ok key => high.signature.rsa.KeyPair.new key
      | .Err e => ok (.Err e)) ⦃ r => KeyPairLoad decode der r ⦄ := by
  step with hm as ⟨r, hr⟩
  unfold SigningKeyLoad at hr
  unfold KeyPairLoad
  rcases hdec : decode der with _ | k <;> simp only [hdec] at hr ⊢
  · obtain ⟨e, rfl⟩ := hr
    simp [WP.spec_ok]
  · rcases r with key | err
    · apply WP.spec_mono (rsa_key_pair_new_spec h key k hr)
      rintro r ⟨kp, rfl, hk⟩
      exact hk
    · simp only [WP.spec_ok]
      exact hr

/-- `KeyPair::from_pkcs8`: refused unless `der` is PKCS#8 DER of an RSA
private key, as `pkcs8PrivateComponents` decodes it, and its integers
meet `CanLoad`. A loaded key pair holds exactly those integers, with
public key `(n, e)`. Loading writes no encoding of the public key. -/
theorem rsa_key_pair_from_pkcs8_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns)
    (hlinux : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
    (der : Slice U8) :
    high.signature.rsa.KeyPair.from_pkcs8 der ⦃ r =>
      KeyPairLoad rind.der.pkcs8PrivateComponents der.val r ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := id h
  exact rsa_key_pair_load h _ _ _ (signing_key_from_pkcs8_der_spec h hheld hifma der
    fun _ _ => mont_products t ht (hlinux t ht))

/-- `KeyPair::from_pkcs1`: refused unless `der` is PKCS#1 `RSAPrivateKey`
DER, as `privateComponents` decodes it, and its integers meet `CanLoad`.
A loaded key pair holds exactly those integers, with public key `(n, e)`.
Loading writes no encoding of the public key. -/
theorem rsa_key_pair_from_pkcs1_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns)
    (hlinux : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
    (der : Slice U8) :
    high.signature.rsa.KeyPair.from_pkcs1 der ⦃ r =>
      KeyPairLoad rind.der.privateComponents der.val r ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := id h
  exact rsa_key_pair_load h _ _ _ (signing_key_from_pkcs1_der_spec h hheld hifma der
    fun _ _ => mont_products t ht (hlinux t ht))

/-- `KeyPair::from_components(&KeyPairComponents { .. })`: a key pair it
returns holds the two-prime RSA private key its big-endian integers are,
which meet RFC 8017's relations but for the primes' primality, and its
public key `(n, e)` meets `KeyOk` with `e` in at most eight bytes, given
Montgomery products at the wider prime's width. -/
theorem rsa_key_pair_from_components_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns)
    (n e d p q dp dq qi : Slice U8) (hP : MontProducts (keyWords (beNat p.val) (beNat q.val))) :
    high.signature.rsa.KeyPair.from_components n e d p q dp dq qi ⦃ r => ∀ kp, r = .Ok kp →
      RsaKeyPairOf kp (beNat n.val) (beNat e.val) (beNat d.val) (beNat p.val) (beNat q.val) (beNat dp.val)
        (beNat dq.val) (beNat qi.val) ∧ e.length ≤ 8 ∧ KeyOk (beNat n.val) (beNat e.val) ⦄ := by
  unfold high.signature.rsa.KeyPair.from_components
  step with signing_key_from_components_spec h hheld hifma { n, e, d, p, q, dp, dq, qi } hP as ⟨r, hr⟩
  rcases r with key | err
  · apply WP.spec_mono (rsa_key_pair_new_spec h key _ (hr key rfl))
    rintro r ⟨kp, rfl, hk, hl, ho⟩ _ heq
    cases heq
    exact ⟨hk, hl, ho.pub⟩
  · simp [WP.spec_ok]

/-- Both RSA-2048 loaders use s2n-bignum's 16-word products for the
benchmark's 1024-bit primes, independently of the Linux build. -/
theorem load_products_1024 (t : low.x86_64.cpu.HaveBmi2Adx)
    (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t)) (k : rind.der.RsaPrivV)
    (hp : (beNat k.p).size = 1024) (hq : (beNat k.q).size = 1024) :
    MontProducts (keyWords (beNat k.p) (beNat k.q)) := by
  have : keyWords (beNat k.p) (beNat k.q) = 16 := by unfold keyWords; omega
  rw [this]
  exact karatsuba_products (some t) hadx rfl (Or.inl rfl)

/-- `KeyPair::from_pkcs1` for RSA-2048 on a CPU with BMI2 and ADX, of DER
whose decoded primes have 1024 bits: as `rsa_key_pair_from_pkcs1_spec`, with
the Montgomery products at their 16 words s2n-bignum's Karatsuba routines,
so without `LinuxBuild`, as `rsa2048_pkcs1_sha256_sign_spec` and
`rsa2048_pss_sha256_sign_spec` take the key pair. -/
theorem rsa2048_key_pair_from_pkcs1_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (der : Slice U8)
    (hprimes : ∀ k, rind.der.privateComponents der.val = some k →
      (beNat k.p).size = 1024 ∧ (beNat k.q).size = 1024) :
    high.signature.rsa.KeyPair.from_pkcs1 der ⦃ r =>
      KeyPairLoad rind.der.privateComponents der.val r ⦄ := by
  refine rsa_key_pair_load h _ _ _ (signing_key_from_pkcs1_der_spec h hheld hifma der fun k hk => ?_)
  exact load_products_1024 t hadx k (hprimes k hk).1 (hprimes k hk).2

/-- `KeyPair::from_pkcs8` for RSA-2048 on BMI2 and ADX with 1024-bit primes,
including refusals, without `LinuxBuild`. -/
theorem rsa2048_key_pair_from_pkcs8_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (der : Slice U8)
    (hprimes : ∀ k, rind.der.pkcs8PrivateComponents der.val = some k →
      (beNat k.p).size = 1024 ∧ (beNat k.q).size = 1024) :
    high.signature.rsa.KeyPair.from_pkcs8 der ⦃ r =>
      KeyPairLoad rind.der.pkcs8PrivateComponents der.val r ⦄ := by
  refine rsa_key_pair_load h _ _ _ (signing_key_from_pkcs8_der_spec h hheld hifma der fun k hk => ?_)
  exact load_products_1024 t hadx k (hprimes k hk).1 (hprimes k hk).2

end rind.x86_64
