module
public import Rind.RsaSignLemmas
public import Rind.X86_64.RsaPrivKey
public import Rind.X86_64.RsaPadding
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# RSA signing on x86_64

`SigningKey`'s RSASSA-PKCS1-v1_5 and RSASSA-PSS signing with SHA-2 are RFC
8017's RSASSA-PKCS1-V1_5-SIGN and RSASSA-PSS-SIGN, as `Rind.Rsa` transliterates
them, with RSASP1 by the CRT, for a key meeting `PrivKeyInv`, the values
`RsaPrivateKey::new` computes. `encode_pss_sig` is EMSA-PSS-ENCODE over any
hash meeting `HashSpec` and any random source whose draws return, for the salt
the source drew, which the functional spec leaves out. Both schemes refuse
when `private_op`'s fault check fails because RSASP1's result raised to `e`
modulo `n` differs from the encoded message's representative. PSS rejects
`emLen < hLen + sLen + 2` before drawing the salt and also reports a failed
draw. Only the draw into the zero-initialized message buffer needs to return.

Key loading is `Rind.X86_64.RsaLoad`'s.
-/

namespace rind.x86_64

open rind.x86_64.rsa

/-- What signing returns for the encoded message `EM` with `key`: RSASP1 of
`EM`'s representative by the CRT, as the modulus's `k` octets, which
`private_op`'s fault check found raised to `e` modulo `n` is that
representative, or `Fault` where it is not. -/
def SignedAs (key : mid.rsa_priv.RsaPrivateKey) (EM : List U8) :
    core.result.Result (Slice U8) error.Error → Prop
  | .Ok s => i2osp (keyRsasp1 key (beNat EM)) (octetLen (keyN key)) = some (bv s.val) ∧
      keyRsasp1 key (beNat EM) ^ key.public.e.val % keyN key = beNat EM
  | .Err e => e = .Fault ∧ keyRsasp1 key (beNat EM) ^ key.public.e.val % keyN key ≠ beNat EM

/-- The indexed loop shared by `to_bytes` and `to_bytes_asn1` writes the low
`i` words at the back, preserving any prefix before the first word. -/
theorem to_bytes_loop_spec {N : Usize} (words : Std.Array U64 N) (req : Usize) (out0 : Slice U8)
    (iter : core.ops.range.Range Usize) (hreq : 8 * iter.end.val ≤ req.val) (hlen : out0.length = req.val)
    (hN : iter.end.val ≤ N.val) (hstart : iter.start.val ≤ iter.end.val) (out : Slice U8)
    (hinv : out.length = req.val ∧ ∃ L : List U8, L.length = 8 * iter.start.val ∧
      out.val = out0.val.take (req.val - 8 * iter.start.val) ++ L ∧
      beNat L = wordsNat (words.val.take iter.start.val)) :
    low.posint.PosInt.to_bytes_loop iter words req out ⦃ o =>
      o.length = req.val ∧ ∃ L, o.val = out0.val.take (req.val - 8 * iter.end.val) ++ L ∧
        beNat L = wordsNat (words.val.take iter.end.val) ⦄ := by
  unfold low.posint.PosInt.to_bytes_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x : core.ops.range.Range Usize × Slice U8 => x.1.end = iter.end ∧ x.1.start.val ≤ x.1.end.val ∧
      x.2.length = req.val ∧ ∃ L : List U8, L.length = 8 * x.1.start.val ∧
      x.2.val = out0.val.take (req.val - 8 * x.1.start.val) ++ L ∧
      beNat L = wordsNat (words.val.take x.1.start.val))
  · rintro ⟨it, o⟩ ⟨he, hs, hol, L, hL, ho, hLv⟩
    simp only at he hs hol hL ho hLv
    have h2 : it.end.val = iter.end.val := by rw [he]
    unfold low.posint.PosInt.to_bytes_loop.body
    step as ⟨op, iter1, hop, hend1⟩
    cases op with
    | none =>
      have : it.start.val = iter.end.val := by
        split at hop
        · simp at hop
        · omega
      rw [this] at hLv hL ho
      simp only [WP.spec_ok]
      exact ⟨hol, L, ho, hLv⟩
    | some i =>
      have hlt : it.start.val < it.end.val := by
        by_contra hc; simp [hc] at hop
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hop
      obtain ⟨rfl, hst⟩ := hop
      have h3 : iter1.end.val = it.end.val := by rw [hend1]
      have hwl : words.val.length = N.val := by simp
      have hoL : o.length = o.val.length := rfl
      have h0L : out0.length = out0.val.length := rfl
      step as ⟨i1, hi1⟩
      step as ⟨e, he1⟩
      step as ⟨i2, hi2⟩
      step as ⟨s, back, hs1, hs2, hback⟩
      step as ⟨w, hw⟩
      step as ⟨a1, ha1⟩
      step as ⟨s1, hs1v⟩
      step as ⟨s2, hs2v⟩
      have hbl : s1.val.length = 8 := by simp [hs1v, ha1]
      have hs1' : s1.val = w.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) := by simp [hs1v, ha1]
      refine ⟨by rw [hend1, he], by omega, by simp [hback, hs2v]; omega,
        ⟨s1.val ++ L, by simp [hbl, hL, hst]; ring, ?_, ?_⟩, by omega⟩
      · rw [hback, hs2v]
        rw [Slice.setSlice!_val]
        have hsplit := take_eq_take_append_slice out0.val i2.val e.val (by omega)
        have hA : (out0.val.take i2.val).length = i2.val := by simp; omega
        have hset := setSlice!_append (out0.val.take i2.val) (out0.val.slice i2.val e.val) L s1.val
          (by rw [hbl, length_slice _ _ _ (by omega)]; omega)
        rw [hA] at hset
        rw [ho, show req.val - 8 * it.start.val = e.val by omega, hsplit, hset, hst,
          show req.val - 8 * (it.start.val + 1) = i2.val by omega]
        simp
      · rw [beNat_append, hLv, hL, hst, List.take_add_one, wordsNat_append,
          List.getElem?_eq_getElem (by omega)]
        rw [hs1', beNat_toBEBytes, hw]
        simp [wordsNat, List.length_take, hwl, show min it.start.val N.val = it.start.val by omega]
        rw [show (256 : Nat) ^ (8 * it.start.val) = 2 ^ (64 * it.start.val) by
          rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul]; ring_nf]
        ring
  · exact ⟨rfl, hstart, hinv⟩

/-- `to_bytes` writes a number of at most `N` words as `8 used` big-endian
bytes, given room for them. -/
private theorem to_bytes_spec {N : Usize} (p : low.posint.PosInt N) (out : Slice U8) (hN : p.used.val ≤ N.val)
    (hlen : 8 * p.used.val ≤ out.length) :
    low.posint.PosInt.to_bytes p out ⦃ r _ => ∃ s, r = .Ok s ∧ s.length = 8 * p.used.val ∧
      beNat s.val = wordsNat (p.words.val.take p.used.val) ⦄ := by
  unfold low.posint.PosInt.to_bytes
  step as ⟨req, hreq⟩
  have hle : req ≤ out.length := by scalar_tac
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, hle, ↓reduceIte]
  have hl0 : (Slice.from (out.val.slice 0 req.val) (by scalar_tac) : Slice U8).length = req.val := by
    simp [Slice.length]; scalar_tac
  step with to_bytes_loop_spec p.words req _ { start := 0#usize, «end» := p.used } (by simp [hreq]; omega) hl0
    (by simpa using hN) (by simp) _ ⟨hl0, [], by simp, by simp, by simp [beNat, leNat, wordsNat_nil]⟩
    as ⟨o, hol, L, ho, hov⟩
  refine ⟨o, rfl, by omega, ?_⟩
  rw [ho, show req.val - 8 * p.used.val = 0 by omega]
  simpa using hov

/-- `i2osp` reads its excess bytes with the same loop as `from_secret_bytes`. -/
private theorem i2osp_loop_spec (excess : Slice U8) (iter : core.ops.range.Range Usize)
    (hend : iter.end.val = excess.length) (hstart : iter.start.val ≤ iter.end.val) (any : U8)
    (hany : any.val = 0 ↔ ∀ x ∈ excess.val.take iter.start.val, x = 0#u8) :
    high.rsa.i2osp_loop iter excess any ⦃ a => a.val = 0 ↔ ∀ x ∈ excess.val, x = 0#u8 ⦄ := by
  have hloop : high.rsa.i2osp_loop iter excess any =
      low.posint.PosInt.from_secret_bytes_loop0 iter excess any := rfl
  rw [hloop]
  have htake : excess.val.take iter.end.val = excess.val := by
    rw [hend, show excess.length = excess.val.length from rfl, List.take_length]
  simpa only [htake] using from_secret_bytes_loop0_spec excess iter (by rw [hend]) hstart any hany

/-- I2OSP: `i2osp` writes `x` to all of `out` if it fits in that many bytes,
and refuses it otherwise. -/
theorem i2osp_spec (x : RsaInt) (out : Slice U8) (hu : x.used.val ≤ 128) :
    high.rsa.i2osp x out ⦃ r out' =>
      (wordsNat (lowWords x x.used) < 256 ^ out.length →
        r = .Ok () ∧ out'.length = out.length ∧ beNat out'.val = wordsNat (lowWords x x.used)) ∧
      (256 ^ out.length ≤ wordsNat (lowWords x x.used) → r = .Err .WrongLength) ⦄ := by
  unfold high.rsa.i2osp
  step as ⟨s, _p, hs⟩
  have hsl : s.length = 1024 := by
    simp only [Slice.length, hs, Array.repeat_val, List.length_replicate]; rfl
  step with to_bytes_spec x s (by simpa using hu) (by omega) as ⟨r, _q, val, hr, hvl, hvv⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  have hsat := usize_saturating_sub_val val.len out.len
  have hvL : val.length = val.val.length := rfl
  have hoL : out.length = out.val.length := rfl
  simp only [lift]
  step as ⟨excess, bytes1, hel, hbl, hev, hbv⟩
  · rw [hsat]; simp
  rw [hsat] at hel hbl hev hbv
  simp only [Slice.len_val] at hel hbl hev hbv
  step with i2osp_loop_spec excess { start := 0#usize, «end» := excess.len } (by simp) (by simp)
    0#u8 (by simp) as ⟨any, hany⟩
  simp only [low.ct.into_public, bind_ok]
  have hX : wordsNat (lowWords x x.used) = beNat val.val := by rw [hvv]; rfl
  rw [hX]
  have hsplit : beNat val.val = beNat excess.val * 256 ^ bytes1.length + beNat bytes1.val := by
    rw [← beNat_append, hev, hbv, List.take_append_drop]
  have hbl' : bytes1.length = min val.length out.length := by rw [hbl]; omega
  split
  · rename_i hne
    simp only [WP.spec_ok]
    have hne' : any.val ≠ 0 := by
      intro h0
      have : any = 0#u8 := by rw [UScalar.eq_equiv]; simpa using h0
      simp [this] at hne
    have hnz : ∃ y ∈ excess.val, y ≠ 0#u8 := by
      by_contra hc
      push Not at hc
      exact hne' (hany.mpr hc)
    have hpos := beNat_pos _ hnz
    have hbo : bytes1.length = out.length := by
      have : 0 < excess.val.length := by
        obtain ⟨y, hy, _⟩ := hnz; exact List.length_pos_of_mem hy
      have : excess.length = excess.val.length := rfl
      omega
    refine ⟨fun hlt => ?_, fun _ => rfl⟩
    exfalso
    rw [hsplit, hbo] at hlt
    have := Nat.mul_le_mul_right (256 ^ out.length) hpos
    omega
  · rename_i heq
    have hz : any.val = 0 := by simpa [UScalar.eq_equiv] using heq
    have hall := hany.mp hz
    have hex0 : beNat excess.val = 0 := beNat_zeros _ hall
    have hlt : beNat val.val < 256 ^ out.length := by
      rw [hsplit, hex0, zero_mul, zero_add]
      calc beNat bytes1.val < 256 ^ bytes1.val.length := beNat_lt _
        _ ≤ 256 ^ out.length := Nat.pow_le_pow_right (by norm_num) (by
          have : bytes1.length = bytes1.val.length := rfl; omega)
    step as ⟨i7, hi7⟩
    step as ⟨zv, vs, bk, hz1, hz2, hz3, hz4, hback⟩
    step as ⟨zeroes1, hzl, hzv⟩
    · simp
    have hb7 : bytes1.length = out.length - i7.val := by
      have : bytes1.len.val = bytes1.length := rfl
      have : out.len.val = out.length := rfl
      omega
    step as ⟨value1, hval1⟩
    have hbk := hback zeroes1 value1 (by rw [hzl, hz1]) (by rw [hval1, hb7])
    refine ⟨fun _ => ⟨hbk.2, ?_⟩, fun hge => absurd hlt (by omega)⟩
    rw [hbk.1, hzv, hval1, beNat_append, beNat_zeros _ (by simp), zero_mul, zero_add, hsplit, hex0,
      zero_mul, zero_add]

/-- `to_signature` writes `c`, below `n`, to the first `k` bytes of
`signature`, the modulus's length, given room for them. -/
theorem to_signature_spec (key : high.rsa.SigningKey) (hinv : PubKeyInv key.public) (c : RsaInt)
    (hcu : c.used.val ≤ 128) (hcN : wordsNat (lowWords c c.used) < keyN key)
    (signature : Slice U8) (hroom : octetLen (keyN key) ≤ signature.length) :
    high.rsa.SigningKey.to_signature key c signature ⦃ r sig' =>
      ∃ s, r = .Ok s ∧ s.length = octetLen (keyN key) ∧ beNat s.val = wordsNat (lowWords c c.used) ∧
        sig'.length = signature.length ∧ sig'.val.take s.length = s.val ⦄ := by
  unfold high.rsa.SigningKey.to_signature mid.rsa_priv.RsaPrivateKey.modulus_len_bytes
  step with modulus_len_bytes_spec key.public hinv as ⟨k, hkv⟩
  have hk : k.val ≤ signature.length := by rw [hkv]; exact hroom
  step with get_mut_prefix_spec signature k hk as ⟨prefixResult, back, s1, hr0, hs1l, _, hback⟩
  subst prefixResult
  step with i2osp_spec c s1 hcu as ⟨r, s2, hi, _⟩
  obtain ⟨rfl, hs2l, hs2v⟩ := hi (by rw [hs1l, hkv]; exact lt_octetLen _ _ hcN)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
  rw [hs1l] at hs2l
  refine ⟨s2, rfl, by rw [hs2l, hkv], hs2v, ?_, ?_⟩
  · show (back (some s2)).val.length = signature.val.length
    rw [hback s2 hs2l, List.length_setSlice!]
  · rw [hback s2 hs2l]
    have hfit : s2.val.length ≤ signature.val.length := by
      change s2.length ≤ signature.length
      rw [hs2l]
      exact hk
    have h := take_setSlice! signature.val s2.val 0 (by simpa only [zero_add] using hfit)
    simpa [Slice.length] using h

/-- The CRT's result for a representative below `n` is below `n`. -/
theorem keyRsasp1_lt (key : mid.rsa_priv.RsaPrivateKey) (hinv : PrivKeyInv key) (c : Nat) :
    keyRsasp1 key c < keyN key := by
  obtain ⟨-, -, -, -, -, -, hp1, hq1, hn, -⟩ := hinv
  unfold keyN keyRsasp1
  rw [hn]
  exact rsasp1Crt_lt _ _ _ _ _ _ (by omega) (by omega)

/-- `_sign_pkcs1`, given a buffer at least as long as the modulus, signs the
EMSA-PKCS1-v1_5 encoding of `M`, given its hash and `DigestInfo`. -/
-- BEGIN x86_64
theorem sign_pkcs1_core_spec (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (key : high.rsa.SigningKey) (hinv : PrivKeyInv key)
    (hPn : MontProducts key.public.nInt.used.val)
    (hcrt : key.ifma.w = 0#usize → CrtProducts adx key.p.used.val)
-- END x86_64
-- aarch64: theorem sign_pkcs1_core_spec
-- aarch64:     (key : high.rsa.SigningKey) (hinv : PrivKeyInv key)
-- aarch64:     (hcrt : key.p.used.val = 16 ∨ key.p.used.val = 32)
    (signature digest_info hash : Slice U8) (hT : digest_info.length + hash.length + 11 ≤ 128)
    (hroom : octetLen (keyN key) ≤ signature.length) (H : List Byte → List Byte) (M : List Byte)
    (hH : H M = bv hash.val) :
    high.rsa.SigningKey._sign_pkcs1 key signature digest_info hash ⦃ r sig' =>
      ∃ EM : List U8, emsaPkcs1v15Encode H (bv digest_info.val) M (octetLen (keyN key)) = some (bv EM) ∧
        SignedAs key EM r ∧ ∀ s, r = .Ok s → sig'.length = signature.length ∧ sig'.val.take s.length = s.val ⦄ := by
  have hpub := hinv.1
  obtain ⟨-, hk, hodd, -, -, -, -, hs1, hs2, -, -⟩ := hpub
  unfold high.rsa.SigningKey._sign_pkcs1 mid.rsa_priv.RsaPrivateKey.modulus_len_bytes
  step with modulus_len_bytes_spec key.public hinv.1 as ⟨k, hkv⟩
  have hk128 : 128 ≤ k.val := by rw [hkv, octetLen]; omega
  have hk1024 : k.val ≤ 1024 := by rw [hkv, octetLen]; omega
  split
  · rename_i hlt
    exfalso
    have h1 : signature.len.val < k.val := hlt
    have h2 : signature.len.val = signature.length := rfl
    unfold keyN at hroom
    omega
  · step as ⟨m1, _b, hm1, hm1l, _⟩
    step with encode_pkcs1_sig_spec m1 digest_info hash (by omega) as ⟨m2, hm2⟩
    have hm2l : m2.val.length = k.val := by
      rw [hm2]; simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      have : m1.length = k.val := hm1l
      have : digest_info.length = digest_info.val.length := rfl
      have : hash.length = hash.val.length := rfl
      omega
    have hEM : emsaPkcs1v15Encode H (bv digest_info.val) M (octetLen (keyN key)) = some (bv m2.val) := by
      unfold emsaPkcs1v15Encode
      have hTl : (bv digest_info.val ++ H M).length = digest_info.length + hash.length := by
        simp [hH, bv]
      dsimp only
      rw [hTl, ← hkv, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hm2, hm1l, hH, bv_pkcs1]
    have hlt : beNat m2.val < keyN key := by
      rw [← os2ip_bv]
      exact emsaPkcs1v15Encode_lt _ _ _ _ (by unfold keyN; omega) _ hEM
    step with posint_from_bytes_spec m2 (beNat_lt_8192 _ (by omega)) as ⟨r, c, hr, hcu, hcz, hcv, _⟩
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
-- BEGIN x86_64
    step with private_op_spec havx adx hadx hifma key hinv hPn hcrt c hcu hcz as ⟨r1, hr1⟩
-- END x86_64
-- aarch64:     step with private_op_spec key hinv hcrt c hcu as ⟨r1, hr1⟩
    cases r1 with
    | Err e =>
      simp only [PrivateOpResult] at hr1
      rcases hr1 with ⟨-, hge⟩ | ⟨rfl, -, hne⟩
      · exfalso; unfold keyN at hlt; rw [hcv] at hge; omega
      · simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok, bind_tc_ok]
        refine (WP.spec_ok _).mpr ?_
        simp only [WP.uncurry'_pair]
        exact ⟨m2.val, hEM, ⟨rfl, by rw [hcv] at hne; exact hne⟩, fun s h => nomatch h⟩
    | Ok sv =>
      obtain ⟨-, hsu, hsv, hchk⟩ := hr1
      simp only [low.ct.into_public, bind_ok]
      have hsN : wordsNat (lowWords sv sv.used) < keyN key := by
        rw [hsv]; exact keyRsasp1_lt key hinv _
      step with to_signature_spec key hinv.1 sv (by rw [hsu]; exact hk) hsN signature hroom
        as ⟨r2, sig', s, hr2, hsl, hsb, hsig'l, hsig'v⟩
      subst hr2
      refine ⟨m2.val, hEM, ?_, fun s' h => by injection h with h; subst h; exact ⟨hsig'l, hsig'v⟩⟩
      simp only [SignedAs]
      refine ⟨?_, by rw [hcv] at hchk; exact hchk⟩
      rw [← hcv, ← hsv, ← hsb, ← hsl, i2osp_beNat]

/-- The three hashes used by both families of RSA signing statics. -/
inductive RsaHash where
  | sha256 | sha384 | sha512

namespace RsaHash

/-- The hash function in the RFC 8017 encoding. -/
def hash : RsaHash → List Byte → List Byte
  | .sha256 => rind.spec.sha256.hash
  | .sha384 => sha384Bytes
  | .sha512 => sha512Bytes

/-- RFC 8017 Appendix B.1's digest identifier and OCTET STRING header. -/
def info : RsaHash → List Byte
  | .sha256 => digestInfoSha256
  | .sha384 => digestInfoSha384
  | .sha512 => digestInfoSha512

/-- PSS uses a digest-length salt. -/
def len : RsaHash → Usize
  | .sha256 => 32#usize
  | .sha384 => 48#usize
  | .sha512 => 64#usize

/-- The PKCS#1 v1.5 branch of `RsaScheme::signer`. -/
def pkcs1 : RsaHash → high.rsa.SigningKey → Slice U8 → Slice U8 →
    Result (core.result.Result (Slice U8) error.Error × Slice U8)
  | .sha256 => high.rsa.SigningKey.sign_pkcs1_sha256
  | .sha384 => high.rsa.SigningKey.sign_pkcs1_sha384
  | .sha512 => high.rsa.SigningKey.sign_pkcs1_sha512

/-- The PSS branch of `RsaScheme::signer`. -/
def pss : RsaHash → high.rsa.SigningKey → high.rsa.PssSalt → Slice U8 → Slice U8 →
    Result (core.result.Result (Slice U8) error.Error × Slice U8)
  | .sha256 => high.rsa.SigningKey.sign_pss_sha256
  | .sha384 => high.rsa.SigningKey.sign_pss_sha384
  | .sha512 => high.rsa.SigningKey.sign_pss_sha512

/-- A hash contract and the translated PKCS#1 v1.5 entry point that uses it.
Each static supplies only its own proof of the compression function. PSS has
its own contract, so it does not rest on PKCS#1 v1.5's DigestInfo. -/
def Pkcs1Spec (a : RsaHash) : Prop :=
  ∃ (T C S : Type) (inst : high.hash.Hash T C S) (B : Nat)
    (Abs : List U8 → S → Prop) (CAbs : List U8 → C → Prop) (di : Slice U8),
    HashSpec inst a.hash B a.len.val maxInput Abs CAbs ∧
    (bv di.val = a.info ∧ di.length = 19) ∧
    ∀ key out msg, a.pkcs1 key out msg = do
      let _ ← low.entry.Entry.new_secret
      let d ← high.hash.Hash.hash.default inst msg
      let b ← high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref d
      high.rsa.SigningKey._sign_pkcs1 key out di b

/-- A hash contract and the translated PSS entry point that uses it. -/
def PssSpec (a : RsaHash) : Prop :=
  ∃ (T C S : Type) (inst : high.hash.Hash T C S) (B : Nat)
    (Abs : List U8 → S → Prop) (CAbs : List U8 → C → Prop),
    HashSpec inst a.hash B a.len.val maxInput Abs CAbs ∧
    (inst.new ⦃ c => CAbs [] c ⦄) ∧ 0 < a.len.val ∧
    ∀ key salt out msg, a.pss key salt out msg = do
      let _ ← low.entry.Entry.new_secret
      high.rsa.SigningKey._sign_pss inst key salt out msg

theorem pkcs1Spec256 (hb : Sha256Blocks) : Pkcs1Spec .sha256 :=
  ⟨_, _, _, _, _, _, _, _, sha256_hashSpec hb, digestinfo_sha256, fun _ _ _ => rfl⟩

theorem pssSpec256 (hb : Sha256Blocks) : PssSpec .sha256 :=
  ⟨_, _, _, _, _, _, _, sha256_hashSpec hb, sha256_ctx_new_spec, by decide, fun _ _ _ _ => rfl⟩

theorem pkcs1Spec384 (hb : RunsSha512) : Pkcs1Spec .sha384 :=
  ⟨_, _, _, _, _, _, _, _, sha384_hashSpec hb, digestinfo_sha384, fun _ _ _ => rfl⟩

theorem pssSpec384 (hb : RunsSha512) : PssSpec .sha384 :=
  ⟨_, _, _, _, _, _, _, sha384_hashSpec hb, sha384_ctx_new_spec, by decide, fun _ _ _ _ => rfl⟩

theorem pkcs1Spec512 (hb : RunsSha512) : Pkcs1Spec .sha512 :=
  ⟨_, _, _, _, _, _, _, _, sha512_hashSpec hb, digestinfo_sha512, fun _ _ _ => rfl⟩

theorem pssSpec512 (hb : RunsSha512) : PssSpec .sha512 :=
  ⟨_, _, _, _, _, _, _, sha512_hashSpec hb, sha512_ctx_new_spec, by decide, fun _ _ _ _ => rfl⟩

end RsaHash

/-- Each translated PKCS#1 v1.5 signer hashes the message and supplies
the corresponding RFC 8017 DigestInfo. -/
theorem sign_pkcs1_sha2_spec (h : Runs) (a : RsaHash) (hb : a.Pkcs1Spec)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (key : high.rsa.SigningKey) (hinv : PrivKeyInv key)
    (hPn : MontProducts key.public.nInt.used.val)
    (hcrt : key.ifma.w = 0#usize → CrtProducts adx key.p.used.val)
-- END x86_64
-- aarch64:     (key : high.rsa.SigningKey) (hinv : PrivKeyInv key)
-- aarch64:     (hcrt : key.p.used.val = 16 ∨ key.p.used.val = 32)
    (signature message : Slice U8) (hm : message.length ≤ maxInput)
    (hroom : octetLen (keyN key) ≤ signature.length) :
    a.pkcs1 key signature message ⦃ r sig' =>
      ∃ EM : List U8, emsaPkcs1v15Encode a.hash a.info (bv message.val)
          (octetLen (keyN key)) = some (bv EM) ∧
        SignedAs key EM r ∧ ∀ s, r = .Ok s → sig'.length = signature.length ∧ sig'.val.take s.length = s.val ⦄ := by
  obtain ⟨_, _, _, _, _, _, _, di, hs, hdi, hpk⟩ := hb
  rw [hpk]
  step with new_secret_spec h
  have hh := hs.hash_spec message hm
  rw [hs.hash_default] at hh
  step with hh as ⟨d, hdl, hdv⟩
  step with digest_as_ref_spec d as ⟨sh, hshl, hshv⟩
  rw [← hdi.1]
-- BEGIN x86_64
  exact sign_pkcs1_core_spec h.2.2.2 adx hadx hifma key hinv hPn hcrt signature di sh
-- END x86_64
-- aarch64:   exact sign_pkcs1_core_spec key hinv hcrt signature di sh
    (by rw [hdi.2, hshl, hdl]; have := hs.out.2.1; omega) hroom _ (bv message.val) (by rw [hshv, hdv])

/-- `PssSalt::len` is the salt length it names. -/
theorem pss_salt_len_of (salt : high.rsa.PssSalt) (em_len h_len : Usize) (hh : h_len.val ≤ 64)
    (hem : em_len.val ≤ 1024) :
    high.rsa.PssSalt.len salt em_len h_len ⦃ x => x.val = pssSaltLen em_len.val h_len.val salt ∧ x.val ≤ 65535 ⦄ := by
  unfold high.rsa.PssSalt.len
  cases salt with
  | Hash =>
    show (ok h_len : Result Usize) ⦃ x => _ ⦄
    simp only [WP.spec_ok, pssSaltLen]
    exact ⟨trivial, by omega⟩
  | Max =>
    show (do
      let i ← h_len + 2#usize
      ok (core.num.Usize.saturating_sub em_len i) : Result Usize) ⦃ x => _ ⦄
    step as ⟨i, hi⟩
    simp only [pssSaltLen]
    rw [usize_saturating_sub_val, hi]
    omega
  | Len l =>
    show core.convert.IntoFrom.into core.convert.FromUsizeU16 l ⦃ x => _ ⦄
    simp only [core.convert.IntoFrom.into, WP.spec_ok, pssSaltLen, core.convert.num.FromUsizeU16.from_val_eq]
    exact ⟨trivial, by scalar_tac⟩

section
variable {Self C S : Type} {inst : high.hash.Hash Self C S} {H : List Byte → List Byte}
  {B L max : Nat} {Abs : List U8 → S → Prop} {CAbs : List U8 → C → Prop}

/-- `_sign_pss`, given a buffer at least as long as the modulus, refuses a
salt too long for its encoded message and a failed draw, and otherwise signs
the EMSA-PSS encoding of `message` with the salt it reads back from the
buffer the draw filled. -/
theorem sign_pss_core_spec (hs : HashSpec inst H B L max Abs CAbs) (hnew : inst.new ⦃ c => CAbs [] c ⦄)
    (hL : 0 < L) (hmax : 2048 ≤ max) {n : Usize}
    (hd : DrawsAt mid.rng.SystemRandom.Insts.RindMidRngRandomSource n (fun _ => True))
-- BEGIN x86_64
    (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (key : high.rsa.SigningKey) (hinv : PrivKeyInv key)
    (hPn : MontProducts key.public.nInt.used.val)
    (hcrt : key.ifma.w = 0#usize → CrtProducts adx key.p.used.val)
-- END x86_64
-- aarch64:     (key : high.rsa.SigningKey) (hinv : PrivKeyInv key)
-- aarch64:     (hcrt : key.p.used.val = 16 ∨ key.p.used.val = 32)
    (salt : high.rsa.PssSalt) (signature message : Slice U8) (hm : message.length ≤ max)
    (hroom : octetLen (keyN key) ≤ signature.length)
    (hn : pssSaltLen (((keyN key).size - 1 + 7) / 8) L salt = n.val) :
    high.rsa.SigningKey._sign_pss inst key salt signature message ⦃ r sig' =>
      (∃ e, r = .Err e ∧ (e = .RngFailed ∨ (e = .KeyRejected .RsaModulus ∧
        ((keyN key).size - 1 + 7) / 8 < L + pssSaltLen (((keyN key).size - 1 + 7) / 8) L salt + 2))) ∨
      ∃ salt' : List U8, salt'.length = pssSaltLen (((keyN key).size - 1 + 7) / 8) L salt ∧
        ∃ EM : List U8, emsaPssEncode H L (bv message.val) (bv salt') ((keyN key).size - 1) = some (bv EM) ∧
          SignedAs key EM r ∧ ∀ s, r = .Ok s → sig'.length = signature.length ∧ sig'.val.take s.length = s.val ⦄ := by
  have hpub := hinv.1
  obtain ⟨-, hk, hodd, -, -, -, -, -, hs2, -, hbits⟩ := hpub
  have hL64 : L ≤ 64 := hs.out.2.1
  unfold high.rsa.SigningKey._sign_pss mid.rsa_priv.RsaPrivateKey.modulus_len_bytes
  step with modulus_len_bytes_spec key.public hinv.1 as ⟨k, hkv⟩
  split
  · rename_i hlt
    exfalso
    have h1 : signature.len.val < k.val := hlt
    have h2 : signature.len.val = signature.length := rfl
    unfold keyN at hroom
    omega
  · step with hs.hash_spec message hm as ⟨d, hdl, hdv⟩
    unfold mid.rsa_priv.RsaPrivateKey.modulus_len_bits mid.rsa_pub.RsaPublicKey.modulus_len_bits
    simp only [bind_ok]
    step as ⟨em_bits, hemb⟩
    have hemb' : em_bits.val = (keyN key).size - 1 := by rw [hemb, hbits]
    unfold core.num.Usize.div_ceil
    simp only [show ¬ (8#usize).val = 0 by decide, _root_.dite_false, bind_ok]
    step as ⟨em1, _b, hem1, hem1l, _⟩
    have hemL : em1.length = ((keyN key).size - 1 + 7) / 8 := by rw [hem1l, hemb']; omega
    step with digest_as_ref_spec d as ⟨sh, hshl, hshv⟩
    rw [hdl] at hshl
    step with pss_salt_len_of salt em1.len sh.len (by show sh.length ≤ 64; omega)
      (by show em1.length ≤ 1024; rw [hemL]; unfold keyN; omega) as ⟨sl, hslv, hslb⟩
    have hslv' : sl.val = pssSaltLen (((keyN key).size - 1 + 7) / 8) L salt := by
      rw [hslv, show em1.len.val = em1.length from rfl, hemL, show sh.len.val = sh.length from rfl, hshl]
    have hHL := hs.out.2.2.2.2
    have hz : em1.val = List.replicate ((em_bits.val + 7) / 8) 0#u8 := by
      rw [hem1]
      simp only [List.slice, Array.repeat_val, List.drop_zero, Nat.sub_zero, List.take_replicate]
      rw [show (1024#usize).val = 1024 from rfl]
      congr 1
      unfold keyN at hemb'
      omega
    step with encode_pss_sig_spec hs hnew hL hmax _ hd () em1 em_bits (by rw [hemL, hemb'])
      (by rw [hemL]; unfold keyN; omega) sh (bv message.val) (by rw [hshv, hdv]) sl hslb hz (hslv'.trans hn) as ⟨r, em2, hr⟩
    rcases r with ⟨⟩ | e
    · obtain ⟨salt', hsl', henc⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, low.ct.public_slice]
      obtain ⟨hEMl, hEMlt⟩ := emsaPssEncode_lt H L hL hHL _ _ _ _ henc
      rw [bv_length] at hEMl
      have hlt : beNat em2.val < keyN key := by
        rw [← os2ip_bv]
        calc _ < 2 ^ ((keyN key).size - 1) := by rw [← hemb']; exact hEMlt
          _ ≤ keyN key := two_pow_size_le _ (by unfold keyN; omega)
      have hem2L : em2.val.length ≤ 1024 := by rw [hEMl, hemb']; unfold keyN; omega
      step with posint_from_bytes_spec em2 (beNat_lt_8192 _ hem2L) as ⟨r, c, hr, hcu, hcz, hcv, _⟩
      subst hr
      simp only [bind_ok]
-- BEGIN x86_64
      step with private_op_spec havx adx hadx hifma key hinv hPn hcrt c hcu hcz as ⟨r1, hr1⟩
-- END x86_64
-- aarch64:       step with private_op_spec key hinv hcrt c hcu as ⟨r1, hr1⟩
      have henc' : emsaPssEncode H L (bv message.val) (bv salt') ((keyN key).size - 1) = some (bv em2.val) := by
        rw [← hemb']; exact henc
      have hsl'' : salt'.length = pssSaltLen (((keyN key).size - 1 + 7) / 8) L salt := by rw [hsl', hslv']
      cases r1 with
      | Err e =>
        simp only [PrivateOpResult] at hr1
        rcases hr1 with ⟨-, hge⟩ | ⟨rfl, -, hne⟩
        · exfalso; unfold keyN at hlt; rw [hcv] at hge; omega
        · simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok, bind_tc_ok]
          refine (WP.spec_ok _).mpr ?_
          simp only [WP.uncurry'_pair]
          exact Or.inr ⟨salt', hsl'', em2.val, henc', ⟨rfl, by rw [hcv] at hne; exact hne⟩, fun s h => nomatch h⟩
      | Ok sv =>
        obtain ⟨-, hsu, hsv, hchk⟩ := hr1
        simp only [low.ct.into_public, bind_ok]
        have hsN : wordsNat (lowWords sv sv.used) < keyN key := by
          rw [hsv]; exact keyRsasp1_lt key hinv _
        step with to_signature_spec key hinv.1 sv (by rw [hsu]; exact hk) hsN signature hroom
          as ⟨r2, sig', s, hr2, hsl, hsb, hsig'l, hsig'v⟩
        subst hr2
        refine Or.inr ⟨salt', hsl'', em2.val, henc', ?_,
          fun s' h => by injection h with h; subst h; exact ⟨hsig'l, hsig'v⟩⟩
        simp only [SignedAs]
        refine ⟨?_, by rw [hcv] at hchk; exact hchk⟩
        rw [← hcv, ← hsv, ← hsb, ← hsl, i2osp_beNat]
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      refine (WP.spec_ok _).mpr ?_
      simp only [WP.uncurry'_pair]
      left
      refine ⟨e, rfl, ?_⟩
      rcases hr with h | ⟨hl, he⟩
      · exact Or.inl h
      · right; refine ⟨he, ?_⟩; rw [hemL, hslv'] at hl; exact hl

end

/-- Each translated PSS signer uses the selected hash for both the digest
and MGF1. The salt length is checked against the encoded message length. -/
theorem sign_pss_sha2_spec (h : Runs) (a : RsaHash) (hb : a.PssSpec) {n : Usize} (hfill : getrandom.Returns n)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (key : high.rsa.SigningKey) (hinv : PrivKeyInv key)
    (hPn : MontProducts key.public.nInt.used.val)
    (hcrt : key.ifma.w = 0#usize → CrtProducts adx key.p.used.val)
-- END x86_64
-- aarch64:     (key : high.rsa.SigningKey) (hinv : PrivKeyInv key)
-- aarch64:     (hcrt : key.p.used.val = 16 ∨ key.p.used.val = 32)
    (salt : high.rsa.PssSalt) (signature message : Slice U8) (hm : message.length ≤ maxInput)
    (hroom : octetLen (keyN key) ≤ signature.length)
    (hn : pssSaltLen (((keyN key).size - 1 + 7) / 8) a.len.val salt = n.val) :
    a.pss key salt signature message ⦃ r sig' =>
      (∃ e, r = .Err e ∧ (e = .RngFailed ∨ (e = .KeyRejected .RsaModulus ∧
        ((keyN key).size - 1 + 7) / 8 < a.len.val + pssSaltLen (((keyN key).size - 1 + 7) / 8) a.len.val salt + 2))) ∨
      ∃ salt' : List U8, salt'.length = pssSaltLen (((keyN key).size - 1 + 7) / 8) a.len.val salt ∧
        ∃ EM : List U8, emsaPssEncode a.hash a.len.val (bv message.val) (bv salt') ((keyN key).size - 1) =
            some (bv EM) ∧
          SignedAs key EM r ∧ ∀ s, r = .Ok s → sig'.length = signature.length ∧ sig'.val.take s.length = s.val ⦄ := by
  obtain ⟨_, _, _, _, _, _, _, hs, hnew, hlen, hpss⟩ := hb
  rw [hpss]
  step with new_secret_spec h
  exact sign_pss_core_spec hs hnew hlen maxInput_ge (system_draws_at hfill)
-- BEGIN x86_64
    h.2.2.2 adx hadx hifma key hinv hPn hcrt salt signature message hm hroom hn
-- END x86_64
-- aarch64:     key hinv hcrt salt signature message hm hroom hn

/-- A public key meeting `PubKeyInv` is the RSA public key its modulus and
exponent are, in exactly the modulus's words. -/
theorem keyLoaded_of_inv (key : mid.rsa_pub.RsaPublicKey) (hinv : PubKeyInv key) :
    KeyLoaded key (wordsNat (lowWords key.nInt key.nInt.used)) key.e.val := by
  refine ⟨hinv, rfl, rfl, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbits⟩ := hinv
  change key.wU.val = _
  rw [wU_val, hbits]

end rind.x86_64
