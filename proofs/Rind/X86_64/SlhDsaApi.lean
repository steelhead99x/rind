module
public import Rind.X86_64.SlhDsaHt
public import Rind.X86_64.SlhDsaMessage
public import Rind.X86_64.SlhDsaLanes
import Rind.Bytes
@[expose] public section

/-! SLH-DSA's verification against FIPS 205 for every parameter set of
table 2: `mid::slhdsa::verify` is `slh_verify_internal` (algorithm 20), and
the API's `PublicKey::verify` is `slh_verify` (algorithm 24). -/

open Aeneas Aeneas.Std Result rind.spec.slhdsa

namespace rind.x86_64.SlhDsaApi

open rind.x86_64.slhdsa

open mid.slhdsa SlhDsaAddress SlhDsaHash SlhDsaVerify SlhDsaChains SlhDsaHt SlhDsaMessage SlhDsaGlue
  SlhDsaLanes

/-! ## The parameter sets

Aeneas cannot translate a parameter set's `Params` impl (UPSTREAM.md, "Aeneas
cannot translate an auto trait's built-in impl"), so each theorem takes it as
an argument whose constants `Consts` describes, and the API's also its keys'
`ByteArray` impls (`IsBytes`). `admin/prove` checks the trait, the macro that
writes the impls, its rows, whose fields are `Rind/SlhDsa.lean`'s sets' in
order, and the arrays' `ByteArray` impl are still these; `table2` and
`sigLen_eq` check the trait's defaults for `LEN` and `SIG_LEN` give each
set's `len` and signature length:

```rust
pub trait Params: fmt::Debug + Send + Sync + Unpin + UnwindSafe + RefUnwindSafe + 'static {
    /// SHAKE256 rather than SHA-2.
    #[doc(hidden)]
    const SHAKE: bool;
    /// `n`, the hash output length.
    #[doc(hidden)]
    const N: usize;
    /// `h`, the hypertree's height.
    #[doc(hidden)]
    const H: usize;
    /// `d`, the hypertree's layers.
    #[doc(hidden)]
    const D: usize;
    /// `a`, each FORS tree's height.
    #[doc(hidden)]
    const A: usize;
    /// `k`, the FORS trees.
    #[doc(hidden)]
    const K: usize;

    /// `h'`, each XMSS tree's height.
    #[doc(hidden)]
    const HP: usize = Self::H / Self::D;
    /// `len`, the WOTS+ chains per key.
    #[doc(hidden)]
    const LEN: usize = 2 * Self::N + 3;
    /// A FORS signature's length.
    #[doc(hidden)]
    const FORS_LEN: usize = Self::K * (Self::A + 1) * Self::N;
    /// An XMSS signature's length: a WOTS+ signature and an authentication
    /// path.
    #[doc(hidden)]
    const XMSS_LEN: usize = (Self::LEN + Self::HP) * Self::N;
    /// A signature's length.
    #[doc(hidden)]
    const SIG_LEN: usize = Self::N + Self::FORS_LEN + Self::D * Self::XMSS_LEN;

    /// `PK.seed || PK.root`, FIPS 205's public key encoding.
    #[doc(hidden)]
    type PublicKey: ByteArray;
    /// `SK.seed || SK.prf || PK.seed || PK.root`, FIPS 205's private key
    /// encoding.
    #[doc(hidden)]
    type SecretKey: ByteArray;
}

macro_rules! params {
    ($(
        $set:ident: $family:ident, n = $n:literal, h = $h:literal, d = $d:literal,
        a = $a:literal, k = $k:literal, m = $m:literal, sig = $sig:literal;
    )*) => {$(
        impl Params for $set {
            const SHAKE: bool = params!(@shake $family);
            const N: usize = $n;
            const H: usize = $h;
            const D: usize = $d;
            const A: usize = $a;
            const K: usize = $k;
            type PublicKey = [u8; 2 * $n];
            type SecretKey = [u8; 4 * $n];
        }

        // FIPS 205's table 2.
        const _: () = {
            assert!(<$set as Params>::SIG_LEN == $sig);
            assert!(digest_len::<$set>() == $m && $m <= MAX_M);
            assert!($n <= MAX_N && $a <= MAX_A && $k <= MAX_K);
            assert!(<$set as Params>::HP * $d == $h);
            // The trees hash a whole group of lanes at their foot.
            assert!(1 << <$set as Params>::HP >= MAX_LANES && 1 << $a >= MAX_LANES);
            // MGF1's digest takes at most two of SHA-2's blocks.
            assert!($m <= 2 * if $n < 24 { 32 } else { 64 });
        };
    )*};
    (@shake Sha2) => { false };
    (@shake Shake) => { true };
}

params! {
    SlhDsaSha2_128s: Sha2, n = 16, h = 63, d = 7, a = 12, k = 14, m = 30, sig = 7856;
    SlhDsaSha2_128f: Sha2, n = 16, h = 66, d = 22, a = 6, k = 33, m = 34, sig = 17088;
    SlhDsaSha2_192s: Sha2, n = 24, h = 63, d = 7, a = 14, k = 17, m = 39, sig = 16224;
    SlhDsaSha2_192f: Sha2, n = 24, h = 66, d = 22, a = 8, k = 33, m = 42, sig = 35664;
    SlhDsaSha2_256s: Sha2, n = 32, h = 64, d = 8, a = 14, k = 22, m = 47, sig = 29792;
    SlhDsaSha2_256f: Sha2, n = 32, h = 68, d = 17, a = 9, k = 35, m = 49, sig = 49856;
    SlhDsaShake128s: Shake, n = 16, h = 63, d = 7, a = 12, k = 14, m = 30, sig = 7856;
    SlhDsaShake128f: Shake, n = 16, h = 66, d = 22, a = 6, k = 33, m = 34, sig = 17088;
    SlhDsaShake192s: Shake, n = 24, h = 63, d = 7, a = 14, k = 17, m = 39, sig = 16224;
    SlhDsaShake192f: Shake, n = 24, h = 66, d = 22, a = 8, k = 33, m = 42, sig = 35664;
    SlhDsaShake256s: Shake, n = 32, h = 64, d = 8, a = 14, k = 22, m = 47, sig = 29792;
    SlhDsaShake256f: Shake, n = 32, h = 68, d = 17, a = 9, k = 35, m = 49, sig = 49856;
}

impl<const LEN: usize> ByteArray for [u8; LEN] {
    fn zeroed() -> Self {
        [0; LEN]
    }
}

```
-/

/-- `inst`'s constants are those of the parameter set `P`. -/
structure Consts {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params) : Prop where
  shake : inst.SHAKE = ok (P.family == .shake)
  n : ∃ v : Usize, inst.N = ok v ∧ v.val = P.n
  h : ∃ v : Usize, inst.H = ok v ∧ v.val = P.h
  d : ∃ v : Usize, inst.D = ok v ∧ v.val = P.d
  a : ∃ v : Usize, inst.A = ok v ∧ v.val = P.a
  k : ∃ v : Usize, inst.K = ok v ∧ v.val = P.k
  hp : ∃ v : Usize, inst.HP = ok v ∧ v.val = P.hp
  len : ∃ v : Usize, inst.LEN = ok v ∧ v.val = P.len
  fors_len : ∃ v : Usize, inst.FORS_LEN = ok v ∧ v.val = P.k * (P.a + 1) * P.n
  xmss_len : ∃ v : Usize, inst.XMSS_LEN = ok v ∧ v.val = xmssLen P
  sig_len : ∃ v : Usize, inst.SIG_LEN = ok v ∧ v.val = P.sigLen

theorem mem_all (P : Params) (hP : P ∈ all) :
    P = sha2_128s ∨ P = sha2_128f ∨ P = sha2_192s ∨ P = sha2_192f ∨ P = sha2_256s ∨
      P = sha2_256f ∨ P = shake_128s ∨ P = shake_128f ∨ P = shake_192s ∨ P = shake_192f ∨
      P = shake_256s ∨ P = shake_256f := by
  simpa [all] using hP

theorem msgBounds (P : Params) (hP : P ∈ all) : MsgBounds P := by
  rcases mem_all P hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem forsBounds (P : Params) (hP : P ∈ all) : ForsBounds P := by
  rcases mem_all P hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem htBounds (P : Params) (hP : P ∈ all) : HtBounds P := by
  rcases mem_all P hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide⟩

/-- A signature is `R`, then FORS's, then the hypertree's `d` layers. -/
theorem sigLen_eq (P : Params) (hP : P ∈ all) :
    P.sigLen = P.n + P.k * (P.a + 1) * P.n + P.d * xmssLen P := by
  rcases mem_all P hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-! ## FORS reads the digest's first bytes -/

private theorem getElem!_take (X : List Byte) (t i : Nat) (hi : i < t) : (X.take t)[i]! = X[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]

/-- `base_2b` reads only the bytes that hold its `outLen b` bits. -/
theorem base2b_take (X : List Byte) (b outLen t : Nat) (hb : 0 < b) (ht : outLen * b ≤ 8 * t) :
    base2b (X.take t) b outLen = base2b X b outLen := by
  rw [base2b_eq_bitsAt _ _ _ hb, base2b_eq_bitsAt _ _ _ hb]
  apply List.map_congr_left
  intro m hm
  rw [List.mem_range] at hm
  apply bitsAt_congr
  intro j hj
  have hmb : (m + 1) * b ≤ outLen * b := Nat.mul_le_mul_right b hm
  have hlt : (m * b + j) / 8 < t := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]
    rw [Nat.add_mul, one_mul] at hmb
    omega
  simp only [bitAt]
  rw [getElem!_take _ _ _ hlt]

theorem forsPkFromSig_take (P : Params) (ha : 0 < P.a) (sigFors md pkSeed ADRS : List Byte) (t : Nat)
    (ht : P.k * P.a ≤ 8 * t) :
    forsPkFromSig P sigFors (md.take t) pkSeed ADRS = forsPkFromSig P sigFors md pkSeed ADRS := by
  have : forsRoot P sigFors (md.take t) pkSeed ADRS = forsRoot P sigFors md pkSeed ADRS := by
    funext i
    simp only [forsRoot, base2b_take md P.a P.k t ha ht]
  rw [forsPkFromSig_eq, forsPkFromSig_eq, this]

/-! ## Verification -/

theorem bne_usize (x y : Usize) : (x != y) = true ↔ x.val ≠ y.val := by
  rw [bne_iff_ne]
  constructor
  · intro h h'
    exact h (UScalar.eq_of_val_eq h')
  · intro h h'
    exact h (by rw [h'])

theorem len_val (s : Slice U8) : (Slice.len s).val = s.length := by
  simp [Slice.len, Slice.length]

theorem length_bv (x : List U8) : (bv x).length = x.length := by simp [bv]

/-- `verify`: FIPS 205's `slh_verify_internal(prefix || M, SIG, PK)`, for any
parameter set of table 2, given that the multilane glue's CPU checks
return (`Glue`). -/
theorem verify_spec (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params) (hP : P ∈ all)
    (hc : Consts inst P) (hg : Glue) (pk pre message signature : Slice U8)
    (hmsg : pre.length + message.length ≤ maxInput - 96)
    /- armv7: (h32 : pre.length < 2 ^ 32 ∧ message.length < 2 ^ 32) -/ :
    mid.slhdsa.verify inst pk pre message signature ⦃ r =>
      r = if verifyInternal P (bv pre.val ++ bv message.val) (bv signature.val) (bv pk.val)
        then .Ok () else .Err .BadSignature ⦄ := by
  obtain ⟨e, he⟩ := hent
  have hS := hc.shake
  obtain ⟨n, hN, hn⟩ := hc.n
  obtain ⟨hz, hHz, hhz⟩ := hc.h
  obtain ⟨d, hD, hd⟩ := hc.d
  obtain ⟨a, hA, ha⟩ := hc.a
  obtain ⟨k, hK, hk⟩ := hc.k
  obtain ⟨hp, hHP, hhp⟩ := hc.hp
  obtain ⟨len, hLEN, hlen⟩ := hc.len
  obtain ⟨fl, hFL, hfl⟩ := hc.fors_len
  obtain ⟨xl, hXL, hxl⟩ := hc.xmss_len
  obtain ⟨sl, hSL, hsl⟩ := hc.sig_len
  have hM := msgBounds P hP
  have hF := forsBounds P hP
  have hT := htBounds P hP
  have hsig := sigLen_eq P hP
  have hn32 : P.n ≤ 32 := by rcases hM.n with h | h | h <;> omega
  have hm := hM.m
  have hm49 := hM.m49
  have hka : P.k * P.a ≤ 400 := by omega
  unfold mid.slhdsa.verify
  simp only [he, hN, bind_ok]
  step as ⟨i1, hi1⟩
  split
  · rename_i hne
    rw [bne_usize, len_val, hi1, hn] at hne
    have hv : verifyInternal P (bv pre.val ++ bv message.val) (bv signature.val) (bv pk.val) = false := by
      simp [verifyInternal, length_bv, hne]
    simp [hv]
  · rename_i hpkl
    have hpkl' : pk.length = 2 * P.n := by
      rw [bne_usize, len_val, hi1, hn] at hpkl
      omega
    simp only [hSL, bind_ok]
    split
    · rename_i hne
      rw [bne_usize, len_val, hsl] at hne
      have hv : verifyInternal P (bv pre.val ++ bv message.val) (bv signature.val) (bv pk.val) = false := by
        simp [verifyInternal, length_bv, hne]
      simp [hv]
    · rename_i hsigl
      have hsigl' : signature.length = P.sigLen := by
        rw [bne_usize, len_val, hsl] at hsigl
        omega
      have hsigl2 : n.val ≤ signature.length := by rw [hsigl', hsig, hn]; omega
      step with core.slice.Slice.split_at.spec pk n (by rw [hpkl', hn]; omega)
        as ⟨pk_seed, pk_root, hpsl, hprl, hps, hpr⟩
      step as ⟨s, hs⟩
      step with core.slice.Slice.split_at.spec s n (by simp [Slice.length, hs, hn]; omega)
        as ⟨s1, s1', hs1l, _, _, _⟩
      step with SlhDsaHash.new_spec hb h512 inst P n hN hn hM.n hS pk_seed s1 (by rw [hpsl, hn])
        (by rw [hs1l, hn]) as ⟨hasher, hhps, hhss, hkey⟩
      have hHs := hashes_of_keyed hg hb h512 h3 inst P hM.n n hN hn hS hasher hkey
      rw [hhps, hhss] at hHs
      step with core.slice.Slice.split_at.spec signature n hsigl2 as ⟨r, sig1, hrl, hsig1l, hr, hsig1⟩
      step with hash_message_spec hb h512 h3 inst P hM n k a hz hp hN hn hK hk hA ha hHz hhz hHP hhp hS
        r pk_seed pk_root pre message (by rw [hrl, hn]) (by rw [hpsl, hn])
        (by rw [hprl, hpkl', hn]; omega) hmsg /- armv7: h32 -/ as ⟨md, tree, idx_leaf, hmd, htree, hleaf⟩
      step with SlhDsaAddress.new_spec as ⟨fa, hfa⟩
      have hfa' : bytes fa = adrs 0 0 3 0 0 0 := by
        rw [hfa, adrs0_eq, setTypeAndClear_adrs]
        simp [mid.slhdsa.FORS_TREE]
      step with set_tree_spec fa tree (by rw [hfa']; simp [adrs, toByte_zero]) as ⟨fa1, hfa1⟩
      step with set_keypair_spec fa1 idx_leaf as ⟨fa2, hfa2⟩
      have hfa2' : bytes fa2 = adrs 0 tree.val 3 idx_leaf.val 0 0 := by
        rw [hfa2, hfa1, hfa', setTreeAddress_adrs, setKeyPairAddress_adrs]
      simp only [hFL, bind_ok]
      have hsiglv : signature.length = signature.val.length := rfl
      step with core.slice.Slice.split_at.spec sig1 fl (by rw [hsig1l, hfl, hsigl', hsig]; omega)
        as ⟨fors, layers, hforsl, hlayl, hfors, hlay⟩
      step as ⟨s2, hs2⟩
      have hs2v : s2.val = md.val := by rw [hs2]; simp
      have hs2l : s2.length = 49 := by simp [Slice.length, hs2v]
      step with fors_pk_from_sig_spec inst P hF hasher _ _ hHs n a k hN hn hA ha hK hk fors s2
        (le_of_eq (by rw [hforsl, hfl, Nat.mul_assoc])) (by rw [hs2l]; omega) fa2 0 tree.val 3
        idx_leaf.val 0 0 (by scalar_tac) hfa2' as ⟨fpk, hfpk⟩
      step with ht_verify_spec inst P hT hasher _ _ hHs (lanes_spec inst _ hS (keccak8x_available_ok h3)) n len hp d xl hN hn
        hLEN hlen hHP hhp hD hd hXL hxl layers
        (by rw [hlayl, hsig1l, hfl, hsigl', hsig, hn]; omega) fpk tree idx_leaf as ⟨root, hroot⟩
      step as ⟨s3, hs3⟩
      step with core.slice.Slice.split_at.spec s3 n (by simp [Slice.length, hs3]; omega)
        as ⟨s4, s4', hs4l, _, hs4, _⟩
      step with core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 s4 pk_root
        (fun x y => by simp [liftFun2]) as ⟨b, hbq⟩
      -- The spec's pieces of `PK` and `SIG` are rind's slices.
      have hPKs : (bv pk.val).take P.n = bv pk_seed.val := by
        rw [hps, hn]
        simp [bv, List.map_take]
      have hPKr : ((bv pk.val).drop P.n).take P.n = bv pk_root.val := by
        rw [hpr, hn, List.take_of_length_le (by simp [bv]; simp [Slice.length] at hpkl'; omega)]
        simp [bv, List.map_drop]
      have hR : (bv signature.val).take P.n = bv r.val := by
        rw [hr, hn]
        simp [bv, List.map_take]
      have hFs : ((bv signature.val).drop P.n).take (P.k * (1 + P.a) * P.n) = bv fors.val := by
        rw [hfors, hsig1, hfl, hn, Nat.add_comm 1 P.a]
        simp [bv, List.map_take, List.map_drop]
      have hLs : (bv signature.val).drop (P.n + P.k * (1 + P.a) * P.n) = bv layers.val := by
        rw [hlay, hsig1, hfl, hn, Nat.add_comm 1 P.a, List.drop_drop]
        simp [bv, List.map_drop]
      have hcond : ¬ ((bv signature.val).length ≠ P.sigLen ∨ (bv pk.val).length ≠ 2 * P.n) := by
        rw [length_bv, length_bv]
        have : pk.length = pk.val.length := rfl
        omega
      have hD : digestIndices P (Hmsg P (bv r.val) (bv pk_seed.val) (bv pk_root.val)
          (bv pre.val ++ bv message.val)) =
          ((Hmsg P (bv r.val) (bv pk_seed.val) (bv pk_root.val) (bv pre.val ++ bv message.val)).take
            ((P.k * P.a + 7) / 8), tree.val, idx_leaf.val) := by
        rw [htree, hleaf]
        rfl
      have hADRS : setKeyPairAddress (setTypeAndClear (setTreeAddress adrs0 tree.val)
          rind.spec.slhdsa.FORS_TREE) idx_leaf.val =
          adrs 0 tree.val rind.spec.slhdsa.FORS_TREE idx_leaf.val 0 0 := by
        rw [adrs0_eq, setTreeAddress_adrs, setTypeAndClear_adrs, setKeyPairAddress_adrs]
      have hmdt : (Hmsg P (bv r.val) (bv pk_seed.val) (bv pk_root.val) (bv pre.val ++ bv message.val)).take
          ((P.k * P.a + 7) / 8) = (bv s2.val).take ((P.k * P.a + 7) / 8) := by
        rw [← hmd, List.take_take, Nat.min_eq_left (by omega), hs2v]
      have hv : verifyInternal P (bv pre.val ++ bv message.val) (bv signature.val) (bv pk.val) = b := by
        unfold verifyInternal
        simp only [hcond, ↓reduceIte]
        simp only [hPKs, hPKr, hR, hFs, hLs, hD, hADRS, hmdt]
        rw [forsPkFromSig_take P hF.a0 _ _ _ _ _ (by omega), ← hfpk, htVerify_eq P hT.d0, ← hroot]
        rw [Bool.eq_iff_iff, beq_iff_eq, hbq]
        have hs4v : bv s4.val = nodeBytes P.n root := by
          rw [hs4, hs3, hn]
          simp [nodeBytes, bv, List.map_take]
        rw [← hs4v, Slice.eq_iff]
        exact bv_inj _ _
      cases b <;> simp [hv]

/-! ## The signature API -/

/-- `inst` is `[u8; m]`'s `ByteArray` impl, as `params!` makes each key's:
zeroed is every byte zero, and its slices are the array's. -/
structure IsBytes {m : Usize} (inst : mid.util.ByteArray (Std.Array U8 m)) : Prop where
  zeroed : inst.zeroed = ok (Std.Array.repeat m 0#u8)
  as_ref : inst.coreconvertAsRefSelfSliceU8Inst = Array.Insts.CoreConvertAsRefSlice U8 m
  as_mut : inst.coreconvertAsMutSelfSliceU8Inst = Array.Insts.CoreConvertAsMutSlice U8 m

/-- `pure_prefix` encodes both the context length and the context in a
bounded buffer, and rejects contexts longer than one byte can encode. -/
theorem pure_prefix_spec (ctx : Slice U8) :
    high.signature.slh_dsa.pure_prefix ctx ⦃ r =>
      if ctx.length ≤ 255 then
        ∃ (p : Std.Array U8 257#usize) (e : Usize), r = some (p, e) ∧ e.val = 2 + ctx.length ∧
          bv (p.val.take e.val) = pureMessage [] (bv ctx.val)
      else r = none ⦄ := by
  unfold high.signature.slh_dsa.pure_prefix
  simp only [U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar]
  by_cases hc : ctx.length ≤ 255
  · have hle : (Slice.len ctx).val ≤ UScalar.max .U8 := by
      simpa only [len_val, UScalar.max_UScalarTy_U8_eq, U8.max_eq] using hc
    simp only [hle, hc, ↓reduceIte, bind_ok]
    have hl := len_val ctx
    step as ⟨e, he⟩
    have he' : e.val = 2 + ctx.length := by rw [he, hl]
    step with Std.Array.update_spec (Std.Array.repeat 257#usize 0#u8) 1#usize _
      (by
        change (1 : Nat) < (Std.Array.repeat 257#usize 0#u8).val.length
        rw [Std.Array.property]
        decide) as ⟨p, hp⟩
    step with Std.Array.index_mut_SliceIndexRangeUsizeSlice.step p
      { start := 2#usize, «end» := e } (by show 2 ≤ e.val; omega) (by show e.val ≤ 257; omega)
      as ⟨s, back, _, hsl, hback⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s ctx
      (by rw [hsl]; show e.val - 2 = ctx.length; omega) as ⟨s1, hs1⟩
    subst s1
    refine ⟨back ctx, e, rfl, he', ?_⟩
    have hlen : p.val.length = 257 := p.property
    rw [hback, he', rind.spec.take_setSlice! p.val ctx.val 2 (by change 2 + ctx.length ≤ _; omega),
      hp, Std.Array.set_val_eq, Std.Array.repeat_val]
    have hcast : (UScalar.cast .U8 (Slice.len ctx)).bv = BitVec.ofNat 8 ctx.length := by
      apply BitVec.eq_of_toNat_eq
      change (BitVec.setWidth 8 (Slice.len ctx).bv).toNat = ctx.length % 2 ^ 8
      rw [BitVec.toNat_setWidth, UScalar.bv_toNat, hl]
    change bv ([0#u8, UScalar.cast .U8 (Slice.len ctx)] ++ ctx.val) = _
    simp only [bv, List.map_append, List.map_cons, List.map_nil, hcast]
    simp [pureMessage, toByte]
  · have hle : ¬ (Slice.len ctx).val ≤ UScalar.max .U8 := by
      simpa only [len_val, UScalar.max_UScalarTy_U8_eq, U8.max_eq] using hc
    simp only [hle, hc, ↓reduceIte, bind_ok, WP.spec_ok]

/-- Slicing the buffer to its returned length yields pure SLH-DSA's prefix. -/
theorem prefix_slice_spec (ctx : Slice U8) (p : Std.Array U8 257#usize) (e : Usize)
    (hc : ctx.length ≤ 255) (he : e.val = 2 + ctx.length)
    (hp : bv (p.val.take e.val) = pureMessage [] (bv ctx.val)) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := e } p.to_slice ⦃ pre =>
      pre.length = 2 + ctx.length ∧ bv pre.val = pureMessage [] (bv ctx.val) ⦄ := by
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := e } p.to_slice
    (by
      change e.val ≤ p.to_slice.val.length
      rw [Std.Array.val_to_slice, p.property]
      show e.val ≤ 257
      omega) as ⟨pre, hv, hl⟩
  refine ⟨hl.trans he, ?_⟩
  rw [hv, Std.Array.val_to_slice, ← hp]
  simp [List.slice]

theorem pureMessage_append (M ctx : List Byte) : pureMessage [] ctx ++ M = pureMessage M ctx := by
  simp [pureMessage, List.append_assoc]

/-- `PublicKey::verify`: FIPS 205's `slh_verify(M, SIG, ctx, PK)` (algorithm
24) for any parameter set of table 2 whose public key is a `[u8; 2n]`
(`IsBytes`). For an accepted context, the prefixed message fits within the
SHA-2 proofs' input limit less the 96 bytes `H_msg` prepends. -/
theorem api_verify_spec (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    (hent : ∃ e, low.entry.Entry.new_public = ok e)
    {X SK : Type} {mp : Usize} (inst : high.signature.slh_dsa.ParameterSet X (Std.Array U8 mp) SK)
    (P : Params) (hP : P ∈ all) (hc : Consts inst.midslhdsaParamsInst P) (hg : Glue)
    (hpk : IsBytes inst.midslhdsaParamsInst.utilByteArrayPublicKeyInst)
    (pk : Std.Array U8 mp) (ctx message signature : Slice U8)
    (hmsg : ctx.length ≤ 255 → 2 + ctx.length + message.length ≤ maxInput - 96)
    /- armv7: (h32 : message.length < 2 ^ 32) -/ :
    high.signature.slh_dsa.PublicKey.verify inst pk ctx message signature ⦃ r =>
      r = if rind.spec.slhdsa.verify P (bv message.val) (bv signature.val) (bv ctx.val) (bv pk.val)
        then .Ok () else .Err .BadSignature ⦄ := by
  unfold high.signature.slh_dsa.PublicKey.verify
    high.signature.slh_dsa.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step with pure_prefix_spec ctx as ⟨o, ho⟩
  have hlen : (bv ctx.val).length = ctx.length := length_bv _
  by_cases hctx : ctx.length ≤ 255
  · simp only [hctx, ↓reduceIte] at ho
    obtain ⟨p, e, rfl, he, hp⟩ := ho
    simp only [show inst.midslhdsaParamsInst.utilByteArrayInst (T := Std.Array U8 mp) =
        inst.midslhdsaParamsInst.utilByteArrayPublicKeyInst from rfl, hpk.as_ref,
      Array.Insts.CoreConvertAsRefSlice, Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok]
    step with prefix_slice_spec ctx p e hctx he hp as ⟨pre, hpre, hbytes⟩
    refine WP.spec_mono (verify_spec hb h512 h3 hent inst.midslhdsaParamsInst P hP hc hg _ pre message
      signature (by rw [hpre]; exact hmsg hctx) /- armv7: ⟨by omega, h32⟩ -/) fun r hr => ?_
    simp [hr, hbytes, pureMessage_append, rind.spec.slhdsa.verify, hlen,
      Nat.not_lt.mpr hctx]
  · simp only [hctx, ↓reduceIte] at ho
    subst o
    simp [rind.spec.slhdsa.verify, hlen, Nat.lt_of_not_ge hctx]

end rind.x86_64.SlhDsaApi
