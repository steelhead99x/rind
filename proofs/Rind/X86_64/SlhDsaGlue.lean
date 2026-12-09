module
public import Rind.X86_64.Shake4xAvx2
public import Rind.X86_64.Shake8Avx512
public import Rind.X86_64.SlhDsaShake
public import Rind.X86_64.Sha256x8
public import Rind.X86_64.Sha
public import Rind.X86_64.ShaBlocks
import Rind.Bytes
@[expose] public section

/-! SLH-DSA's multilane glue on x86_64, which Aeneas cannot translate: the
SHAKE256 kernels `shake256_xn` batches lanes with, and `sha256_finish_x8`,
eight SHA-256 hashes continuing one chaining value. Each is modelled by hand,
quoting its Rust, which `admin/prove` checks, and the models are proven from
the four- and eight-lane kernels' theorems to compute each lane's hash.
`Glue` takes the translation's opaque entry points to be these models. -/

open Aeneas Aeneas.Std Result rind.spec

namespace rind.x86_64.SlhDsaGlue

open SlhDsaShake

/-! ## The SHAKE256 kernels -/

/-- `crate::low::sha3_keccak4x_shake256`: four lanes with AVX2, AVX-512 VL's
rotations where the CPU has them, and `false` without AVX2.

```rust
pub(crate) fn sha3_keccak4x_shake256<const P: usize>(
    inputs: &[[&[u8]; P]; 4],
    rc: &[u64; 24],
    out: &mut [[u8; 32]; 4],
) -> bool {
    #[cfg(rind_backend = "x86_64")]
    if let Some(avx2) = super::super::x86_64::cpu::HaveAvx2::check() {
        super::super::x86_64::sha3_keccak4x_avx2::sha3_keccak4x_shake256(avx2, inputs, rc, out);
        return true;
    }
    let _ = (inputs, rc, out);
    false
}

pub(crate) fn sha3_keccak4x_shake256<const P: usize>(
    _: HaveAvx2,
    inputs: &[[&[u8]; P]; 4],
    rc: &[u64; 24],
    out: &mut [[u8; 32]; 4],
) {
    match HaveAvx512Vl::check() {
        // SAFETY: the token proves AVX-512 F and VL, with AVX2.
        Some(_) => unsafe { shake256_vl(inputs, rc, out) },
        // SAFETY: the token proves AVX2.
        None => unsafe { shake256(inputs, rc, out) },
    }
}

```
-/
def keccak4x {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 4#usize)
    (rc : Std.Array U64 24#usize) (out : Std.Array (Std.Array U8 32#usize) 4#usize) :
    Result (Bool × Std.Array (Std.Array U8 32#usize) 4#usize) := do
  let avx2 ← low.x86_64.cpu.HaveAvx2.check
  match avx2 with
  | none => ok (false, out)
  | some _ =>
    let vl ← low.x86_64.cpu.HaveAvx512Vl.check
    match vl with
    | some _ =>
      let out1 ← low.x86_64.sha3_keccak4x_avx2.shake256_vl inputs rc out
      ok (true, out1)
    | none =>
      let out1 ← low.x86_64.sha3_keccak4x_avx2.shake256 inputs rc out
      ok (true, out1)

/-- `crate::low::sha3_keccak8x_shake256`: eight lanes with AVX-512, and
`false` without it.

```rust
pub(crate) fn sha3_keccak8x_shake256<const P: usize>(
    inputs: &[[&[u8]; P]; 8],
    rc: &[u64; 24],
    out: &mut [[u8; 32]; 8],
) -> bool {
    #[cfg(rind_backend = "x86_64")]
    if let Some(vl) = super::super::x86_64::cpu::HaveAvx512Vl::check() {
        super::super::x86_64::sha3_keccak8_f1600::sha3_keccak8x_shake256(inputs, rc, out, vl);
        return true;
    }
    let _ = (inputs, rc, out);
    false
}

pub(crate) fn sha3_keccak8x_shake256<const P: usize>(
    inputs: &[[&[u8]; P]; 8],
    rc: &[u64; 24],
    out: &mut [[u8; 32]; 8],
    _: HaveAvx512Vl,
) {
    // SAFETY: `HaveAvx512Vl` proves AVX-512 F.
    unsafe { shake256(inputs, rc, out) }
}

```
-/
def keccak8x {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 8#usize)
    (rc : Std.Array U64 24#usize) (out : Std.Array (Std.Array U8 32#usize) 8#usize) :
    Result (Bool × Std.Array (Std.Array U8 32#usize) 8#usize) := do
  let vl ← low.x86_64.cpu.HaveAvx512Vl.check
  match vl with
  | some _ =>
    let out1 ← low.x86_64.sha3_keccak8_f1600.shake256 inputs rc out
    ok (true, out1)
  | none => ok (false, out)

theorem keccak4x_kernel (h : RunsSha3) {P : Usize} : SlhDsaShake.Kernel (keccak4x (P := P)) := by
  intro full out hP hlen
  obtain ⟨-, -, ⟨a, ha⟩, ⟨v, hv⟩⟩ := h
  unfold keccak4x
  rw [ha, bind_ok]
  cases a with
  | none => simp
  | some _ =>
    simp only
    rw [hv, bind_ok]
    cases v with
    | some _ =>
      simp only
      step with keccak4x.shake256_vl_spec full hP hlen _ rc_bv out as ⟨r, hr⟩
      exact fun _ => hr
    | none =>
      simp only
      step with keccak4x.shake256_spec full hP hlen _ rc_bv out as ⟨r, hr⟩
      exact fun _ => hr

theorem keccak8x_kernel (h : RunsSha3) {P : Usize} : SlhDsaShake.Kernel (keccak8x (P := P)) := by
  intro full out hP hlen
  obtain ⟨-, -, -, ⟨v, hv⟩⟩ := h
  unfold keccak8x
  rw [hv, bind_ok]
  cases v with
  | some _ =>
    simp only
    step with keccak8.shake256_spec full hP hlen _ rc_bv out as ⟨r, hr⟩
    exact fun _ => hr
  | none => simp

/-! ## The eight-way SHA-256 glue -/

/-- `crate::low::generic::sha256x8::sha256_finish_x8`'s loop, from message
`j`. -/
def finishGeneric (state : Std.Array U32 8#usize) (messages : Slice (Slice U8))
    (length : Std.Array U8 8#usize) (j : Usize) (digests : Std.Array (Std.Array U8 32#usize) 8#usize) :
    Result (Std.Array (Std.Array U8 32#usize) 8#usize) :=
  if j.val < 8 ∧ j.val < messages.length then do
    let message ← Slice.index_usize messages j
    let digest ← low.x86_64.sha256_mux.sha256_finish state message length
    let digests1 ← Std.Array.update digests j digest
    let j1 ← j + 1#usize
    finishGeneric state messages length j1 digests1
  else ok digests
partial_fixpoint

/-- `crate::low::generic::sha256x8::sha256_finish_x8`: one message at a
time, and zero digests past them.

```rust
pub(crate) fn sha256_finish_x8(
    state: &[u32; 8],
    messages: &[&[u8]],
    length: [u8; 8],
) -> [[u8; 32]; 8] {
    let mut digests = [[0u8; 32]; 8];
    for (digest, message) in digests.iter_mut().zip(messages) {
        *digest = crate::low::sha256_finish(state, message, length);
    }
    digests
}

```
-/
def sha256FinishGeneric (state : Std.Array U32 8#usize) (messages : Slice (Slice U8))
    (length : Std.Array U8 8#usize) : Result (Std.Array (Std.Array U8 32#usize) 8#usize) :=
  finishGeneric state messages length 0#usize (Std.Array.repeat 8#usize (Std.Array.repeat 32#usize 0#u8))

/-- `finish_avx2`'s `lane`: message `j`, or the last for lanes past them. -/
def lane (messages : Slice (Slice U8)) (j : Nat) : Slice U8 :=
  messages.val[min j (messages.length - 1)]!

/-- Each lane's block at byte `start`. -/
def blocksAt (messages : Slice (Slice U8)) (start : Nat)
    (h : ∀ j < 8, start + 64 ≤ (lane messages j).length) : Std.Array (Std.Array U8 64#usize) 8#usize :=
  Std.Array.from (List.ofFn fun j : Fin 8 => Std.Array.from (((lane messages j).val.drop start).take 64)
    (by have := h j.val j.isLt; simp only [Slice.length] at this; simp; omega)) (by simp)

/-- `finish_avx2`'s loop over the whole blocks, from byte `start`. -/
def wholeBlocks (messages : Slice (Slice U8)) (whole start : Nat)
    (states : Std.Array (Std.Array U32 8#usize) 8#usize) :
    Result (Std.Array (Std.Array U32 8#usize) 8#usize) :=
  if start < whole then
    if h : ∀ j < 8, start + 64 ≤ (lane messages j).length then do
      let states1 ← low.x86_64.sha256x8.compress states (blocksAt messages start h)
      wholeBlocks messages whole (start + 64) states1
    else fail .panic
  else ok states
termination_by whole - start

/-- `finish_avx2`'s padding loop, from lane `j`: each lane's rest after
`whole` padded in its two blocks, still zero when it is padded, and the
blocks the padding fills. -/
def padLasts (messages : Slice (Slice U8)) (whole : Usize) (length : Std.Array U8 8#usize)
    (j : Usize) (last : Std.Array (Std.Array (Std.Array U8 64#usize) 2#usize) 8#usize)
    (tails : Usize) : Result (Std.Array (Std.Array (Std.Array U8 64#usize) 2#usize) 8#usize × Usize) :=
  if j.val < 8 then do
    let rest ← core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := whole }
      (lane messages j.val)
    let (padded, l) ← low.generic.blockwise.pad rest length
      (Std.Array.repeat 2#usize (Std.Array.repeat 64#usize 0#u8))
    let last1 ← Std.Array.update last j l
    let tails1 ← Slice.len padded / 64#usize
    let j1 ← j + 1#usize
    padLasts messages whole length j1 last1 tails1
  else ok (last, tails)
partial_fixpoint

/-- `finish_avx2`'s loop over the padded blocks, from block `block`. -/
def tailBlocks (last : Std.Array (Std.Array (Std.Array U8 64#usize) 2#usize) 8#usize)
    (tails block : Nat) (states : Std.Array (Std.Array U32 8#usize) 8#usize) :
    Result (Std.Array (Std.Array U32 8#usize) 8#usize) :=
  if block < tails then
    if block < 2 then do
      let states1 ← low.x86_64.sha256x8.compress states
        (Std.Array.from (last.val.map fun l => l.val[block]!) (by simp))
      tailBlocks last tails (block + 1) states1
    else fail .panic
  else ok states
termination_by tails - block

/-- `finish_avx2`'s digests, from lane `j`. -/
def digestLanes (states : Std.Array (Std.Array U32 8#usize) 8#usize) (j : Usize)
    (out : Std.Array (Std.Array U8 32#usize) 8#usize) :
    Result (Std.Array (Std.Array U8 32#usize) 8#usize) :=
  if j.val < 8 then do
    let s ← Std.Array.index_usize states j
    let d ← low.generic.blockwise.sha256_digest s
    let out1 ← Std.Array.update out j d
    let j1 ← j + 1#usize
    digestLanes states j1 out1
  else ok out
partial_fixpoint

/-- `finish_avx2`: eight lanes at once with AVX2.

```rust
fn finish_avx2(
    state: &[u32; 8],
    messages: &[&[u8]],
    length: [u8; 8],
    token: HaveAvx2,
) -> [[u8; 32]; 8] {
    // Unused lanes hash the last message again.
    let lane = |j: usize| messages[Ord::min(j, messages.len() - 1)];
    let len = messages[0].len();
    assert!(messages.iter().all(|m| m.len() == len));

    let mut states = [*state; 8];
    let (whole, _) = split_tail::<64, 8>(messages[0]);
    for start in (0..whole.len()).step_by(64) {
        let blocks = core::array::from_fn(|j| lane(j)[start..start + 64].try_into().unwrap());
        sha256_compress_x8_avx2(&mut states, &blocks, token);
    }
    let mut last = [[[0u8; 64]; 2]; 8];
    let mut tails = 0;
    for (j, last) in last.iter_mut().enumerate() {
        tails = pad(&lane(j)[whole.len()..], length, last).len() / 64;
    }
    for block in 0..tails {
        let blocks = last.map(|lane| lane[block]);
        sha256_compress_x8_avx2(&mut states, &blocks, token);
    }
    states.map(|h| sha256_digest(&h))
}

fn sha256_compress_x8_avx2(states: &mut [[u32; 8]; 8], blocks: &[[u8; 64]; 8], _token: HaveAvx2) {
    // SAFETY: `_token` proves the caller checked AVX2.
    unsafe { compress(states, blocks) }
}

```
-/
def finishAvx2 (state : Std.Array U32 8#usize) (messages : Slice (Slice U8))
    (length : Std.Array U8 8#usize) : Result (Std.Array (Std.Array U8 32#usize) 8#usize) := do
  let m0 ← Slice.index_usize messages 0#usize
  massert (messages.val.all fun m => m.length = m0.length)
  let (whole, _) ← low.generic.blockwise.split_tail 64#usize 8#usize m0
  let states1 ← wholeBlocks messages whole.length 0 (Std.Array.repeat 8#usize state)
  let (last, tails) ← padLasts messages (Slice.len whole) length 0#usize
    (Std.Array.repeat 8#usize (Std.Array.repeat 2#usize (Std.Array.repeat 64#usize 0#u8))) 0#usize
  let states2 ← tailBlocks last tails.val 0 states1
  digestLanes states2 0#usize (Std.Array.repeat 8#usize (Std.Array.repeat 32#usize 0#u8))

/-- `crate::low::x86_64::sha256x8::sha256_finish_x8`: AVX2 without the SHA
extensions, for two messages or more, and otherwise one at a time.

```rust
pub(crate) fn sha256_finish_x8(
    state: &[u32; 8],
    messages: &[&[u8]],
    length: [u8; 8],
) -> [[u8; 32]; 8] {
    match (HaveSha256::check(), HaveAvx2::check()) {
        (None, Some(token)) if messages.len() > 1 => finish_avx2(state, messages, length, token),
        _ => crate::low::generic::sha256x8::sha256_finish_x8(state, messages, length),
    }
}

```
-/
def sha256FinishX8 (state : Std.Array U32 8#usize) (messages : Slice (Slice U8))
    (length : Std.Array U8 8#usize) : Result (Std.Array (Std.Array U8 32#usize) 8#usize) := do
  let sha ← low.x86_64.cpu.HaveSha256.check
  let avx2 ← low.x86_64.cpu.HaveAvx2.check
  match sha, avx2 with
  | none, some _ =>
    if 1 < messages.length then finishAvx2 state messages length
    else sha256FinishGeneric state messages length
  | _, _ => sha256FinishGeneric state messages length

/-! ### Proofs -/

/-- `as_flattened_mut` writes array `j` back from bytes `j N` on. -/
theorem flattened_back_spec {N : Usize} (s : Slice (Std.Array U8 N))
    (h : (s.val.flatMap (·.val)).length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened_mut s ⦃ f back => f.val = s.val.flatMap (·.val) ∧
      ∀ t : Slice U8, t.length = s.length * N.val → (back t).length = s.length ∧
        ∀ j < s.length, ((back t).val[j]!).val = (t.val.drop (j * N.val)).take N.val ⦄ := by
  unfold core.slice.SliceArray.as_flattened_mut
  simp only
  rw [dite_eq_left_of_eq_true (eq_true h)]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  refine ⟨by simp, fun t ht => ⟨by simp [Slice.length], fun j hj => ?_⟩⟩
  have hj' : j < s.val.length := hj
  simp only [Slice.from_val, List.getElem!_eq_getElem?_getD, List.getElem?_mapIdx,
    List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]
  rw [Std.Array.from_slice_val _ _ (by
    simp only [Slice.from_val, List.length_take, List.length_drop]
    have : t.val.length = s.val.length * N.val := ht
    have : (j + 1) * N.val ≤ s.val.length * N.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    omega)]
  simp only [Slice.from_val]

/-- `pad` leaves the padded bytes, then zeros, in its two blocks. -/
theorem pad_last_spec (rest : Slice U8) (length : Std.Array U8 8#usize)
    (hr : rest.length + 1 + 8 ≤ 2 * 64) :
    low.generic.blockwise.pad rest length (Std.Array.repeat 2#usize (Std.Array.repeat 64#usize 0#u8))
      ⦃ s l => ∀ b < 2, (l.val[b]!).val =
        ((s.val ++ List.replicate (128 - s.val.length) 0#u8).drop (b * 64)).take 64 ⦄ := by
  unfold low.generic.blockwise.pad
  have hlen : rest.len.val = rest.length := by simp [Slice.len, Slice.length]
  have hpad := padded_eq (N := 64) (L := 8) (n := rest.length) (by norm_num) (by norm_num) hr
  have hP2 := padded_le (N := 64) (L := 8) (n := rest.length) (by norm_num) (by norm_num) hr
  have hzero : (Std.Array.repeat 2#usize (Std.Array.repeat 64#usize 0#u8)).val.flatMap (·.val) =
      List.replicate 128 0#u8 := by
    simp only [Std.Array.repeat, Std.Array.from_val]
    simp [List.replicate_succ]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  apply WP.spec_bind (Pₘ := fun (padded : Usize) =>
    padded.val = rest.length + 1 + 8 + padZeros 64 8 rest.length)
  · have hd : rest.length / 64 ≤ 1 :=
      Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    have hxN : rest.length / 64 * 64 ≤ 64 :=
      (Nat.mul_le_mul_right _ hd).trans (by simp)
    split
    · rename_i hc
      have hc' : rest.length % 64 + 1 + 8 ≤ 64 := by
        have := hc; simp only [UScalar.le_equiv] at this; simp only [hlen] at *; scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      rw [hz, hy, hx, hlen, ← hpad, ite_eq_left hc']
    · rename_i hc
      have hc' : ¬ rest.length % 64 + 1 + 8 ≤ 64 := by
        have := hc; simp only [UScalar.le_equiv] at this; simp only [hlen] at *; scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨w, hw⟩
      step as ⟨z, hz⟩
      rw [hz, hy, hx, hlen, hw, ← hpad, ite_eq_right hc']
  · intro padded hP
    step as ⟨s, tsb, hs, htsb⟩
    step with flattened_back_spec s (by rw [hs, hzero]; simp; scalar_tac) as ⟨s1, afb, hs1, hafb⟩
    have hs1v : s1.val = List.replicate 128 0#u8 := by rw [hs1, hs, hzero]
    step as ⟨last1, imb, hl1, hl1l, himb⟩
    step as ⟨s2, imb1, hs2, hs2l, himb1⟩
    step as ⟨s3, hs3⟩
    step as ⟨last3, hlast3⟩
    step as ⟨i6, hi6⟩
    have hl3 : last3.length = padded.val := by
      show last3.val.length = _
      rw [hlast3, Slice.set_val_eq, List.length_set, himb1, List.length_setSlice!]
      exact hl1l
    step as ⟨s4, imb2, hs4, hs4l, himb2⟩
    step as ⟨s5, hs5⟩
    have hs5l : s5.length = 8 := by rw [hs5]; simp
    have hs45 : s4.length = s5.length := by rw [hs4l, hs5l, hl3, hi6]; omega
    step as ⟨s6, hs6⟩
    have hl4 : (imb2 s6).val.length = padded.val := by
      rw [himb2, List.length_setSlice!]; exact hl3
    intro b hb
    have hsl : s.length = 2 := by show s.val.length = 2; rw [hs]; simp
    have ht : (imb (imb2 s6)).length = s.length * 64 := by
      show (imb (imb2 s6)).val.length = _
      rw [himb, List.length_setSlice!, hs1v, hsl]; simp
    obtain ⟨hal, hae⟩ := hafb _ ht
    rw [htsb, Std.Array.from_slice_val _ _ (by show (afb _).length = 2; rw [hal, hsl]),
      hae b (by omega), himb, hs1v, rind.spec.setSlice!_zero _ _ (by simp; omega),
      List.drop_replicate]

theorem compress_lane (s r : Std.Array (Std.Array U32 8#usize) 8#usize)
    (b : Std.Array (Std.Array U8 64#usize) 8#usize)
    (hr : ∀ j : Fin 8, r.val[j.val]!.val.map UScalar.bv =
      sha256.compress ((s[j.val]'(by simp)).val.map UScalar.bv) ((b[j.val]'(by simp)).val.map UScalar.bv))
    (j : Nat) (hj : j < 8) :
    words (r.val[j]!).val =
      (rind.spec.blocks 64 (bv (b.val[j]!).val)).foldl sha256.compress (words (s.val[j]!).val) := by
  rw [blocks_single 64 (by norm_num) _ (by simp [bv]), List.foldl_cons, List.foldl_nil]
  have := hr ⟨j, hj⟩
  simp only at this
  rw [words, this, words, bv]
  congr 2
  · rw [getElem!_pos s.val j (by simp; omega)]; rfl
  · rw [getElem!_pos b.val j (by simp; omega)]; rfl

theorem wholeBlocks_spec (P : List U8) (messages : Slice (Slice U8)) (whole : Nat)
    (hw : whole % 64 = 0) (hlen : ∀ j < 8, whole ≤ (lane messages j).length) :
    ∀ (n start : Nat) (states : Std.Array (Std.Array U32 8#usize) 8#usize),
    whole - start ≤ n → start % 64 = 0 → start ≤ whole →
    (∀ j < 8, Absorbed sha256.compress sha256.H0 (P ++ (lane messages j).val.take start)
      (states.val[j]!)) →
    wholeBlocks messages whole start states ⦃ r => ∀ j < 8,
      Absorbed sha256.compress sha256.H0 (P ++ (lane messages j).val.take whole) (r.val[j]!) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro start states hn hs hsw hm
    rw [wholeBlocks, ite_eq_right (by omega)]
    simp only [WP.spec_ok]
    have : start = whole := by omega
    subst this
    exact hm
  | succ n ih =>
    intro start states hn hs hsw hm
    rw [wholeBlocks]
    split
    · rename_i hlt
      have h64 : start + 64 ≤ whole := by omega
      have hc : ∀ j < 8, start + 64 ≤ (lane messages j).length := fun j hj => by
        have := hlen j hj; omega
      rw [dite_eq_left hc]
      step with sha256x8.compress_spec states (blocksAt messages start hc) as ⟨states1, hs1⟩
      refine ih (start + 64) states1 (by omega) (by omega) h64 ?_
      intro j hj
      have hb : ((blocksAt messages start hc).val[j]!).val =
          ((lane messages j).val.drop start).take 64 := by
        rw [blocksAt, Std.Array.from_val, getElem!_pos _ j (by simp; omega), List.getElem_ofFn,
          Std.Array.from_val]
      have := absorbed_append (hm j hj) (b := ((lane messages j).val.drop start).take 64)
        (by have := hc j hj; simp only [Slice.length] at this; simp; omega)
        (by rw [compress_lane states states1 _ hs1 j hj, hb])
      rwa [List.append_assoc, ← List.take_add] at this
    · rename_i hge
      simp only [WP.spec_ok]
      have : start = whole := by omega
      subst this
      exact hm

/-- Lane `j`'s rest after `whole`, padded. -/
def padBytes (messages : Slice (Slice U8)) (whole : Nat) (length : Std.Array U8 8#usize) (j : Nat) :
    List U8 :=
  (lane messages j).val.drop whole ++ [128#u8] ++
    List.replicate (padZeros 64 8 ((lane messages j).val.drop whole).length) 0#u8 ++ length.val

theorem padLasts_spec (messages : Slice (Slice U8)) (whole : Usize) (length : Std.Array U8 8#usize)
    (len : Nat) (hlen : ∀ j < 8, (lane messages j).length = len) (hw : whole.val ≤ len)
    (hr : len - whole.val + 1 + 8 ≤ 2 * 64) :
    ∀ (n : Nat) (j : Usize) (last : Std.Array (Std.Array (Std.Array U8 64#usize) 2#usize) 8#usize)
      (tails : Usize), 8 - j.val = n →
    padLasts messages whole length j last tails ⦃ r =>
      (∀ i < 8, i < j.val → r.1.val[i]! = last.val[i]!) ∧
      (∀ i < 8, j.val ≤ i → ∀ b < 2, ((r.1.val[i]!).val[b]!).val =
        ((padBytes messages whole.val length i ++ List.replicate
          (128 - (padBytes messages whole.val length i).length) 0#u8).drop (b * 64)).take 64) ∧
      ((j.val < 8 ∨ tails.val * 64 = len - whole.val + 1 + 8 + padZeros 64 8 (len - whole.val)) →
        r.2.val * 64 = len - whole.val + 1 + 8 + padZeros 64 8 (len - whole.val)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro j last tails hn
    rw [padLasts, ite_eq_right (by omega)]
    simp only [WP.spec_ok]
    exact ⟨fun i hi _ => trivial, fun i hi hji => by omega,
      fun h => h.resolve_left (by omega)⟩
  | succ n ih =>
    intro j last tails hn
    have hj8 : j.val < 8 := by omega
    rw [padLasts, ite_eq_left hj8]
    step as ⟨rest, hrest, hrestl⟩
    have hrl : rest.length = len - whole.val := by rw [hrestl, hlen j.val hj8]
    step with WP.spec_and (pad_spec rest length (N := 64#usize) (L := 8#usize) (by simp)
      (by scalar_tac) (by simp) (by rw [hrl]; simpa using hr))
      (pad_last_spec rest length (by rw [hrl]; omega)) as ⟨padded, l, hpv, hlb⟩
    step as ⟨last1, hlast1⟩
    step as ⟨tails1, htails1⟩
    step as ⟨j1, hj1⟩
    have hpb : padded.val = padBytes messages whole.val length j.val := by
      rw [hpv, padBytes, ← hrest]
    have hpl : padded.val.length = len - whole.val + 1 + 8 + padZeros 64 8 (len - whole.val) := by
      have hrl' : rest.val.length = len - whole.val := hrl
      have h8 : length.val.length = 8 := by simp
      rw [hpv]
      simp only [List.length_append, List.length_replicate, List.length_singleton, Slice.length, hrl', h8]
      omega
    have ht1 : tails1.val * 64 = len - whole.val + 1 + 8 + padZeros 64 8 (len - whole.val) := by
      have hm := pad_mod (N := 64) (L := 8) (len - whole.val) (by norm_num)
      have hpl' : padded.len.val = padded.val.length := by simp [Slice.len]
      rw [htails1, hpl', hpl]
      omega
    apply WP.spec_mono (ih j1 last1 tails1 (by omega))
    intro r ⟨hr1, hr2, hr3⟩
    refine ⟨fun i hi hij => ?_, fun i hi hji b hb => ?_, fun _ => hr3 (Or.inr ht1)⟩
    · rw [hr1 i hi (by omega), hlast1]
      simp [show j.val ≠ i by omega]
    · by_cases hij : i = j.val
      · subst hij
        have h1 : last1.val[j.val]! = l := by rw [hlast1]; simp [hj8]
        rw [hr1 j.val hi (by omega), h1, hlb b hb, hpb]
      · exact hr2 i hi (by omega) b hb

theorem tailBlocks_spec (last : Std.Array (Std.Array (Std.Array U8 64#usize) 2#usize) 8#usize)
    (X T : Nat → List U8) (tails : Nat) (ht2 : tails ≤ 2)
    (hT : ∀ j < 8, (T j).length = tails * 64)
    (hlast : ∀ j < 8, ∀ b < tails, ((last.val[j]!).val[b]!).val = ((T j).drop (b * 64)).take 64) :
    ∀ (n block : Nat) (states : Std.Array (Std.Array U32 8#usize) 8#usize),
    tails - block ≤ n → block ≤ tails →
    (∀ j < 8, Absorbed sha256.compress sha256.H0 (X j ++ (T j).take (block * 64)) (states.val[j]!)) →
    tailBlocks last tails block states ⦃ r => ∀ j < 8,
      Absorbed sha256.compress sha256.H0 (X j ++ T j) (r.val[j]!) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro block states hn hb hm
    rw [tailBlocks, ite_eq_right (by omega)]
    simp only [WP.spec_ok]
    intro j hj
    have := hm j hj
    rwa [show block = tails by omega, List.take_of_length_le (by rw [hT j hj])] at this
  | succ n ih =>
    intro block states hn hb hm
    rw [tailBlocks]
    split
    · rename_i hlt
      rw [ite_eq_left (show block < 2 by omega)]
      step with sha256x8.compress_spec states _ as ⟨states1, hs1⟩
      refine ih (block + 1) states1 (by omega) (by omega) ?_
      intro j hj
      have hb' : ∀ B : Std.Array (Std.Array U8 64#usize) 8#usize,
          B.val = last.val.map (fun l => l.val[block]!) →
          (B.val[j]!).val = ((T j).drop (block * 64)).take 64 := by
        intro B hB
        rw [hB, getElem!_pos _ j (by simp; omega), List.getElem_map,
          ← getElem!_pos last.val j (by simp; omega)]
        exact hlast j hj block hlt
      have := absorbed_append (hm j hj) (b := ((T j).drop (block * 64)).take 64)
        (by simp; rw [hT j hj]; omega)
        (by rw [compress_lane _ _ _ hs1 j hj, hb' _ (Std.Array.from_val _ _)])
      rwa [List.append_assoc, ← List.take_add, show block * 64 + 64 = (block + 1) * 64 by ring] at this
    · rename_i hge
      simp only [WP.spec_ok]
      intro j hj
      have := hm j hj
      rwa [show block = tails by omega, List.take_of_length_le (by rw [hT j hj])] at this

theorem digestLanes_spec (states : Std.Array (Std.Array U32 8#usize) 8#usize) :
    ∀ (n : Nat) (j : Usize) (out : Std.Array (Std.Array U8 32#usize) 8#usize), 8 - j.val = n →
    digestLanes states j out ⦃ r => ∀ i < 8,
      (j.val ≤ i → bv (r.val[i]!).val = (words (states.val[i]!).val).flatMap BitVec.toBEBytes) ∧
      (i < j.val → r.val[i]! = out.val[i]!) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro j out hn
    rw [digestLanes, ite_eq_right (by omega)]
    simp only [WP.spec_ok]
    intro i hi
    exact ⟨fun h => by omega, fun _ => trivial⟩
  | succ n ih =>
    intro j out hn
    have hj8 : j.val < 8 := by omega
    rw [digestLanes, ite_eq_left hj8]
    step as ⟨s, hs⟩
    step with sha256_digest_spec s as ⟨d, hd⟩
    step as ⟨out1, hout1⟩
    step as ⟨j1, hj1⟩
    apply WP.spec_mono (ih j1 out1 (by omega))
    intro r hr i hi
    obtain ⟨hr1, hr2⟩ := hr i hi
    refine ⟨fun hji => ?_, fun hij => ?_⟩
    · by_cases hij : i = j.val
      · subst hij
        have h1 : out1.val[j.val]! = d := by rw [hout1]; simp [hi]
        rw [hr2 (by omega), h1, hd, hs, ← getElem!_pos states.val j.val (by simp; omega)]
      · exact hr1 (by omega)
    · rw [hr2 (by omega), hout1]
      simp [show j.val ≠ i by omega]

theorem finishGeneric_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (messages : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) :
    ∀ (n : Nat) (j : Usize) (digests : Std.Array (Std.Array U8 32#usize) 8#usize), 8 - j.val = n →
    finishGeneric state messages length j digests ⦃ r => ∀ i < 8,
      (j.val ≤ i → i < messages.length →
        bv (r.val[i]!).val = sha256Finished P (messages.val[i]!).val length.val) ∧
      (i < j.val → r.val[i]! = digests.val[i]!) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro j digests hn
    rw [finishGeneric, ite_eq_right (by omega)]
    simp only [WP.spec_ok]
    intro i hi
    exact ⟨fun h => by omega, fun _ => trivial⟩
  | succ n ih =>
    intro j digests hn
    rw [finishGeneric]
    split
    · rename_i hj
      step as ⟨message, hmsg⟩
      step with sha256_finish_spec hb P state message length hR as ⟨digest, hd⟩
      step as ⟨digests1, hd1⟩
      step as ⟨j1, hj1⟩
      apply WP.spec_mono (ih j1 digests1 (by omega))
      intro r hr i hi
      obtain ⟨hr1, hr2⟩ := hr i hi
      refine ⟨fun hji hil => ?_, fun hij => ?_⟩
      · by_cases hij : i = j.val
        · subst hij
          have h1 : digests1.val[j.val]! = digest := by rw [hd1]; simp [hi]
          rw [hr2 (by omega), h1, hd, hmsg, ← getElem!_pos messages.val j.val hj.2]
        · exact hr1 (by omega) hil
      · rw [hr2 (by omega), hd1]
        simp [show j.val ≠ i by omega]
    · rename_i hj
      simp only [WP.spec_ok]
      intro i hi
      exact ⟨fun h hl => by omega, fun _ => trivial⟩

theorem lane_eq (messages : Slice (Slice U8)) (j : Nat) (hj : j < messages.length) :
    lane messages j = messages.val[j]! := by
  rw [lane, Nat.min_eq_left (by omega)]

theorem length_lane (messages : Slice (Slice U8)) (hl : 1 ≤ messages.length)
    (heq : ∀ j < messages.length, (messages.val[j]!).length = (messages.val[0]!).length) (j : Nat) :
    (lane messages j).length = (messages.val[0]!).length := by
  rw [lane]
  exact heq _ (by omega)

/-- `finish_avx2` of messages of one length. -/
theorem finishAvx2_spec (P : List U8) (state : Std.Array U32 8#usize) (messages : Slice (Slice U8))
    (length : Std.Array U8 8#usize) (hR : Absorbed sha256.compress sha256.H0 P state)
    (hl : 1 ≤ messages.length)
    (heq : ∀ j < messages.length, (messages.val[j]!).length = (messages.val[0]!).length) :
    finishAvx2 state messages length ⦃ r => ∀ j < 8, j < messages.length →
      bv (r.val[j]!).val = sha256Finished P (messages.val[j]!).val length.val ⦄ := by
  unfold finishAvx2
  step as ⟨m0, hm0⟩
  have hm0' : m0 = messages.val[0]! := by rw [hm0, getElem!_pos messages.val 0 (by scalar_tac)]
  have hall : (messages.val.all fun m => m.length = m0.length) = true := by
    rw [List.all_eq_true]
    intro m hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have := heq j hj
    rw [getElem!_pos messages.val j hj, ← hm0'] at this
    simpa using this
  step
  step with split_tail_spec m0 (N := 64#usize) (L := 8#usize) (by simp) (by scalar_tac) (by simp)
    as ⟨whole, rest0, hwm, hwr, hrl, hpz⟩
  have hlen : ∀ j < 8, (lane messages j).length = m0.length := fun j _ => by
    rw [hm0']; exact length_lane messages hl heq j
  have hwl : whole.length + rest0.length = m0.length := by
    show whole.val.length + rest0.val.length = m0.val.length
    rw [← hwr, List.length_append]
  have hwlen : whole.len.val = whole.length := by simp [Slice.len]
  have hrep : ∀ j < 8, (Std.Array.repeat 8#usize state).val[j]! = state := by
    intro j hj
    have : (Std.Array.repeat 8#usize state).val = List.replicate 8 state := rfl
    rw [this, getElem!_pos _ j (by simp; omega), List.getElem_replicate]
  step with wholeBlocks_spec P messages whole.length hwm (fun j hj => by rw [hlen j hj]; omega)
    _ 0 _ le_rfl (by simp) (by omega)
    (fun j hj => by rw [List.take_zero, List.append_nil, hrep j hj]; exact hR) as ⟨states1, hst1⟩
  step with padLasts_spec messages whole.len length m0.length hlen (by rw [hwlen]; omega)
    (by rw [hwlen]; omega) _ 0#usize _ 0#usize rfl as ⟨last, tails, hl1, hl2, hl3⟩
  have ht64 := hl3 (Or.inl (by simp))
  have ht2 : tails.val ≤ 2 := by
    have := padded_le (N := 64) (L := 8) (n := m0.length - whole.len.val) (by norm_num) (by norm_num)
      (by rw [hwlen]; omega)
    omega
  have hTl : ∀ j < 8, (padBytes messages whole.len.val length j).length = tails.val * 64 := by
    intro j hj
    rw [ht64, padBytes]
    have h1 : (lane messages j).val.length = m0.length := hlen j hj
    have h8 : length.val.length = 8 := by simp
    simp only [List.length_append, List.length_drop, List.length_replicate, List.length_singleton,
      h1, h8]
    omega
  have hlast : ∀ j < 8, ∀ b < tails.val, ((last.val[j]!).val[b]!).val =
      ((padBytes messages whole.len.val length j).drop (b * 64)).take 64 := by
    intro j hj b hb
    rw [hl2 j hj (by simp) b (by omega), List.drop_append_of_le_length (by rw [hTl j hj]; omega),
      List.take_append_of_le_length (by rw [List.length_drop, hTl j hj]; omega)]
  step with tailBlocks_spec last (fun j => P ++ (lane messages j).val.take whole.length)
    (fun j => padBytes messages whole.len.val length j) tails.val ht2 hTl hlast _ 0 states1 le_rfl
    (by simp) (fun j hj => by simp only [Nat.zero_mul, List.take_zero, List.append_nil]; exact hst1 j hj)
    as ⟨states2, hst2⟩
  step with digestLanes_spec states2 _ 0#usize _ rfl as ⟨out, hout⟩
  rename_i j hj8 hjm
  rw [(hout j hj8).1 (by simp), (hst2 j hj8).1]
  have hm : whole.length ≤ (messages.val[j]!).val.length := by
    have := hlen j hj8; rw [lane_eq messages j hjm] at this
    show whole.val.length ≤ _
    simp only [Slice.length] at this hwl; omega
  have hpz' : padZeros 64 8 ((messages.val[j]!).val.drop whole.length).length =
      padZeros 64 8 (messages.val[j]!).val.length := by
    rw [List.length_drop]; exact padZeros_sub hwm hm
  have hlist : P ++ (lane messages j).val.take whole.length ++ padBytes messages whole.len.val length j =
      P ++ (messages.val[j]!).val ++ [128#u8] ++
        List.replicate (padZeros 64 8 (messages.val[j]!).val.length) 0#u8 ++ length.val := by
    rw [padBytes, lane_eq messages j hjm, hwlen, hpz']
    simp only [List.append_assoc]
    rw [← List.append_assoc ((messages.val[j]!).val.take whole.length), List.take_append_drop]
  rw [sha256Finished, ← hlist]

/-- `sha256_finish_x8` of one to eight messages of one length, from a hash
value that has absorbed `P`: each lane's digest is SHA-256's of `P`, then its
message, padded and closed by `length`. -/
theorem sha256FinishX8_spec (hb : Sha256Blocks) (hsha : ∃ t, low.x86_64.cpu.HaveSha256.check = ok t)
    (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t) (P : List U8) (state : Std.Array U32 8#usize)
    (messages : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hl : 1 ≤ messages.length ∧ messages.length ≤ 8)
    (heq : ∀ j < messages.length, (messages.val[j]!).length = (messages.val[0]!).length) :
    sha256FinishX8 state messages length ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256Finished P (messages.val[j]!).val length.val ⦄ := by
  obtain ⟨a, ha⟩ := hsha
  obtain ⟨v, hv⟩ := havx
  have hgen : sha256FinishGeneric state messages length ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256Finished P (messages.val[j]!).val length.val ⦄ := by
    unfold sha256FinishGeneric
    apply WP.spec_mono (finishGeneric_spec hb P state messages length hR _ 0#usize _ rfl)
    intro r hr j hj
    exact (hr j (by omega)).1 (by simp) hj
  have hx : finishAvx2 state messages length ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256Finished P (messages.val[j]!).val length.val ⦄ :=
    WP.spec_mono (finishAvx2_spec P state messages length hR hl.1 heq)
      (fun r hr j hj => hr j (by omega) hj)
  unfold sha256FinishX8
  rw [ha, bind_ok, hv, bind_ok]
  cases a <;> cases v <;> simp only
  all_goals first | exact hgen | (split <;> first | exact hx | exact hgen)

/-- `sha3_keccak8x_available` returns, so SLH-DSA picks its lanes. -/
theorem keccak8x_available_ok (h : RunsSha3) :
    ∃ b, low.generic.keccak4x.sha3_keccak8x_available = ok b := by
  obtain ⟨t, ht⟩ := h.2.2.2
  exact ⟨t.isSome, by simp [low.generic.keccak4x.sha3_keccak8x_available, ht]⟩

/-- The multilane glue's entry points are the models above, which `admin/prove`
quote-checks, on lanes whose parts agree in length, which only a debug build's
assertion checks, and the SHA extensions' detection returns. -/
structure Glue : Prop where
  shake256_xn : ∀ {OUT P : Usize} (inputs : Slice (Std.Array (Slice U8) P))
    (outputs : Slice (Std.Array U8 OUT)), PartsAgree inputs →
    mid.sha3.shake256_xn inputs outputs = shake256Xn keccak4x keccak8x inputs outputs
  sha256_finish_x8 : ∀ (state : Std.Array U32 8#usize) (messages : Slice (Slice U8))
    (length : Std.Array U8 8#usize),
    low.x86_64.sha256x8.sha256_finish_x8 state messages length = sha256FinishX8 state messages length
  sha256_check : ∃ t, low.x86_64.cpu.HaveSha256.check = ok t

/-- `shake256_xn` is SHAKE256 of each lane's parts in turn. -/
theorem shake256_xn_spec (hg : Glue) (h : RunsSha3) {OUT P : Usize}
    (inputs : Slice (Std.Array (Slice U8) P)) (outputs : Slice (Std.Array U8 OUT)) (hOUT : OUT.val ≤ 136)
    (hl : 1 ≤ inputs.length ∧ inputs.length ≤ 8) (hlo : inputs.length ≤ outputs.length)
    (ha : PartsAgree inputs) :
    mid.sha3.shake256_xn inputs outputs ⦃ r => r.length = outputs.length ∧ ∀ i < inputs.length,
      bv (r.val[i]!).val = shake256 (laneMsg inputs i P.val) OUT.val ⦄ := by
  rw [hg.shake256_xn inputs outputs ha]
  exact shake256Xn_spec h keccak4x keccak8x (keccak4x_kernel h) (keccak8x_kernel h) inputs outputs hOUT hl
    hlo ha

/-- `Sha256State::finish_x8` is SHA-256 of what the state has absorbed, then
each message. -/
theorem finish_x8_spec (hg : Glue) (hb : Sha256Blocks) (h3 : RunsSha3) (P : List U8)
    (s : mid.sha2.Sha256State) (messages : Slice (Slice U8)) (hs : Sha256Absorbed P s)
    (hl : 1 ≤ messages.length ∧ messages.length ≤ 8)
    (heq : ∀ j < messages.length, (messages.val[j]!).length = (messages.val[0]!).length)
    (hlen : 8 * (P.length + (messages.val[0]!).length) ≤ U64.max) :
    mid.sha2.Sha256State.finish_x8 s messages ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256.hash (bv (P ++ (messages.val[j]!).val)) ⦄ := by
  obtain ⟨⟨hh, hP⟩, hn⟩ := hs
  unfold mid.sha2.Sha256State.finish_x8
  step as ⟨m0, hm0⟩
  have hm0' : m0 = messages.val[0]! := by rw [hm0, getElem!_pos messages.val 0 (by scalar_tac)]
  have hml : m0.len.val = m0.length := by simp [Slice.len]
  step with sha256_length_spec P s m0.len hn (by rw [hml, hm0']; omega) as ⟨l, bits, hbits, hlv⟩
  simp only [hb.held, bind_ok]
  rw [hg.sha256_finish_x8]
  apply WP.spec_mono (sha256FinishX8_spec hb hg.sha256_check h3.2.2.1 P s.h messages l ⟨hh, hP⟩ hl heq)
  intro r hr j hj
  rw [hr j hj, sha256Finished, hlv,
    pad_bv P (messages.val[j]!).val bits hP (by rw [hbits, hml, hm0', ← heq j hj])]
  rfl

end rind.x86_64.SlhDsaGlue
