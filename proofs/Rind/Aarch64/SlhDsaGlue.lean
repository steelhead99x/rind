module
public import Rind.Aarch64.SlhDsaShake
public import Rind.Aarch64.Sha256x4
public import Rind.Aarch64.Sha
public import Rind.Aarch64.ShaBlocks
import Rind.Bytes
@[expose] public section

/-! SLH-DSA's multilane glue on aarch64, which Aeneas cannot translate: the
SHAKE256 kernels `shake256_xn` batches lanes with, which run nothing off
x86_64, and `sha256_finish_x8`, eight SHA-256 hashes continuing one chaining
value, four lanes at a time with the SHA-256 instructions. Each is modelled
by hand, quoting its Rust, which `admin/prove` checks, and the models are
proven from the four-lane block's theorem to compute each lane's hash.
`Glue` takes the translation's opaque entry points to be these models. -/

open Aeneas Aeneas.Std Result rind.spec rind.simd rind.vale
open core.core_arch.arm_shared.neon (uint32x4_t)

namespace rind.aarch64.SlhDsaGlue

open SlhDsaShake

/-! ## The SHAKE256 kernels -/

/-- `crate::low::sha3_keccak4x_shake256`, which runs no kernel off x86_64.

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

```
-/
def keccak4x {P : Usize} (_inputs : Std.Array (Std.Array (Slice U8) P) 4#usize)
    (_rc : Std.Array U64 24#usize) (out : Std.Array (Std.Array U8 32#usize) 4#usize) :
    Result (Bool × Std.Array (Std.Array U8 32#usize) 4#usize) :=
  ok (false, out)

/-- `crate::low::sha3_keccak8x_shake256`, which runs no kernel off x86_64.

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

```
-/
def keccak8x {P : Usize} (_inputs : Std.Array (Std.Array (Slice U8) P) 8#usize)
    (_rc : Std.Array U64 24#usize) (out : Std.Array (Std.Array U8 32#usize) 8#usize) :
    Result (Bool × Std.Array (Std.Array U8 32#usize) 8#usize) :=
  ok (false, out)

theorem keccak4x_kernel {P : Usize} : SlhDsaShake.Kernel (keccak4x (P := P)) := by
  intro full out _ _
  simp [keccak4x]

theorem keccak8x_kernel {P : Usize} : SlhDsaShake.Kernel (keccak8x (P := P)) := by
  intro full out _ _
  simp [keccak8x]

/-! ## The eight-way SHA-256 glue -/

/-- `crate::low::generic::sha256x8::sha256_finish_x8`'s loop, from message
`j`. -/
def finishGeneric (state : Std.Array U32 8#usize) (messages : Slice (Slice U8))
    (length : Std.Array U8 8#usize) (j : Usize) (digests : Std.Array (Std.Array U8 32#usize) 8#usize) :
    Result (Std.Array (Std.Array U8 32#usize) 8#usize) :=
  if j.val < 8 ∧ j.val < messages.length then do
    let message ← Slice.index_usize messages j
    let digest ← low.aarch64.sha256.sha256_finish state message length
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


/-- Each of `blocks`' 64 bytes at `start`. -/
def blocksAt (blocks : Std.Array (Slice U8) 4#usize) (start : Nat) : Std.Array (Slice U8) 4#usize :=
  Std.Array.from (blocks.val.map fun b => Slice.from ((b.val.drop start).take 64) (by
    have := b.property; simp only [List.length_take, List.length_drop]; omega)) (by simp)

/-- `finish_neon`'s loop over each lane's blocks, from byte `start`. -/
def neonBlocks (blocks : Std.Array (Slice U8) 4#usize) (len start : Nat)
    (abcd efgh : Std.Array uint32x4_t 4#usize) :
    Result (Std.Array uint32x4_t 4#usize × Std.Array uint32x4_t 4#usize) :=
  if start < len then
    if ∀ j < 4, start + 64 ≤ (blocks.val[j]!).length then do
      let (abcd1, efgh1) ← low.aarch64.sha256x8.block abcd efgh (blocksAt blocks start)
      neonBlocks blocks len (start + 64) abcd1 efgh1
    else fail .panic
  else ok (abcd, efgh)
termination_by len - start

/-- `vst1q_u8` of each half's words byte-reversed: the big-endian digest. -/
def digestOf (abcd efgh : uint32x4_t) : Std.Array U8 32#usize :=
  Std.Array.from ((storeBytes (rev32 abcd)).val ++ (storeBytes (rev32 efgh)).val) (by
    simp [storeBytes, leQuad32ToBytes])

/-- `finish_neon`: the four lanes' digests, each continuing `state` over its
whole blocks and then its padded ones.

```rust
fn finish_neon(
    state: &[u32; 8],
    whole: [&[u8]; WIDTH],
    padded: [&[u8]; WIDTH],
) -> [[u8; 32]; WIDTH] {
    // SAFETY: `state` is 8 readable words.
    let (abcd, efgh) = unsafe {
        (
            vld1q_u32(state[..4].as_ptr()),
            vld1q_u32(state[4..].as_ptr()),
        )
    };
    let (mut abcd, mut efgh) = ([abcd; WIDTH], [efgh; WIDTH]);
    for blocks in [whole, padded] {
        let len = blocks[0].len();
        assert!(len.is_multiple_of(64) && blocks.iter().all(|b| b.len() == len));
        for start in (0..len).step_by(64) {
            (abcd, efgh) = block(abcd, efgh, blocks.map(|b| &b[start..start + 64]));
        }
    }

    let mut digests = [[0u8; 32]; WIDTH];
    for (j, digest) in digests.iter_mut().enumerate() {
        // SAFETY: each digest is 32 writable bytes.
        unsafe {
            vst1q_u8(
                digest[..16].as_mut_ptr(),
                vrev32q_u8(vreinterpretq_u8_u32(abcd[j])),
            );
            vst1q_u8(
                digest[16..].as_mut_ptr(),
                vrev32q_u8(vreinterpretq_u8_u32(efgh[j])),
            );
        }
    }
    digests
}

```
-/
def finishNeon (state : Std.Array U32 8#usize) (whole padded : Std.Array (Slice U8) 4#usize) :
    Result (Std.Array (Std.Array U8 32#usize) 4#usize) := do
  let abcd := ofLanes32 fun i => (state.val[i]!).bv
  let efgh := ofLanes32 fun i => (state.val[4 + i]!).bv
  let len := (whole.val[0]!).length
  massert (len % 64 = 0 ∧ whole.val.all fun b => b.length = len)
  let (abcd1, efgh1) ← neonBlocks whole len 0 (Std.Array.repeat 4#usize abcd)
    (Std.Array.repeat 4#usize efgh)
  let len2 := (padded.val[0]!).length
  massert (len2 % 64 = 0 ∧ padded.val.all fun b => b.length = len2)
  let (abcd2, efgh2) ← neonBlocks padded len2 0 abcd1 efgh1
  ok (Std.Array.from ((List.range 4).map fun j => digestOf (abcd2.val[j]!) (efgh2.val[j]!)) (by simp))

/-- `finish_group`'s `pad` of a lane's rest after `whole`, into fresh zeroed
blocks. -/
def padLane (lane : Slice U8) (whole : Usize) (length : Std.Array U8 8#usize) : Result (Slice U8) := do
  let rest ← core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := whole } lane
  let (padded, _) ← low.generic.blockwise.pad rest length
    (Std.Array.repeat 2#usize (Std.Array.repeat 64#usize 0#u8))
  ok padded

/-- `finish_group`: the four lanes' digests, each split where the first
lane's whole blocks end and its rest padded.

```rust
fn finish_group(
    state: &[u32; 8],
    lanes: [&[u8]; WIDTH],
    length: [u8; 8],
    _token: HaveCryptoExt,
) -> [[u8; 32]; WIDTH] {
    let (whole, _) = split_tail::<64, 8>(lanes[0]);
    let whole = whole.len();
    let mut last = [[[0u8; 64]; 2]; WIDTH];
    let mut padded = [&[][..]; WIDTH];
    for ((padded, last), lane) in padded.iter_mut().zip(&mut last).zip(lanes) {
        *padded = pad(&lane[whole..], length, last);
    }
    // SAFETY: `_token` proves the CPU has the SHA-256 instructions, and rind
    // requires NEON.
    unsafe { finish_neon(state, lanes.map(|lane| &lane[..whole]), padded) }
}

```
-/
def finishGroup (state : Std.Array U32 8#usize) (lanes : Std.Array (Slice U8) 4#usize)
    (length : Std.Array U8 8#usize) : Result (Std.Array (Std.Array U8 32#usize) 4#usize) := do
  let (whole, _) ← low.generic.blockwise.split_tail 64#usize 8#usize (lanes.val[0]!)
  let p0 ← padLane (lanes.val[0]!) (Slice.len whole) length
  let p1 ← padLane (lanes.val[1]!) (Slice.len whole) length
  let p2 ← padLane (lanes.val[2]!) (Slice.len whole) length
  let p3 ← padLane (lanes.val[3]!) (Slice.len whole) length
  if ∀ j < 4, whole.length ≤ (lanes.val[j]!).length then
    finishNeon state
      (Std.Array.from (lanes.val.map fun l => Slice.from (l.val.take whole.length) (by
        have := l.property; simp only [List.length_take]; omega)) (by simp))
      (Std.Array.from [p0, p1, p2, p3] rfl)
  else fail .panic

/-- `finish`'s loop body: a chunk of one to four messages' digests over
`digests`, the serial routine's up to `SERIAL` messages and otherwise
`finish_group`'s, the lanes past the chunk hashing its last again. -/
def chunkDigests (state : Std.Array U32 8#usize) (group : Slice (Slice U8))
    (length : Std.Array U8 8#usize) (digests : Std.Array (Std.Array U8 32#usize) 4#usize) :
    Result (Std.Array (Std.Array U8 32#usize) 4#usize) :=
  if h : group.length ≤ 2 then do
    let serial ← sha256FinishGeneric state group length
    ok (Std.Array.from (serial.val.take group.length ++ digests.val.drop group.length) (by
      have h1 : serial.val.length = 8 := serial.property
      have h2 : digests.val.length = 4 := digests.property
      rw [List.length_append, List.length_take, List.length_drop, h1, h2]
      show _ = 4
      simp only [Slice.length] at h ⊢
      omega))
  else
    finishGroup state
      (Std.Array.from ((List.range 4).map fun j => group.val[min j (group.length - 1)]!) (by simp))
      length

/-- `finish`: one to eight messages of one length, four lanes at a time. The
assertion leaves at most two chunks of `WIDTH`, one for each half of the
digests.

```rust
const WIDTH: usize = 4;

const SERIAL: usize = 2;

fn finish(
    state: &[u32; 8],
    messages: &[&[u8]],
    length: [u8; 8],
    token: HaveCryptoExt,
) -> [[u8; 32]; 8] {
    assert!((1..=8).contains(&messages.len()));
    let len = messages[0].len();
    assert!(messages.iter().all(|m| m.len() == len));

    let mut digests = [[0u8; 32]; 8];
    for (group, digests) in messages
        .chunks(WIDTH)
        .zip(digests.as_chunks_mut::<WIDTH>().0)
    {
        if group.len() <= SERIAL {
            let serial = crate::low::generic::sha256x8::sha256_finish_x8(state, group, length);
            digests[..group.len()].copy_from_slice(&serial[..group.len()]);
            continue;
        }
        // Unused lanes hash the group's last message again.
        let lanes = core::array::from_fn(|j| group[Ord::min(j, group.len() - 1)]);
        *digests = finish_group(state, lanes, length, token);
    }
    digests
}

```
-/
def finish (state : Std.Array U32 8#usize) (messages : Slice (Slice U8))
    (length : Std.Array U8 8#usize) : Result (Std.Array (Std.Array U8 32#usize) 8#usize) := do
  massert (1 ≤ messages.length ∧ messages.length ≤ 8)
  let len := (messages.val[0]!).length
  massert (messages.val.all fun m => m.length = len)
  let zeros := Std.Array.repeat 4#usize (Std.Array.repeat 32#usize 0#u8)
  let d0 ← chunkDigests state (Slice.from (messages.val.take 4) (by
    have := messages.property; simp only [List.length_take]; omega)) length zeros
  let d1 ← if 4 < messages.length then
      chunkDigests state (Slice.from (messages.val.drop 4) (by
        have := messages.property; simp only [List.length_drop]; omega)) length zeros
    else ok zeros
  ok (Std.Array.from (d0.val ++ d1.val) (by simp))

/-- `crate::low::aarch64::sha256x8::sha256_finish_x8`: four lanes at a time
with the SHA-256 instructions, and otherwise one message at a time.

```rust
pub(crate) fn sha256_finish_x8(
    state: &[u32; 8],
    messages: &[&[u8]],
    length: [u8; 8],
) -> [[u8; 32]; 8] {
    match HaveCryptoExt::check() {
        Some(token) => finish(state, messages, length, token),
        None => crate::low::generic::sha256x8::sha256_finish_x8(state, messages, length),
    }
}

```
-/
def sha256FinishX8 (state : Std.Array U32 8#usize) (messages : Slice (Slice U8))
    (length : Std.Array U8 8#usize) : Result (Std.Array (Std.Array U8 32#usize) 8#usize) := do
  let c ← low.aarch64.cpu.HaveCryptoExt.check
  match c with
  | some _ => finish state messages length
  | none => sha256FinishGeneric state messages length

/-! ### Proofs -/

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

/-- The serial routine's digests of up to eight messages. -/
theorem sha256FinishGeneric_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (messages : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hl : messages.length ≤ 8) :
    sha256FinishGeneric state messages length ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256Finished P (messages.val[j]!).val length.val ⦄ := by
  unfold sha256FinishGeneric
  apply WP.spec_mono (finishGeneric_spec hb P state messages length hR _ 0#usize _ rfl)
  intro r hr j hj
  exact (hr j (by omega)).1 (by simp) hj

/-- A lane's two vectors hold the hash value after `p`'s whole blocks. -/
def PairAbsorbed (p : List U8) (a e : BitVec 128) : Prop :=
  sha256x4.states a e = (rind.spec.blocks 64 (bv p)).foldl sha256.compress sha256.H0 ∧
    p.length % 64 = 0

theorem pairAbsorbed_append {p b : List U8} {a e a' e' : BitVec 128} (hR : PairAbsorbed p a e)
    (hb : b.length = 64) (hh : sha256x4.states a' e' = sha256.compress (sha256x4.states a e) (bv b)) :
    PairAbsorbed (p ++ b) a' e' := by
  refine ⟨?_, by simp [hR.2, hb]⟩
  rw [hh, hR.1, show bv (p ++ b) = bv p ++ bv b from List.map_append,
    blocks_append (by decide) _ _ (by simp [bv, hR.2]), List.foldl_append,
    blocks_single 64 (by norm_num) (bv b) (by simp [bv, hb]), List.foldl_cons, List.foldl_nil]

theorem blocksAt_val (blocks : Std.Array (Slice U8) 4#usize) (start j : Nat) (hj : j < 4) :
    ((blocksAt blocks start).val[j]!).val = ((blocks.val[j]!).val.drop start).take 64 := by
  rw [blocksAt, Std.Array.from_val, getElem!_pos _ j (by simp; omega), List.getElem_map, Slice.from_val,
    ← getElem!_pos blocks.val j (by simp; omega)]

theorem arr_getElem {α : Type} [Inhabited α] {n : Usize} (v : Std.Array α n) (j : Nat)
    (h : j < v.val.length) : v[j] = v.val[j]! := by
  rw [getElem!_pos v.val j h]; rfl

theorem neonBlocks_spec (X : Nat → List U8) (blocks : Std.Array (Slice U8) 4#usize) (len : Nat)
    (hlen : ∀ j < 4, (blocks.val[j]!).length = len) (hl : len % 64 = 0) :
    ∀ (n start : Nat) (abcd efgh : Std.Array uint32x4_t 4#usize),
    len - start ≤ n → start % 64 = 0 → start ≤ len →
    (∀ j < 4, PairAbsorbed (X j ++ (blocks.val[j]!).val.take start) (abcd.val[j]!) (efgh.val[j]!)) →
    neonBlocks blocks len start abcd efgh ⦃ abcd' efgh' => ∀ j < 4,
      PairAbsorbed (X j ++ (blocks.val[j]!).val) (abcd'.val[j]!) (efgh'.val[j]!) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro start abcd efgh hn hs hsl hm
    rw [neonBlocks, ite_eq_right (by omega)]
    simp only [WP.spec_ok, WP.uncurry'_pair]
    intro j hj
    have := hm j hj
    rwa [show start = len by omega, List.take_of_length_le (by rw [← hlen j hj])] at this
  | succ n ih =>
    intro start abcd efgh hn hs hsl hm
    rw [neonBlocks]
    split
    · rename_i hlt
      have hc : ∀ j < 4, start + 64 ≤ (blocks.val[j]!).length := fun j hj => by
        rw [hlen j hj]; omega
      rw [ite_eq_left hc]
      have hb64 : ∀ j < 4, ((blocksAt blocks start).val[j]!).val.length = 64 := fun j hj => by
        have := hc j hj
        simp only [Slice.length] at this
        rw [blocksAt_val blocks start j hj]
        simp only [List.length_take, List.length_drop]
        omega
      step with sha256x4.block_spec abcd efgh (blocksAt blocks start) (fun j => by
        have := hb64 j.val j.isLt
        rwa [getElem!_pos _ j.val (by simp)] at this) as ⟨abcd1, efgh1, hr⟩
      refine ih (start + 64) abcd1 efgh1 (by omega) (by omega) (by omega) ?_
      intro j hj
      have := pairAbsorbed_append (hm j hj) (b := ((blocks.val[j]!).val.drop start).take 64)
        (by
          have := hc j hj
          simp only [Slice.length] at this
          simp only [List.length_take, List.length_drop]
          omega)
        (by
          have h1 := hr ⟨j, hj⟩
          simp only at h1
          rw [h1, arr_getElem abcd j (by simp; omega), arr_getElem efgh j (by simp; omega),
            arr_getElem (blocksAt blocks start) j (by simp; omega), blocksAt_val blocks start j hj]
          rfl)
      rwa [List.append_assoc, ← List.take_add] at this
    · rename_i hge
      simp only [WP.spec_ok, WP.uncurry'_pair]
      intro j hj
      have := hm j hj
      rwa [show start = len by omega, List.take_of_length_le (by rw [← hlen j hj])] at this

theorem states_load (state : Std.Array U32 8#usize) :
    sha256x4.states (ofLanes32 fun i => (state.val[i]!).bv) (ofLanes32 fun i => (state.val[4 + i]!).bv) =
      words state.val := by
  have hl : state.val.length = 8 := state.property
  generalize state.val = l at hl ⊢
  match l, hl with
  | [s0, s1, s2, s3, s4, s5, s6, s7], _ =>
    simp [sha256x4.states, words, List.range_succ, rind.select.lane32_ofLanes32]

theorem toBEBytes_wbyte (w : BitVec 32) :
    w.toBEBytes = [wbyte w 3, wbyte w 2, wbyte w 1, wbyte w 0] := by
  have hl : w.toLEBytes.length = 4 := by simp
  apply List.ext_getElem (by simp [BitVec.toBEBytes, hl])
  intro i h1 h2
  have hi : i < 4 := by simpa using h2
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp only [BitVec.toBEBytes, List.getElem_reverse]
  rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ _ hj (by rw [hl]; omega)]
  interval_cases i <;> simp [hl, wbyte, BitVec.getElem_extractLsb'] <;>
    exact (BitVec.getLsbD_eq_getElem (by omega)).symm

theorem bytes_rev32 (a : BitVec 128) :
    leQuad32ToBytes (rev32 a) = ((List.range 4).map (lane32 a)).flatMap BitVec.toBEBytes := by
  rw [leQuad32ToBytes, show (fun i => (rev32 a).extractLsb' (8 * i) 8) = byte (rev32 a) from rfl]
  simp [rev32, byte_ofBytes, List.range_succ, toBEBytes_wbyte, wbyte_lane32]

theorem digestOf_bv (a e : BitVec 128) :
    bv (digestOf a e).val = (sha256x4.states a e).flatMap BitVec.toBEBytes := by
  rw [digestOf, Std.Array.from_val, sha256x4.states, List.flatMap_append, ← bytes_rev32, ← bytes_rev32]
  simp [bv, storeBytes, Function.comp_def]

/-- `finish_neon` of lanes of whole blocks: each lane's digest is SHA-256's
from `state`, which has absorbed `P`, over its blocks of `whole`, then of
`padded`. -/
theorem finishNeon_spec (P : List U8) (state : Std.Array U32 8#usize)
    (whole padded : Std.Array (Slice U8) 4#usize) (hR : Absorbed sha256.compress sha256.H0 P state)
    (w t : Nat) (hw : w % 64 = 0) (ht : t % 64 = 0)
    (hwl : ∀ j < 4, (whole.val[j]!).length = w) (htl : ∀ j < 4, (padded.val[j]!).length = t) :
    finishNeon state whole padded ⦃ r => ∀ j < 4, bv (r.val[j]!).val =
      ((rind.spec.blocks 64 (bv (P ++ (whole.val[j]!).val ++ (padded.val[j]!).val))).foldl
        sha256.compress sha256.H0).flatMap BitVec.toBEBytes ⦄ := by
  have hall : ∀ (B : Std.Array (Slice U8) 4#usize) (n : Nat), (∀ j < 4, (B.val[j]!).length = n) →
      (B.val.all fun b => b.length = (B.val[0]!).length) = true := by
    intro B n hB
    rw [List.all_eq_true]
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hj4 : j < 4 := by simpa using hj
    simp only [decide_eq_true_eq]
    rw [← getElem!_pos B.val j hj, hB j hj4, hB 0 (by omega)]
  have hrep : ∀ (x : uint32x4_t) j, j < 4 → (Std.Array.repeat 4#usize x).val[j]! = x := by
    intro x j hj
    have : (Std.Array.repeat 4#usize x).val = List.replicate 4 x := rfl
    rw [this, getElem!_pos _ j (by simp; omega), List.getElem_replicate]
  unfold finishNeon
  have hw0 := hall whole w hwl
  have ht0 := hall padded t htl
  rw [hwl 0 (by omega)] at hw0
  rw [htl 0 (by omega)] at ht0
  simp only [hwl 0 (by omega), htl 0 (by omega)]
  step
  step with neonBlocks_spec (fun _ => P) whole w hwl hw _ 0
    (Std.Array.repeat 4#usize (ofLanes32 fun i => (state.val[i]!).bv))
    (Std.Array.repeat 4#usize (ofLanes32 fun i => (state.val[4 + i]!).bv)) le_rfl (by simp) (by omega)
    (fun j hj => by
      rw [List.take_zero, List.append_nil, hrep _ j hj, hrep _ j hj]
      exact ⟨by rw [states_load, hR.1], hR.2⟩) as ⟨abcd1, efgh1, h1⟩
  step
  step with neonBlocks_spec (fun j => P ++ (whole.val[j]!).val) padded t htl ht _ 0 _ _ le_rfl (by simp)
    (by omega) (fun j hj => by rw [List.take_zero, List.append_nil]; exact h1 j hj)
    as ⟨abcd2, efgh2, h2⟩
  intro j hj
  rw [Std.Array.from_val, getElem!_pos _ j (by simp; omega), List.getElem_map, List.getElem_range,
    digestOf_bv, (h2 j hj).1]

theorem padLane_spec (lane : Slice U8) (whole : Usize) (length : Std.Array U8 8#usize)
    (hw : whole.val ≤ lane.length) (hr : lane.length - whole.val + 1 + 8 ≤ 2 * 64) :
    padLane lane whole length ⦃ p => p.val = lane.val.drop whole.val ++ [128#u8] ++
      List.replicate (padZeros 64 8 (lane.length - whole.val)) 0#u8 ++ length.val ⦄ := by
  unfold padLane
  step as ⟨rest, hrest, hrestl⟩
  have hrl : rest.length = lane.length - whole.val := hrestl
  step with pad_spec rest length (N := 64#usize) (L := 8#usize) (by simp) (by scalar_tac) (by simp)
    (by rw [hrl]; simpa using hr) as ⟨padded, l, hpv⟩
  rw [hpv, ← hrest, hrl]

/-- `finish_group` of lanes of one length: each lane's digest is SHA-256's
of `P`, then the lane, padded and closed by `length`. -/
theorem finishGroup_spec (P : List U8) (state : Std.Array U32 8#usize)
    (lanes : Std.Array (Slice U8) 4#usize) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (len : Nat)
    (hl : ∀ j < 4, (lanes.val[j]!).length = len) :
    finishGroup state lanes length ⦃ r => ∀ j < 4,
      bv (r.val[j]!).val = sha256Finished P (lanes.val[j]!).val length.val ⦄ := by
  unfold finishGroup
  have h0 := hl 0 (by omega)
  step with split_tail_spec (lanes.val[0]!) (N := 64#usize) (L := 8#usize) (by simp) (by scalar_tac)
    (by simp) as ⟨whole, rest0, hwm, hwr, hrl, hpz⟩
  have hwl : whole.length + rest0.length = len := by
    show whole.val.length + rest0.val.length = _
    rw [← List.length_append, hwr]; exact h0
  have hwlen : whole.len.val = whole.length := by simp [Slice.len]
  have hpad : ∀ j < 4, padLane (lanes.val[j]!) whole.len length ⦃ p => p.val =
      (lanes.val[j]!).val.drop whole.length ++ [128#u8] ++
        List.replicate (padZeros 64 8 (len - whole.length)) 0#u8 ++ length.val ⦄ := by
    intro j hj
    apply WP.spec_mono (padLane_spec (lanes.val[j]!) whole.len length (by rw [hwlen, hl j hj]; omega)
      (by rw [hwlen, hl j hj]; omega))
    intro p hp
    rw [hp, hwlen, hl j hj]
  step with hpad 0 (by omega) as ⟨p0, hp0⟩
  step with hpad 1 (by omega) as ⟨p1, hp1⟩
  step with hpad 2 (by omega) as ⟨p2, hp2⟩
  step with hpad 3 (by omega) as ⟨p3, hp3⟩
  rw [ite_eq_left (fun j hj => by rw [hl j hj]; omega)]
  have hpv : ∀ j < 4, ((Std.Array.from [p0, p1, p2, p3] rfl : Std.Array (Slice U8) 4#usize).val[j]!).val =
      (lanes.val[j]!).val.drop whole.length ++ [128#u8] ++
        List.replicate (padZeros 64 8 (len - whole.length)) 0#u8 ++ length.val := by
    intro j hj
    interval_cases j <;> simp [hp0, hp1, hp2, hp3]
  have hwv : ∀ j < 4, ((Std.Array.from (lanes.val.map fun l => Slice.from (l.val.take whole.length) (by
      have := l.property; simp only [List.length_take]; omega)) (by simp) :
      Std.Array (Slice U8) 4#usize).val[j]!).val = (lanes.val[j]!).val.take whole.length := by
    intro j hj
    rw [Std.Array.from_val, getElem!_pos _ j (by simp; omega), List.getElem_map, Slice.from_val,
      ← getElem!_pos lanes.val j (by simp; omega)]
  have h8 : length.val.length = 8 := by simp
  have hpm := pad_mod (N := 64) (L := 8) (len - whole.length) (by norm_num)
  refine WP.spec_mono (finishNeon_spec P state _ _ hR whole.length
    (len - whole.length + 1 + 8 + padZeros 64 8 (len - whole.length)) hwm (by omega) ?_ ?_) ?_
  · intro j hj
    simp only [Slice.length]
    rw [hwv j hj, List.length_take]
    have := hl j hj
    simp only [Slice.length] at this hwl ⊢
    omega
  · intro j hj
    simp only [Slice.length]
    rw [hpv j hj]
    have := hl j hj
    simp only [List.length_append, List.length_drop, List.length_replicate, List.length_singleton, h8,
      Slice.length] at this hwl ⊢
    omega
  intro r hr j hj
  rw [hr j hj, hwv j hj, hpv j hj, sha256Finished]
  have hm : whole.length ≤ (lanes.val[j]!).val.length := by
    have := hl j hj; simp only [Slice.length] at this hwl ⊢; omega
  have hpz' : padZeros 64 8 (len - whole.length) = padZeros 64 8 (lanes.val[j]!).val.length := by
    rw [← hl j hj]; exact padZeros_sub hwm hm
  rw [hpz']
  simp only [List.append_assoc]
  rw [← List.append_assoc ((lanes.val[j]!).val.take whole.length), List.take_append_drop]

/-- A chunk of one to four messages of one length: each digest is SHA-256's
of `P`, then the message, padded and closed by `length`. -/
theorem chunkDigests_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (group : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (digests : Std.Array (Std.Array U8 32#usize) 4#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hg : 1 ≤ group.length ∧ group.length ≤ 4)
    (len : Nat) (heq : ∀ j < group.length, (group.val[j]!).length = len) :
    chunkDigests state group length digests ⦃ r => ∀ j < group.length,
      bv (r.val[j]!).val = sha256Finished P (group.val[j]!).val length.val ⦄ := by
  unfold chunkDigests
  split
  · rename_i h
    step with sha256FinishGeneric_spec hb P state group length hR (by omega) as ⟨serial, hs⟩
    intro j hj
    have hsl : serial.val.length = 8 := serial.property
    rw [Std.Array.from_val, getElem!_append_of_lt _ _ (by
      rw [List.length_take, hsl]; simp only [Slice.length] at hj h ⊢; omega),
      getElem!_take_lt _ _ _ hj, hs j hj]
  · rename_i h
    apply WP.spec_mono (finishGroup_spec P state _ length hR len (fun j hj => by
      rw [Std.Array.from_val, getElem!_pos _ j (by simp; omega), List.getElem_map, List.getElem_range]
      exact heq _ (by omega)))
    intro r hr j hj
    rw [hr j (by omega), Std.Array.from_val, getElem!_pos _ j (by simp; omega), List.getElem_map,
      List.getElem_range, Nat.min_eq_left (by omega)]

/-- `finish` of one to eight messages of one length. -/
theorem finish_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (messages : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hl : 1 ≤ messages.length ∧ messages.length ≤ 8)
    (heq : ∀ j < messages.length, (messages.val[j]!).length = (messages.val[0]!).length) :
    finish state messages length ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256Finished P (messages.val[j]!).val length.val ⦄ := by
  have hall : (messages.val.all fun m => m.length = (messages.val[0]!).length) = true := by
    rw [List.all_eq_true]
    intro m hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have := heq j hj
    rw [getElem!_pos messages.val j hj] at this
    simpa using this
  have hm := messages.property
  replace hl : 1 ≤ messages.val.length ∧ messages.val.length ≤ 8 := hl
  have hlt : (Slice.from (messages.val.take 4) (by simp only [List.length_take]; exact (Nat.min_le_right _ _).trans hm) :
      Slice (Slice U8)).length = min 4 messages.val.length := by
    simp only [Slice.length, Slice.from_val, List.length_take]
  have hld : (Slice.from (messages.val.drop 4) (by simp only [List.length_drop]; exact (Nat.sub_le _ _).trans hm) :
      Slice (Slice U8)).length = messages.val.length - 4 := by
    simp only [Slice.length, Slice.from_val, List.length_drop]
  unfold finish
  step
  step
  step with chunkDigests_spec hb P state (Slice.from (messages.val.take 4) (by
      simp only [List.length_take]; exact (Nat.min_le_right _ _).trans hm)) length _ hR (by rw [hlt]; omega) (messages.val[0]!).length
    (fun j hj => by
      rw [hlt] at hj
      rw [Slice.from_val, getElem!_take_lt _ _ _ (by omega)]
      exact heq j (by show _ < messages.val.length; omega)) as ⟨d0, hd0⟩
  have hd0v : d0.val.length = 4 := d0.property
  split
  · rename_i h4
    simp only [Slice.length] at h4
    step with chunkDigests_spec hb P state (Slice.from (messages.val.drop 4) (by
        simp only [List.length_drop]; exact (Nat.sub_le _ _).trans hm)) length _ hR (by rw [hld]; omega) (messages.val[0]!).length
      (fun j hj => by
        rw [hld] at hj
        rw [Slice.from_val, getElem!_drop_add]
        exact heq _ (by show _ < messages.val.length; omega)) as ⟨d1, hd1⟩
    intro j hj
    replace hj : j < messages.val.length := hj
    rw [Std.Array.from_val]
    by_cases hj4 : j < 4
    · rw [getElem!_append_of_lt _ _ (by omega)]
      have := hd0 j (by rw [hlt]; omega)
      rwa [Slice.from_val, getElem!_take_lt _ _ _ hj4] at this
    · rw [getElem!_append_of_ge _ _ (by omega), hd0v]
      have := hd1 (j - 4) (by rw [hld]; omega)
      rwa [Slice.from_val, getElem!_drop_add, show 4 + (j - 4) = j by omega] at this
  · rename_i h4
    replace h4 : ¬ 4 < messages.val.length := h4
    simp only [bind_ok, WP.spec_ok]
    intro j hj
    replace hj : j < messages.val.length := hj
    rw [Std.Array.from_val, getElem!_append_of_lt _ _ (by omega)]
    have := hd0 j (by rw [hlt]; omega)
    rwa [Slice.from_val, getElem!_take_lt _ _ _ (by omega)] at this

/-- `sha256_finish_x8` of one to eight messages of one length, from a hash
value that has absorbed `P`: each lane's digest is SHA-256's of `P`, then its
message, padded and closed by `length`. -/
theorem sha256FinishX8_spec (hb : Sha256Blocks) (P : List U8) (state : Std.Array U32 8#usize)
    (messages : Slice (Slice U8)) (length : Std.Array U8 8#usize)
    (hR : Absorbed sha256.compress sha256.H0 P state) (hl : 1 ≤ messages.length ∧ messages.length ≤ 8)
    (heq : ∀ j < messages.length, (messages.val[j]!).length = (messages.val[0]!).length) :
    sha256FinishX8 state messages length ⦃ r => ∀ j < messages.length,
      bv (r.val[j]!).val = sha256Finished P (messages.val[j]!).val length.val ⦄ := by
  obtain ⟨c, hc⟩ := hb.crypto
  unfold sha256FinishX8
  rw [hc, bind_ok]
  exact finish_spec hb P state messages length hR hl heq

/-- `sha3_keccak8x_available` returns, so SLH-DSA picks its lanes. -/
theorem keccak8x_available_ok (_h : RunsSha3) :
    ∃ b, low.generic.keccak4x.sha3_keccak8x_available = ok b :=
  ⟨false, by unfold low.generic.keccak4x.sha3_keccak8x_available; rfl⟩

/-- The multilane glue's entry points are the models above, which `admin/prove`
quote-checks, on lanes whose parts agree in length, which only a debug build's
assertion checks. -/
structure Glue : Prop where
  shake256_xn : ∀ {OUT P : Usize} (inputs : Slice (Std.Array (Slice U8) P))
    (outputs : Slice (Std.Array U8 OUT)), PartsAgree inputs →
    mid.sha3.shake256_xn inputs outputs = shake256Xn keccak4x keccak8x inputs outputs
  sha256_finish_x8 : ∀ (state : Std.Array U32 8#usize) (messages : Slice (Slice U8))
    (length : Std.Array U8 8#usize),
    low.aarch64.sha256x8.sha256_finish_x8 state messages length = sha256FinishX8 state messages length

/-- `shake256_xn` is SHAKE256 of each lane's parts in turn. -/
theorem shake256_xn_spec (hg : Glue) (h : RunsSha3) {OUT P : Usize}
    (inputs : Slice (Std.Array (Slice U8) P)) (outputs : Slice (Std.Array U8 OUT)) (hOUT : OUT.val ≤ 136)
    (hl : 1 ≤ inputs.length ∧ inputs.length ≤ 8) (hlo : inputs.length ≤ outputs.length)
    (ha : PartsAgree inputs) :
    mid.sha3.shake256_xn inputs outputs ⦃ r => r.length = outputs.length ∧ ∀ i < inputs.length,
      bv (r.val[i]!).val = shake256 (laneMsg inputs i P.val) OUT.val ⦄ := by
  rw [hg.shake256_xn inputs outputs ha]
  exact shake256Xn_spec h keccak4x keccak8x keccak4x_kernel keccak8x_kernel inputs outputs hOUT hl hlo ha

/-- `Sha256State::finish_x8` is SHA-256 of what the state has absorbed, then
each message. -/
theorem finish_x8_spec (hg : Glue) (hb : Sha256Blocks) (_h3 : RunsSha3) (P : List U8)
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
  apply WP.spec_mono (sha256FinishX8_spec hb P s.h messages l ⟨hh, hP⟩ hl heq)
  intro r hr j hj
  rw [hr j hj, sha256Finished, hlv,
    pad_bv P (messages.val[j]!).val bits hP (by rw [hbits, hml, hm0', ← heq j hj])]
  rfl

end rind.aarch64.SlhDsaGlue
