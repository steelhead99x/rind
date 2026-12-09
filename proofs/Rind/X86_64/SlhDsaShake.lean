module
public import Rind.X86_64.KeccakDispatch
public import Rind.X86_64.Sha3
public import Rind.SliceInhabited
import Rind.Bytes
@[expose] public section

/-! SLH-DSA's multi-way SHAKE256, `mid::sha3::shake256_xn`, which Aeneas
cannot translate for its function-pointer dispatch: SHAKE256 of one to eight
inputs made of parts, a batch kernel's lanes at once or four states at a
time. It is modelled by hand, quoting its Rust, which `admin/prove` checks,
over the target's kernels, and proven to compute each lane's SHAKE256 from
theirs and Keccak-f's theorems. -/

open Aeneas Aeneas.Std Result rind.spec

namespace rind.x86_64.SlhDsaShake

/-- A SHAKE256 kernel of `L` lanes of `P` parts, as `type Kernel` in the Rust:
it hashes the lanes to 32 bytes each and returns whether the CPU has it. -/
abbrev KernelFn (L P : Usize) : Type :=
  Std.Array (Std.Array (Slice U8) P) L → Std.Array U64 24#usize →
    Std.Array (Std.Array U8 32#usize) L → Result (Bool × Std.Array (Std.Array U8 32#usize) L)

/-- `batch`'s lanes: the inputs, the last repeated to `L`. -/
def fullOf {L P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) :
    Std.Array (Std.Array (Slice U8) P) L :=
  Std.Array.from ((List.range L.val).map fun j => inputs.val[min j (inputs.length - 1)]!) (by simp)

/-- `batch`, with the kernel `hash` of `L` lanes. Its in-place path, which a
full batch of 32-byte outputs takes, writes what its copying path writes,
the `L` digests to the `L` outputs, so this models only the copying path. A
kernel that reports `false` has written nothing.

```rust
type Kernel<const L: usize, const P: usize> =
    fn(&[[&[u8]; P]; L], &[u64; 24], &mut [[u8; 32]; L]) -> bool;

fn batch<const L: usize, const OUT: usize, const P: usize>(
    inputs: &[[&[u8]; P]],
    outputs: &mut [[u8; OUT]],
    hash: Kernel<L, P>,
) -> bool {
    let lanes = inputs.len();
    if OUT == 32
        && let Ok(full) = inputs.try_into()
        && let Some(out) = outputs
            .as_flattened_mut()
            .as_chunks_mut::<32>()
            .0
            .first_chunk_mut::<L>()
    {
        return hash(full, &RC, out);
    }
    let full = core::array::from_fn(|j| inputs[Ord::min(j, lanes - 1)]);
    let mut digests = [[0u8; 32]; L];
    let done = hash(&full, &RC, &mut digests);
    if done {
        for (output, digest) in outputs.iter_mut().zip(&digests[..lanes]) {
            output.copy_from_slice(&digest[..OUT]);
        }
    }
    done
}

```
-/
def batch {L OUT P : Usize} (hash : KernelFn L P) (inputs : Slice (Std.Array (Slice U8) P)) (outputs : Slice (Std.Array U8 OUT)) :
    Result (Bool × Slice (Std.Array U8 OUT)) := do
  let (done, digests) ← hash (fullOf inputs) mid.sha3.RC
    (Std.Array.repeat L (Std.Array.repeat 32#usize 0#u8))
  if done then
    if h : OUT.val ≤ 32 then
      ok (true, Slice.from (outputs.val.mapIdx fun j o =>
        if j < inputs.length then Std.Array.from ((digests.val[j]!).val.take OUT.val) (by simp; omega)
        else o)
        (by simp [outputs.property]))
    else fail .panic
  else ok (false, outputs)

/-- `shake256_x4`'s `permute`: Keccak-f of the first `lanes` states. -/
def permute (lanes : Usize) (states : Std.Array (Std.Array U64 25#usize) 4#usize) :
    Result (Std.Array (Std.Array U64 25#usize) 4#usize) :=
  if lanes = 4#usize then low.x86_64.sha3_keccak4_f1600_shim.sha3_keccak4_f1600 states mid.sha3.RC
  else if lanes = 3#usize then
    low.x86_64.sha3_keccak_nof4_f1600.sha3_keccak_nof4_f1600 3#usize states mid.sha3.RC
  else if lanes = 2#usize then
    low.x86_64.sha3_keccak_nof4_f1600.sha3_keccak_nof4_f1600 2#usize states mid.sha3.RC
  else low.x86_64.sha3_keccak_nof4_f1600.sha3_keccak_nof4_f1600 1#usize states mid.sha3.RC

/-- `shake256_x4`'s loop adding bytes `start` to `stop` of each lane's part
`part` to its state from byte `used`: lanes `j` onward. -/
def addLanes {P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) (part used start stop : Usize)
    (j : Usize) (states : Std.Array (Std.Array U64 25#usize) 4#usize) :
    Result (Std.Array (Std.Array U64 25#usize) 4#usize) :=
  if j.val < 4 ∧ j.val < inputs.length then do
    let input ← Slice.index_usize inputs j
    let p ← Std.Array.index_usize input part
    let bytes ← core.slice.index.SliceIndexRangeUsizeSlice.index { start := start, «end» := stop } p
    let s ← Std.Array.index_usize states j
    let s1 ← mid.sha3.add_bytes s used bytes
    let states1 ← Std.Array.update states j s1
    let j1 ← j + 1#usize
    addLanes inputs part used start stop j1 states1
  else ok states
partial_fixpoint

/-- `shake256_x4`'s `while done < len` loop over part `part`, from byte
`start` of it with `used` bytes of the block absorbed. -/
def absorbPart {P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) (part len : Usize)
    (states : Std.Array (Std.Array U64 25#usize) 4#usize) (used start : Usize) :
    Result (Std.Array (Std.Array U64 25#usize) 4#usize × Usize) :=
  if start.val < len.val then do
    let room ← 136#usize - used
    let left ← len - start
    let take := core.cmp.impls.OrdUsize.min room left
    let stop ← start + take
    let states1 ← addLanes inputs part used start stop 0#usize states
    let used1 ← used + take
    if used1 = 136#usize then
      let states2 ← permute (Slice.len inputs) states1
      absorbPart inputs part len states2 0#usize stop
    else absorbPart inputs part len states1 used1 stop
  else ok (states, used)
partial_fixpoint

/-- `shake256_x4`'s loop over the parts, from part `part`. -/
def absorbParts {P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) (part : Usize)
    (states : Std.Array (Std.Array U64 25#usize) 4#usize) (used : Usize) :
    Result (Std.Array (Std.Array U64 25#usize) 4#usize × Usize) :=
  if part.val < P.val then do
    let input ← Slice.index_usize inputs 0#usize
    let p ← Std.Array.index_usize input part
    let (states1, used1) ← absorbPart inputs part (Slice.len p) states used 0#usize
    let part1 ← part + 1#usize
    absorbParts inputs part1 states1 used1
  else ok (states, used)
partial_fixpoint

/-- `shake256_x4`'s padding of the first `lanes` states, from state `j`. -/
def padLanes (lanes used j : Usize) (states : Std.Array (Std.Array U64 25#usize) 4#usize) :
    Result (Std.Array (Std.Array U64 25#usize) 4#usize) :=
  if j.val < lanes.val then do
    let s ← Std.Array.index_usize states j
    let s1 ← mid.sha3.pad 136#usize 31#u8 s used
    let states1 ← Std.Array.update states j s1
    let j1 ← j + 1#usize
    padLanes lanes used j1 states1
  else ok states
partial_fixpoint

/-- `shake256_x4`'s stores of the first `lanes` states, from state `j`. -/
def storeLanes {OUT : Usize} (lanes j : Usize) (states : Std.Array (Std.Array U64 25#usize) 4#usize)
    (outputs : Slice (Std.Array U8 OUT)) : Result (Slice (Std.Array U8 OUT)) :=
  if j.val < 4 ∧ j.val < lanes.val then do
    let s ← Std.Array.index_usize states j
    let output ← Slice.index_usize outputs j
    let (o, back) ← lift (Std.Array.to_slice_mut output)
    let o1 ← mid.sha3.store_bytes s o
    let outputs1 ← Slice.update outputs j (back o1)
    let j1 ← j + 1#usize
    storeLanes lanes j1 states outputs1
  else ok outputs
partial_fixpoint

/-- `shake256_x4`: SHAKE256 of one to four inputs, a state each.

```rust
fn shake256_x4<const OUT: usize, const P: usize>(inputs: &[[&[u8]; P]], outputs: &mut [[u8; OUT]]) {
    const R: usize = SHAKE_256_R_BYTES;
    let lanes = inputs.len();
    // A short batch leaves stale states in the unused lanes, whose outputs
    // are never read.
    let permute = |states: &mut [[u64; 25]; 4]| match lanes {
        4 => sha3_keccak4_f1600(states, &RC),
        3 => sha3_keccak_nof4_f1600::<3>(states, &RC),
        2 => sha3_keccak_nof4_f1600::<2>(states, &RC),
        _ => sha3_keccak_nof4_f1600::<1>(states, &RC),
    };
    let mut states = [[0u64; 25]; 4];
    // The bytes of the current block absorbed so far, under `R`.
    let mut used = 0;
    for part in 0..P {
        let len = inputs[0][part].len();
        debug_assert!(inputs.iter().all(|input| input[part].len() == len));
        let mut done = 0;
        while done < len {
            let take = Ord::min(R - used, len - done);
            for (s, input) in states.iter_mut().zip(inputs) {
                add_bytes(s, used, &input[part][done..done + take]);
            }
            (used, done) = (used + take, done + take);
            if used == R {
                permute(&mut states);
                used = 0;
            }
        }
    }
    // The padding closes the last block, even an empty one.
    for s in &mut states[..lanes] {
        pad::<R, SHAKE_PAD_BYTE>(s, used);
    }
    permute(&mut states);

    for (s, output) in states.iter().zip(&mut outputs[..lanes]) {
        store_bytes(s, output);
    }
}

```
-/
def shake256X4 {OUT P : Usize} (inputs : Slice (Std.Array (Slice U8) P))
    (outputs : Slice (Std.Array U8 OUT)) : Result (Slice (Std.Array U8 OUT)) := do
  let lanes := Slice.len inputs
  let states := Std.Array.repeat 4#usize (Std.Array.repeat 25#usize 0#u64)
  let (states1, used) ← absorbParts inputs 0#usize states 0#usize
  massert (lanes.val ≤ 4)
  let states2 ← padLanes lanes used 0#usize states1
  let states3 ← permute lanes states2
  massert (lanes.val ≤ outputs.length)
  storeLanes lanes 0#usize states3 outputs

/-- `shake256_xn`'s batches, with `crate::low`'s four- and eight-lane kernels
`k4` and `k8`: inputs under a block, of whole words, three or more at once. The total of the first input's part lengths is a `usize` sum in
the Rust, which this takes as the natural number it is for the inputs the
theorems take, under the rate. -/
def batches {OUT P : Usize} (k4 : KernelFn 4#usize P) (k8 : KernelFn 8#usize P)
    (inputs : Slice (Std.Array (Slice U8) P)) (outputs : Slice (Std.Array U8 OUT)) :
    Result (Bool × Slice (Std.Array U8 OUT)) :=
  let first := (inputs.val[0]!).val
  let total : Nat := (first.map fun part => part.length).sum
  let words : Bool := first.all fun part => part.length % 8 = 0
  if total < 136 ∧ words ∧ OUT.val ≤ 32 ∧ 3 ≤ inputs.length then
    if 5 ≤ inputs.length then batch k8 inputs outputs else batch k4 inputs outputs
  else ok (false, outputs)

/-- `shake256_xn`'s fallback: `shake256_x4` of the first four lanes, then of
the rest. -/
def byFours {OUT P : Usize} (inputs : Slice (Std.Array (Slice U8) P))
    (outputs : Slice (Std.Array U8 OUT)) : Result (Slice (Std.Array U8 OUT)) :=
  if 4 < inputs.length then do
    let i1 ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 4#usize } inputs
    let (s1, back1) ← core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := 4#usize } outputs
    let o1 ← shake256X4 i1 s1
    let i2 ← core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := 4#usize } inputs
    let (s2, back2) ← core.slice.index.SliceIndexRangeUsizeSlice.index_mut
      { start := 4#usize, «end» := Slice.len inputs } (back1 o1)
    let o2 ← shake256X4 i2 s2
    ok (back2 o2)
  else shake256X4 inputs outputs

/-- `shake256_xn`, with `crate::low`'s four- and eight-lane kernels `k4` and
`k8`: SHAKE256 of each of one to eight inputs, its parts in turn, to the
first `OUT` bytes of its output. A batch that does not run
leaves the outputs to the fallback.

```rust
pub(crate) fn shake256_xn<const OUT: usize, const P: usize>(
    inputs: &[[&[u8]; P]],
    outputs: &mut [[u8; OUT]],
) {
    const { assert!(OUT <= SHAKE_256_R_BYTES) };
    let lanes = inputs.len();
    assert!((1..=8).contains(&lanes) && outputs.len() >= lanes);
    Entry::assert_held();

    // Inputs under a block, of whole words, which every F, H, and PRF of
    // SLH-DSA is, three or more at once: each lane's words go into the
    // vectors and its digest out of them in registers, eight at once where
    // the CPU permutes eight. A short batch repeats its last lane. Lengths
    // are public.
    let total: usize = inputs[0].iter().map(|part| part.len()).sum();
    let words = inputs[0].iter().all(|part| part.len() % 8 == 0);
    if total < SHAKE_256_R_BYTES && words && OUT <= 32 && lanes >= 3 {
        let done = match lanes {
            5.. => batch(inputs, outputs, crate::low::sha3_keccak8x_shake256::<P>),
            _ => batch(inputs, outputs, crate::low::sha3_keccak4x_shake256::<P>),
        };
        if done {
            return;
        }
    }
    if lanes > 4 {
        shake256_x4(&inputs[..4], &mut outputs[..4]);
        shake256_x4(&inputs[4..], &mut outputs[4..lanes]);
    } else {
        shake256_x4(inputs, outputs);
    }
}

```
-/
def shake256Xn {OUT P : Usize} (k4 : KernelFn 4#usize P) (k8 : KernelFn 8#usize P)
    (inputs : Slice (Std.Array (Slice U8) P)) (outputs : Slice (Std.Array U8 OUT)) :
    Result (Slice (Std.Array U8 OUT)) := do
  massert (OUT.val ≤ 136)
  massert (1 ≤ inputs.length ∧ inputs.length ≤ 8 ∧ inputs.length ≤ outputs.length)
  low.entry.Entry.assert_held
  let (done, outputs1) ← batches k4 k8 inputs outputs
  if done then ok outputs1 else byFours inputs outputs

/-! ### Four states -/

theorem sbl_states4 (a r : Std.Array (Std.Array U64 25#usize) 4#usize) (N : Nat)
    (h : (states r).take N = ((states a).take N).map (keccak 24)) (j : Nat) (hj : j < N)
    (hj4 : j < 4) : sbl (r.val[j]!).val = keccakF (sbl (a.val[j]!).val) := by
  apply keccakF_sbl
  have := congrArg (·[j]?) h
  simp only [List.getElem?_take, List.getElem?_map, ite_eq_left hj, states,
    List.getElem?_eq_getElem (show j < r.val.length by simp; omega),
    List.getElem?_eq_getElem (show j < a.val.length by simp; omega), Option.map_some,
    Option.some.injEq] at this
  rw [getElem!_pos r.val j (by simp; omega), getElem!_pos a.val j (by simp; omega), this]

/-- `permute` is Keccak-f of each of the first `lanes` states. -/
theorem permute_spec (h : RunsSha3) (lanes : Usize) (hl : 1 ≤ lanes.val ∧ lanes.val ≤ 4)
    (a : Std.Array (Std.Array U64 25#usize) 4#usize) :
    permute lanes a ⦃ r => ∀ j < lanes.val, sbl (r.val[j]!).val = keccakF (sbl (a.val[j]!).val) ⦄ := by
  unfold permute
  split
  · rename_i h4
    apply WP.spec_mono (keccak4_f1600_spec h a)
    intro r hr j hj
    have h4' : lanes.val = 4 := by rw [h4]; rfl
    exact sbl_states4 a r 4 (by rw [hr]; simp) j (by omega) (by omega)
  · split
    · rename_i h3
      have h3' : lanes.val = 3 := by rw [h3]; rfl
      apply WP.spec_mono (keccak_nof4_f1600_spec h 3#usize (by scalar_tac) a)
      intro r hr j hj
      exact sbl_states4 a r 3 hr j (by scalar_tac) (by omega)
    · split
      · rename_i h2
        have h2' : lanes.val = 2 := by rw [h2]; rfl
        apply WP.spec_mono (keccak_nof4_f1600_spec h 2#usize (by scalar_tac) a)
        intro r hr j hj
        exact sbl_states4 a r 2 hr j (by scalar_tac) (by omega)
      · rename_i h4 h3 h2
        have h1' : lanes.val = 1 := by
          have : lanes.val ≠ 4 := fun e => h4 (UScalar.eq_of_val_eq (by rw [e]; rfl))
          have : lanes.val ≠ 3 := fun e => h3 (UScalar.eq_of_val_eq (by rw [e]; rfl))
          have : lanes.val ≠ 2 := fun e => h2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
          omega
        apply WP.spec_mono (keccak_nof4_f1600_spec h 1#usize (by scalar_tac) a)
        intro r hr j hj
        exact sbl_states4 a r 1 hr j (by scalar_tac) (by omega)

/-- Lane `j`'s part `q`. -/
def part {P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) (j q : Nat) : Slice U8 :=
  (inputs.val[j]!).val[q]!

/-- `addLanes` adds bytes `start` to `stop` of each lane's part `q` to its
state, from lane `j` on. -/
theorem addLanes_spec {P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) (q used start stop : Usize)
    (hq : q.val < P.val) (hss : start.val ≤ stop.val) (hu : used.val + (stop.val - start.val) ≤ 200)
    (hlen : ∀ j < inputs.length, stop.val ≤ (part inputs j q.val).length) :
    ∀ (n : Nat) (j : Usize) (states : Std.Array (Std.Array U64 25#usize) 4#usize), 4 - j.val = n →
    addLanes inputs q used start stop j states ⦃ r => ∀ i < 4,
      sbl (r.val[i]!).val = if j.val ≤ i ∧ i < inputs.length then
        xorAt (sbl (states.val[i]!).val) used.val (bv ((part inputs i q.val).val.slice start.val stop.val))
      else sbl (states.val[i]!).val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro j states hn
    rw [addLanes, ite_eq_right (show ¬(j.val < 4 ∧ j.val < inputs.length) by omega)]
    simp only [WP.spec_ok]
    intro i hi
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    intro j states hn
    rw [addLanes]
    split
    · rename_i hj
      step as ⟨input, hinput⟩
      step as ⟨p, hp⟩
      have hpj : p = part inputs j.val q.val := by
        rw [part, getElem!_pos inputs.val j.val (by scalar_tac), ← hinput,
          getElem!_pos input.val q.val (by rw [input.property]; exact hq), hp]
      have hpl : stop.val ≤ p.length := by rw [hpj]; exact hlen j.val hj.2
      step as ⟨bytes, hbytes, hbl⟩
      step as ⟨s, hs⟩
      step with add_bytes_spec s used bytes (by rw [hbl]; omega) as ⟨s1, hs1⟩
      step as ⟨states1, hst1⟩
      step as ⟨j1, hj1⟩
      apply WP.spec_mono (ih j1 states1 (by scalar_tac))
      intro r hr i hi
      rw [hr i hi]
      by_cases hij : i = j.val
      · subst hij
        have h1 : states1.val[j.val]! = s1 := by
          rw [hst1]; simp [hi]
        have h0 : states.val[j.val]! = s := by
          rw [hs, getElem!_pos states.val j.val (by scalar_tac)]
        rw [ite_eq_right (by omega), h1, hs1, h0, ite_eq_left ⟨le_refl _, hj.2⟩, hbytes, hpj]
      · have h1 : states1.val[i]! = states.val[i]! := by
          rw [hst1]; simp [Ne.symm hij]
        rw [h1]
        by_cases hji : j.val ≤ i ∧ i < inputs.length
        · rw [ite_eq_left ⟨by omega, hji.2⟩, ite_eq_left hji]
        · rw [ite_eq_right (by omega), ite_eq_right hji]
    · rename_i hj
      simp only [WP.spec_ok]
      intro i hi
      rw [ite_eq_right (by omega)]

/-! ### Absorbing -/

/-- XORing in a chunk that leaves the block short extends what a state has
absorbed. -/
theorem absorbed_add (R : Nat) (s s' : Std.Array U64 25#usize) (used : Nat) (m c : List Byte)
    (hm : SpongeAbsorbed R s used m) (hc : used + c.length < R)
    (hs : sbl s'.val = xorAt (sbl s.val) used c) :
    SpongeAbsorbed R s' (used + c.length) (m ++ c) := by
  obtain ⟨P0, r0, rfl, hP0, hr0, rfl, h0⟩ := hm
  refine ⟨P0, r0 ++ c, by rw [List.append_assoc], hP0, by rw [List.length_append]; omega,
    by rw [List.length_append], ?_⟩
  rw [hs, h0, ← xorAt_xorAt, Nat.zero_add]

/-- XORing in a chunk that fills the block, then Keccak-f, absorbs the block. -/
theorem absorbed_full (R : Nat) (hR : 0 < R) (s s' s'' : Std.Array U64 25#usize) (used : Nat)
    (m c : List Byte) (hm : SpongeAbsorbed R s used m) (hc : used + c.length = R)
    (hs : sbl s'.val = xorAt (sbl s.val) used c) (hs'' : sbl s''.val = keccakF (sbl s'.val)) :
    SpongeAbsorbed R s'' 0 (m ++ c) := by
  obtain ⟨P0, r0, rfl, hP0, hr0, rfl, h0⟩ := hm
  have hblk : (r0 ++ c).length = R := by rw [List.length_append]; exact hc
  refine ⟨P0 ++ (r0 ++ c), [], by simp, ?_, by simpa using hR, rfl, ?_⟩
  · rw [List.length_append, hblk, Nat.add_mod, hP0, Nat.mod_self]; simp
  · rw [hs'', hs, h0, xorAt_xorAt' _ 0 _ _ _ (fun _ => by simp), xorAt_nil,
      absorb_append_block R hR _ _ _ hP0 hblk]

theorem take_append_slice {α : Type} (l : List α) (a b : Nat) (h : a ≤ b) :
    l.take a ++ l.slice a b = l.take b := by
  rw [List.slice, ← List.take_add, Nat.add_sub_cancel' h]

/-- Lane `j`'s first `q` parts, in turn. -/
def laneMsg {P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) (j q : Nat) : List Byte :=
  (((inputs.val[j]!).val.take q).map fun s => bv s.val).flatten

theorem laneMsg_zero {P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) (j : Nat) :
    laneMsg inputs j 0 = [] := by
  simp [laneMsg]

theorem laneMsg_succ {P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) (j k : Nat)
    (hk : k < P.val) : laneMsg inputs j (k + 1) = laneMsg inputs j k ++ bv (part inputs j k).val := by
  have hl : k < (inputs.val[j]!).val.length := by rw [(inputs.val[j]!).property]; exact hk
  simp only [laneMsg, part, List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some,
    List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  rw [getElem!_pos (inputs.val[j]!).val k hl]

/-- `absorbPart` absorbs the rest of each lane's part `q`, from byte `start`,
`len` bytes long in every lane. -/
theorem absorbPart_spec (h : RunsSha3) {P : Usize} (inputs : Slice (Std.Array (Slice U8) P))
    (q len : Usize) (hq : q.val < P.val) (hl : 1 ≤ inputs.length ∧ inputs.length ≤ 4)
    (hlen : ∀ j < inputs.length, (part inputs j q.val).val.length = len.val) (m : Nat → List Byte) :
    ∀ (n : Nat) (states : Std.Array (Std.Array U64 25#usize) 4#usize) (used start : Usize),
    len.val - start.val ≤ n → start.val ≤ len.val → used.val < 136 →
    (∀ j < inputs.length, SpongeAbsorbed 136 (states.val[j]!) used.val
      (m j ++ bv ((part inputs j q.val).val.take start.val))) →
    absorbPart inputs q len states used start ⦃ r => r.2.val < 136 ∧
      ∀ j < inputs.length, SpongeAbsorbed 136 (r.1.val[j]!) r.2.val
        (m j ++ bv (part inputs j q.val).val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro states used start hn hs hu hm
    rw [absorbPart, ite_eq_right (by omega)]
    simp only [WP.spec_ok]
    refine ⟨hu, fun j hj => ?_⟩
    have := hm j hj
    rwa [List.take_of_length_le (by rw [hlen j hj]; omega)] at this
  | succ n ih =>
    intro states used start hn hs hu hm
    rw [absorbPart]
    split
    · rename_i hlt
      step as ⟨room, hroom⟩
      step as ⟨left, hleft⟩
      have htake : (core.cmp.impls.OrdUsize.min room left).val =
          min (136 - used.val) (len.val - start.val) := by
        rw [core.cmp.impls.OrdUsize.min_val, hroom, hleft]
      step as ⟨stop, hstop⟩
      step with addLanes_spec inputs q used start stop hq (by omega) (by omega)
        (fun j hj => by show stop.val ≤ (part inputs j q.val).val.length; rw [hlen j hj]; omega)
        _ 0#usize states rfl as ⟨states1, hst1⟩
      step as ⟨used1, hused1⟩
      have hc : ∀ j < inputs.length,
          (bv ((part inputs j q.val).val.slice start.val stop.val)).length = stop.val - start.val := by
        intro j hj
        simp only [bv, List.length_map, List.slice_length, hlen j hj]
        omega
      have hx : ∀ j < inputs.length, sbl (states1.val[j]!).val =
          xorAt (sbl (states.val[j]!).val) used.val
            (bv ((part inputs j q.val).val.slice start.val stop.val)) := by
        intro j hj
        rw [hst1 j (by omega), ite_eq_left ⟨by simp, hj⟩]
      split
      · rename_i heq
        have h136 : used1.val = 136 := by rw [heq]; rfl
        step with permute_spec h (Slice.len inputs) (by scalar_tac) states1 as ⟨states2, hst2⟩
        refine ih states2 0#usize stop (by omega) (by omega) (by simp) ?_
        intro j hj
        have e := absorbed_full 136 (by norm_num) _ _ (states2.val[j]!) used.val
          (m j ++ bv ((part inputs j q.val).val.take start.val))
          (bv ((part inputs j q.val).val.slice start.val stop.val)) (hm j hj)
          (by rw [hc j hj]; omega) (hx j hj) (hst2 j (by scalar_tac))
        rw [List.append_assoc, bv, bv, ← List.map_append, take_append_slice _ _ _ (by omega)] at e
        exact e
      · rename_i hne
        have h136 : used1.val ≠ 136 := fun e => hne (UScalar.eq_of_val_eq (by rw [e]; rfl))
        refine ih states1 used1 stop (by omega) (by omega) (by omega) ?_
        intro j hj
        have e := absorbed_add 136 _ _ used.val
          (m j ++ bv ((part inputs j q.val).val.take start.val))
          (bv ((part inputs j q.val).val.slice start.val stop.val)) (hm j hj)
          (by rw [hc j hj]; omega) (hx j hj)
        rw [hc j hj, show used.val + (stop.val - start.val) = used1.val by omega, List.append_assoc,
          bv, bv, ← List.map_append, take_append_slice _ _ _ (by omega)] at e
        exact e
    · rename_i hge
      simp only [WP.spec_ok]
      refine ⟨hu, fun j hj => ?_⟩
      have := hm j hj
      rwa [List.take_of_length_le (by rw [hlen j hj]; omega)] at this

/-- Each lane's parts are as long as lane 0's. -/
def PartsAgree {P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) : Prop :=
  ∀ j < inputs.length, ∀ q < P.val, (part inputs j q).val.length = (part inputs 0 q).val.length

/-- `absorbParts` absorbs each lane's parts from part `k` on. -/
theorem absorbParts_spec (h : RunsSha3) {P : Usize} (inputs : Slice (Std.Array (Slice U8) P))
    (hl : 1 ≤ inputs.length ∧ inputs.length ≤ 4) (ha : PartsAgree inputs) :
    ∀ (n : Nat) (k : Usize) (states : Std.Array (Std.Array U64 25#usize) 4#usize) (used : Usize),
    P.val - k.val = n → k.val ≤ P.val → used.val < 136 →
    (∀ j < inputs.length, SpongeAbsorbed 136 (states.val[j]!) used.val (laneMsg inputs j k.val)) →
    absorbParts inputs k states used ⦃ r => r.2.val < 136 ∧
      ∀ j < inputs.length, SpongeAbsorbed 136 (r.1.val[j]!) r.2.val (laneMsg inputs j P.val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k states used hn hk hu hm
    rw [absorbParts, ite_eq_right (by omega)]
    simp only [WP.spec_ok]
    have hkP : k.val = P.val := by omega
    exact ⟨hu, fun j hj => hkP ▸ hm j hj⟩
  | succ n ih =>
    intro k states used hn hk hu hm
    rw [absorbParts, ite_eq_left (by omega)]
    step as ⟨input, hinput⟩
    step as ⟨p, hp⟩
    have hp0 : p = part inputs 0 k.val := by
      rw [part, getElem!_pos inputs.val 0 (by scalar_tac), ← hinput,
        getElem!_pos input.val k.val (by rw [input.property]; omega), hp]
    step with absorbPart_spec h inputs k (Slice.len p) (by omega) hl
      (fun j hj => by rw [ha j hj k.val (by omega), hp0]; simp) (fun j => laneMsg inputs j k.val)
      _ states used 0#usize le_rfl (by simp) hu (fun j hj => by simpa [bv] using hm j hj)
      as ⟨states1, used1, hu1, hm1⟩
    step as ⟨k1, hk1⟩
    refine ih k1 states1 used1 (by omega) (by omega) hu1 ?_
    intro j hj
    rw [hk1, laneMsg_succ inputs j k.val (by omega)]
    exact hm1 j hj

/-- `padLanes` pads each of the states from `j` to `lanes`, as `pad` does one. -/
theorem padLanes_spec (lanes used : Usize) (hl : lanes.val ≤ 4) (m : Nat → List Byte) :
    ∀ (n : Nat) (j : Usize) (states : Std.Array (Std.Array U64 25#usize) 4#usize),
    lanes.val - j.val = n →
    (∀ i, j.val ≤ i → i < lanes.val → SpongeAbsorbed 136 (states.val[i]!) used.val (m i)) →
    padLanes lanes used j states ⦃ r => ∀ i < 4,
      (i < j.val → r.val[i]! = states.val[i]!) ∧
      (j.val ≤ i → i < lanes.val →
        keccakF (sbl (r.val[i]!).val) = absorb 136 zeros (keccakPad 136 (31#u8).bv (m i))) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro j states hn hm
    rw [padLanes, ite_eq_right (by omega)]
    simp only [WP.spec_ok]
    intro i hi
    exact ⟨fun _ => trivial, fun h1 h2 => by omega⟩
  | succ n ih =>
    intro j states hn hm
    rw [padLanes, ite_eq_left (by omega)]
    have hj4 : j.val < states.length := by simp; omega
    step as ⟨s, hs⟩
    step with sponge_pad_spec 136#usize 31#u8 (by simp) s used (m j.val)
      (by rw [hs, ← getElem!_pos states.val j.val (by scalar_tac)]; exact hm j.val le_rfl (by omega))
      as ⟨s1, hs1⟩
    step as ⟨states1, hst1⟩
    step as ⟨j1, hj1⟩
    have hget : ∀ i, i ≠ j.val → states1.val[i]! = states.val[i]! := by
      intro i hij; rw [hst1]; simp [Ne.symm hij]
    apply WP.spec_mono (ih j1 states1 (by omega) ?_)
    · intro r hr i hi
      obtain ⟨hr1, hr2⟩ := hr i hi
      refine ⟨fun hij => ?_, fun hji hil => ?_⟩
      · rw [hr1 (by omega), hget i (by omega)]
      · by_cases hij : i = j.val
        · subst hij
          have h1 : states1.val[j.val]! = s1 := by rw [hst1]; simp [hi]
          rw [hr1 (by omega), h1]
          exact hs1
        · exact hr2 (by omega) hil
    · intro i hji hil
      rw [hget i (by omega)]
      exact hm i (by omega) hil

/-- `storeLanes` writes the first `OUT` bytes of each state from `j` to
`lanes` to its output, and leaves the other outputs. -/
theorem storeLanes_spec {OUT : Usize} (lanes : Usize) (hOUT : OUT.val ≤ 200)
    (states : Std.Array (Std.Array U64 25#usize) 4#usize) :
    ∀ (n : Nat) (j : Usize) (outputs : Slice (Std.Array U8 OUT)), 4 - j.val = n →
    lanes.val ≤ outputs.length →
    storeLanes lanes j states outputs ⦃ r => r.length = outputs.length ∧ ∀ i < r.length,
      (j.val ≤ i ∧ i < 4 ∧ i < lanes.val →
        bv (r.val[i]!).val = (sbl (states.val[i]!).val).take OUT.val) ∧
      (¬(j.val ≤ i ∧ i < 4 ∧ i < lanes.val) → r.val[i]! = outputs.val[i]!) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro j outputs hn ho
    rw [storeLanes, ite_eq_right (by omega)]
    simp only [WP.spec_ok]
    exact ⟨trivial, fun i hi => ⟨fun h => by omega, fun _ => trivial⟩⟩
  | succ n ih =>
    intro j outputs hn ho
    rw [storeLanes]
    split
    · rename_i hj
      step as ⟨s, hs⟩
      step as ⟨output, houtput⟩
      step as ⟨o, back, ho1, hback⟩
      have hol : o.length = OUT.val := by
        rw [show o.length = o.val.length from rfl, ho1, output.property]
      step with store_bytes_spec s o (by omega) as ⟨o1, ho1l, ho1v⟩
      step as ⟨outputs1, hout1⟩
      step as ⟨j1, hj1⟩
      have hlen1 : outputs1.length = outputs.length := by rw [hout1]; simp
      have hget : ∀ i, i ≠ j.val → outputs1.val[i]! = outputs.val[i]! := by
        intro i hij; rw [hout1]; simp [Ne.symm hij]
      have hgetj : outputs1.val[j.val]! = back o1 := by
        rw [hout1]; simp [show j.val < outputs.length by omega]
      have hbo : (back o1).val = o1.val := by
        rw [hback, Std.Array.from_slice_val _ _ (by
          rw [show o1.val.length = o1.length from rfl, ho1l, hol])]
      apply WP.spec_mono (ih j1 outputs1 (by omega) (by omega))
      intro r ⟨hrl, hr⟩
      refine ⟨by rw [hrl, hlen1], fun i hi => ⟨fun hc h4 hl' => ?_, fun hc => ?_⟩⟩
      · by_cases hij : i = j.val
        · subst hij
          rw [(hr j.val hi).2 (by omega), hgetj, hbo, ho1v, hol, hs,
            ← getElem!_pos states.val j.val (by scalar_tac)]
        · exact (hr i hi).1 ⟨by omega, h4, hl'⟩
      · rw [(hr i hi).2 (by omega), hget i (by omega)]
    · rename_i hj
      simp only [WP.spec_ok]
      exact ⟨trivial, fun i hi => ⟨fun h => by omega, fun _ => trivial⟩⟩

theorem absorbed_init (j : Nat) (hj : j < 4) :
    SpongeAbsorbed 136 ((Std.Array.repeat 4#usize (Std.Array.repeat 25#usize 0#u64)).val[j]!) 0 [] := by
  have hr : (Std.Array.repeat 4#usize (Std.Array.repeat 25#usize 0#u64)).val =
      List.replicate 4 (Std.Array.repeat 25#usize 0#u64) := rfl
  rw [hr, getElem!_pos _ j (by simp; omega), List.getElem_replicate]
  refine ⟨[], [], rfl, by simp, by norm_num, rfl, ?_⟩
  rw [sbl_zero]
  simp [absorb, blocks_nil]

/-- `shake256X4` is SHAKE256 of each of one to four lanes' parts, to the
first `OUT` bytes of its output. -/
theorem shake256X4_spec (h : RunsSha3) {OUT P : Usize} (inputs : Slice (Std.Array (Slice U8) P))
    (outputs : Slice (Std.Array U8 OUT)) (hOUT : OUT.val ≤ 136)
    (hl : 1 ≤ inputs.length ∧ inputs.length ≤ 4) (hlo : inputs.length ≤ outputs.length)
    (ha : PartsAgree inputs) :
    shake256X4 inputs outputs ⦃ r => r.length = outputs.length ∧ ∀ i < r.length,
      (i < inputs.length → bv (r.val[i]!).val = shake256 (laneMsg inputs i P.val) OUT.val) ∧
      (inputs.length ≤ i → r.val[i]! = outputs.val[i]!) ⦄ := by
  unfold shake256X4
  step with absorbParts_spec h inputs hl ha _ 0#usize
    (Std.Array.repeat 4#usize (Std.Array.repeat 25#usize 0#u64)) 0#usize rfl (by simp) (by simp)
    (fun j hj => by
      rw [show (0#usize).val = 0 from rfl, laneMsg_zero]; exact absorbed_init j (by omega))
    as ⟨states1, used, hu, hm⟩
  step
  step with padLanes_spec (Slice.len inputs) used (by scalar_tac) (fun j => laneMsg inputs j P.val)
    _ 0#usize states1 rfl (fun i _ hi => hm i (by scalar_tac)) as ⟨states2, hst2⟩
  step with permute_spec h (Slice.len inputs) (by scalar_tac) states2 as ⟨states3, hst3⟩
  step
  step with storeLanes_spec (Slice.len inputs) (by omega) states3 _ 0#usize outputs rfl
    (by scalar_tac) as ⟨r, hrl, hr⟩
  refine ⟨hrl, fun i hi => ⟨fun hii => ?_, fun hii => ?_⟩⟩
  · rw [(hr i hi).1 (by simp) (by omega) (by scalar_tac), hst3 i (by scalar_tac),
      (hst2 i (by omega)).2 (by simp) (by scalar_tac), shake256, sponge,
      squeeze_block 136 OUT.val _ hOUT (by rw [length_absorb 136 zeros _ (List.length_replicate ..)]; omega)]
    rfl
  · exact (hr i hi).2 (by scalar_tac)

/-! ### Batches -/

/-- Lane `i`'s first `p` parts, of a kernel's array of lanes, in turn. -/
def arrayMsg {P N : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) N) (i p : Nat) : List Byte :=
  (((inputs.val[i]!).val.take p).map fun s => bv s.val).flatten

/-- A kernel's lanes' parts `q` agree in length, a whole number of words. -/
def ArrayParts {P N : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) N) : Prop :=
  ∀ q < P.val, ∀ i < N.val, ((inputs.val[i]!).val[q]!).length = ((inputs.val[0]!).val[q]!).length ∧
    ((inputs.val[0]!).val[q]!).length % 8 = 0

/-- A kernel of `L` lanes that, when it reports it ran, made each lane's
SHAKE256 to 32 bytes. -/
def Kernel {L P : Usize} (hash : KernelFn L P) : Prop :=
  ∀ (full : Std.Array (Std.Array (Slice U8) P) L) (out : Std.Array (Std.Array U8 32#usize) L),
    ArrayParts full → (arrayMsg full 0 P.val).length < 136 →
    hash full mid.sha3.RC out ⦃ r => r.1 = true →
      ∀ i < L.val, bv (r.2.val[i]!).val = shake256 (arrayMsg full i P.val) 32 ⦄

theorem shake256_take (M : List Byte) (k n : Nat) (h : k ≤ n) :
    (shake256 M n).take k = shake256 M k := by
  simp only [shake256, sponge, squeeze, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem laneMsg_congr {P : Usize} {a b : Slice (Std.Array (Slice U8) P)} {j k : Nat}
    (h : a.val[j]! = b.val[k]!) (q : Nat) : laneMsg a j q = laneMsg b k q := by
  simp only [laneMsg, h]

theorem part_congr {P : Usize} {a b : Slice (Std.Array (Slice U8) P)} {j k : Nat}
    (h : a.val[j]! = b.val[k]!) (q : Nat) : part a j q = part b k q := by
  simp only [part, h]

theorem fullOf_get {L P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) (i : Nat) (hi : i < L.val) :
    (fullOf inputs : Std.Array (Std.Array (Slice U8) P) L).val[i]! =
      inputs.val[min i (inputs.length - 1)]! := by
  rw [fullOf, Std.Array.from_val, getElem!_pos _ i (by simp; omega), List.getElem_map,
    List.getElem_range]

/-- `batch` of one to `L` lanes whose parts agree in length, whole words, and
total under a block: when its kernel ran, each lane's output is the first
`OUT` bytes of its SHAKE256. -/
theorem batch_spec {L OUT P : Usize} (hash : KernelFn L P) (hk : Kernel hash) (inputs : Slice (Std.Array (Slice U8) P)) (outputs : Slice (Std.Array U8 OUT))
    (hOUT : OUT.val ≤ 32) (hl : 1 ≤ inputs.length ∧ inputs.length ≤ L.val)
    (hlo : inputs.length ≤ outputs.length)
    (hP : ∀ q < P.val, ∀ j < inputs.length, (part inputs j q).val.length =
      (part inputs 0 q).val.length ∧ (part inputs 0 q).val.length % 8 = 0)
    (htot : (laneMsg inputs 0 P.val).length < 136) :
    batch hash inputs outputs ⦃ r => r.1 = true → r.2.length = outputs.length ∧
      ∀ i < inputs.length, bv (r.2.val[i]!).val = shake256 (laneMsg inputs i P.val) OUT.val ⦄ := by
  unfold batch
  have hmsg : ∀ i < L.val, arrayMsg (fullOf inputs : Std.Array (Std.Array (Slice U8) P) L) i P.val =
      laneMsg inputs (min i (inputs.length - 1)) P.val := by
    intro i hi
    simp only [arrayMsg, laneMsg, fullOf_get inputs i hi]
  have hparts : ArrayParts (fullOf inputs : Std.Array (Std.Array (Slice U8) P) L) := by
    intro q hq i hi
    rw [fullOf_get inputs i hi, fullOf_get inputs 0 (by omega), Nat.zero_min]
    exact hP q hq _ (by omega)
  step with hk (fullOf inputs) _ hparts (by rw [hmsg 0 (by omega), Nat.zero_min]; exact htot)
    as ⟨done, digests, hd⟩
  split
  · rename_i hdone
    simp only [WP.spec_ok]
    intro _
    refine ⟨by simp [Slice.length], fun i hi => ?_⟩
    have hio : i < outputs.val.length := by
      have := hlo; simp only [Slice.length] at this hi; omega
    rw [Slice.from_val, getElem!_pos _ i (by simpa using hio), List.getElem_mapIdx,
      ite_eq_left hi, Std.Array.from_val, bv, List.map_take, ← bv, hd hdone i (by omega),
      hmsg i (by omega), Nat.min_eq_left (by omega), shake256_take _ _ _ hOUT]
  · simp

theorem length_laneMsg {P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) (j : Nat) :
    (laneMsg inputs j P.val).length = ((inputs.val[j]!).val.map (·.length)).sum := by
  simp only [laneMsg, List.length_flatten, List.map_map]
  rw [List.take_of_length_le (by rw [(inputs.val[j]!).property])]
  congr 1
  apply List.map_congr_left
  intro s _
  simp [bv, Slice.length]

/-- `batches`: when a batch ran, each lane's output is the first `OUT` bytes of
its SHAKE256. -/
theorem batches_spec {OUT P : Usize} (k4 : KernelFn 4#usize P) (k8 : KernelFn 8#usize P)
    (hk4 : Kernel k4) (hk8 : Kernel k8) (inputs : Slice (Std.Array (Slice U8) P))
    (outputs : Slice (Std.Array U8 OUT)) (hl : 1 ≤ inputs.length ∧ inputs.length ≤ 8)
    (hlo : inputs.length ≤ outputs.length) (ha : PartsAgree inputs) :
    batches k4 k8 inputs outputs ⦃ r => r.1 = true → r.2.length = outputs.length ∧
      ∀ i < inputs.length, bv (r.2.val[i]!).val = shake256 (laneMsg inputs i P.val) OUT.val ⦄ := by
  unfold batches
  dsimp only
  split
  · rename_i hc
    obtain ⟨htot, hw, hOUT, h3⟩ := hc
    have hP : ∀ q < P.val, ∀ j < inputs.length, (part inputs j q).val.length =
        (part inputs 0 q).val.length ∧ (part inputs 0 q).val.length % 8 = 0 := by
      intro q hq j hj
      refine ⟨ha j hj q hq, ?_⟩
      have hq' : q < (inputs.val[0]!).val.length := by rw [(inputs.val[0]!).property]; exact hq
      have := List.all_eq_true.mp hw _ (List.getElem_mem hq')
      rw [part, getElem!_pos _ q hq']
      simpa [Slice.length] using this
    have htot' : (laneMsg inputs 0 P.val).length < 136 := by rw [length_laneMsg]; exact htot
    split
    · exact batch_spec k8 hk8 inputs outputs hOUT
        ⟨hl.1, by simpa using hl.2⟩ hlo hP htot'
    · exact batch_spec k4 hk4 inputs outputs hOUT ⟨hl.1, by scalar_tac⟩
        hlo hP htot'
  · simp

theorem getElem!_take_lt {α : Type} [Inhabited α] (l : List α) (n i : Nat) (h : i < n) :
    (l.take n)[i]! = l[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, h, ↓reduceIte]

theorem getElem!_drop_add {α : Type} [Inhabited α] (l : List α) (n i : Nat) :
    (l.drop n)[i]! = l[n + i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]

/-- `byFours`: SHAKE256 of each lane, four at a time. -/
theorem byFours_spec (h : RunsSha3) {OUT P : Usize} (inputs : Slice (Std.Array (Slice U8) P))
    (outputs : Slice (Std.Array U8 OUT)) (hOUT : OUT.val ≤ 136)
    (hl : 1 ≤ inputs.length ∧ inputs.length ≤ 8) (hlo : inputs.length ≤ outputs.length)
    (ha : PartsAgree inputs) :
    byFours inputs outputs ⦃ r => r.length = outputs.length ∧ ∀ i < inputs.length,
      bv (r.val[i]!).val = shake256 (laneMsg inputs i P.val) OUT.val ⦄ := by
  unfold byFours
  split
  · rename_i h4
    step as ⟨i1, hi1, hi1l⟩
    step as ⟨s1, back1, hs1, hs1l, hback1⟩
    have hg1 : ∀ j < 4, i1.val[j]! = inputs.val[j]! := by
      intro j hj
      rw [hi1, List.slice_zero_j, getElem!_take_lt _ _ _ (by simpa using hj)]
    have hi1n : i1.length = 4 := by simpa using hi1l
    have hs1n : s1.length = 4 := by simpa using hs1l
    step with shake256X4_spec h i1 s1 hOUT (by omega) (by omega)
      (fun j hj q hq => by
        rw [part_congr (hg1 j (by omega)), part_congr (hg1 0 (by omega))]
        exact ha j (by omega) q hq)
      as ⟨o1, ho1l, ho1⟩
    step as ⟨i2, hi2, hi2l⟩
    have hg2 : ∀ j, i2.val[j]! = inputs.val[4 + j]! := by
      intro j
      rw [hi2, getElem!_drop_add]
    have hb1v : (back1 o1).val = outputs.val.setSlice! 0 o1.val := hback1 o1
    have hb1l : (back1 o1).length = outputs.length := by
      simp only [Slice.length, hb1v, List.length_setSlice!]
    step as ⟨s2, back2, hs2, hs2l, hback2⟩
    have hs2n : s2.length = inputs.length - 4 := by scalar_tac
    step with shake256X4_spec h i2 s2 hOUT (by omega) (by omega)
      (fun j hj q hq => by
        rw [part_congr (hg2 j), part_congr (hg2 0), ha (4 + j) (by omega) q hq,
          ha (4 + 0) (by omega) q hq])
      as ⟨o2, ho2l, ho2⟩
    have hb2v : (back2 o2).val = (back1 o1).val.setSlice! 4 o2.val := by
      rw [hback2, Slice.setSlice!_val]
    simp only [Slice.length] at *
    refine ⟨by rw [hb2v, List.length_setSlice!, hb1v, List.length_setSlice!], fun i hi => ?_⟩
    rw [hb2v]
    by_cases hi4 : i < 4
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ hi4, hb1v,
        List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, Nat.sub_zero,
        (ho1 i (by omega)).1 (by omega), laneMsg_congr (hg1 i hi4)]
    · rw [List.getElem!_setSlice!_middle _ _ _ _
          ⟨by omega, by omega, by rw [hb1v, List.length_setSlice!]; omega⟩,
        (ho2 (i - 4) (by omega)).1 (by omega), laneMsg_congr (hg2 (i - 4)),
        Nat.add_sub_cancel' (by omega)]
  · rename_i h4
    step with shake256X4_spec h inputs outputs hOUT ⟨hl.1, by omega⟩ hlo ha as ⟨r, hrl, hr⟩
    exact ⟨hrl, fun i hi => (hr i (by omega)).1 hi⟩

/-- `shake256_xn` is SHAKE256 of each lane's parts in turn, to the first
`OUT` bytes of its output, for one to eight lanes whose parts agree in
length. -/
theorem shake256Xn_spec (h : RunsSha3) {OUT P : Usize} (k4 : KernelFn 4#usize P)
    (k8 : KernelFn 8#usize P) (hk4 : Kernel k4) (hk8 : Kernel k8)
    (inputs : Slice (Std.Array (Slice U8) P)) (outputs : Slice (Std.Array U8 OUT)) (hOUT : OUT.val ≤ 136)
    (hl : 1 ≤ inputs.length ∧ inputs.length ≤ 8) (hlo : inputs.length ≤ outputs.length)
    (ha : PartsAgree inputs) :
    shake256Xn k4 k8 inputs outputs ⦃ r => r.length = outputs.length ∧ ∀ i < inputs.length,
      bv (r.val[i]!).val = shake256 (laneMsg inputs i P.val) OUT.val ⦄ := by
  unfold shake256Xn
  step
  step
  step with sha3_assert_held_spec h
  step with batches_spec k4 k8 hk4 hk8 inputs outputs hl hlo ha as ⟨done, outputs1, hd⟩
  split
  · rename_i hdone
    simp only [WP.spec_ok]
    exact hd hdone
  · exact byFours_spec h inputs outputs hOUT hl hlo ha

end rind.x86_64.SlhDsaShake
