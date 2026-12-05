module
public import Rind.Aarch64.Neon
@[expose] public section
set_option linter.dupNamespace false

/-!
# The aarch64 interleaved SHA-256 block function

Aeneas cannot translate the nested borrows in the loop that loads each
block. This models the function over hardware-checked NEON intrinsics, using
the name and types Aeneas emits for an opaque `block`. `admin/prove` checks
the Rust against these quotes.

```rust
const WIDTH: usize = 4;

fn block(
    mut abcd: [uint32x4_t; WIDTH],
    mut efgh: [uint32x4_t; WIDTH],
    blocks: [&[u8]; WIDTH],
) -> ([uint32x4_t; WIDTH], [uint32x4_t; WIDTH]) {
    let mut msg = [[vdupq_n_u32(0); 4]; WIDTH];
    for j in 0..WIDTH {
        assert!(blocks[j].len() == 64);
        for (i, msg) in msg[j].iter_mut().enumerate() {
            // SAFETY: each block is 64 readable bytes.
            let bytes = unsafe { vld1q_u8(blocks[j][16 * i..].as_ptr()) };
            *msg = vreinterpretq_u32_u8(vrev32q_u8(bytes));
        }
    }
    let (abcd0, efgh0) = (abcd, efgh);

    // Each step runs four rounds in every lane before the next step, so the
    // lanes' dependency chains overlap.
    for i in 0..16 {
        // SAFETY: `K` holds 64 words, so `4 * i + 4 <= 64`.
        let k = unsafe { vld1q_u32(K[4 * i..].as_ptr()) };
        for j in 0..WIDTH {
            let m = &mut msg[j];
            let wk = vaddq_u32(m[i % 4], k);
            if i < 12 {
                // The message words four steps on.
                m[i % 4] = vsha256su1q_u32(
                    vsha256su0q_u32(m[i % 4], m[(i + 1) % 4]),
                    m[(i + 2) % 4],
                    m[(i + 3) % 4],
                );
            }
            let prev = abcd[j];
            abcd[j] = vsha256hq_u32(abcd[j], efgh[j], wk);
            efgh[j] = vsha256h2q_u32(efgh[j], prev, wk);
        }
    }

    for j in 0..WIDTH {
        abcd[j] = vaddq_u32(abcd[j], abcd0[j]);
        efgh[j] = vaddq_u32(efgh[j], efgh0[j]);
    }
    (abcd, efgh)
}

pub(crate) static K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

```

An unaligned load reads 16 bytes starting at the indicated offset. The
little-endian word load puts the first constant in register word 0. The
inner loop reads and writes only lane `j`, so its 16 steps can be listed
per lane, retaining the four-entry circular message schedule and both
registers of working variables. The first load overwrites every slot.
-/

namespace rind.aarch64.sha256x4_model

open Aeneas Aeneas.Std Result rind.simd rind.vale

def constants : List (BitVec 32) :=
  [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]

/-- One message and its two vectors of working words; message slots are indexed modulo four. -/
structure Work where
  abcd : BitVec 128
  efgh : BitVec 128
  msg : Nat → BitVec 128

/-- Add corresponding 32-bit register words, as VADD does. -/
def add (x y : BitVec 128) : BitVec 128 :=
  ofLanes32 fun k => lane32 x k + lane32 y k

/-- The four rounds and the schedule update at slot `i % 4` of a message. -/
def step (s : Work) (i : Nat) : Work :=
  let k := ofLanes32 fun j => constants[4 * i + j]!
  let wk := add (s.msg (i % 4)) k
  let next := sha256_instr.hash s.abcd s.efgh wk
  let msg := if i < 12 then
    let x := sha256_instr.su0 (s.msg (i % 4)) (s.msg ((i + 1) % 4))
    let y := sha256_instr.su1 x (s.msg ((i + 2) % 4)) (s.msg ((i + 3) % 4))
    fun j => if j = i % 4 then y else s.msg j
  else s.msg
  ⟨ofLanes32 (fun j => next[j]!), ofLanes32 (fun j => next[j+4]!), msg⟩

/-- The four big-endian message words loaded into slot `i`. -/
def load (b : List Byte) (i : Nat) : BitVec 128 :=
  rev32 (leBytesToQuad32 ((b.drop (16 * i)).take 16))

/-- Run one lane through round group `n - 1`. -/
def rounds (initial : Work) : Nat → Work
  | 0 => initial
  | n + 1 => step (rounds initial n) n

/-- One lane's block, with the original chaining value added back. -/
def compressLane (abcd efgh : BitVec 128) (block : List Byte) : BitVec 128 × BitVec 128 :=
  let result := rounds ⟨abcd, efgh, load block⟩ 16
  (add result.abcd abcd, add result.efgh efgh)

theorem constants_spec : constants = rind.spec.sha256.K := rfl

end rind.aarch64.sha256x4_model

namespace rind.aarch64.low.aarch64.sha256x8

open Aeneas Aeneas.Std Result rind.aarch64.sha256x4_model
open core.core_arch.arm_shared.neon (uint32x4_t)

/-- The four interleaved lanes of Rust's `block`. -/
def block (abcd efgh : Std.Array uint32x4_t 4#usize)
    (blocks : Std.Array (Slice U8) 4#usize) :
    Result (Std.Array uint32x4_t 4#usize × Std.Array uint32x4_t 4#usize) :=
  if ∀ j : Fin 4, (blocks[j.val]'(by simp)).val.length = 64 then
    let lane (j : Fin 4) :=
      compressLane (abcd[j.val]'(by simp)) (efgh[j.val]'(by simp))
        ((blocks[j.val]'(by simp)).val.map UScalar.bv)
    ok (Std.Array.make 4#usize (List.ofFn fun j => (lane j).1),
      Std.Array.make 4#usize (List.ofFn fun j => (lane j).2))
  else fail .panic

end rind.aarch64.low.aarch64.sha256x8
