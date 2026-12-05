module
public import Aeneas
public import Rind.Xmd.Rfc
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec.xmd

/-!
# The Rust message expansion loop

Aeneas translates the SHA contexts on each target. It cannot translate
the nested message borrows or the zip over mutable output chunks, so
this model spells out those operations. `admin/prove` checks the quote
against the implementation and its three Xmd instances.

```rust
pub(crate) trait Xmd {
    /// The input block size, `s_in_bytes`.
    const BLOCK: usize;

    /// The output size, `b_in_bytes`.
    const OUTPUT: usize;

    fn new() -> Self;

    fn update(&mut self, bytes: &[u8]);

    /// Writes the hash to the start of `out`.
    fn finish_into(&self, out: &mut [u8; MAX_OUTPUT]);
}

const MAX_OUTPUT: usize = Sha512Context::OUTPUT_SZ;

impl Xmd for Sha256Context {
    const BLOCK: usize = Self::BLOCK_SZ;
    const OUTPUT: usize = Self::OUTPUT_SZ;

    fn new() -> Self {
        Self::new()
    }

    fn update(&mut self, bytes: &[u8]) {
        self.update(bytes);
    }

    fn finish_into(&self, out: &mut [u8; MAX_OUTPUT]) {
        out[..Self::OUTPUT].copy_from_slice(&self.finish());
    }
}

impl Xmd for Sha384Context {
    const BLOCK: usize = Sha512Context::BLOCK_SZ;
    const OUTPUT: usize = Self::OUTPUT_SZ;

    fn new() -> Self {
        Self::new()
    }

    fn update(&mut self, bytes: &[u8]) {
        self.update(bytes);
    }

    fn finish_into(&self, out: &mut [u8; MAX_OUTPUT]) {
        out[..Self::OUTPUT].copy_from_slice(&self.finish());
    }
}

impl Xmd for Sha512Context {
    const BLOCK: usize = Self::BLOCK_SZ;
    const OUTPUT: usize = Self::OUTPUT_SZ;

    fn new() -> Self {
        Self::new()
    }

    fn update(&mut self, bytes: &[u8]) {
        self.update(bytes);
    }

    fn finish_into(&self, out: &mut [u8; MAX_OUTPUT]) {
        *out = self.finish();
    }
}

pub(crate) fn expand_message_xmd<H: Xmd>(
    msg: &[&[u8]],
    dst: &[u8],
    out: &mut [u8],
) -> Result<(), Error> {
    let len = u16::try_from(out.len()).map_err(|_| Error::WrongLength)?;
    if dst.is_empty() || out.len().div_ceil(H::OUTPUT) > 255 {
        return Err(Error::WrongLength);
    }

    let mut oversize = [0u8; MAX_OUTPUT];
    let dst = match dst.len() {
        ..=255 => dst,
        _ => {
            let mut h = H::new();
            h.update(b"H2C-OVERSIZE-DST-");
            h.update(dst);
            h.finish_into(&mut oversize);
            &oversize[..H::OUTPUT]
        }
    };
    let dst_len = [u8::try_from(dst.len()).expect("dst is at most 255 bytes now")];

    let mut h = H::new();
    h.update(&[0; 128][..H::BLOCK]);
    for part in msg {
        h.update(part);
    }
    h.update(&len.to_be_bytes());
    h.update(&[0]);
    h.update(dst);
    h.update(&dst_len);
    let mut b_0 = [0u8; MAX_OUTPUT];
    h.finish_into(&mut b_0);

    // `b_i` hashes `b_0 ^ b_(i - 1)`, and `b_1` hashes `b_0` alone, as
    // `b_i` starts zero.
    let mut b_i = [0u8; MAX_OUTPUT];
    for (i, chunk) in (1..=255u8).zip(out.chunks_mut(H::OUTPUT)) {
        for (b, b0) in b_i.iter_mut().zip(b_0) {
            *b ^= b0;
        }
        let mut h = H::new();
        h.update(&b_i[..H::OUTPUT]);
        h.update(&[i]);
        h.update(dst);
        h.update(&dst_len);
        h.finish_into(&mut b_i);
        chunk.copy_from_slice(&b_i[..chunk.len()]);
    }
    Ok(())
}

```
-/

namespace rind.xmd

/-- A translated SHA context viewed through the quoted Xmd implementation.
`finish` returns the digest before the model copies it into the work buffer. -/
structure Ops (Context : Type) where
  blockSize : Nat
  digestSize : Nat
  new : Result Context
  update : Context → Bytes → Result Context
  finish : Context → Result Bytes

/-- Each part reaches the context in order, including empty parts. -/
def Ops.hash (op : Ops C) (parts : List Bytes) : Result Bytes := do
  let ctx ← op.new
  let ctx ← parts.foldlM op.update ctx
  op.finish ctx

/-- All three Rust implementations overwrite the digest prefix, leaving the
rest alone. For SHA-512 the digest occupies the entire array. -/
def Ops.hashInto (op : Ops C) (parts : List Bytes) (buf : Bytes) : Result Bytes := do
  let digest ← op.hash parts
  if op.digestSize ≤ buf.length then
    ok (digest ++ buf.drop op.digestSize)
  else fail .panic

def workBuffer : Bytes := List.replicate 64 0#8

/-- The byte slices visited by the outer loop. `written` is the prefix
already overwritten, and `remaining` still contains the caller's bytes.
The counter is represented by the number of visited chunks, so the
inclusive u8 iterator ends when that count reaches 255. -/
def expandLoop (op : Ops C) (b₀ dst lenByte : Bytes) (i : Nat)
    (previous written remaining : Bytes) : Result Bytes :=
  if _ : 0 < op.digestSize ∧ 0 < remaining.length ∧ i < 255 then do
    let x := List.zipWith (· ^^^ ·) previous b₀
    let next ← op.hashInto [x.take op.digestSize, [octet (i + 1)], dst, lenByte] x
    let chunk := next.take (min op.digestSize remaining.length)
    expandLoop op b₀ dst lenByte (i + 1) next (written ++ chunk) (remaining.drop op.digestSize)
  else ok (written ++ remaining)
termination_by remaining.length
decreasing_by simp only [List.length_drop]; omega

inductive Outcome where
  | wrongLength (out : Bytes)
  | written (out : Bytes)
  deriving Repr, DecidableEq

def Ops.prepareDst (op : Ops C) (dst : Bytes) : Result Bytes :=
  if dst.length ≤ 255 then ok dst else do
    let oversize ← op.hashInto [oversizeLabel, dst] workBuffer
    ok (oversize.take op.digestSize)

/-- The model returns the entire caller buffer on either Rust result.
The outer Aeneas Result also represents a panic in the model. -/
def expandMessageXmd (op : Ops C) (msg : List Bytes) (dst out : Bytes) : Result Outcome :=
  let len := out.length
  if 65536 ≤ len then ok (.wrongLength out)
  else if dst.isEmpty then ok (.wrongLength out)
  else if op.digestSize = 0 then fail .panic
  else if 255 * op.digestSize < len then ok (.wrongLength out)
  else do
    let dst ← op.prepareDst dst
    if 255 < dst.length ∨ 128 < op.blockSize then fail .panic
    else
      let dstLen := [octet dst.length]
      let pad := (List.replicate 128 0).take op.blockSize
      let lenBytes := (BitVec.ofNat 16 len).toBEBytes
      let b₀ ← op.hashInto ([pad] ++ msg ++ [lenBytes, [0], dst, dstLen]) workBuffer
      let result ← expandLoop op b₀ dst dstLen 0 workBuffer [] out
      ok (.written result)

end rind.xmd
