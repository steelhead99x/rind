module
public import Rind.Exec.AesModes
@[expose] public section

namespace rind.vale

/-- The 8 bytes of the 64-bit big-endian integer `n`. -/
def be64 (n : Nat) : List (BitVec 8) := (be128 n).drop 8

/-- Bytewise XOR. -/
def xorBytes (a b : List (BitVec 8)) : List (BitVec 8) := List.zipWith (· ^^^ ·) a b

/-- The bytes `p` as `p.length / 8` semiblocks of 8 bytes. -/
def semiblocks (p : List (BitVec 8)) : List (List (BitVec 8)) :=
  (List.range (p.length / 8)).map fun i => (p.drop (8 * i)).take 8

/-- KW's default ICV1. -/
def icv1 : List (BitVec 8) := List.replicate 8 0xa6

/-- KWP's ICV2, which the plaintext's 32-bit length follows. -/
def icv2 : List (BitVec 8) := [0xa6, 0x59, 0x59, 0xa6]

/-- KWP's padded plaintext: `p` and the zeros that fill its last semiblock. -/
def kwpPad (p : List (BitVec 8)) : List (BitVec 8) :=
  p ++ List.replicate ((8 - p.length % 8) % 8) 0

/-! ## AES-256's, on the domains cryptol-specs' take

Each takes a proof that its inputs are in the domain `Rind.CryptolAesKwEq`
proves it equal to cryptol-specs' on, and repeats the mode below at AES-256
rather than calling it, as those also cover the inputs no audited spec does.
They come first because Lean names a matcher or instance proof two definitions
share after the first, and these must not reach the ones awaiting grounding. -/

/-- W's and W⁻¹'s inputs: a 32-byte key, one semiblock `a`, and at least two in `p`. -/
def KwW256Inputs (key a p : List (BitVec 8)) : Prop :=
  key.length = 32 ∧ a.length = 8 ∧ 16 ≤ p.length ∧ p.length % 8 = 0 ∧ p.length / 8 < 2 ^ 64

/-- KW-AE's inputs. -/
def KwAE256Inputs (key p : List (BitVec 8)) : Prop :=
  key.length = 32 ∧ 16 ≤ p.length ∧ p.length % 8 = 0 ∧ p.length / 8 < 2 ^ 64

/-- KW-AD's inputs. -/
def KwAD256Inputs (key c : List (BitVec 8)) : Prop :=
  key.length = 32 ∧ 24 ≤ c.length ∧ c.length % 8 = 0 ∧ c.length / 8 < 2 ^ 64

/-- KWP-AE's inputs. -/
def KwpAE256Inputs (key p : List (BitVec 8)) : Prop :=
  key.length = 32 ∧ 1 ≤ p.length ∧ p.length < 2 ^ 32

/-- KWP-AD's inputs. The ciphertexts of the longest 15 plaintexts, of `2^32`
bytes or more, are outside cryptol-specs' domain. -/
def KwpAD256Inputs (key c : List (BitVec 8)) : Prop :=
  key.length = 32 ∧ 16 ≤ c.length ∧ c.length % 8 = 0 ∧ c.length < 2 ^ 32

theorem KwAE256Inputs.w {key p : List (BitVec 8)} (h : KwAE256Inputs key p) : KwW256Inputs key icv1 p :=
  ⟨h.1, rfl, h.2⟩

theorem KwAD256Inputs.w {key c : List (BitVec 8)} (h : KwAD256Inputs key c) :
    KwW256Inputs key (c.take 8) (c.drop 8) := by
  obtain ⟨hk, h24, h8, hn⟩ := h
  refine ⟨hk, ?_, ?_, ?_, ?_⟩ <;> simp only [List.length_take, List.length_drop] <;> omega

theorem KwpAE256Inputs.w {key p : List (BitVec 8)} (h : KwpAE256Inputs key p) (hp : ¬p.length ≤ 8) :
    KwW256Inputs key (icv2 ++ be32 p.length) (kwpPad p) := by
  obtain ⟨hk, h1, h32⟩ := h
  refine ⟨hk, by simp [icv2, be32, be128], ?_, ?_, ?_⟩ <;>
    simp only [kwpPad, List.length_append, List.length_replicate] <;> omega

theorem KwpAD256Inputs.w {key c : List (BitVec 8)} (h : KwpAD256Inputs key c) (hn : ¬c.length / 8 - 1 = 1) :
    KwW256Inputs key (c.take 8) (c.drop 8) := by
  obtain ⟨hk, h16, h8, h32⟩ := h
  refine ⟨hk, ?_, ?_, ?_, ?_⟩ <;> simp only [List.length_take, List.length_drop] <;> omega

/-- `kwW` under AES-256. -/
def kwW256 (key a p : List (BitVec 8)) (_ : KwW256Inputs key a p) : List (BitVec 8) :=
  let n := p.length / 8
  let s := (List.range (6 * n)).foldl (fun s k =>
    let b := aesBlock .AES_256 key (s.1 ++ s.2[k % n]!)
    (xorBytes (b.take 8) (be64 (k + 1)), s.2.set (k % n) (b.drop 8))) (a, semiblocks p)
  s.1 ++ s.2.flatten

/-- `kwWInv` under AES-256. -/
def kwWInv256 (key a c : List (BitVec 8)) (_ : KwW256Inputs key a c) : List (BitVec 8) × List (BitVec 8) :=
  let n := c.length / 8
  let s := (List.range (6 * n)).reverse.foldl (fun s k =>
    let b := aesBlockDecrypt .AES_256 key (xorBytes s.1 (be64 (k + 1)) ++ s.2[k % n]!)
    (b.take 8, s.2.set (k % n) (b.drop 8))) (a, semiblocks c)
  (s.1, s.2.flatten)

/-- `kwAE` under AES-256. -/
def kwAE256 (key p : List (BitVec 8)) (h : KwAE256Inputs key p) : List (BitVec 8) :=
  kwW256 key icv1 p h.w

/-- `kwAD` under AES-256. -/
def kwAD256 (key c : List (BitVec 8)) (h : KwAD256Inputs key c) : Option (List (BitVec 8)) :=
  let (a, p) := kwWInv256 key (c.take 8) (c.drop 8) h.w
  if a = icv1 then some p else none

/-- `kwpAE` under AES-256. -/
def kwpAE256 (key p : List (BitVec 8)) (h : KwpAE256Inputs key p) : List (BitVec 8) :=
  if hp : p.length ≤ 8 then aesBlock .AES_256 key ((icv2 ++ be32 p.length) ++ kwpPad p)
  else kwW256 key (icv2 ++ be32 p.length) (kwpPad p) (h.w hp)

/-- `kwpAD` under AES-256. -/
def kwpAD256 (key c : List (BitVec 8)) (h : KwpAD256Inputs key c) : Option (List (BitVec 8)) :=
  let n := c.length / 8 - 1
  let (a, p) :=
    if hn : c.length / 8 - 1 = 1 then
      let s := aesBlockDecrypt .AES_256 key c
      (s.take 8, s.drop 8)
    else kwWInv256 key (c.take 8) (c.drop 8) (h.w hn)
  let m := ofBe (a.drop 4)
  if a.take 4 = icv2 ∧ 8 * (n - 1) < m ∧ m ≤ 8 * n ∧ ∀ b ∈ p.drop m, b = 0 then some (p.take m)
  else none

/-! ## Every AES key size's -/

/-- W's step `t = k + 1` over `n` semiblocks: `B = CIPH(A | R[i])`, then
`A = MSB64(B) ⊕ [t]64` and `R[i] = LSB64(B)`, with `i = k mod n`. -/
def wStep (alg : Algorithm) (key : List (BitVec 8)) (n : Nat)
    (s : List (BitVec 8) × List (List (BitVec 8))) (k : Nat) :
    List (BitVec 8) × List (List (BitVec 8)) :=
  let b := aesBlock alg key (s.1 ++ s.2[k % n]!)
  (xorBytes (b.take 8) (be64 (k + 1)), s.2.set (k % n) (b.drop 8))

/-- SP 800-38F's wrapping function W of the semiblocks `a | p`: its `6n`
steps for the `n` semiblocks of `p`, returning `A` and the `R[i]` in order. -/
def kwW (alg : Algorithm) (key a p : List (BitVec 8)) : List (BitVec 8) :=
  let n := p.length / 8
  let s := (List.range (6 * n)).foldl (wStep alg key n) (a, semiblocks p)
  s.1 ++ s.2.flatten

/-- W⁻¹'s step `t = k + 1`, the inverse of `wStep`: `B = CIPH⁻¹((A ⊕ [t]64) | R[i])`,
then `A = MSB64(B)` and `R[i] = LSB64(B)`. -/
def uStep (alg : Algorithm) (key : List (BitVec 8)) (n : Nat)
    (s : List (BitVec 8) × List (List (BitVec 8))) (k : Nat) :
    List (BitVec 8) × List (List (BitVec 8)) :=
  let b := aesBlockDecrypt alg key (xorBytes s.1 (be64 (k + 1)) ++ s.2[k % n]!)
  (b.take 8, s.2.set (k % n) (b.drop 8))

/-- SP 800-38F's unwrapping function W⁻¹ of the semiblocks `a | c`: its `6n`
steps from the last, returning `A` and the `R[i]` in order. -/
def kwWInv (alg : Algorithm) (key a c : List (BitVec 8)) : List (BitVec 8) × List (BitVec 8) :=
  let n := c.length / 8
  let s := (List.range (6 * n)).reverse.foldl (uStep alg key n) (a, semiblocks c)
  (s.1, s.2.flatten)

/-- KW-AE, for a plaintext of at least two semiblocks. -/
def kwAE (alg : Algorithm) (key p : List (BitVec 8)) : List (BitVec 8) :=
  kwW alg key icv1 p

/-- KW-AD, for a ciphertext of at least three semiblocks: the plaintext, unless
W⁻¹'s `A` is not ICV1. -/
def kwAD (alg : Algorithm) (key c : List (BitVec 8)) : Option (List (BitVec 8)) :=
  let (a, p) := kwWInv alg key (c.take 8) (c.drop 8)
  if a = icv1 then some p else none

/-- KWP-AE, for a plaintext of 1 to `2^32 - 1` bytes: one AES block of
`ICV2 | [len]32 | PAD` for a single padded semiblock, else W of it. -/
def kwpAE (alg : Algorithm) (key p : List (BitVec 8)) : List (BitVec 8) :=
  let a := icv2 ++ be32 p.length
  if p.length ≤ 8 then aesBlock alg key (a ++ kwpPad p) else kwW alg key a (kwpPad p)

/-- KWP-AD, for a ciphertext of at least two semiblocks: its `n` semiblocks of
padded plaintext, from one AES block for `n = 1` and W⁻¹ otherwise, are
returned without their padding if `A` is ICV2 and a length `m` with
`8(n - 1) < m ≤ 8n`, and the padding is zeros. -/
def kwpAD (alg : Algorithm) (key c : List (BitVec 8)) : Option (List (BitVec 8)) :=
  let n := c.length / 8 - 1
  let (a, p) :=
    if n = 1 then
      let s := aesBlockDecrypt alg key c
      (s.take 8, s.drop 8)
    else kwWInv alg key (c.take 8) (c.drop 8)
  let m := ofBe (a.drop 4)
  if a.take 4 = icv2 ∧ 8 * (n - 1) < m ∧ m ≤ 8 * n ∧ ∀ b ∈ p.drop m, b = 0 then some (p.take m)
  else none

end rind.vale
