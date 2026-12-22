module
public import Rind.HashSpec
@[expose] public section

/-!
# RFC 6979's deterministic nonces

SP 800-90A section 10.1.2's HMAC_DRBG over any PRF, as RFC 6979 section 3.2
runs it: its update, its instantiation, and blocks of output with no
additional input, and RFC 6979's candidates and nonce for an order of any
length, a candidate taking as many PRF outputs as cover the order's bits.
-/

namespace rind.spec

/-- SP 800-90A section 10.1.2.2's `HMAC_DRBG_Update` of the key and value
`KV` with `provided_data`, under the PRF `prf key text`. -/
def hmacDrbgUpdate (prf : List Byte → List Byte → List Byte) (data : List Byte)
    (KV : List Byte × List Byte) : List Byte × List Byte :=
  let K := prf KV.1 (KV.2 ++ [0] ++ data)
  let V := prf K KV.2
  if data = [] then (K, V) else
    let K := prf K (V ++ [1] ++ data)
    (K, prf K V)

/-- SP 800-90A section 10.1.2.3's `HMAC_DRBG_Instantiate_algorithm`, steps 2
to 4, for a PRF of `outLen`-byte outputs: the key and value after
`seed_material`. -/
def hmacDrbgInstantiate (prf : List Byte → List Byte → List Byte) (outLen : Nat)
    (seed : List Byte) : List Byte × List Byte :=
  hmacDrbgUpdate prf seed (List.replicate outLen 0, List.replicate outLen 1)

/-- SP 800-90A section 10.1.2.5's `HMAC_DRBG_Generate_algorithm`, steps 4 to
6, for one block and no additional input: the block, `V = HMAC (K, V)`, and
the key and value after the update with no data. -/
def hmacDrbgBlock (prf : List Byte → List Byte → List Byte) (KV : List Byte × List Byte) :
    List Byte × (List Byte × List Byte) :=
  let V := prf KV.1 KV.2
  (V, hmacDrbgUpdate prf [] (KV.1, V))

/-- The key and value from which RFC 6979 section 3.2 step h draws its
`j`-th candidate, where `qlen` is the PRF's output, so one block is a
candidate: steps b to g instantiate HMAC_DRBG with `seed = int2octets(x) ||
bits2octets(h1)`, and the retry of step h.3 is the update with no data that
ends a block. -/
def rfc6979State (prf : List Byte → List Byte → List Byte) (outLen : Nat) (seed : List Byte) :
    Nat → List Byte × List Byte
  | 0 => hmacDrbgInstantiate prf outLen seed
  | j + 1 => (hmacDrbgBlock prf (rfc6979State prf outLen seed j)).2

/-- RFC 6979 section 3.2 step h's `j`-th candidate `T`. -/
def rfc6979Candidate (prf : List Byte → List Byte → List Byte) (outLen : Nat) (seed : List Byte)
    (j : Nat) : List Byte :=
  (hmacDrbgBlock prf (rfc6979State prf outLen seed j)).1

/-- SP 800-90A section 10.1.2.5's `HMAC_DRBG_Generate_algorithm`, steps 4 and
5, for `n` blocks under the key `K`: the blocks from `V`, each `V = HMAC (K,
V)`, and the last `V`. -/
def hmacDrbgVs (prf : List Byte → List Byte → List Byte) (K : List Byte) :
    Nat → List Byte → List Byte × List Byte
  | 0, V => ([], V)
  | n + 1, V =>
    let V := prf K V
    let (T, V') := hmacDrbgVs prf K n V
    (V ++ T, V')

/-- `hmacDrbgBlock` for `n` blocks: their concatenation, and the key and
value after the update with no data that ends the request. -/
def hmacDrbgBlocks (prf : List Byte → List Byte → List Byte) (n : Nat)
    (KV : List Byte × List Byte) : List Byte × (List Byte × List Byte) :=
  let (T, V) := hmacDrbgVs prf KV.1 n KV.2
  (T, hmacDrbgUpdate prf [] (KV.1, V))

theorem hmacDrbgBlocks_one (prf : List Byte → List Byte → List Byte) (KV : List Byte × List Byte) :
    hmacDrbgBlocks prf 1 KV = hmacDrbgBlock prf KV := by
  simp [hmacDrbgBlocks, hmacDrbgVs, hmacDrbgBlock]

/-- `rfc6979State` for candidates of `n` blocks each, as step h.2 loops until
`T` covers the order's bits. -/
def rfc6979StateN (prf : List Byte → List Byte → List Byte) (outLen n : Nat) (seed : List Byte) :
    Nat → List Byte × List Byte
  | 0 => hmacDrbgInstantiate prf outLen seed
  | j + 1 => (hmacDrbgBlocks prf n (rfc6979StateN prf outLen n seed j)).2

/-- Step h's `j`-th `T`, of `n` blocks. -/
def rfc6979CandidateN (prf : List Byte → List Byte → List Byte) (outLen n : Nat) (seed : List Byte)
    (j : Nat) : List Byte :=
  (hmacDrbgBlocks prf n (rfc6979StateN prf outLen n seed j)).1

theorem rfc6979StateN_one (prf : List Byte → List Byte → List Byte) (outLen : Nat)
    (seed : List Byte) (j : Nat) :
    rfc6979StateN prf outLen 1 seed j = rfc6979State prf outLen seed j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [rfc6979StateN, rfc6979State, ih, hmacDrbgBlocks_one]

theorem rfc6979CandidateN_one (prf : List Byte → List Byte → List Byte) (outLen : Nat)
    (seed : List Byte) (j : Nat) :
    rfc6979CandidateN prf outLen 1 seed j = rfc6979Candidate prf outLen seed j := by
  simp only [rfc6979CandidateN, rfc6979Candidate, rfc6979StateN_one, hmacDrbgBlocks_one]

/-- RFC 6979 section 2.3.2's `bits2int` for a `qlen`-bit order: the bits'
big-endian value, cut to its leftmost `qlen` bits. -/
def bits2int (qlen : Nat) (b : List Byte) : Nat :=
  (BitVec.fromBEBytes b).toNat / 2 ^ (8 * b.length - qlen)

/-- RFC 6979 section 2.3.3's `int2octets`: `x` as `rlen = 8 * ceil(qlen /
8)` bits, big-endian. -/
def int2octets (qlen x : Nat) : List Byte :=
  (BitVec.ofNat (8 * ((qlen + 7) / 8)) x).toBEBytes

/-- RFC 6979 section 2.3.4's `bits2octets` for the order `q` of `qlen` bits. -/
def bits2octets (q qlen : Nat) (b : List Byte) : List Byte :=
  int2octets qlen (bits2int qlen b % q)

/-- RFC 6979 section 3.2's nonce for the order `q`, the private key `x`, and
the message hash `h1`, under a PRF of `outLen`-byte outputs: steps b to g
seed HMAC_DRBG with `int2octets(x) || bits2octets(h1)`, and step h takes the
first candidate `bits2int(T)` from 1 to `q - 1`. The RFC bounds no retry;
`tries` bounds the candidates searched, and `none` means none of them was. -/
def rfc6979Nonce (prf : List Byte → List Byte → List Byte) (outLen q x : Nat) (h1 : List Byte)
    (tries : Nat) : Option Nat :=
  let qlen := q.log2 + 1
  let seed := int2octets qlen x ++ bits2octets q qlen h1
  let n := (qlen + 8 * outLen - 1) / (8 * outLen)
  (List.range tries).findSome? fun j =>
    let k := bits2int qlen (rfc6979CandidateN prf outLen n seed j)
    if 0 < k ∧ k < q then some k else none

end rind.spec
