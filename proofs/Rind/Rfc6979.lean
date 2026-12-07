module
public import Rind.HashSpec
@[expose] public section

/-!
# RFC 6979's deterministic nonces

SP 800-90A section 10.1.2's HMAC_DRBG over any PRF, as RFC 6979 section 3.2
runs it: its update, its instantiation, and one block of output with no
additional input, and RFC 6979's candidates for a nonce one PRF output wide.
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

end rind.spec
