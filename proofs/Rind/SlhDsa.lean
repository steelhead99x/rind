module
public import Rind.Sha3
public import Rind.Sha2
public import Rind.Rsa
@[expose] public section

/-!
# SLH-DSA

FIPS 205's stateless hash-based signatures, transliterated from its
algorithms 1 to 20, 22, and 24, for its twelve approved parameter sets
(table 2) and the hash functions of its section 11. Each definition names the
algorithm it transliterates.

The standard's pseudocode mutates its address `ADRS` in place, and passes it
to the algorithms it calls. Here an address is a value, and a callee's changes
to it are not seen by the caller. That computes the same thing: every callee
that changes an address it was given first sets its type, which clears every
field below the tree address, and the callers set the layer and tree address
themselves before each call, so no caller reads a field a callee changed.

The hashes are FIPS 202's SHAKE256 (`Rind.Sha3`), and FIPS 180-4's SHA-256
(`Rind.HashSpec`) and SHA-512 (`Rind.Sha2`), with FIPS 198-1's HMAC, which
`Rind.HashSpec` transliterates from RFC 2104, and RFC 8017's MGF1
(`Rind.Rsa`) over them: the definitions rind's other proofs are stated in. Randomness is an argument: signing takes
its `addrnd`, the hedged variant's, or `PK.seed` for the deterministic one.
-/

namespace rind.spec.slhdsa

/-- The hash family of section 11. -/
inductive Family
  | shake
  | sha2
  deriving DecidableEq, Repr

/-- A parameter set of table 2. Every set has `lg_w = 4`. -/
structure Params where
  family : Family
  n : Nat
  h : Nat
  d : Nat
  a : Nat
  k : Nat
  m : Nat
  deriving DecidableEq, Repr

namespace Params

/-- `lg_w`, every set's. -/
def lgw : Nat := 4
/-- `w = 2^lg_w`, equation 5.1. -/
def w : Nat := 2 ^ lgw

variable (P : Params)

/-- `h' = h / d`, each XMSS tree's height. -/
def hp : Nat := P.h / P.d
/-- `len_1`, equation 5.2: `ceil(8n / lg_w)`. -/
def len1 : Nat := (8 * P.n + lgw - 1) / lgw
/-- Algorithm 1, `gen_len2(n, lg_w)`: `len_2`, equation 5.3, as
`floor(log2(len_1 (w - 1)) / lg_w) + 1`. Its loop finds the least `len_2`
with `w^len_2 > len_1 (w - 1)`, which is that. -/
def len2 : Nat := Nat.log2 (P.len1 * (w - 1)) / lgw + 1
/-- `len`, equation 5.4. -/
def len : Nat := P.len1 + P.len2
/-- A signature's length in bytes, `(1 + k(1 + a) + h + d len) n`, which
algorithm 20 checks. -/
def sigLen : Nat := (1 + P.k * (1 + P.a) + P.h + P.d * P.len) * P.n
/-- Security category 1, whose SHA-2 hashes are all SHA-256 (section 11.2.1),
against categories 3 and 5's (section 11.2.2): table 2's sets with `n = 16`. -/
def cat1 : Bool := P.n == 16

end Params

/-! ## Table 2 -/

def sha2_128s : Params := ⟨.sha2, 16, 63, 7, 12, 14, 30⟩
def sha2_128f : Params := ⟨.sha2, 16, 66, 22, 6, 33, 34⟩
def sha2_192s : Params := ⟨.sha2, 24, 63, 7, 14, 17, 39⟩
def sha2_192f : Params := ⟨.sha2, 24, 66, 22, 8, 33, 42⟩
def sha2_256s : Params := ⟨.sha2, 32, 64, 8, 14, 22, 47⟩
def sha2_256f : Params := ⟨.sha2, 32, 68, 17, 9, 35, 49⟩
def shake_128s : Params := ⟨.shake, 16, 63, 7, 12, 14, 30⟩
def shake_128f : Params := ⟨.shake, 16, 66, 22, 6, 33, 34⟩
def shake_192s : Params := ⟨.shake, 24, 63, 7, 14, 17, 39⟩
def shake_192f : Params := ⟨.shake, 24, 66, 22, 8, 33, 42⟩
def shake_256s : Params := ⟨.shake, 32, 64, 8, 14, 22, 47⟩
def shake_256f : Params := ⟨.shake, 32, 68, 17, 9, 35, 49⟩

/-- The sets by the names FIPS 205 gives them, `SLH-DSA-SHA2-128s` and so on. -/
def ofName : String → Option Params
  | "SLH-DSA-SHA2-128s" => some sha2_128s
  | "SLH-DSA-SHA2-128f" => some sha2_128f
  | "SLH-DSA-SHA2-192s" => some sha2_192s
  | "SLH-DSA-SHA2-192f" => some sha2_192f
  | "SLH-DSA-SHA2-256s" => some sha2_256s
  | "SLH-DSA-SHA2-256f" => some sha2_256f
  | "SLH-DSA-SHAKE-128s" => some shake_128s
  | "SLH-DSA-SHAKE-128f" => some shake_128f
  | "SLH-DSA-SHAKE-192s" => some shake_192s
  | "SLH-DSA-SHAKE-192f" => some shake_192f
  | "SLH-DSA-SHAKE-256s" => some shake_256s
  | "SLH-DSA-SHAKE-256f" => some shake_256f
  | _ => none

/-- Every set of table 2. -/
def all : List Params :=
  [sha2_128s, sha2_128f, sha2_192s, sha2_192f, sha2_256s, sha2_256f,
    shake_128s, shake_128f, shake_192s, shake_192f, shake_256s, shake_256f]

/-- Table 2's signature lengths; its `m`, the bytes algorithm 19's lines 6
to 8 take from the digest, `ceil(k a / 8) + ceil((h - h / d) / 8) +
ceil(h / (8 d))`; its `h'`, with `h = d h'`; and `len = 2n + 3` for
`lg_w = 4`. -/
theorem table2 :
    all.map Params.sigLen = [7856, 17088, 16224, 35664, 29792, 49856,
      7856, 17088, 16224, 35664, 29792, 49856] ∧
    all.all (fun P => P.m == (P.k * P.a + 7) / 8 + (P.h - P.hp + 7) / 8 + (P.hp + 7) / 8) ∧
    all.all (fun P => P.len == 2 * P.n + 3 && P.hp * P.d == P.h) := by
  decide

/-! ## Section 4: functions and addresses -/

/-- Algorithm 2, `toInt(X, n)`: the integer the big-endian bytes `X` encode. -/
def toInt (X : List Byte) : Nat := X.foldl (fun total x => 256 * total + x.toNat) 0

/-- Algorithm 3, `toByte(x, n)`: `x mod 256^n` as `n` big-endian bytes. -/
def toByte (x n : Nat) : List Byte :=
  (List.range n).reverse.map fun i => BitVec.ofNat 8 (x / 256 ^ i)

/-- Algorithm 4, `base_2b(X, b, out_len)`: `out_len` integers of `b` bits
from the bytes `X`, most significant first. Its inner `while bits < b` loop
takes `ceil((b - bits) / 8)` bytes, which this takes at once; a byte past the
end of `X`, which no caller reaches, reads as zero. -/
def base2b (X : List Byte) (b outLen : Nat) : List Nat :=
  go outLen 0 0 0
where
  go : Nat → Nat → Nat → Nat → List Nat
    | 0, _, _, _ => []
    | out + 1, i, bits, total =>
      let take := if bits < b then (b - bits + 7) / 8 else 0
      let total := ((X.drop i).take take ++ List.replicate (take - (X.length - i)) 0).foldl
        (fun t (x : Byte) => 256 * t + x.toNat) total
      let bits := bits + 8 * take - b
      (total / 2 ^ bits) % 2 ^ b :: go out (i + take) bits total

/-- Section 4.2's address types. -/
def WOTS_HASH : Nat := 0
def WOTS_PK : Nat := 1
def TREE : Nat := 2
def FORS_TREE : Nat := 3
def FORS_ROOTS : Nat := 4
def WOTS_PRF : Nat := 5
def FORS_PRF : Nat := 6

/-- `ADRS` with its bytes from `off` replaced by `bs`. -/
def put (ADRS : List Byte) (off : Nat) (bs : List Byte) : List Byte :=
  ADRS.take off ++ bs ++ ADRS.drop (off + bs.length)

/-! Table 1's member functions, on the 32-byte address of figure 2. -/

def setLayerAddress (ADRS : List Byte) (l : Nat) := put ADRS 0 (toByte l 4)
def setTreeAddress (ADRS : List Byte) (t : Nat) := put ADRS 4 (toByte t 12)
def setTypeAndClear (ADRS : List Byte) (Y : Nat) := put ADRS 16 (toByte Y 4 ++ toByte 0 12)
def setKeyPairAddress (ADRS : List Byte) (i : Nat) := put ADRS 20 (toByte i 4)
def setChainAddress (ADRS : List Byte) (i : Nat) := put ADRS 24 (toByte i 4)
def setTreeHeight (ADRS : List Byte) (z : Nat) := put ADRS 24 (toByte z 4)
def setHashAddress (ADRS : List Byte) (i : Nat) := put ADRS 28 (toByte i 4)
def setTreeIndex (ADRS : List Byte) (i : Nat) := put ADRS 28 (toByte i 4)
def getKeyPairAddress (ADRS : List Byte) : Nat := toInt ((ADRS.drop 20).take 4)
def getTreeIndex (ADRS : List Byte) : Nat := toInt ((ADRS.drop 28).take 4)

/-- The all-zero address, `toByte(0, 32)`. -/
def adrs0 : List Byte := toByte 0 32

/-- Section 11.2's compressed address `ADRS^c` (figure 18), 22 bytes:
`ADRS[3] || ADRS[8 : 16] || ADRS[19] || ADRS[20 : 32]`. -/
def compress (ADRS : List Byte) : List Byte :=
  [ADRS[3]!] ++ (ADRS.drop 8).take 8 ++ [ADRS[19]!] ++ ADRS.drop 20

/-! ## Section 11: the hash functions -/

/-- SHA-512 on bytes. -/
def sha512 (M : List Byte) : List Byte := (rind.spec.sha512 (M.map (⟨·⟩))).map (·.bv)

variable (P : Params)

/-- `PRF(PK.seed, SK.seed, ADRS)`: sections 11.1 and 11.2.1, and 11.2.2's,
which is 11.2.1's. -/
def PRF (pkSeed skSeed ADRS : List Byte) : List Byte :=
  match P.family with
  | .shake => shake256 (pkSeed ++ ADRS ++ skSeed) P.n
  | .sha2 => (sha256.hash (pkSeed ++ toByte 0 (64 - P.n) ++ compress ADRS ++ skSeed)).take P.n

/-- `PRF_msg(SK.prf, opt_rand, M)`: sections 11.1, 11.2.1, and 11.2.2. -/
def PRFmsg (skPrf optRand M : List Byte) : List Byte :=
  match P.family, P.cat1 with
  | .shake, _ => shake256 (skPrf ++ optRand ++ M) P.n
  | .sha2, true => (hmac sha256.hash 64 skPrf (optRand ++ M)).take P.n
  | .sha2, false => (hmac sha512 128 skPrf (optRand ++ M)).take P.n

/-- `H_msg(R, PK.seed, PK.root, M)`, `m` bytes: sections 11.1, 11.2.1, and
11.2.2. -/
def Hmsg (R pkSeed pkRoot M : List Byte) : List Byte :=
  match P.family, P.cat1 with
  | .shake, _ => shake256 (R ++ pkSeed ++ pkRoot ++ M) P.m
  | .sha2, true => rsa.mgf1 sha256.hash 32 (R ++ pkSeed ++ sha256.hash (R ++ pkSeed ++ pkRoot ++ M)) P.m
  | .sha2, false => rsa.mgf1 sha512 64 (R ++ pkSeed ++ sha512 (R ++ pkSeed ++ pkRoot ++ M)) P.m

/-- `F(PK.seed, ADRS, M_1)`: sections 11.1 and 11.2.1, and 11.2.2's, which is
11.2.1's. -/
def F (pkSeed ADRS M1 : List Byte) : List Byte :=
  match P.family with
  | .shake => shake256 (pkSeed ++ ADRS ++ M1) P.n
  | .sha2 => (sha256.hash (pkSeed ++ toByte 0 (64 - P.n) ++ compress ADRS ++ M1)).take P.n

/-- `T_l(PK.seed, ADRS, M_l)`: sections 11.1, 11.2.1, and 11.2.2. -/
def T (pkSeed ADRS M : List Byte) : List Byte :=
  match P.family, P.cat1 with
  | .shake, _ => shake256 (pkSeed ++ ADRS ++ M) P.n
  | .sha2, true => (sha256.hash (pkSeed ++ toByte 0 (64 - P.n) ++ compress ADRS ++ M)).take P.n
  | .sha2, false => (sha512 (pkSeed ++ toByte 0 (128 - P.n) ++ compress ADRS ++ M)).take P.n

/-- `H(PK.seed, ADRS, M_2)`, section 4.1's special case of `T_l` with
`l = 2`, which each of section 11's instantiations defines as `T_l`'s. -/
def H (pkSeed ADRS M2 : List Byte) : List Byte := T P pkSeed ADRS M2

/-! ## Section 5: WOTS+ -/

/-- Algorithm 5, `chain(X, i, s, PK.seed, ADRS)`. -/
def chain (X : List Byte) (i s : Nat) (pkSeed ADRS : List Byte) : List Byte :=
  (List.range s).foldl (fun tmp j => F P pkSeed (setHashAddress ADRS (i + j)) tmp) X

/-- Algorithm 6, `wots_pkGen(SK.seed, PK.seed, ADRS)`. -/
def wotsPkGen (skSeed pkSeed ADRS : List Byte) : List Byte :=
  let skADRS := setKeyPairAddress (setTypeAndClear ADRS WOTS_PRF) (getKeyPairAddress ADRS)
  let tmp := (List.range P.len).flatMap fun i =>
    let sk := PRF P pkSeed skSeed (setChainAddress skADRS i)
    chain P sk 0 (Params.w - 1) pkSeed (setChainAddress ADRS i)
  let wotspkADRS := setKeyPairAddress (setTypeAndClear ADRS WOTS_PK) (getKeyPairAddress ADRS)
  T P pkSeed wotspkADRS tmp

/-- Algorithm 7's lines 1 to 7, which algorithm 8 repeats: the message `M`
and its checksum in base `w`, the `len` chain lengths. -/
def wotsMsg (M : List Byte) : List Nat :=
  let msg := base2b M Params.lgw P.len1
  let csum := msg.foldl (fun csum x => csum + (Params.w - 1 - x)) 0
  let csum := csum <<< ((8 - (P.len2 * Params.lgw) % 8) % 8)
  msg ++ base2b (toByte csum ((P.len2 * Params.lgw + 7) / 8)) Params.lgw P.len2

/-- Algorithm 7, `wots_sign(M, SK.seed, PK.seed, ADRS)`. -/
def wotsSign (M skSeed pkSeed ADRS : List Byte) : List Byte :=
  let msg := wotsMsg P M
  let skADRS := setKeyPairAddress (setTypeAndClear ADRS WOTS_PRF) (getKeyPairAddress ADRS)
  (List.range P.len).flatMap fun i =>
    let sk := PRF P pkSeed skSeed (setChainAddress skADRS i)
    chain P sk 0 msg[i]! pkSeed (setChainAddress ADRS i)

/-- Algorithm 8, `wots_pkFromSig(sig, M, PK.seed, ADRS)`. -/
def wotsPkFromSig (sig M pkSeed ADRS : List Byte) : List Byte :=
  let msg := wotsMsg P M
  let tmp := (List.range P.len).flatMap fun i =>
    chain P ((sig.drop (i * P.n)).take P.n) msg[i]! (Params.w - 1 - msg[i]!) pkSeed
      (setChainAddress ADRS i)
  let wotspkADRS := setKeyPairAddress (setTypeAndClear ADRS WOTS_PK) (getKeyPairAddress ADRS)
  T P pkSeed wotspkADRS tmp

/-! ## Section 6: XMSS -/

/-- Algorithm 9, `xmss_node(SK.seed, i, z, PK.seed, ADRS)`. -/
def xmssNode (skSeed : List Byte) (i : Nat) : Nat → List Byte → List Byte → List Byte
  | 0, pkSeed, ADRS =>
    wotsPkGen P skSeed pkSeed (setKeyPairAddress (setTypeAndClear ADRS WOTS_HASH) i)
  | z + 1, pkSeed, ADRS =>
    let lnode := xmssNode skSeed (2 * i) z pkSeed ADRS
    let rnode := xmssNode skSeed (2 * i + 1) z pkSeed ADRS
    H P pkSeed (setTreeIndex (setTreeHeight (setTypeAndClear ADRS TREE) (z + 1)) i) (lnode ++ rnode)

/-- Algorithm 10, `xmss_sign(M, SK.seed, idx, PK.seed, ADRS)`. -/
def xmssSign (M skSeed : List Byte) (idx : Nat) (pkSeed ADRS : List Byte) : List Byte :=
  let AUTH := (List.range P.hp).flatMap fun j => xmssNode P skSeed ((idx / 2 ^ j) ^^^ 1) j pkSeed ADRS
  let ADRS := setKeyPairAddress (setTypeAndClear ADRS WOTS_HASH) idx
  wotsSign P M skSeed pkSeed ADRS ++ AUTH

/-- Lines 7 to 18 of algorithm 11 and 8 to 18 of algorithm 17: the root of
a tree of height `height` from the leaf `node` at index `idx` and its
authentication path `AUTH`, under `ADRS`, which sets each node's height and
index, starting from `idx`, the index algorithm 17's line 5 sets. -/
def climb (node : List Byte) (idx height : Nat) (AUTH pkSeed ADRS : List Byte) : List Byte :=
  ((List.range height).foldl (fun (node, ADRS) k =>
    let ADRS := setTreeHeight ADRS (k + 1)
    let auth := (AUTH.drop (k * P.n)).take P.n
    if (idx / 2 ^ k) % 2 = 0 then
      let ADRS := setTreeIndex ADRS (getTreeIndex ADRS / 2)
      (H P pkSeed ADRS (node ++ auth), ADRS)
    else
      let ADRS := setTreeIndex ADRS ((getTreeIndex ADRS - 1) / 2)
      (H P pkSeed ADRS (auth ++ node), ADRS)) (node, setTreeIndex ADRS idx)).1

/-- Algorithm 11, `xmss_pkFromSig(idx, SIG_XMSS, M, PK.seed, ADRS)`. -/
def xmssPkFromSig (idx : Nat) (sigXmss M pkSeed ADRS : List Byte) : List Byte :=
  let ADRS := setKeyPairAddress (setTypeAndClear ADRS WOTS_HASH) idx
  let sig := sigXmss.take (P.len * P.n)
  let AUTH := (sigXmss.drop (P.len * P.n)).take (P.hp * P.n)
  let node := wotsPkFromSig P sig M pkSeed ADRS
  climb P node idx P.hp AUTH pkSeed (setTypeAndClear ADRS TREE)

/-! ## Section 7: the hypertree -/

/-- An XMSS signature's length, `(len + h') n`. -/
def xmssLen : Nat := (P.len + P.hp) * P.n

/-- Algorithm 12, `ht_sign(M, SK.seed, PK.seed, idx_tree, idx_leaf)`. -/
def htSign (M skSeed pkSeed : List Byte) (idxTree idxLeaf : Nat) : List Byte :=
  let ADRS := setTreeAddress adrs0 idxTree
  let sigTmp := xmssSign P M skSeed idxLeaf pkSeed ADRS
  let root := xmssPkFromSig P idxLeaf sigTmp M pkSeed ADRS
  let (_, _, sigHt) := (List.range (P.d - 1)).foldl (fun (idxTree, root, sigHt) j' =>
    let j := j' + 1
    let idxLeaf := idxTree % 2 ^ P.hp
    let idxTree := idxTree / 2 ^ P.hp
    let ADRS := setTreeAddress (setLayerAddress ADRS j) idxTree
    let sigTmp := xmssSign P root skSeed idxLeaf pkSeed ADRS
    let root := if j < P.d - 1 then xmssPkFromSig P idxLeaf sigTmp root pkSeed ADRS else root
    (idxTree, root, sigHt ++ sigTmp)) (idxTree, root, sigTmp)
  sigHt

/-- Algorithm 13, `ht_verify(M, SIG_HT, PK.seed, idx_tree, idx_leaf, PK.root)`. -/
def htVerify (M sigHt pkSeed : List Byte) (idxTree idxLeaf : Nat) (pkRoot : List Byte) : Bool :=
  let ADRS := setTreeAddress adrs0 idxTree
  let sigTmp := sigHt.take (xmssLen P)
  let node := xmssPkFromSig P idxLeaf sigTmp M pkSeed ADRS
  let (_, node) := (List.range (P.d - 1)).foldl (fun (idxTree, node) j' =>
    let j := j' + 1
    let idxLeaf := idxTree % 2 ^ P.hp
    let idxTree := idxTree / 2 ^ P.hp
    let ADRS := setTreeAddress (setLayerAddress ADRS j) idxTree
    let sigTmp := (sigHt.drop (j * xmssLen P)).take (xmssLen P)
    (idxTree, xmssPkFromSig P idxLeaf sigTmp node pkSeed ADRS)) (idxTree, node)
  node == pkRoot

/-! ## Section 8: FORS -/

/-- Algorithm 14, `fors_skGen(SK.seed, PK.seed, ADRS, idx)`. -/
def forsSkGen (skSeed pkSeed ADRS : List Byte) (idx : Nat) : List Byte :=
  let skADRS := setKeyPairAddress (setTypeAndClear ADRS FORS_PRF) (getKeyPairAddress ADRS)
  PRF P pkSeed skSeed (setTreeIndex skADRS idx)

/-- Algorithm 15, `fors_node(SK.seed, i, z, PK.seed, ADRS)`. -/
def forsNode (skSeed : List Byte) (i : Nat) : Nat → List Byte → List Byte → List Byte
  | 0, pkSeed, ADRS =>
    let sk := forsSkGen P skSeed pkSeed ADRS i
    F P pkSeed (setTreeIndex (setTreeHeight ADRS 0) i) sk
  | z + 1, pkSeed, ADRS =>
    let lnode := forsNode skSeed (2 * i) z pkSeed ADRS
    let rnode := forsNode skSeed (2 * i + 1) z pkSeed ADRS
    H P pkSeed (setTreeIndex (setTreeHeight ADRS (z + 1)) i) (lnode ++ rnode)

/-- Algorithm 16, `fors_sign(md, SK.seed, PK.seed, ADRS)`. -/
def forsSign (md skSeed pkSeed ADRS : List Byte) : List Byte :=
  let indices := base2b md P.a P.k
  (List.range P.k).flatMap fun i =>
    forsSkGen P skSeed pkSeed ADRS (i * 2 ^ P.a + indices[i]!) ++
      (List.range P.a).flatMap fun j =>
        let s := (indices[i]! / 2 ^ j) ^^^ 1
        forsNode P skSeed (i * 2 ^ (P.a - j) + s) j pkSeed ADRS

/-- Algorithm 17, `fors_pkFromSig(SIG_FORS, md, PK.seed, ADRS)`. -/
def forsPkFromSig (sigFors md pkSeed ADRS : List Byte) : List Byte :=
  let indices := base2b md P.a P.k
  let root := (List.range P.k).flatMap fun i =>
    let sk := (sigFors.drop (i * (P.a + 1) * P.n)).take P.n
    let idx := i * 2 ^ P.a + indices[i]!
    let node := F P pkSeed (setTreeIndex (setTreeHeight ADRS 0) idx) sk
    let auth := (sigFors.drop ((i * (P.a + 1) + 1) * P.n)).take (P.a * P.n)
    climb P node idx P.a auth pkSeed ADRS
  let forspkADRS := setKeyPairAddress (setTypeAndClear ADRS FORS_ROOTS) (getKeyPairAddress ADRS)
  T P pkSeed forspkADRS root

/-! ## Section 9: SLH-DSA's internal functions -/

/-- Algorithm 18, `slh_keygen_internal(SK.seed, SK.prf, PK.seed)`: the
private key `SK.seed || SK.prf || PK.seed || PK.root` and the public key
`PK.seed || PK.root`. -/
def keygenInternal (skSeed skPrf pkSeed : List Byte) : List Byte × List Byte :=
  let pkRoot := xmssNode P skSeed 0 P.hp pkSeed (setLayerAddress adrs0 (P.d - 1))
  (skSeed ++ skPrf ++ pkSeed ++ pkRoot, pkSeed ++ pkRoot)

/-- Algorithm 19's lines 6 to 10 and algorithm 20's 9 to 13: the FORS message
`md` and the indices of the tree and leaf that sign its key, from the digest. -/
def digestIndices (digest : List Byte) : List Byte × Nat × Nat :=
  let mdLen := (P.k * P.a + 7) / 8
  let treeLen := (P.h - P.hp + 7) / 8
  let leafLen := (P.hp + 7) / 8
  let md := digest.take mdLen
  let idxTree := toInt ((digest.drop mdLen).take treeLen) % 2 ^ (P.h - P.hp)
  let idxLeaf := toInt ((digest.drop (mdLen + treeLen)).take leafLen) % 2 ^ P.hp
  (md, idxTree, idxLeaf)

/-- Algorithm 19, `slh_sign_internal(M, SK, addrnd)`, where `addrnd` is
`opt_rand`: `PK.seed` for the deterministic variant. -/
def signInternal (M SK addrnd : List Byte) : List Byte :=
  let skSeed := SK.take P.n
  let skPrf := (SK.drop P.n).take P.n
  let pkSeed := (SK.drop (2 * P.n)).take P.n
  let pkRoot := (SK.drop (3 * P.n)).take P.n
  let R := PRFmsg P skPrf addrnd M
  let (md, idxTree, idxLeaf) := digestIndices P (Hmsg P R pkSeed pkRoot M)
  let ADRS := setKeyPairAddress (setTypeAndClear (setTreeAddress adrs0 idxTree) FORS_TREE) idxLeaf
  let sigFors := forsSign P md skSeed pkSeed ADRS
  let pkFors := forsPkFromSig P sigFors md pkSeed ADRS
  R ++ sigFors ++ htSign P pkFors skSeed pkSeed idxTree idxLeaf

/-- Algorithm 20, `slh_verify_internal(M, SIG, PK)`, which also refuses a
`PK` other than the `2n` bytes `PK.seed || PK.root` take, as rind's parser
does, rather than reading a prefix of it. -/
def verifyInternal (M SIG PK : List Byte) : Bool :=
  if SIG.length ≠ P.sigLen ∨ PK.length ≠ 2 * P.n then false
  else
    let pkSeed := PK.take P.n
    let pkRoot := (PK.drop P.n).take P.n
    let R := SIG.take P.n
    let forsLen := P.k * (1 + P.a) * P.n
    let sigFors := (SIG.drop P.n).take forsLen
    let sigHt := SIG.drop (P.n + forsLen)
    let (md, idxTree, idxLeaf) := digestIndices P (Hmsg P R pkSeed pkRoot M)
    let ADRS := setKeyPairAddress (setTypeAndClear (setTreeAddress adrs0 idxTree) FORS_TREE) idxLeaf
    let pkFors := forsPkFromSig P sigFors md pkSeed ADRS
    htVerify P pkFors sigHt pkSeed idxTree idxLeaf pkRoot

/-! ## Section 10: pure SLH-DSA -/

/-- Algorithms 22 and 24's message under the context `ctx`:
`toByte(0, 1) || toByte(|ctx|, 1) || ctx || M`. -/
def pureMessage (M ctx : List Byte) : List Byte := toByte 0 1 ++ toByte ctx.length 1 ++ ctx ++ M

/-- Algorithm 22, `slh_sign(M, ctx, SK)`, with the randomness `addrnd` it
draws, or `PK.seed` for the deterministic variant: none for a context longer
than 255 bytes. -/
def sign (M ctx SK addrnd : List Byte) : Option (List Byte) :=
  if ctx.length > 255 then none else some (signInternal P (pureMessage M ctx) SK addrnd)

/-- Algorithm 24, `slh_verify(M, SIG, ctx, PK)`. -/
def verify (M SIG ctx PK : List Byte) : Bool :=
  if ctx.length > 255 then false else verifyInternal P (pureMessage M ctx) SIG PK

end rind.spec.slhdsa
