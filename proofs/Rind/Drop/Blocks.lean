module
public import Rind.Drop.Heap
@[expose] public section

/-!
# The heap blocks each certified type may own

Read by hand from the types in `src`, so they are part of what the drop
theorems say. A table that names a block the value lacks, or gives it another
place, size or alignment than the code frees it with, proves nothing. One that
omits a block which the drop does not touch would go unnoticed.
-/

namespace Rind.Drop

/-- A `Box<[u8]>`. -/
def bytes : List Block := [{ base := [0], size := .field [] 8 8 0, align := 1 }]

/-- A `Vec<Poly>` of ML-DSA, 1,024 bytes each, `off` into the key at `b`. -/
def polys (b : Base) (off : Nat) («public» : Bool) : Block :=
  { base := b ++ [off], size := .field b (off + 8) 8 10, align := 32, «public» }

/-- An ML-DSA key pair at `b`: its public matrix, which `free_expansion` frees
unwiped, and its secret vectors. -/
def mlDsa (expansion secret : Nat) (b : Base) : List Block := [polys b expansion true, polys b secret false]

/-- The decoded polynomials of an ML-KEM or X-Wing key at `b`, `off` into it. -/
def decoded (off size : Nat) (b : Base) : Block := { base := b ++ [off], size := .const size, align := 32 }

/-- A decapsulation key's two copies: its own, and its encapsulation key's. -/
def copies (off off' size : Nat) (b : Base) : List Block := [decoded off size b, decoded off' size b]

/-- A value of `size` bytes in a block of its own, and the blocks it owns. -/
def boxed (size : Nat) (inner : Base → List Block) (null : Bool := true) : List Block :=
  { base := [0], size := .const size, align := 8, null } :: inner [0]

/-- The blocks of the certificate `e`'s value, none unless listed here. `gcm`
are an AES-GCM key's, and `rsa` is the size of an RSA key pair, which differ by
architecture. -/
def blocks (gcm : List Block) (rsa : Nat) (e : String) : List Block :=
  let table := [
    ("argon2_secret", bytes),
    ("pkcs8", bytes),
    ("aead_key", gcm),
    ("gcm_key", gcm),
    ("hpke_recipient", gcm),
    ("hpke_sender", gcm),
    ("ml_dsa_key_pair_44", mlDsa 1376 3960 []),
    ("ml_dsa_key_pair_65", mlDsa 2016 6072 []),
    ("ml_dsa_key_pair_87", mlDsa 2656 7576 []),
    ("boxed_ml_dsa_44", boxed 4016 (mlDsa 1376 3960) (null := false)),
    ("boxed_ml_dsa_65", boxed 6128 (mlDsa 2016 6072) (null := false)),
    ("boxed_ml_dsa_87", boxed 7632 (mlDsa 2656 7576) (null := false)),
    ("boxed_rsa_key_pair", boxed rsa (fun _ => []) (null := false)),
    ("kem_encapsulation_key_512", [decoded 832 3072 []]),
    ("kem_encapsulation_key_768", [decoded 1216 6144 []]),
    ("kem_encapsulation_key_1024", [decoded 1600 10240 []]),
    ("kem_encapsulation_key_xwing", [decoded 2464 6144 []]),
    ("kem_decapsulation_key_512", copies 1704 2552 3072 []),
    ("kem_decapsulation_key_768", copies 2472 3704 6144 []),
    ("kem_decapsulation_key_1024", copies 3240 4856 10240 []),
    ("kem_decapsulation_key_xwing", copies 2504 4984 6144 []),
    ("box_encapsulation_key_ml_kem512", boxed 848 fun b => [decoded 832 3072 b]),
    ("box_encapsulation_key_ml_kem768", boxed 1232 fun b => [decoded 1216 6144 b]),
    ("box_encapsulation_key_ml_kem1024", boxed 1616 fun b => [decoded 1600 10240 b]),
    ("box_encapsulation_key_xwing", boxed 2480 fun b => [decoded 2464 6144 b]),
    ("box_decapsulation_key_ml_kem512", boxed 2568 (copies 1704 2552 3072)),
    ("box_decapsulation_key_ml_kem768", boxed 3720 (copies 2472 3704 6144)),
    ("box_decapsulation_key_ml_kem1024", boxed 4872 (copies 3240 4856 10240)),
    ("box_decapsulation_key_xwing", boxed 5000 (copies 2504 4984 6144))]
  (table.lookup e).getD []

end Rind.Drop
