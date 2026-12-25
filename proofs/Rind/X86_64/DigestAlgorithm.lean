module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
# The digest API's algorithms, modelled by hand

`Algorithm` holds each hash's function pointers, which Aeneas cannot
translate, so the translation leaves it opaque and this file models it, below
the translation that reads it. `admin/prove` fails unless this quote is still
that Rust, so a change to it is a change to this model:

```rust
pub struct Algorithm {
    id: Id,
    // The only paths to the hash's code, so a binary links only the hashes
    // whose algorithms it names.
    hash: fn(&[u8]) -> Digest,
    start: fn(&[u8]) -> Active,
}

pub static MD5: Algorithm = Algorithm {
    id: Id::Md5,
    hash: |data| Digest::new(Id::Md5, &md5::Md5State::new().finish_with(data)),
    start: Hashing::<Md5Context>::start,
};

pub static SHA1: Algorithm = Algorithm {
    id: Id::Sha1,
    hash: LegacySha1::hash,
    start: Hashing::<Sha1Context>::start,
};

pub static SHA256: Algorithm = Algorithm {
    id: Id::Sha256,
    hash: Sha256::hash,
    start: Hashing::<Sha256Context>::start,
};

pub static SHA384: Algorithm = Algorithm {
    id: Id::Sha384,
    hash: Sha384::hash,
    start: Hashing::<Sha384Context>::start,
};

pub static SHA512: Algorithm = Algorithm {
    id: Id::Sha512,
    hash: Sha512::hash,
    start: Hashing::<Sha512Context>::start,
};

pub static SHA512_256: Algorithm = Algorithm {
    id: Id::Sha512_256,
    hash: |data| {
        let output = sha2::Sha512_256Context::INITIAL.finish_with(data);
        Digest::new(Id::Sha512_256, &sha2::Sha512_256Context::truncate(&output))
    },
    start: Hashing::<Sha512_256Context>::start,
};

pub static SHA3_256: Algorithm = Algorithm {
    id: Id::Sha3_256,
    hash: one_shot::<Sha3_256Context>,
    start: Hashing::<Sha3_256Context>::start,
};

pub static SHA3_384: Algorithm = Algorithm {
    id: Id::Sha3_384,
    hash: one_shot::<Sha3_384Context>,
    start: Hashing::<Sha3_384Context>::start,
};

pub static SHA3_512: Algorithm = Algorithm {
    id: Id::Sha3_512,
    hash: one_shot::<Sha3_512Context>,
    start: Hashing::<Sha3_512Context>::start,
};

```

An `Algorithm` is which of these statics it is: its fields are private to
`high::digest`, which builds no other, and callers hold only `&'static`
references to them. `admin/prove` checks that the quote holds every
`= Algorithm {` in `high::digest`. `Rind.X86_64.DigestDispatch` models `id`,
`hash` and `start`, the fields.
-/

namespace rind.x86_64

/-- `&'static Algorithm`: which of `high::digest`'s statics. -/
inductive high.digest.Algorithm where
  | MD5
  | SHA1
  | SHA256
  | SHA384
  | SHA512
  | SHA512_256
  | SHA3_256
  | SHA3_384
  | SHA3_512
deriving DecidableEq

end rind.x86_64
