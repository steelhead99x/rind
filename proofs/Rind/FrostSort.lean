module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# FROST's sort of the signers' commitments

Aeneas cannot translate the standard library's sort, so the translation
leaves `sorted` opaque and this file models it by hand, quoting its Rust,
which `admin/prove` checks against the source. Each target's `FunsExternal`
instantiates the model with whether a commitment holds an identifier and the
identifier's place in `Identifier`'s order: its suite, then the integer it
encodes, little-endian on the edwards25519 suites.

`Commitments::identifier` panics unless the commitment's bytes hold an
identifier, which every commitment `Commitments::new` and
`SigningNonces::commit` build does; with two or more commitments, the sort
and the check of neighbours call it on each. Sorted by that order,
commitments with distinct identifiers have one order, which `List.mergeSort`
gives, and equal identifiers are refused whatever order the sort leaves
them in.

```rust
enum SuiteId {
    Ed25519Sha512 = 0,
    Ristretto255Sha512,
    P256Sha256,
}

fn compare<G: Group>(a: &[u8; SCALAR_LEN], b: &[u8; SCALAR_LEN]) -> Ordering {
    for i in 0..SCALAR_LEN {
        // The most significant byte first.
        let j = match G::LITTLE_ENDIAN {
            true => SCALAR_LEN - 1 - i,
            false => i,
        };
        if a[j] != b[j] {
            return match a[j] < b[j] {
                true => Ordering::Less,
                false => Ordering::Greater,
            };
        }
    }
    Ordering::Equal
}

impl PartialEq for Identifier {
    fn eq(&self, other: &Self) -> bool {
        self.suite == other.suite && self.bytes == other.bytes
    }
}

impl Ord for Identifier {
    fn cmp(&self, other: &Self) -> Ordering {
        match self.suite.cmp(&other.suite) {
            Ordering::Equal => {
                with_group!(self.suite(), G => compare::<G>(&self.bytes, &other.bytes))
            }
            ordering => ordering,
        }
    }
}

    pub fn identifier(&self) -> Identifier {
        let (identifier, _) = self.split();
        Identifier {
            suite: self.suite,
            bytes: *identifier,
        }
    }

    fn split(&self) -> (&[u8; SCALAR_LEN], &[u8]) {
        let split = self.bytes.as_ref().split_first_chunk::<SCALAR_LEN>();
        split.expect("commitments start with an identifier")
    }

impl<const N: usize> AsRef<[u8]> for Bytes<N> {
    fn as_ref(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

fn sorted(commitments: &[Commitments]) -> Result<Vec<Commitments>, Error> {
    let mut commitments = commitments.to_vec();
    // Unstable, as the stable sort divides; equal identifiers are refused.
    commitments.sort_unstable_by_key(Commitments::identifier);
    if commitments
        .iter()
        .zip(commitments.iter().skip(1))
        .any(|(a, b)| a.identifier() == b.identifier())
    {
        return Err(KeyFormatError::DuplicateIdentifier.into());
    }
    Ok(commitments)
}

```
-/

namespace rind.frostSort

/-- The integer the bytes `bs` encode, little-endian. -/
def littleEndian (bs : List Nat) : Nat := bs.foldr (fun b acc => b + 256 * acc) 0

/-- `sorted`'s model: a panic when two or more commitments include one
without an identifier, `none` when two share an identifier, and otherwise
the commitments in their identifiers' order. -/
def sorted {T : Type _} (valid : T → Bool) (key : T → Nat) (l : List T) :
    Result (Option (List T)) :=
  if 2 ≤ l.length ∧ ¬ l.all valid then fail .panic
  else if (l.map key).Nodup then ok (some (l.mergeSort fun a b => decide (key a ≤ key b)))
  else ok none

end rind.frostSort
