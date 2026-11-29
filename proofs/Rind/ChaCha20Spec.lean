module

@[expose] public section

/-!
# ChaCha20's quarter round

RFC 8439's quarter round and double round (`inner_block`), the part of
`Rind.Spec`'s ChaCha20 that does not need the rest of that module. `Spec`
re-exports these definitions under `rind.spec.chacha20`.
-/

namespace rind.spec.chacha20

/-- A 32-bit word of ChaCha20's state. -/
abbrev Word := BitVec 32

/-- RFC 8439 section 2.1's quarter round on four words. -/
def qr (a b c d : Word) : Word × Word × Word × Word :=
  let a := a + b
  let d := (d ^^^ a).rotateLeft 16
  let c := c + d
  let b := (b ^^^ c).rotateLeft 12
  let a := a + b
  let d := (d ^^^ a).rotateLeft 8
  let c := c + d
  let b := (b ^^^ c).rotateLeft 7
  (a, b, c, d)

/-- RFC 8439 section 2.2's quarter round on state words `x`, `y`, `z`, and `w`. -/
def quarterRound (s : List Word) (x y z w : Nat) : List Word :=
  let (a, b, c, d) := qr s[x]! s[y]! s[z]! s[w]!
  (((s.set x a).set y b).set z c).set w d

/-- RFC 8439 section 2.3.1's `inner_block`: the column rounds, then the
diagonal rounds. -/
def innerBlock (s : List Word) : List Word :=
  let s := quarterRound s 0 4 8 12
  let s := quarterRound s 1 5 9 13
  let s := quarterRound s 2 6 10 14
  let s := quarterRound s 3 7 11 15
  let s := quarterRound s 0 5 10 15
  let s := quarterRound s 1 6 11 12
  let s := quarterRound s 2 7 8 13
  quarterRound s 3 4 9 14

end rind.spec.chacha20
