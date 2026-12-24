module
public import Rind.SpecTest.Core
public import Rind.Exec.Framing

open Aeneas Aeneas.Std rind.spec

@[expose] public section
namespace rind.spec.server

def toU8 (b : List Byte) : List U8 := b.map fun x => ⟨x⟩
def ofU8 (b : List U8) : List Byte := b.map (·.bv)

/-- Only the core oracle compares panics. Every other model must return a value. -/
def modelValue {T : Type} (r : Std.Result T) : Except String T :=
  match r.match with
  | .ok v => .ok v
  | .vis (.fail e) _ => .error s!"model failure {repr e}"
  | .div => .error "model diverged"

def modelOutput {T : Type} (render : T → String) (r : Std.Result T) : Except String String :=
  return render (← modelValue r)

/-- An argument's bytes, as the models take them. -/
def slice (arg : Arg) : Except String (Slice U8) := do coreModel.asSlice (toU8 (← bytes arg))

/-- An argument of exactly `n` bytes. -/
def arrayN (n : Usize) (arg : Arg) : Except String (Std.Array U8 n) := do
  return coreModel.array n (toU8 (← bytesN n.val arg))

def hexOf (s : Slice U8) : String := hex (ofU8 s.val)

/-- An error as Rust's `Debug` nests it, so that no list of variants here can
hide a wrong one: `KeyRejected(Asn1(UnexpectedTag))` is the hex of
`KeyRejected/Asn1/UnexpectedTag`. -/
def errorWord {E : Type} [Repr E] (e : E) : String :=
  let names := ((repr e).pretty 10000).splitToList fun c => c == ' ' || c == '(' || c == ')'
  let names := (names.filter (· ≠ "")).map fun n => (n.splitToList (· == '.')).getLastD n
  hex ((String.intercalate "/" names).toUTF8.toList.map (·.toBitVec))

/-- A flag and the value: `1` and what `show` gives, or `0` and the error. -/
def outcome {T E : Type} [Repr E] (render : T → String) : core.result.Result T E → String
  | .Ok v => s!"1 {render v}"
  | .Err e => s!"0 {errorWord e}"

/-- `1`, or `0` and the error. -/
def verdict {E : Type} [Repr E] : core.result.Result Unit E → String
  | .Ok () => "1"
  | .Err e => s!"0 {errorWord e}"

end rind.spec.server
