import Rind.Armv7.Generated.Aes
import Rind.Armv7.Generated.ChaCha20
open Lean Meta Aeneas Aeneas.Std
open rind.armv7.aes (low.arm.ghash_armv4.NeonTable.mk low.arm.ghashv8_armx.GhashTable.mk)

/-! `admin/prove lean` checks this file: the axioms generated from HOL Light's
ChaCha20 and GHASH theorems hold of the calls in `axiom_vectors.txt`, which the
tests beside the Rust wrappers run the assembly on. It evaluates each axiom's
own statement, taken from the environment: at a call's inputs every premise
must be true, and so must the postcondition at the call's result, but not at
that result with a bit flipped. An axiom that reads an input at the wrong
offset or in the wrong order fails here. -/

namespace rind.armv7.axiomVectors

private def digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

/-- The little-endian numbers of `k` bytes each that `s` holds in hex. -/
def nums (k : Nat) (s : String) : List Nat :=
  let ds := s.toList.toArray.map digit
  (List.range (ds.size / (2 * k))).map fun i =>
    (List.range k).foldr (fun j n => 256 * n + 16 * ds[2 * (k * i + j)]! + ds[2 * (k * i + j) + 1]!) 0

def array {α : Type} [Inhabited α] (n : Usize) (l : List α) : Std.Array α n :=
  if h : l.length = n.val then .from l h else panic! "wrong length"

instance {α : Type} [Inhabited α] {n : Usize} : Inhabited (Std.Array α n) := ⟨Std.Array.repeat n default⟩
instance : Inhabited U8 := ⟨0#u8⟩
instance : Inhabited U32 := ⟨0#u32⟩
instance : Inhabited U64 := ⟨0#u64⟩

def u8s (s : String) : List U8 := (nums 1 s).map fun n => ⟨BitVec.ofNat _ n⟩
def bytes16 (s : String) : Std.Array U8 16#usize := array _ (u8s s)
def words32 (s : String) : Std.Array U32 16#usize := array _ ((nums 4 s).map fun n => ⟨BitVec.ofNat _ n⟩)
def pair (s : String) : Std.Array U64 2#usize := array _ ((nums 8 s).map fun n => ⟨BitVec.ofNat _ n⟩)

/-- `s` cut into pieces of `k` characters. -/
def pieces (k : Nat) (s : String) : List String :=
  (List.range (s.length / k)).map fun i => String.ofList ((s.toList.drop (k * i)).take k)

def rows (s : String) : Std.Array (Std.Array U64 2#usize) 16#usize := array _ ((pieces 32 s).map pair)

instance {α : Type} : Inhabited (Slice α) := ⟨.from [] (by simp)⟩

def slice {α : Type} (l : List α) : Slice α :=
  if h : l.length ≤ Usize.max then .from l h else panic! "too long"

def byteSlice (s : String) : Slice U8 := slice (u8s s)
def blockSlice (s : String) : Slice (Std.Array U8 16#usize) := slice ((pieces 32 s).map bytes16)

/-- The key whose two words, high half first, `s` holds. -/
def key (s : String) : BitVec 128 := ((pair s).val[0]!).bv ++ ((pair s).val[1]!).bv

/-- The blocks' values, which the axiom takes equal to its loads of them. -/
def loads (s : String) : List (BitVec 128) := (blockSlice s).val.map fun b => rind.simd.loadBytes b.val

/-- `s` with its lowest-addressed bit flipped, which every field's axiom reads. -/
def flipped (s : String) : String :=
  let d := digit (s.toList[1]!) ^^^ 1
  String.ofList (s.toList.set 1 (Nat.digitChar d))

/-- Evaluates the closed decidable proposition `p`. -/
unsafe def holds (p : Expr) : MetaM Bool := do
  -- Leaves no token: projections of a table built with one reduce past it.
  let (p, _) ← dsimp p (← Simp.mkContext)
  if p.isTrue then return true
  if p.hasFVar then throwError "not closed: {p}"
  evalExpr Bool (mkConst ``Bool) (← mkDecide p)

/-- Checks the axiom `ax` at `args`, its explicit arguments but for CPU
tokens, and the result `ret`, given its correct and its flipped field. A token
reaches them as a variable, since only the CPU check makes one. -/
unsafe def check (ax : Name) (args : Array String) : MetaM Unit := do
  unless (← getEnv).find? ax matches some (.axiomInfo _) do throwError "{ax} is not an axiom"
  let hex (f : Name) (s : String) := mkApp (mkConst f) (toExpr s)
  let field (i : Nat) := args[i]!
  let table (ctor row : Name) (s : String) (token : Expr) := mkApp2 (mkConst ctor) (hex row s) token
  let neon := table ``low.arm.ghash_armv4.NeonTable.mk ``pair
  let v8 := table ``low.arm.ghashv8_armx.GhashTable.mk ``rows
  let (values, result) : (Expr → List Expr) × (String → Expr → Expr) ← match ax, args.size with
    | ``chacha_nohw_spec_generated, 3 | ``chacha_neon_spec_generated, 3 =>
      pure (fun _ => [hex ``words32 (field 0), hex ``byteSlice (field 1)], fun s _ => hex ``byteSlice s)
    -- The table `init` overwrites starts as something else.
    | ``gcm_init_neon_spec_generated, 2 =>
      pure (fun t => [neon (flipped (field 1)) t, hex ``pair (field 0)], neon)
    | ``gcm_init_v8_spec_generated, 2 =>
      pure (fun t => [v8 (flipped (field 1)) t, hex ``pair (field 0)], v8)
    | ``gcm_ghash_neon_spec_generated, 5 | ``gcm_ghash_v8_spec_generated, 5 =>
      let table := if ax == ``gcm_ghash_v8_spec_generated then v8 else neon
      pure (fun t => [hex ``bytes16 (field 2), table (field 1) t, hex ``blockSlice (field 3),
        hex ``key (field 0), hex ``loads (field 3)], fun s _ => hex ``bytes16 s)
    | _, n => throwError "{ax} takes {n} fields"
  let rec go (type : Expr) (values : List Expr) (token : Expr) : MetaM Unit := do
    match type with
    | .forallE _ dom body _ =>
      if ← isProp dom then
        unless ← holds dom do throwError "{ax}: false premise {dom}"
        go (body.lowerLooseBVars 1 1) values token
      else if dom.isConstOf ``low.arm.cpu.HaveNeon || dom.isConstOf ``low.arm.cpu.HaveCryptoExt then
        go (body.instantiate1 token) values token
      else match values with
        | v :: values =>
          unless ← isDefEq dom (← inferType v) do throwError "{ax}: {v} is no {dom}"
          go (body.instantiate1 v) values token
        | [] => throwError "{ax} takes another argument: {dom}"
    | _ =>
      unless values.isEmpty do throwError "{ax} takes fewer arguments"
      let some post := type.getAppArgs.back? | throwError "{ax} concludes {type}"
      unless type.getAppFn.isConstOf ``Aeneas.Std.WP.spec do throwError "{ax} concludes {type}"
      let ret := args.back!
      unless ← holds (post.beta #[result ret token]) do throwError "{ax}: false at {args}"
      if ← holds (post.beta #[result (flipped ret) token]) then throwError "{ax}: true at a wrong result"
  let v8 := ax == ``gcm_init_v8_spec_generated || ax == ``gcm_ghash_v8_spec_generated
  let token := mkConst (if v8 then ``low.arm.cpu.HaveCryptoExt else ``low.arm.cpu.HaveNeon)
  withLocalDeclD `token token fun t => do go (← getConstInfo ax).type (values t) t

def vectors : String := include_str "../rind/src/low/arm/axiom_vectors.txt"

run_meta do
  let mut checked : NameMap Nat := {}
  for line in vectors.splitOn "\n" do
    if line.isEmpty || line.startsWith "#" then continue
    let axiom_ :: fields := line.splitOn " " | throwError "an empty line"
    let ax := `rind.armv7 ++ axiom_.toName
    unsafe check ax fields.toArray
    checked := checked.insert ax ((checked.find? ax).getD 0 + 1)
  -- No axiom goes without a call.
  for ax in [``chacha_nohw_spec_generated, ``chacha_neon_spec_generated, ``gcm_init_neon_spec_generated,
      ``gcm_ghash_neon_spec_generated, ``gcm_init_v8_spec_generated, ``gcm_ghash_v8_spec_generated] do
    unless checked.contains ax do throwError "no call of {ax}"
  logInfo m!"{checked.toList}"

end rind.armv7.axiomVectors
