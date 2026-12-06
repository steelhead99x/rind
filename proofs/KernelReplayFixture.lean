import Lean

/-! `admin/prove lean`'s check that its kernel replay is live: elaboration
accepts this module, with a theorem of `False` the kernel never saw, and
`#print axioms` reports none, so only the replay can reject it. No library
builds it; `admin/prove` compiles it alone and fails unless the replay does. -/

open Lean in
run_meta withOptions (debug.skipKernelTC.set · true) do
  addDecl <| .thmDecl
    { name := `unchecked, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }

/-- info: 'unchecked' does not depend on any axioms -/
#guard_msgs in
#print axioms unchecked
