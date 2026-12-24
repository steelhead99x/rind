import Rind.Aarch64.Sha1HwRoutine

/-! Check that the crypto-extension SHA-1 release symbol holds `words`, that
its only relocations are the table's ADRP and ADD with no addend, and that
their target holds `constants`. By `placed_release`, `contract` then covers the
symbol linked at address 0 with the table anywhere ADRP reaches; elsewhere, or
with the pair relaxed, `Placed` is `AddressWords`' model of the linker
resolving the same checked words. Then run it in the ArmPilot Sail projection, reading the release
table, as a differential test of the contract, independent of CPU dispatch. -/

open ArmPilot ArmPilot.Routine rind.aarch64.sha1Hw
open rind.aarch64.sha1Nohw (digest expected replay)

-- Off its page, so the ADD's low twelve bits are not zero.
private def table : VG.Addr := 0x6040

-- Non-IV chaining values and unaligned input exercise the ABI without
-- relying on the high-level digest or padding implementation.
private def sample (consts : ByteArray) (n seed : Nat) : Machine where
  x := fun i => match i with
    | 0 => 0x2000
    | 1 => 0x3001
    | 2 => .ofNat 64 n
    | 30 => 0x5000
    | _ => .ofNat 64 (i * 8192 + seed)
  sp := 0x4000
  pc := 0
  nzcv := 0
  dit := false
  vl := .b128
  z := fun i => .ofNat 2048 (seed + i)
  mem := fun p =>
    if (p - table).toNat < 64 then .ofNat 8 consts[(p - table).toNat]!.toNat
    else .ofNat 8 ((p.toNat * 0x9e3779b9 + seed) >>> 16)
  trace := [42]

def main (args : List String) : IO Unit := do
  let [path, relocFile, data] := args
    | throw <| IO.userError "expected sha1_block_data_order_hw's bytes, relocations and their targets' directory"
  let code ← IO.FS.readBinFile path
  unless code.size == words.length * 4 && released code do
    throw <| IO.userError s!"the {code.size}-byte SHA-1 symbol differs from the proven words"
  let target ← match (← IO.FS.lines relocFile).toList.map (·.splitOn " ") with
    | r@([_, _, t] :: _) =>
      -- An addend would follow the target as `+0x…` or `-0x…`.
      if r == (relocs t).map (fun l => [toString l.off, l.type, l.sym]) &&
          !t.any (fun c => c == '+' || c == '-') then pure t
      else throw <| IO.userError s!"SHA-1's relocations are not exactly the proven ones: {r}"
    | r => throw <| IO.userError s!"SHA-1's relocations are not exactly the proven ones: {r}"
  let consts ← IO.FS.readBinFile (System.FilePath.mk data / target)
  unless consts.size == 64 do
    throw <| IO.userError s!"SHA-1's table {target} holds {consts.size} bytes, not 64"
  unless decide (Fits 0 table) do
    throw <| IO.userError "the sample table is out of ADRP's range"
  let im := link code table
  for n in [1, 2, 3] do
    -- Both runs must follow the same public trace despite differing state and input.
    let a := sample consts n 0
    unless (elements table 4 16).map (fun q => readLE a.mem q 4) == rind.aarch64.sha1Hw.constants do
      throw <| IO.userError s!"SHA-1's table {target} differs from FIPS 180-4's constants"
    for seed in [0, 0xa5a5a5a5] do
      let s := sample consts n seed
      let some b := replay im s (fetches a)
        | throw <| IO.userError s!"SHA-1 Sail execution or fetch trace failed at block count {n}"
      unless digest b (s.x 0) == expected s do
        throw <| IO.userError s!"SHA-1 state mismatch at block count {n}, seed {seed}"
      unless b.pc == s.x 30 && b.sp == s.sp && b.dit == s.dit && b.vl == s.vl &&
          (List.range 13).all (fun i => b.x (18 + i) == s.x (18 + i)) &&
          (List.range 32).all (fun i => (decide (i < 8) || (16 ≤ i && i < 23)) || b.z i == s.z i) do
        throw <| IO.userError "SHA-1 did not preserve the ABI"
      unless b.trace == a.trace ++ addresses a table do
        throw <| IO.userError s!"SHA-1 data trace mismatch: {b.trace}"
      -- The trace records starts, not widths. Inspect a full Q register at
      -- each start to catch a widened store as well as input writes.
      for p in addresses a table do
        for q in elements p 1 16 do
          unless writable s q || b.mem q == s.mem q do
            throw <| IO.userError s!"SHA-1 wrote outside its frame at {q}"
