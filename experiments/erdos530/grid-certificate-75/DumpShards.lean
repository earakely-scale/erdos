import ErdosSwarm.Erdos530Gap75.GridData75.Rows

/-! Input for `gen_shards.py --check-lean`. Print each stored rectangle with its
allocation interval, level and 65 mass bins, in spatial order. -/

open ErdosSwarm.Erdos530Gap75.GridData75

def main : IO Unit := do
  let out ← IO.getStdout
  for row in rows do
    for part in row.parts do
      let ws := (partWitnesses part).map fun (packed, level) =>
        let bins := (List.range 65).map fun j => toString ((packed >>> (16 * j)) % 65536)
        String.intercalate " " (toString level :: bins)
      for (a, b, c, d, w) in partBlocks part do
        let some witness := ws[w]? | throw <| IO.userError s!"missing witness {w}"
        out.putStrLn s!"{row.entry.lo} {row.entry.hi} {a} {b} {c} {d} {witness}"
