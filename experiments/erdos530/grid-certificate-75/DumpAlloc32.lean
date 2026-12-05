import ErdosSwarm.Erdos530Gap75.Alloc32

/-! Input for `check_alloc32.py`. Print the signed band of every grid displacement, then
the actual Lean numerators at every overlap and node for each of the twelve bands. -/

open ErdosSwarm.Erdos530Gap75

def main : IO Unit := do
  let out ← IO.getStdout
  let bands := (List.range 1025).map fun k => toString (alloc32Band ((k : ℤ) - 512))
  out.putStrLn (String.intercalate " " bands)
  let representatives : List ℤ := [0, 1, -12, 12, -24, 24, -40, 40, -56, 56, -80, 80]
  for l in [:513] do
    for d in representatives do
      let values := (List.range (l + 1)).map fun i => toString (alloc32Num l i d)
      out.putStrLn (String.intercalate " " (toString l :: toString d :: values))
