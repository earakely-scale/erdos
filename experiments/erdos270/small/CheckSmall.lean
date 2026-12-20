import ErdosSwarm

/-! Check the two constant values of the Erdős #270 series through the root import. -/

example (f : ℕ → ℕ) : 0 ≤ Erdos270.series f :=
  ErdosSwarm.Erdos270Small.series_nonneg f

example : Erdos270.series (fun _ => 0) = 0 :=
  ErdosSwarm.Erdos270Small.series_zero

example : Erdos270.series (fun _ => 1) = 0 :=
  ErdosSwarm.Erdos270Small.series_one

example : Erdos270.series (fun _ => 2) = 1 / 2 :=
  ErdosSwarm.Erdos270Small.series_two

example : Erdos270.series (fun _ => 3) = 1 / 12 :=
  ErdosSwarm.Erdos270Small.series_three
