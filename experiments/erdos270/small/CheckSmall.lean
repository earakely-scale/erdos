import ErdosSwarm

/-! Check the two constant values of the Erdős #270 series through the root import. -/

example : Erdos270.series (fun _ => 0) = 0 :=
  ErdosSwarm.Erdos270Small.series_zero

example : Erdos270.series (fun _ => 2) = 1 / 2 :=
  ErdosSwarm.Erdos270Small.series_two
