import ErdosSwarm

/-!
# Grid row checks for the 47/50 bound in Erdős #530

The finite pulse check covers both ends of each pulse on the shortest grid.
-/

open ErdosSwarm.Erdos530Gap94

example {n i D : ℕ} {c : Nodes n → ℕ} (hn : 320 ≤ n) (hD : 0 < D)
    (hr : IntegerRow n i D c) : RowOK n i (fun j => (c j : ℝ) / D) :=
  row_of_integer hn hD hr

example (hr : AllRows) : RoundedLower := rounded_lower hr

example : ([-3, -2, 81, 82, 236, 237, 320, 321] : List ℤ).map (envelope 320) =
    [0, 82 ^ 2, 1, 0, 0, 1, 82 ^ 2, 0] := by decide

#print axioms row_of_integer
#print axioms rounded_lower
