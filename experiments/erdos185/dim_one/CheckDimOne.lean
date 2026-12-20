import ErdosSwarm

/-! Check the one-dimensional collinearity theorem, Moser number, and extremal level size. -/

example (s : Set (Fin 1 → ℝ)) : Collinear ℝ s :=
  ErdosSwarm.Erdos185DimOne.collinear_of_fin_one s

example : Erdos185.f3 1 = 2 := ErdosSwarm.Erdos185DimOne.f3_one

example : (ErdosSwarm.Erdos185.level 1 1).card = 2 := by decide
