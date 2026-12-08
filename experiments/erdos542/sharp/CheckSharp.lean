import ErdosSwarm

/-! Check both forms of the sharpness statement and the axioms used by its proofs. -/

open Erdos542

example : type_of% @_root_.Erdos542.erdos_542.variants.sharp :=
  ErdosSwarm.Results.erdos_542_variants_sharp

example : IsLcmFree 5 {2, 3, 5} ∧ ∑ a ∈ ({2, 3, 5} : Finset ℕ), (1 : ℝ) / a = 31 / 30 :=
  ErdosSwarm.Erdos542.sharp

#print axioms ErdosSwarm.Erdos542.sharp
#print axioms ErdosSwarm.Results.erdos_542_variants_sharp
