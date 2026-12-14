import ErdosSwarm

/-! The clique and chromatic lower bound for the Johnson graphs in Erdős Problem 835. -/

open SimpleGraph
open ErdosSwarm.Erdos835Clique

example (n k : ℕ) (hk : 0 < k) (hkn : k < n) : ¬ J(n, k).CliqueFree (k + 1) :=
  not_cliqueFree n k hk hkn

example (k : ℕ) (hk : 0 < k) : (k : ℕ∞) + 1 ≤ J(2 * k, k).chromaticNumber :=
  succ_le_chromaticNumber k hk

example : 4 ≤ J(6, 3).chromaticNumber := succ_le_chromaticNumber 3 (by decide)

example : 5 ≤ J(8, 4).chromaticNumber := succ_le_chromaticNumber 4 (by decide)

example : ¬ J(8, 4).CliqueFree 5 := not_cliqueFree 8 4 (by decide) (by decide)

/-- info: 'ErdosSwarm.Erdos835Clique.not_cliqueFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos835Clique.not_cliqueFree

/-- info: 'ErdosSwarm.Erdos835Clique.succ_le_chromaticNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos835Clique.succ_le_chromaticNumber
