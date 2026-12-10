import ErdosSwarm

/-!
# Checks for Dirac's 6-critical graphs in Erdős Problem 917

The FC statement `erdos_917.variants.dirac` is restated token for token from the Results export.
Dirac's graph on two copies of `C_3` (that is, `K₆`) and on two copies of `C_5` is checked to be
`6`-critical with `15` and `35` edges, and `n = 1` gives `15 ≤ f₆(6)`.
-/

namespace Erdos917

theorem erdos_917.variants.dirac' (n : ℕ) (hn : 1 ≤ n) :
    4 * n ^ 2 + 8 * n + 3 ≤ f 6 (4 * n + 2) :=
  ErdosSwarm.Results.erdos_917_variants_dirac n hn

end Erdos917

open SimpleGraph ErdosSwarm.Erdos917Dirac

/-- Two copies of `C_3` joined completely: `K₆`, which is `6`-critical with `15` edges. -/
example : Erdos917.IsKCritical (dirac 3) 6 := dirac_isKCritical 0

example : (dirac 3).edgeSet.ncard = 15 := dirac_card_edges 0

/-- Two copies of `C_5`: `6`-critical with `35 = 4 · 2² + 8 · 2 + 3` edges on `10` vertices. -/
example : Erdos917.IsKCritical (dirac 5) 6 := dirac_isKCritical 1

example : (dirac 5).edgeSet.ncard = 35 := dirac_card_edges 1

/-- Dirac's graph is not `5`-colourable, for every odd cycle length `2k + 3`. -/
example (k : ℕ) : ¬ (dirac (2 * k + 3)).Colorable 5 := dirac_not_five k

/-- `n = 1` and `n = 2`: `f₆(6) ≥ 15` and `f₆(10) ≥ 35`. -/
example : 15 ≤ Erdos917.f 6 6 := Erdos917.erdos_917.variants.dirac' 1 le_rfl

example : 35 ≤ Erdos917.f 6 10 := Erdos917.erdos_917.variants.dirac' 2 (by norm_num)

/-- info: 'ErdosSwarm.Results.erdos_917_variants_dirac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_917_variants_dirac

/-- info: 'ErdosSwarm.Erdos917Dirac.dirac_isKCritical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dirac_isKCritical
