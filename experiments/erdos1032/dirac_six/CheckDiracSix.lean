import ErdosSwarm

/-!
# Checks for Erdős Problem 1032, `variants.dirac_six`

The FC statement `erdos_1032.variants.dirac_six` is restated token for token and proved from the
Results export. Dirac's graph on two copies of `C_5` (`10` vertices) is checked to be `6`-critical
in the FC #1032 sense, with every vertex of degree `7 > 10 / 2`. The axioms of the export are
pinned.
-/

open Filter

namespace Erdos1032

open scoped Classical in
theorem erdos_1032.variants.dirac_six' :
    ∃ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), IsKCritical G 6 ∧ (n : ℝ) / 2 < (G.minDegree : ℝ) :=
  ErdosSwarm.Results.erdos_1032_variants_dirac_six

end Erdos1032

open SimpleGraph ErdosSwarm.Erdos917Dirac ErdosSwarm.Erdos1032Dirac

/-- Two copies of `C_5` joined completely: `6`-critical in the FC #1032 sense. -/
example : Erdos1032.IsKCritical (dirac 5) 6 := (isKCritical_iff _ _).2 (dirac_isKCritical 1)

open scoped Classical in
/-- Every vertex of the `10`-vertex graph has degree `7`. -/
example (x : Fin 5 ⊕ Fin 5) : (dirac 5).degree x = 7 :=
  dirac_degree 1 x

/-- info: 'ErdosSwarm.Results.erdos_1032_variants_dirac_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1032_variants_dirac_six
