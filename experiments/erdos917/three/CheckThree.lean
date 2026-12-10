import ErdosSwarm

/-!
# Checks for joins of odd cycles in Erdős Problem 917

The FC statement `erdos_917.variants.erdos_three_dvd` is restated token for token from the
Results export. The join of two triangles is checked to be `6`-critical in the `Crit` sense
(not `5`-colourable, `5`-colourable after any deletion) and in the FC `IsKCritical` sense, with
`15` edges. The export gives the instances
`3 ≤ f₃(3)` (the triangle), `15 ≤ f₆(6)` (`K₆`), `35 ≤ f₆(10)` (two `C₅`, Dirac's value) and
`36 ≤ f₉(9)` (`K₉`).
-/

namespace Erdos917

theorem erdos_917.variants.erdos_three_dvd' (k : ℕ) (hk : 3 ≤ k) (h3 : 3 ∣ k) (m : ℕ)
    (hm : Odd m) (hm3 : 3 ≤ m) :
    conjecturedValue k (m * (k / 3)) + ((m * (k / 3) : ℕ) : ℝ) ≤ (f k (m * (k / 3)) : ℝ) :=
  ErdosSwarm.Results.erdos_917_variants_erdos_three_dvd k hk h3 m hm hm3

end Erdos917

open SimpleGraph ErdosSwarm.Erdos917Three

/-- The triangle `C₃` is `3`-critical in the `Crit` sense with `a = 2`. -/
example : Crit (cycleGraph 3) 2 := crit_cycle 0

/-- The join of two triangles (`K₆`) is not `5`-colourable but `5`-colourable after any vertex or
edge deletion, and it has `15` edges. -/
example : Crit (join (cycleGraph 3) (cycleGraph 3)) 5 := crit_join (crit_cycle 0) (crit_cycle 0)

/-- Hence the join of two triangles is `6`-critical in the FC sense. -/
example : Erdos917.IsKCritical (join (cycleGraph 3) (cycleGraph 3)) 6 := by
  have h : Crit (join (cycleGraph 3) (cycleGraph 3)) 5 := crit_join (crit_cycle 0) (crit_cycle 0)
  exact ErdosSwarm.Erdos917Dirac.isKCritical_of _ 5 h.1 h.2.1 h.2.2

example : (join (cycleGraph 3) (cycleGraph 3)).edgeSet.ncard = 15 := by
  rw [ncard_edgeSet_join, ncard_edgeSet_cycle 0]
  simp

/-- `k = 3`, `m = 3`: the conjectured value is `0`, so this is `3 ≤ f₃(3)`. -/
example : 3 ≤ Erdos917.f 3 3 := by
  have h := Erdos917.erdos_917.variants.erdos_three_dvd' 3 le_rfl (by norm_num) 3 (by decide) le_rfl
  norm_num [Erdos917.conjecturedValue] at h
  exact_mod_cast h

/-- `k = 6`, `m = 3`: `½ · ½ · 6² + 6 = 15 ≤ f₆(6)`. -/
example : 15 ≤ Erdos917.f 6 6 := by
  have h := Erdos917.erdos_917.variants.erdos_three_dvd' 6 (by norm_num) (by norm_num) 3 (by decide)
    le_rfl
  norm_num [Erdos917.conjecturedValue] at h
  exact_mod_cast h

/-- `k = 6`, `m = 5`: `½ · ½ · 10² + 10 = 35 ≤ f₆(10)`, Dirac's value for two copies of `C₅`. -/
example : 35 ≤ Erdos917.f 6 10 := by
  have h := Erdos917.erdos_917.variants.erdos_three_dvd' 6 (by norm_num) (by norm_num) 5 (by decide)
    (by norm_num)
  norm_num [Erdos917.conjecturedValue] at h
  exact_mod_cast h

/-- `k = 9`, `m = 3`: `½ · ⅔ · 9² + 9 = 36 ≤ f₉(9)`, the edges of `K₉`. -/
example : 36 ≤ Erdos917.f 9 9 := by
  have h := Erdos917.erdos_917.variants.erdos_three_dvd' 9 (by norm_num) (by norm_num) 3 (by decide)
    le_rfl
  norm_num [Erdos917.conjecturedValue] at h
  exact_mod_cast h

/-- info: 'ErdosSwarm.Results.erdos_917_variants_erdos_three_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_917_variants_erdos_three_dvd

/-- info: 'ErdosSwarm.Erdos917Three.crit_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms crit_join
