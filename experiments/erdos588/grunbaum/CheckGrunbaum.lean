import ErdosSwarm

/-!
Checks for `ErdosSwarm/Erdos588Grunbaum.lean` and the Results exports
`erdos_588_variants_grunbaum` / `erdos_588_variants_grunbaum_order`: the FC Solymosi–Stojaković
statement implies the FC statements `erdos_588.variants.grunbaum` and
`erdos_588.variants.grunbaum_order`, and with the proved estimate both hold outright. Each is
restated through `type_of% @_root_.…`, token for token from the pinned FC file, and at `k = 4`
with the exponent written as `3 / 2`.

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos588/grunbaum/CheckGrunbaum.lean`
-/

open Filter Asymptotics

/-- The implications, with the FC statements taken by `type_of%`. -/
example (h : type_of% @_root_.Erdos588.erdos_588.variants.solymosi_stojakovic) :
    type_of% @_root_.Erdos588.erdos_588.variants.grunbaum :=
  ErdosSwarm.Erdos588.grunbaum_of_solymosi_stojakovic h

example (h : type_of% @_root_.Erdos588.erdos_588.variants.solymosi_stojakovic) :
    type_of% @_root_.Erdos588.erdos_588.variants.grunbaum_order :=
  ErdosSwarm.Erdos588.grunbaum_order_of_solymosi_stojakovic h

/-- The Results exports, with the FC statements taken by `type_of% @_root_.…`. -/
example : type_of% @_root_.Erdos588.erdos_588.variants.grunbaum :=
  ErdosSwarm.Results.erdos_588_variants_grunbaum

example : type_of% @_root_.Erdos588.erdos_588.variants.grunbaum_order :=
  ErdosSwarm.Results.erdos_588_variants_grunbaum_order

namespace Erdos588

open EuclideanGeometry Filter Asymptotics

/-- Token for token from FormalConjectures/ErdosProblems/588.lean (`solymosi_stojakovic` as the
hypothesis, `grunbaum` as the conclusion). -/
example (h : ∀ k : ℕ, 4 ≤ k → ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (2 - C / Real.sqrt (Real.log (n : ℝ))) ≤
        (numLinesWithPointsMax k n : ℝ)) :
    ∀ k : ℕ, 4 ≤ k → ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2)) ≤ (numLinesWithPointsMax k n : ℝ) :=
  ErdosSwarm.Erdos588.grunbaum_of_solymosi_stojakovic h

/-- Token for token from FormalConjectures/ErdosProblems/588.lean (`solymosi_stojakovic` as the
hypothesis, `grunbaum_order` as the conclusion). -/
example (h : ∀ k : ℕ, 4 ≤ k → ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (2 - C / Real.sqrt (Real.log (n : ℝ))) ≤
        (numLinesWithPointsMax k n : ℝ)) :
    ∀ k : ℕ, 4 ≤ k →
      ¬ (fun n : ℕ ↦ (numLinesWithPointsMax k n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2))) :=
  ErdosSwarm.Erdos588.grunbaum_order_of_solymosi_stojakovic h

/-- At `k = 4` the Grünbaum exponent is `3 / 2`: `f_4(n) ≫ n ^ (3 / 2)`. -/
example (h : type_of% @_root_.Erdos588.erdos_588.variants.solymosi_stojakovic) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (numLinesWithPointsMax 4 n : ℝ) := by
  have he : (1 : ℝ) + 1 / (((4 : ℕ) : ℝ) - 2) = 3 / 2 := by norm_num
  simpa only [he] using ErdosSwarm.Erdos588.grunbaum_of_solymosi_stojakovic h 4 le_rfl

/-- At `k = 4`, `f_4(n)` is not `O(n ^ (3 / 2))`. -/
example (h : type_of% @_root_.Erdos588.erdos_588.variants.solymosi_stojakovic) :
    ¬ (fun n : ℕ ↦ (numLinesWithPointsMax 4 n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have he : (1 : ℝ) + 1 / (((4 : ℕ) : ℝ) - 2) = 3 / 2 := by norm_num
  simpa only [he] using ErdosSwarm.Erdos588.grunbaum_order_of_solymosi_stojakovic h 4 le_rfl

/-- Token for token from FormalConjectures/ErdosProblems/588.lean (`grunbaum`), unconditional. -/
example : ∀ k : ℕ, 4 ≤ k → ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2)) ≤ (numLinesWithPointsMax k n : ℝ) :=
  ErdosSwarm.Results.erdos_588_variants_grunbaum

/-- Token for token from FormalConjectures/ErdosProblems/588.lean (`grunbaum_order`),
unconditional. -/
example : ∀ k : ℕ, 4 ≤ k →
      ¬ (fun n : ℕ ↦ (numLinesWithPointsMax k n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (1 + 1 / ((k : ℝ) - 2))) :=
  ErdosSwarm.Results.erdos_588_variants_grunbaum_order

/-- Unconditionally at `k = 4`: `f_4(n) ≫ n ^ (3 / 2)`. -/
example : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (numLinesWithPointsMax 4 n : ℝ) := by
  have he : (1 : ℝ) + 1 / (((4 : ℕ) : ℝ) - 2) = 3 / 2 := by norm_num
  simpa only [he] using ErdosSwarm.Results.erdos_588_variants_grunbaum 4 le_rfl

/-- Unconditionally at `k = 4`: `f_4(n)` is not `O(n ^ (3 / 2))`. -/
example : ¬ (fun n : ℕ ↦ (numLinesWithPointsMax 4 n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have he : (1 : ℝ) + 1 / (((4 : ℕ) : ℝ) - 2) = 3 / 2 := by norm_num
  simpa only [he] using ErdosSwarm.Results.erdos_588_variants_grunbaum_order 4 le_rfl

end Erdos588

#print axioms ErdosSwarm.Erdos588.grunbaum_of_solymosi_stojakovic
#print axioms ErdosSwarm.Erdos588.grunbaum_order_of_solymosi_stojakovic
#print axioms ErdosSwarm.Results.erdos_588_variants_grunbaum
#print axioms ErdosSwarm.Results.erdos_588_variants_grunbaum_order
