import ErdosSwarm

/-! Root-import checks for Erdős #669 at `k = 3`: the comparison with the #588 maximum, the finite
squeeze, both Burr–Grünbaum–Sloane exports and both limits `1/6`. -/

open Filter Asymptotics
open scoped Topology

namespace CheckErdos669BurrGrunbaumSloane

/-- The comparison `f_k⁵⁸⁸(n) ≤ f_k(n)` for all `k` and `n`. -/
example (k n : ℕ) :
    _root_.Erdos588.numLinesWithPointsMax k n ≤ _root_.Erdos669.maxLinesExactly k n :=
  ErdosSwarm.Erdos669.numLinesWithPointsMax_le_maxLinesExactly k n

/-- The finite squeeze `n² - 3n ≤ 6 f₃(n) ≤ 6 F₃(n) ≤ n(n - 1)`, in `ℕ`. -/
example (n : ℕ) :
    n ^ 2 - 3 * n ≤ 6 * _root_.Erdos669.maxLinesExactly 3 n ∧
      _root_.Erdos669.maxLinesExactly 3 n ≤ _root_.Erdos669.maxLinesAtLeast 3 n ∧
      6 * _root_.Erdos669.maxLinesAtLeast 3 n ≤ n * (n - 1) :=
  ⟨ErdosSwarm.Erdos669.sq_sub_le_six_mul_maxLinesExactly_three n,
    _root_.Erdos669.erdos_669.variants.exactly_le_atLeast 3 n,
    ErdosSwarm.Erdos669.six_mul_maxLinesAtLeast_three_le n⟩

/-- A concrete instance: `f₃(9)` and `F₃(9)` lie in `[9, 12]`. -/
example : 9 ≤ _root_.Erdos669.maxLinesExactly 3 9 ∧ _root_.Erdos669.maxLinesAtLeast 3 9 ≤ 12 := by
  have h1 := ErdosSwarm.Erdos669.sq_sub_le_six_mul_maxLinesExactly_three 9
  have h2 := _root_.Erdos669.erdos_669.variants.exactly_le_atLeast 3 9
  have h3 := ErdosSwarm.Erdos669.six_mul_maxLinesAtLeast_three_le 9
  constructor <;> omega

/-- The exported `f₃` estimate, through `type_of%`. -/
example : type_of% @_root_.Erdos669.erdos_669.variants.burr_grunbaum_sloane_exactly :=
  ErdosSwarm.Results.erdos_669_variants_burr_grunbaum_sloane_exactly

/-- The exported `f₃` estimate, written out as in the pinned statement. -/
example :
    (fun n : ℕ => (_root_.Erdos669.maxLinesExactly 3 n : ℝ) - (n : ℝ) ^ 2 / 6) =O[atTop]
      (fun n : ℕ => (n : ℝ)) :=
  ErdosSwarm.Results.erdos_669_variants_burr_grunbaum_sloane_exactly

/-- The exported `F₃` estimate, through `type_of%`. -/
example : type_of% @_root_.Erdos669.erdos_669.variants.burr_grunbaum_sloane_atLeast :=
  ErdosSwarm.Results.erdos_669_variants_burr_grunbaum_sloane_atLeast

/-- The exported `F₃` estimate, written out as in the pinned statement. -/
example :
    (fun n : ℕ => (_root_.Erdos669.maxLinesAtLeast 3 n : ℝ) - (n : ℝ) ^ 2 / 6) =O[atTop]
      (fun n : ℕ => (n : ℝ)) :=
  ErdosSwarm.Results.erdos_669_variants_burr_grunbaum_sloane_atLeast

/-- `f₃(n)/n² → 1/6`. -/
example :
    Tendsto (fun n : ℕ => (_root_.Erdos669.maxLinesExactly 3 n : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / 6)) :=
  ErdosSwarm.Erdos669.tendsto_maxLinesExactly_three

/-- `F₃(n)/n² → 1/6`. -/
example :
    Tendsto (fun n : ℕ => (_root_.Erdos669.maxLinesAtLeast 3 n : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / 6)) :=
  ErdosSwarm.Erdos669.tendsto_maxLinesAtLeast_three

/-- The `k = 3` limit is consistent with the general bound `limit_le`: `1/6 ≤ 1/(3·2)`. -/
example : (1 / 6 : ℝ) ≤ 1 / ((3 : ℝ) * ((3 : ℝ) - 1)) :=
  ErdosSwarm.Results.erdos_669_variants_limit_le 3 (by norm_num) _
    ErdosSwarm.Erdos669.tendsto_maxLinesAtLeast_three

end CheckErdos669BurrGrunbaumSloane

#print axioms ErdosSwarm.Erdos669.numLinesWithPointsMax_le_maxLinesExactly
#print axioms ErdosSwarm.Erdos669.tendsto_maxLinesExactly_three
#print axioms ErdosSwarm.Erdos669.tendsto_maxLinesAtLeast_three
#print axioms ErdosSwarm.Results.erdos_669_variants_burr_grunbaum_sloane_exactly
#print axioms ErdosSwarm.Results.erdos_669_variants_burr_grunbaum_sloane_atLeast
