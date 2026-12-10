import ErdosSwarm

/-!
# Checks for the first-leaf brief C1 of the 93/100 plan (Erdős #530)

`first_leaf_size` is restated token for token from `Plan.lean` and closed by the library
theorem in `FirstLeafSize.lean`. The examples also restate the subset census and the
vanishing seed excess, check that the excess counts a repeated difference, and recompute
the numerical facts the proof uses at `L₁ = 27·2^43`, `m ≥ 2^166`, `ξ = 1/128`.
-/

open ErdosSwarm ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples)

example (_hp : IncidencePacking) (_hg : GroupWindow)
    (_hx : type_of% @group_exclusion) (_he : type_of% @first_error) : FirstLeafSize :=
  first_leaf_size _hp _hg _hx _he

/-- `outer_cover`'s use in `Plan.lean`, with the proved rows C0 and G2′. -/
example (incidence_packing : IncidencePacking) (group_window : GroupWindow) : FirstLeafSize :=
  first_leaf_size incidence_packing group_window group_exclusion first_error

open scoped Classical in
/-- The census on any subset of the terminal live set. -/
example (C I : Finset ℕ) {U : Finset ℕ} (hU : U ⊆ (follow C firstLevel I).1.live) :
    (∀ v ∈ U, (U.filter ((follow C firstLevel I).1.leaf.graph.Adj v)).card ≤ firstLevel) ∧
      4 * (edgeFreeQuadruples (follow C firstLevel I).1.leaf.graph U).card ≤
        U.card * (firstLevel ^ 3 + 8 * firstLevel ^ 2) :=
  subset_census C I firstLevel (by norm_num [firstLevel]) hU

/-- A Sidon seed has `V = 0`. -/
example (M : ℕ) {S : Finset ℕ} (hs : IsSidon (S : Set ℕ)) : excess M S = 0 :=
  excess_eq_zero_of_sidon M hs

/-- `{1, 2, 3}` is not Sidon: the difference `1` occurs twice, so `V = 1`. -/
example : excess 3 {1, 2, 3} = 1 := by
  simp only [excess]
  rw [Finset.sum_Icc_succ_top (by norm_num), Finset.sum_Icc_succ_top (by norm_num),
    Finset.Icc_self, Finset.sum_singleton]
  have h1 : Erdos530Gap96.diffCount {1, 2, 3} 1 = 2 := by decide
  have h2 : Erdos530Gap96.diffCount {1, 2, 3} 2 = 1 := by decide
  have h3 : Erdos530Gap96.diffCount {1, 2, 3} 3 = 0 := by decide
  rw [h1, h2, h3]
  norm_num

/-- The numbers: `f₁ ≤ 1/1000`, `16 L₁² ≤ 2 m`, `39 · 8 · L₁ ≤ (18 · 2^24)²`, the loss
constants against `ξ² = 1/16384`, `√2 - 1 ≥ 2/5`, and `T(43/50, 1) > 2 + ξ²` with slack. -/
example : firstFrac ≤ 1 / 1000 ∧ 16 * (firstLevel : ℝ) ^ 2 ≤ 2 * 2 ^ 166 ∧
    39 * 8 * (firstLevel : ℝ) ≤ (18 * 2 ^ 24) ^ 2 ∧
    (1 + 2 * 50 * ((27 * 2 ^ 43 : ℝ) ^ 3 + 8 * (27 * 2 ^ 43) ^ 2)) / 2 ^ 166 +
      2 * (6 + 2 ^ 52 + 48 * 18 * 2 ^ 24) / 2 ^ 83 < xi ^ 2 ∧
    (2 / 5 : ℝ) ≤ Real.sqrt 2 - 1 ∧
    2 + xi ^ 2 + 1 / 20 < (43 / 50 : ℝ) ^ 2 + (9 / 2 * (43 / 50) - 5 / 2 * (1 + xi)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [firstFrac, firstLevel]
  · norm_num [firstLevel]
  · norm_num [firstLevel]
  · norm_num [xi]
  · have : (7 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  · norm_num [xi]

/--
info: 'ErdosSwarm.Erdos530Gap93.first_leaf_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms first_leaf_size

/--
info: 'ErdosSwarm.Erdos530Gap93.subset_census' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms subset_census

/--
info: 'ErdosSwarm.Erdos530Gap93.subset_quadruple_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms subset_quadruple_bound

/--
info: 'ErdosSwarm.Erdos530Gap93.excess_eq_zero_of_sidon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms excess_eq_zero_of_sidon
