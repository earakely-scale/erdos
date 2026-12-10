import ErdosSwarm

/-!
# Checks for the outer-cover brief C2 of the 93/100 plan (Erdős #530)

`outer_cover_of_parts` is restated from `Plan.lean`, with K1's statement
`sample_cover {M : ℕ} (_hm : LargeHost M) : Cover M (target M) (193 * m M) (sampleCost M)`
copied token for token into a local hypothesis, so that `type_of% @sample_cover` reads as
in the plan. It is proved in `OuterCover.lean`. The leaf count runs at density
`18/L₁ ≤ 1` with `L₁ = 27·2^43`, and `f₁ = 18·193/L₁`.
-/

open ErdosSwarm ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap94 (Cover)

example (sample_cover : ∀ {M : ℕ} (_hm : LargeHost M),
      Cover M (target M) (193 * m M) (sampleCost M))
    (_hs : type_of% @sample_cover) (_hf : FirstLeafSize) :
    OuterCover :=
  outer_cover_of_parts _hs _hf

/-- `visible_gap_93`'s use: the K1 and C1 statements give the outer cover. -/
example (sample_cover : ∀ {M : ℕ} (_hm : LargeHost M),
      Cover M (target M) (193 * m M) (sampleCost M))
    (first_leaf_size : FirstLeafSize) : OuterCover :=
  outer_cover_of_parts @sample_cover first_leaf_size

/-- The leaf count for a container of size at most `193 m`. -/
example {M : ℕ} {C : Finset ℕ} (hC : (C.card : ℝ) ≤ 193 * m M) :
    ((Erdos530Gap103.leaves C firstLevel).card : ℝ) ≤
      Real.exp (firstFrac * m M * (1 + Real.log (firstLevel / 18))) :=
  first_leaf_count hC

/-- The empty container has one leaf, within the bound. -/
example {M : ℕ} : ((Erdos530Gap103.leaves ∅ firstLevel).card : ℝ) ≤
    Real.exp (firstFrac * m M * (1 + Real.log (firstLevel / 18))) :=
  first_leaf_count (by simp [m, Real.sqrt_nonneg])

example : firstLevel = 27 * 2 ^ 43 ∧ firstFrac = 18 * 193 / (27 * 2 ^ 43) ∧
    (18 : ℝ) / firstLevel ≤ 1 := by
  norm_num [firstLevel, firstFrac]

/--
info: 'ErdosSwarm.Erdos530Gap93.outer_cover_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms outer_cover_of_parts

/--
info: 'ErdosSwarm.Erdos530Gap93.first_leaf_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms first_leaf_count
