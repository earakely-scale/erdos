import ErdosSwarm.Erdos91EightNine
import ErdosSwarm.Erdos91Mono
import ErdosSwarm.Erdos91FiveProfiles
import ErdosSwarm.Erdos91NoFiveProfiles

/-!
# Eight points determine four distances; minimizers at eight and nine points (Erdős #91)

The lower bound `8 ≤ |A| → 4 ≤ distinctDistances A` has two halves:

* the geometric reduction (`ReductionStatement`): eight points with at most three distances
  give labels `x, y`, a base `s ∈ {1, x}` with `0 < s < 4`, and five profiles in `Fin 27`
  satisfying `ThreeDistance.Equations x y s`;
* the certificate (`RefutationStatement`): no five profiles satisfy those equations when
  `x, y ∉ {0, 1}`, `x ≠ y`, and `s = 1` or `s = x ≠ 4`.

Both statements are those of the split of the swarm task for this result (parts 1 and 3); this
module composes them. The reduction is proved in `Erdos91FiveProfiles`
(`exists_five_profiles_of_distinctDistances_le_three`), the certificate in
`Erdos91NoFiveProfiles` (`ThreeDistance.no_five_profiles`, a kernel replay of the three-label
refutations of `experiments/erdos91/eight-three-distances`). With the accepted four-distance
witnesses (`exists_dissimilar_eight`,
`exists_dissimilar_nine`), the bound gives `minimalDistinctDistances ℝ² 8 = 4`,
`minimalDistinctDistances ℝ² 9 = 4`, and the nonuniqueness of minimizers at eight and nine
points (Formal Conjectures `erdos_91.variants.eight` and `.nine`).

The paper argument is in `experiments/erdos91/eight-three-distances/NOTES.md`.
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry

/-- The geometric reduction: at least eight points and at most three distances give five
profiles satisfying the three-distance equations. -/
def ReductionStatement : Prop :=
  ∀ {A : Finset ℝ²}, 8 ≤ A.card → distinctDistances A ≤ 3 →
    ∃ x y s : ℝ, 0 < x ∧ 0 < y ∧ x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y ∧ (s = 1 ∨ s = x) ∧ 0 < s ∧ s < 4 ∧
      ∃ S : Finset (Fin 27), S.card = 5 ∧ ThreeDistance.Equations x y s S

/-- The accepted geometric reduction (`Erdos91FiveProfiles`) is `ReductionStatement`. -/
theorem reductionStatement : ReductionStatement :=
  exists_five_profiles_of_distinctDistances_le_three

/-- The certificate: no five profiles satisfy the three-distance equations. -/
def RefutationStatement : Prop :=
  ∀ {x y s : ℝ}, x ≠ 0 → x ≠ 1 → y ≠ 0 → y ≠ 1 → x ≠ y → (s = 1 ∨ (s = x ∧ x ≠ 4)) →
    ∀ {S : Finset (Fin 27)}, 5 ≤ S.card → ThreeDistance.Equations x y s S → False

/-- The accepted certificate (`Erdos91NoFiveProfiles`) is `RefutationStatement`. -/
theorem refutationStatement : RefutationStatement :=
  ThreeDistance.no_five_profiles

/-- The reduction and the certificate give four distances for eight or more points. -/
theorem four_le_distinctDistances_of (hred : ReductionStatement) (href : RefutationStatement)
    {A : Finset ℝ²} (hA : 8 ≤ A.card) : 4 ≤ distinctDistances A := by
  by_contra! hD
  obtain ⟨x, y, s, hx, hy, hx1, hy1, hxy, hs, _, hs4, S, hS, hE⟩ :=
    hred hA (Nat.lt_succ_iff.mp hD)
  refine href hx.ne' hx1 hy.ne' hy1 hxy ?_ hS.ge hE
  rcases hs with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, hs4.ne⟩

/-- A lower bound `k ≤ distinctDistances A` for all `n`-point sets and an `n`-point set with
exactly `k` distances determine the minimum. -/
theorem minimalDistinctDistances_eq_of_le {n k : ℕ}
    (hlow : ∀ A : Finset ℝ², A.card = n → k ≤ distinctDistances A)
    {B : Finset ℝ²} (hB : B.card = n) (hk : distinctDistances B = k) :
    minimalDistinctDistances ℝ² n = k := by
  obtain ⟨C, hC⟩ := exists_isOptimal n
  apply le_antisymm
  · exact hk ▸ Nat.sInf_le ⟨B, hB, rfl⟩
  · exact hC.2 ▸ hlow C hC.1

/-- Two non-similar `n`-point sets with the minimal number of distances refute uniqueness. -/
theorem not_uniqueMinimizer_of_dissimilar {n k : ℕ} (hmin : minimalDistinctDistances ℝ² n = k)
    (h : ∃ A B : Finset ℝ², A.card = n ∧ B.card = n ∧ distinctDistances A = k ∧
      distinctDistances B = k ∧ ¬ DilationEquivSimilar A B) :
    ¬ UniqueMinimizer n := by
  obtain ⟨A, B, hA, hB, hdA, hdB, hAB⟩ := h
  exact fun hU => hAB (hU A B ⟨hA, hdA.trans hmin.symm⟩ ⟨hB, hdB.trans hmin.symm⟩)

/-- **Erdős #91, eight points.** Eight or more points in the plane determine at least four
distinct distances. -/
theorem four_le_distinctDistances {A : Finset ℝ²} (hA : 8 ≤ A.card) : 4 ≤ distinctDistances A :=
  four_le_distinctDistances_of reductionStatement refutationStatement hA

/-- Eight points determine at least four distances, attained by `latticeEight`. -/
theorem minimalDistinctDistances_eight : minimalDistinctDistances ℝ² 8 = 4 :=
  minimalDistinctDistances_eq_of_le (fun _ hA => four_le_distinctDistances hA.ge)
    latticeEight_card latticeEight_distinctDistances

/-- Nine points determine at least four distances, attained by `latticeNine`. -/
theorem minimalDistinctDistances_nine : minimalDistinctDistances ℝ² 9 = 4 :=
  minimalDistinctDistances_eq_of_le (fun _ hA => four_le_distinctDistances (by omega))
    latticeNine_card latticeNine_distinctDistances

/-- The minimizer for eight points is not unique up to similarity. -/
theorem not_uniqueMinimizer_eight : ¬ UniqueMinimizer 8 :=
  not_uniqueMinimizer_of_dissimilar minimalDistinctDistances_eight exists_dissimilar_eight

/-- The minimizer for nine points is not unique up to similarity. -/
theorem not_uniqueMinimizer_nine : ¬ UniqueMinimizer 9 :=
  not_uniqueMinimizer_of_dissimilar minimalDistinctDistances_nine exists_dissimilar_nine

end ErdosSwarm.Erdos91
