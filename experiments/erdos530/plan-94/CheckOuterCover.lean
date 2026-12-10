import ErdosSwarm

/-! Root-import checks for brief C2, the outer cover assembled from the first cover
and the narrow first-level leaves. -/

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap94
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap103 (leaves)
open scoped Classical

-- The two moved definitions are unchanged from Plan.lean.
example : OuterLeafSize ↔
    ∀ {M : ℕ}, LargeHost M → ∀ {C I : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 6 * w M ^ 18 →
      I ⊆ C → IsSidon (I : Set ℕ) → outerSize M ≤ I.card →
      let P := (follow C (firstLevel M) I).1.leaf
      ((P.fixed ∪ P.live).card : ℝ) < 4 * m M := Iff.rfl

example : OuterCover ↔
    ∀ {M : ℕ}, LargeHost M → Cover M (outerSize M) (4 * m M) (outerCost M) := Iff.rfl

-- The exact Plan.lean statement.
example
    (_hfirst : ∀ {M : ℕ}, LargeHost M → Cover M (outerSize M) (6 * w M ^ 18) (firstCost M))
    (_hsize : OuterLeafSize) : OuterCover :=
  outer_cover_of_parts _hfirst _hsize

-- The conclusion written out: a family of at most exp (outerCost M) sets in the host,
-- each of size at most 4m, containing every Sidon target of size at least ⌈4m/5⌉.
example
    (hfirst : ∀ {M : ℕ}, LargeHost M → Cover M (outerSize M) (6 * w M ^ 18) (firstCost M))
    (hsize : OuterLeafSize) {M : ℕ} (hm : LargeHost M) :
    ∃ family : Finset (Finset ℕ), (family.card : ℝ) ≤ Real.exp (outerCost M) ∧
      (∀ C ∈ family, C ⊆ host M ∧ (C.card : ℝ) ≤ 4 * m M) ∧
      ∀ I ⊆ host M, IsSidon (I : Set ℕ) → outerSize M ≤ I.card → ∃ C ∈ family, I ⊆ C :=
  outer_cover_of_parts hfirst hsize hm

-- The per-container leaf count, applied to the empty container at the cutoff host size.
example : 3 ≤ firstLevel (2 ^ 448) ∧
    ((leaves ∅ (firstLevel (2 ^ 448))).card : ℝ) ≤
      Real.exp ((72 * m (2 ^ 448) / w (2 ^ 448) ^ 2) * (1 + Real.log (m (2 ^ 448)) / 4)) := by
  have hm : LargeHost (2 ^ 448) := by
    unfold LargeHost m
    rw [Nat.cast_pow, Nat.cast_ofNat, show (448 : ℕ) = 224 * 2 from rfl, pow_mul,
      Real.sqrt_sq (by positivity)]
  exact first_leaf_count hm (by rw [card_empty, Nat.cast_zero]; positivity)

/-- info: 'ErdosSwarm.Erdos530Gap94.outer_cover_of_parts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms outer_cover_of_parts

/-- info: 'ErdosSwarm.Erdos530Gap94.first_leaf_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_leaf_count
