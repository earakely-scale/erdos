import ErdosSwarm

/-!
# Fixture: three-type Lemma 0 (Erdős #530)

Root-only check of `ErdosSwarm/Erdos530ThreeTypeWindows.lean`, Lemma 0 of
`experiments/erdos530/upper-block-34/three-type/NOTES.md` §1. It restates both theorems from the
root import, derives the `m = 3` bound `n ≤ √(3L) + 3/2 + √(3√(3L) + 9/4)` with the accepted
quadratic step `ErdosSwarm.Erdos530Window.window_bound`, and pins the axioms of both theorems.
-/

open Finset ErdosSwarm.Erdos530ThreeType

namespace ErdosSwarm.Erdos530ThreeType.CheckDisjointDifferences

/-- Lemma 0, window form, restated. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) {L u : ℕ} (hu : 0 < u) (hL : ∀ i, ∀ a ∈ S i, a < L)
    (hS : ∀ i, IsSidon (S i : Set ℕ))
    (hD : ∀ i j, i ≠ j → ∀ a ∈ S i, ∀ a' ∈ S i, ∀ c ∈ S j, ∀ c' ∈ S j, a + c' = a' + c → a = a') :
    u * (∑ i, (S i).card) ^ 2 ≤ Fintype.card ι * (L + u - 1) * (∑ i, (S i).card + u - 1) :=
  card_sq_mul_le_of_disjoint_differences S hu hL hS hD

/-- Lemma 0, square-root form, restated. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) {L : ℕ} (hL : ∀ i, ∀ a ∈ S i, a < L)
    (hS : ∀ i, IsSidon (S i : Set ℕ))
    (hD : ∀ i j, i ≠ j → ∀ a ∈ S i, ∀ a' ∈ S i, ∀ c ∈ S j, ∀ c' ∈ S j, a + c' = a' + c → a = a') :
    ((∑ i, (S i).card : ℕ) : ℝ) ≤
      Real.sqrt (Fintype.card ι * L) + Real.sqrt (Fintype.card ι * (∑ i, (S i).card : ℕ)) :=
  card_le_of_disjoint_differences S hL hS hD

/-- The case `m = 3` (the three types `A`, `X`, `Y`): `n ≤ √(3L) + 3/2 + √(3√(3L) + 9/4)`. -/
theorem three_sets_bound (S : Fin 3 → Finset ℕ) {L : ℕ} (hL : ∀ i, ∀ a ∈ S i, a < L)
    (hS : ∀ i, IsSidon (S i : Set ℕ))
    (hD : ∀ i j, i ≠ j → ∀ a ∈ S i, ∀ a' ∈ S i, ∀ c ∈ S j, ∀ c' ∈ S j, a + c' = a' + c → a = a') :
    ((∑ i, (S i).card : ℕ) : ℝ) ≤
      Real.sqrt (3 * L) + 3 / 2 + Real.sqrt (3 * Real.sqrt (3 * L) + 9 / 4) := by
  have h := card_le_of_disjoint_differences S hL hS hD
  rw [Fintype.card_fin, Nat.cast_ofNat] at h
  have hb := ErdosSwarm.Erdos530Window.window_bound 3 L _ (by norm_num) (Nat.cast_nonneg _) h
  have h94 : (3 : ℝ) ^ 2 / 4 = 9 / 4 := by norm_num
  rwa [h94] at hb

end ErdosSwarm.Erdos530ThreeType.CheckDisjointDifferences

/--
info: 'ErdosSwarm.Erdos530ThreeType.card_sq_mul_le_of_disjoint_differences' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530ThreeType.card_sq_mul_le_of_disjoint_differences
/--
info: 'ErdosSwarm.Erdos530ThreeType.card_le_of_disjoint_differences' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530ThreeType.card_le_of_disjoint_differences
