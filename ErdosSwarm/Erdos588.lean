import FormalConjectures.ErdosProblems.«588»

/-!
# Erdős Problem 588: the pair-counting upper bound

The argument follows Daniel Veljjanoski's
[pair-counting proof](https://github.com/veljjanoski/formal-conjectures-proofs/blob/a199537b29d77124f8e1ea0d816a881e96f0cc0f/FcProofs/Erdos588.lean).
-/

open EuclideanGeometry
open scoped Finset

namespace ErdosSwarm.Erdos588

private theorem linesWithPointsFor_finite (k : ℕ) {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor k S).Finite := by
  refine (hS.image2 (fun p q ↦ affineSpan ℝ {p, q}) hS).subset ?_
  rintro L ⟨⟨p, hp, q, hq, -, rfl⟩, -⟩
  exact ⟨p, hp, q, hq, rfl⟩

/-- Each line containing exactly `k` points accounts for `k * (k - 1)` distinct ordered
pairs of points of `S`. A pair determines its line, so these contributions are disjoint. -/
theorem ncard_linesWithPointsFor_mul_le (k : ℕ) {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor k S).ncard * (k * (k - 1)) ≤ S.ncard * (S.ncard - 1) := by
  classical
  let points := hS.toFinset
  have finiteLines := linesWithPointsFor_finite k hS
  let lines := finiteLines.toFinset
  let onLine (L : AffineSubspace ℝ ℝ²) := points.filter (· ∈ L)
  let pairs (L : AffineSubspace ℝ ℝ²) := (onLine L).offDiag
  have cardOnLine (L) (hL : L ∈ lines) : #(onLine L) = k := by
    have hmem : L ∈ linesWithPointsFor k S := by simpa only [lines, Set.Finite.mem_toFinset] using hL
    have coeOnLine : (↑(onLine L) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
      ext p
      simp [onLine, points, and_comm]
    rw [← Set.ncard_coe_finset, coeOnLine, hmem.2]
  have cardPairs (L) (hL : L ∈ lines) : #(pairs L) = k * (k - 1) := by
    change #((onLine L).offDiag) = _
    rw [Finset.offDiag_card, cardOnLine L hL, Nat.mul_sub_one]
  have spanOfPair (L) (hL : L ∈ lines) {p q : ℝ²} (hpq : (p, q) ∈ pairs L) :
      affineSpan ℝ {p, q} = L := by
    have hmem : L ∈ linesWithPointsFor k S := by simpa only [lines, Set.Finite.mem_toFinset] using hL
    obtain ⟨⟨a, -, b, -, -, rfl⟩, -⟩ := hmem
    simp only [pairs, onLine, Finset.mem_offDiag, Finset.mem_filter] at hpq
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpq.1.2 hpq.2.1.2 hpq.2.2
  have disjointPairs : ∀ L ∈ lines, ∀ M ∈ lines, L ≠ M → Disjoint (pairs L) (pairs M) := by
    intro L hL M hM hne
    rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ hpqL hpqM
    exact hne ((spanOfPair L hL hpqL).symm.trans (spanOfPair M hM hpqM))
  have allPairs : lines.biUnion pairs ⊆ points.offDiag := by
    apply Finset.biUnion_subset.mpr
    intro L _ pq hpq
    simp only [pairs, onLine, Finset.mem_offDiag, Finset.mem_filter] at hpq ⊢
    exact ⟨hpq.1.1, hpq.2.1.1, hpq.2.2⟩
  have bound := Finset.card_le_card allPairs
  rw [Finset.card_biUnion disjointPairs, Finset.sum_congr rfl cardPairs, Finset.sum_const,
    smul_eq_mul, Finset.offDiag_card, ← Nat.mul_sub_one] at bound
  simpa only [Set.ncard_eq_toFinset_card _ finiteLines, Set.ncard_eq_toFinset_card _ hS] using bound

end ErdosSwarm.Erdos588
