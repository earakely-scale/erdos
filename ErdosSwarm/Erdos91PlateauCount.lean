import ErdosSwarm.Erdos91Plateau
import ErdosSwarm.Erdos91Similar

/-!
# Many dissimilar optimal one-point erasures on a plateau

Write `g(n)` for the minimum number of distances among `n` planar points. Suppose
`g(n+1) = g(n)` and `A` is optimal with `n+1` points. Every one-point erasure of `A` is optimal
and keeps every distance (`erase_optimal_of_plateau`). Call two points of `A` related when
their erasures are similar. Each class has pairwise similar, distance-preserving erasures, so it
has at most `2 g(n) + 1` points (`card_le_of_similar_erasures`). A maximal set `P` of pairwise
dissimilar erasures meets every class, so `n + 1 = |A| ≤ (2 g(n) + 1) |P|`.
Hence there are at least `t` pairwise dissimilar optimal erasures whenever
`(t - 1)(2 g(n) + 1) < n + 1`; `t = 2` is the threshold `2 g(n) < n`.

This concerns single deletions of one given optimum only.
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry

/-- On a plateau `g(n+1) = g(n)`, an optimal `(n+1)`-set `A` has a set `P` of points whose
erasures are optimal and pairwise non-similar, with `|A| ≤ (2 g(n) + 1) |P|`. -/
theorem exists_dissimilar_erasures_of_plateau {n : ℕ} (hn : 2 ≤ n) {A : Finset ℝ²}
    (hA : IsOptimal A (n + 1))
    (hflat : minimalDistinctDistances ℝ² (n + 1) = minimalDistinctDistances ℝ² n) :
    ∃ P ⊆ A, (∀ p ∈ P, IsOptimal (A.erase p) n) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ DilationEquivSimilar (A.erase p) (A.erase q)) ∧
      A.card ≤ (2 * minimalDistinctDistances ℝ² n + 1) * P.card := by
  classical
  let S : ℝ² → ℝ² → Prop := fun p q => DilationEquivSimilar (A.erase p) (A.erase q)
  have hS := dilationEquivSimilar_equivalence
  -- the candidate sets: subsets of `A` with pairwise dissimilar erasures
  let good := A.powerset.filter fun P => ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ S p q
  have hgood : (∅ : Finset ℝ²) ∈ good := by simp [good]
  obtain ⟨P, hPg, hmax⟩ := good.exists_max_image Finset.card ⟨_, hgood⟩
  simp only [good, Finset.mem_filter, Finset.mem_powerset] at hPg
  obtain ⟨hPA, hPd⟩ := hPg
  -- every point of `A` is related to a point of `P`
  have hcover : ∀ a ∈ A, ∃ p ∈ P, S a p := by
    intro a ha
    by_contra! hno
    have haP : a ∉ P := fun h => hno a h (hS.refl _)
    have hins : insert a P ∈ good := by
      simp only [good, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset ha hPA, ?_⟩
      intro p hp q hq hpq
      rw [Finset.mem_insert] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · exact absurd rfl hpq
      · exact hno q hq
      · exact fun h => hno p hp (hS.symm h)
      · exact hPd p hp q hq hpq
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem haP] at this
    omega
  -- the class of `p` in `A` has at most `2 g(n) + 1` points
  have hD : ∀ p ∈ A, distanceSet (A.erase p) = distanceSet A :=
    fun p hp => (erase_optimal_of_plateau hA hflat hp).2
  have hclass : ∀ p ∈ P, (A.filter fun a => S a p).card ≤ 2 * minimalDistinctDistances ℝ² n + 1 := by
    intro p _
    have h := card_le_of_similar_erasures (Finset.filter_subset (fun a => S a p) A) (by rw [hA.1]; omega)
      (fun a ha => hD a (Finset.mem_filter.mp ha).1)
      (fun a ha b hb => hS.trans (Finset.mem_filter.mp ha).2 (hS.symm (Finset.mem_filter.mp hb).2))
    rwa [hA.2, hflat] at h
  refine ⟨P, hPA, fun p hp => (erase_optimal_of_plateau hA hflat (hPA hp)).1, hPd, ?_⟩
  calc
    A.card ≤ (P.biUnion fun p => A.filter fun a => S a p).card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨p, hp, hap⟩ := hcover a ha
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨ha, hap⟩⟩
    _ ≤ ∑ p ∈ P, (A.filter fun a => S a p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, (2 * minimalDistinctDistances ℝ² n + 1) := Finset.sum_le_sum hclass
    _ = (2 * minimalDistinctDistances ℝ² n + 1) * P.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- On a plateau `g(n+1) = g(n)`, if `(t - 1)(2 g(n) + 1) < n + 1` then an optimal `(n+1)`-set
has at least `t` points whose erasures are optimal and pairwise non-similar. -/
theorem many_dissimilar_erasures_of_plateau {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    {A : Finset ℝ²} (hA : IsOptimal A (n + 1))
    (hflat : minimalDistinctDistances ℝ² (n + 1) = minimalDistinctDistances ℝ² n)
    (hsmall : (t - 1) * (2 * minimalDistinctDistances ℝ² n + 1) < n + 1) :
    ∃ P ⊆ A, t ≤ P.card ∧ (∀ p ∈ P, IsOptimal (A.erase p) n) ∧
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ DilationEquivSimilar (A.erase p) (A.erase q) := by
  obtain ⟨P, hPA, hopt, hdis, hcard⟩ := exists_dissimilar_erasures_of_plateau hn hA hflat
  refine ⟨P, hPA, ?_, hopt, hdis⟩
  by_contra! hlt
  have hle : P.card ≤ t - 1 := by omega
  have := hcard.trans (Nat.mul_le_mul_left (2 * minimalDistinctDistances ℝ² n + 1) hle)
  rw [hA.1, mul_comm] at this
  omega

end ErdosSwarm.Erdos91
