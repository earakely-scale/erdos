import ErdosSwarm.Erdos712Limit
import Mathlib.Algebra.Order.Chebyshev

/-!
# A finite upper bound for tetrahedron-free triple systems

The codegree of a pair is the number of triples through it. On a triple of a
tetrahedron-free family, the three pair codegrees sum to at most `2 * n - 3`:
each outside vertex can complete at most two pairs. Summing over triples bounds
the sum of squared codegrees. Cauchy–Schwarz then bounds the number of triples.
-/

namespace ErdosSwarm.Erdos712

open Finset

variable {n : ℕ} {H : Finset (Finset (Fin n))}

/-- The number of members of a family containing the given pair. -/
private def pairCodegree (H : Finset (Finset (Fin n))) (p : Finset (Fin n)) : ℕ :=
  (H.filter fun e => p ⊆ e).card

/-- Count weighted incidences of pairs and edges in either order. -/
private lemma sum_pairCodegree_mul (H : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℕ) :
    ∑ p ∈ (univ : Finset (Fin n)).powersetCard 2, pairCodegree H p * w p =
      ∑ e ∈ H, ∑ p ∈ e.powersetCard 2, w p := by
  classical
  simp_rw [pairCodegree, card_filter, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter]
  congr 1
  ext p
  simp [mem_powersetCard, and_comm]

/-- Every triple through a pair adds a unique third vertex. -/
private lemma pairCodegree_eq_completions (hH : H.IsUniform 3)
    {p : Finset (Fin n)} (hp : p.card = 2) :
    pairCodegree H p = (univ.filter fun x => x ∉ p ∧ insert x p ∈ H).card := by
  classical
  symm
  refine card_bij (fun x _ => insert x p) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2.2, subset_insert _ _⟩
  · intro x hx y _ hxy
    exact (insert_inj (mem_filter.mp hx).2.1).mp hxy
  · intro e he
    obtain ⟨heH, hpe⟩ := mem_filter.mp he
    obtain ⟨x, hxp, rfl⟩ := exists_eq_insert_iff.mpr ⟨hpe, by rw [hp, hH e heH]⟩
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, hxp, heH⟩, rfl⟩

/-- A vertex of an edge completes at most one of its pairs. An outside vertex
completes at most two, since completing all three would give a tetrahedron. -/
private lemma completions_on_edge_le (hfree : ¬ H.ContainsCompleteHypergraph 3 4)
    {e : Finset (Fin n)} (he : e ∈ H) (hc : e.card = 3) (x : Fin n) :
    ((e.powersetCard 2).filter fun p => x ∉ p ∧ insert x p ∈ H).card ≤
      if x ∈ e then 1 else 2 := by
  classical
  split_ifs with hx
  · have hsub : ((e.powersetCard 2).filter fun p => x ∉ p ∧ insert x p ∈ H) ⊆
        (e.erase x).powersetCard 2 := by
      intro p hp
      obtain ⟨hp, hxp, _⟩ := mem_filter.mp hp
      obtain ⟨hpe, hpc⟩ := mem_powersetCard.mp hp
      exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨hpe, hxp⟩, hpc⟩
    simpa [card_powersetCard, card_erase_of_mem hx, hc] using card_le_card hsub
  · by_contra! hlt
    have hall := eq_of_subset_of_card_le (filter_subset
      (fun p => x ∉ p ∧ insert x p ∈ H) (e.powersetCard 2)) (by
        rw [card_powersetCard, hc]
        exact hlt)
    apply hfree
    refine ⟨insert x e, by simp [hx, hc], ?_⟩
    have hself : e.powersetCard 3 = {e} := hc ▸ powersetCard_self e
    rw [powersetCard_succ_insert hx 2, hself, union_subset_iff]
    refine ⟨singleton_subset_iff.mpr he, ?_⟩
    intro s hs
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
    rw [← hall] at hp
    exact (mem_filter.mp hp).2.2

private lemma sum_pairCodegree_on_edge_le (hH : H.IsUniform 3)
    (hfree : ¬ H.ContainsCompleteHypergraph 3 4) {e : Finset (Fin n)} (he : e ∈ H) :
    ∑ p ∈ e.powersetCard 2, pairCodegree H p ≤ 2 * n - 3 := by
  classical
  have hc := hH e he
  calc
    _ = ∑ p ∈ e.powersetCard 2,
          (univ.filter fun x => x ∉ p ∧ insert x p ∈ H).card :=
      sum_congr rfl fun _ hp => pairCodegree_eq_completions hH (mem_powersetCard.mp hp).2
    _ = ∑ x : Fin n, ((e.powersetCard 2).filter fun p => x ∉ p ∧ insert x p ∈ H).card := by
      simp_rw [card_filter]
      rw [sum_comm]
    _ ≤ ∑ x : Fin n, if x ∈ e then 1 else 2 :=
      sum_le_sum fun x _ => completions_on_edge_le hfree he hc x
    _ = 2 * n - 3 := by
      have hn : 3 ≤ n := by simpa [hc] using card_le_card (subset_univ e)
      rw [sum_ite]
      simp [filter_not, hc, card_sdiff_of_subset]
      omega

/-- The tetrahedron-free extremal number satisfies `9 ex(n,3,4) ≤ C(n,2)(2n-3)`. -/
theorem cliqueExtremalNumber_three_four_mul_nine_le (n : ℕ) :
    Hypergraph.cliqueExtremalNumber n 3 4 * 9 ≤ n.choose 2 * (2 * n - 3) := by
  classical
  apply extremalNumber_mul_le
  intro H hsub hfree
  have hH : H.IsUniform 3 := fun e he => (mem_powersetCard.mp (hsub he)).2
  obtain hempty | hpos := H.eq_empty_or_nonempty
  · simp [hempty]
  let pairs := (univ : Finset (Fin n)).powersetCard 2
  have hsum : ∑ p ∈ pairs, pairCodegree H p = H.card * 3 := by
    calc
      _ = ∑ e ∈ H, e.card.choose 2 := by
        simpa [pairs, card_powersetCard] using sum_pairCodegree_mul H (fun _ => 1)
      _ = _ := sum_const_nat fun e he => by simp [hH e he]
  have hsq : ∑ p ∈ pairs, pairCodegree H p ^ 2 ≤ H.card * (2 * n - 3) := by
    calc
      _ = ∑ e ∈ H, ∑ p ∈ e.powersetCard 2, pairCodegree H p := by
        simpa only [sq, pairs] using sum_pairCodegree_mul H (pairCodegree H)
      _ ≤ ∑ _e ∈ H, (2 * n - 3) := sum_le_sum fun _ he => sum_pairCodegree_on_edge_le hH hfree he
      _ = _ := by simp
  have hpairs : pairs.card = n.choose 2 := by simp [pairs, card_powersetCard]
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hpos)
  calc
    _ = (∑ p ∈ pairs, pairCodegree H p) ^ 2 := by rw [hsum]; ring
    _ ≤ pairs.card * ∑ p ∈ pairs, pairCodegree H p ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ pairs.card * (H.card * (2 * n - 3)) := Nat.mul_le_mul_left _ hsq
    _ = _ := by rw [hpairs]; ring

end ErdosSwarm.Erdos712
