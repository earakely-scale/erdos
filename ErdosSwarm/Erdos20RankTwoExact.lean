import ErdosSwarm.Erdos20BarrierCount
import ErdosSwarm.Erdos20OddCliques
import ErdosSwarm.Erdos20Separator
import ErdosSwarm.Erdos20Subdivision

/-!
# The exact rank-two sunflower threshold

Distinct edges through a common vertex have that vertex as their intersection, and a
matching has empty pairwise intersections. Hence a family without an `(s + 1)`-petal
sunflower has maximum degree and matching number at most `s`. The Chvátal–Hanson
edge bound then matches the two-odd-cliques construction for even `s` and the
subdivision construction for odd `s`.
-/

namespace ErdosSwarm.Erdos20

open Finset
open _root_.Erdos20 (f)

/-- The Chvátal–Hanson upper bound for a family of pairs with maximum degree at most
`d` and matching number at most `m`. -/
theorem card_le_of_degree_matching {α : Type*} [DecidableEq α] {T : Finset (Finset α)}
    {d m : ℕ} (hd : 1 ≤ d) (hpair : ∀ e ∈ T, e.card = 2)
    (hdegree : ∀ x, (T.filter (x ∈ ·)).card ≤ d)
    (hmatching : ∀ M ⊆ T, (M : Set (Finset α)).PairwiseDisjoint id → M.card ≤ m) :
    T.card ≤ d * m + (d / 2) * (m / ((d + 1) / 2)) := by
  obtain ⟨U, P, hbudget, hcover⟩ := exists_pair_separator T m hpair hmatching
  exact card_le_of_rank_two_barrier hd hpair hdegree hbudget hcover

private theorem sunflower_of_rank_two_bound {α : Type*} [DecidableEq α]
    {T : Finset (Finset α)} {s : ℕ} (hs : 1 ≤ s) (hpair : ∀ e ∈ T, e.card = 2)
    (hcard : s * s + s / 2 * (s / ((s + 1) / 2)) < T.card) :
    ∃ G ⊆ T, G.card = s + 1 ∧ ∃ K : Finset α,
      (G : Set (Finset α)).Pairwise fun A B => A ∩ B = K := by
  by_contra hfree
  apply hcard.not_ge
  apply card_le_of_degree_matching hs hpair
  · intro x
    by_contra! h
    obtain ⟨G, hG, hc⟩ := exists_subset_card_eq h
    refine hfree ⟨G, hG.trans (filter_subset _ _), hc, {x}, ?_⟩
    intro A hA B hB hne
    obtain ⟨hAT, hxA⟩ := mem_filter.mp (hG hA)
    obtain ⟨hBT, hxB⟩ := mem_filter.mp (hG hB)
    refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hxA, hxB⟩, fun y hy => ?_⟩
    by_contra hyx
    -- Two common vertices would determine both edges.
    have eq_pair {e : Finset α} (he : e ∈ T) (hx : x ∈ e) (hy : y ∈ e) : {y, x} = e :=
      eq_of_subset_of_card_le (insert_subset hy (singleton_subset_iff.mpr hx))
        (by simp [hpair e he, hyx])
    exact hne ((eq_pair hAT hxA (mem_inter.mp hy).1).symm.trans
      (eq_pair hBT hxB (mem_inter.mp hy).2))
  · intro M hMT hdisj
    by_contra! h
    obtain ⟨G, hG, hc⟩ := exists_subset_card_eq h
    exact hfree ⟨G, hG.trans hMT, hc, ∅, fun _ hA _ hB hne =>
      disjoint_iff_inter_eq_empty.mp (hdisj (hG hA) (hG hB) hne)⟩

private theorem diagonal_bound (s : ℕ) (hs : 1 ≤ s) :
    s * s + s / 2 * (s / ((s + 1) / 2)) =
      (if Even s then s * (s + 1) else s ^ 2 + s / 2) := by
  split_ifs with he
  · have hrem := Nat.even_iff.mp he
    have hquot : s / ((s + 1) / 2) = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hquot, Nat.mul_add, mul_one]
    omega
  · have hrem := mt Nat.even_iff.mpr he
    have hquot : s / ((s + 1) / 2) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hquot, mul_one, sq]

/-- The least number of two-element sets forcing a sunflower with `s + 1` petals. -/
theorem f_two_succ (s : ℕ) (hs : 1 ≤ s) :
    f 2 (s + 1) = (if Even s then s * (s + 1) else s ^ 2 + s / 2) + 1 := by
  classical
  apply Nat.le_antisymm
  · apply Nat.sInf_le
    intro α F ⟨hu, hF⟩
    obtain ⟨T, hTcard, hTmem⟩ := exists_finset_family (by decide : 0 < 2) (by omega) hu
    have hpair (A : Finset α) (hA : A ∈ T) : A.card = 2 := by
      simpa only [Set.ncard_coe_finset] using hu _ ((hTmem A).mp hA)
    obtain ⟨G, hGT, hc, K, hK⟩ := sunflower_of_rank_two_bound hs hpair
      (by rwa [hTcard, diagonal_bound s hs])
    refine ⟨((↑) : Finset α → Set α) '' (G : Set (Finset α)), ?_, ?_, (K : Set α), ?_⟩
    · exact Set.image_subset_iff.mpr fun A hA => (hTmem A).mp (hGT hA)
    · rwa [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
    · apply Set.Pairwise.image
      intro A hA B hB hne
      change (A : Set α) ∩ (B : Set α) = (K : Set α)
      rw [← Finset.coe_inter, hK hA hB hne]
  · split_ifs with he
    · obtain ⟨d, hd⟩ := he
      have hsd : s = 2 * d := by omega
      rw [hsd]
      exact odd_cliques_lt_f_two d (by omega)
    · exact subdivision_lt_f_two s hs

end ErdosSwarm.Erdos20
