import ErdosSwarm.Erdos39
import Mathlib.Data.Finset.Powerset

/-!
# Ordered triples in the greedy Sidon construction

When the greedy scan skips `x`, its previously chosen elements already give
`x + a = b + c` with `a < b ≤ c < x`. An unordered pair records a witness with
`b = c`, and an unordered triple records one with `b < c`. Counting these
witnesses bounds every cutoff in terms of the number of chosen elements.
-/

namespace ErdosSwarm.Erdos39

open Finset

/-- Each skipped positive integer has a collision with three earlier chosen
elements. The two summands on the right may coincide. -/
theorem exists_ordered_triple_of_greedy_skip {N x : ℕ} (hx : x ∈ Icc 1 N)
    (hskip : x ∉ greedySidonStage N) :
    ∃ a ∈ greedySidonStage N, ∃ b ∈ greedySidonStage N, ∃ c ∈ greedySidonStage N,
      a < b ∧ b ≤ c ∧ c < x ∧ x + a = b + c := by
  obtain ⟨hx₀, hxN⟩ := mem_Icc.mp hx
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  have hsub : greedySidonStage m ⊆ greedySidonStage N := greedySidonStage_mono (by omega)
  have hlt {a : ℕ} (ha : a ∈ greedySidonStage m) : a < m + 1 :=
    Nat.lt_succ_of_le (mem_Icc.mp (greedySidonStage_subset_Icc m ha)).2
  by_contra hno
  apply hskip
  apply greedySidonStage_mono hxN
  have hins : IsSidon (↑(insert (m + 1) (greedySidonStage m)) : Set ℕ) := by
    rw [coe_insert, ← Set.union_singleton, Set.IsSidon.insert (greedySidonStage_isSidon m)]
    right
    intro a ha b hb
    have hax := hlt ha
    have hbx := hlt hb
    refine ⟨by omega, ?_⟩
    intro c hc heq
    have hcx := hlt hc
    apply hno
    rcases le_total b c with hbc | hcb
    · exact ⟨a, hsub ha, b, hsub hb, c, hsub hc, by omega, hbc, hcx, heq⟩
    · exact ⟨a, hsub ha, c, hsub hc, b, hsub hb, by omega, hcb, hbx, heq.trans (add_comm _ _)⟩
  rw [greedySidonStage, if_pos hins]
  exact mem_insert_self _ _

/-- If the greedy scan has chosen `k` points by cutoff `N`, the other points
are covered by at most `choose k 2 + choose k 3 = choose (k+1) 3` values. -/
theorem greedySidonStage_card_choose_bound (N : ℕ) :
    N ≤ (greedySidonStage N).card + ((greedySidonStage N).card + 1).choose 3 := by
  let S := greedySidonStage N
  let pairValue (t : Finset ℕ) := if h : t.Nonempty then 2 * t.max' h - t.min' h else 0
  let tripleValue (t : Finset ℕ) := if h : t.Nonempty then t.sum id - 2 * t.min' h else 0
  let pairs := (S.powersetCard 2).image pairValue
  let triples := (S.powersetCard 3).image tripleValue
  have hcover : Icc 1 N ⊆ S ∪ (pairs ∪ triples) := by
    intro x hx
    by_cases hmem : x ∈ S
    · exact mem_union_left _ hmem
    apply mem_union_right
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, _, hsum⟩ :=
      exists_ordered_triple_of_greedy_skip hx hmem
    rcases hbc.eq_or_lt with rfl | hbc
    · apply mem_union_left
      refine mem_image.mpr ⟨{a, b}, mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · simpa only [insert_subset_iff, singleton_subset_iff] using And.intro ha hb
      · simp [hab.ne]
      · simp [pairValue, min_eq_left hab.le, max_eq_right hab.le]
        omega
    · apply mem_union_right
      refine mem_image.mpr ⟨{a, b, c}, mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · simpa only [insert_subset_iff, singleton_subset_iff] using And.intro ha (And.intro hb hc)
      · exact card_triple_eq_three_iff.mpr ⟨hab.ne, (hab.trans hbc).ne, hbc.ne⟩
      · simp [tripleValue, hab.ne, (hab.trans hbc).ne, hbc.ne,
          min_eq_left hab.le, min_eq_left hbc.le]
        omega
  calc
    N = (Icc 1 N).card := by simp
    _ ≤ (S ∪ (pairs ∪ triples)).card := card_le_card hcover
    _ ≤ S.card + (pairs.card + triples.card) :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    _ ≤ S.card + ((S.powersetCard 2).card + (S.powersetCard 3).card) :=
      Nat.add_le_add_left (Nat.add_le_add card_image_le card_image_le) _
    _ = _ := by rw [card_powersetCard, card_powersetCard, Nat.choose_succ_succ]

/-- Polynomial form of the greedy prefix bound. -/
theorem six_mul_le_greedySidonStage_cube_add (N : ℕ) :
    6 * N ≤ (greedySidonStage N).card ^ 3 + 5 * (greedySidonStage N).card := by
  refine (Nat.mul_le_mul_left 6 (greedySidonStage_card_choose_bound N)).trans_eq ?_
  generalize (greedySidonStage N).card = k
  cases k with
  | zero => decide
  | succ k =>
    have h := Nat.descFactorial_eq_factorial_mul_choose (k + 2) 3
    simp only [Nat.succ_descFactorial_succ, Nat.descFactorial_one] at h
    norm_num [Nat.factorial] at h
    nlinarith

end ErdosSwarm.Erdos39
