import ErdosSwarm.Erdos28SquareTail
import ErdosSwarm.WeakSidon

/-!
# Removing repeated strict sums from a prefix

Choose one increasing pair for each represented strict sum. After deleting the
smaller endpoint of every other pair, each surviving increasing pair is the
chosen one for its sum. Each surplus pair contributes two ordered representations.
Every singleton target below `2N` has its midpoint in the prefix below `N`.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset
open scoped Classical Pointwise

/-- A weak Sidon subset can be obtained by deleting at most one element per
strict representation beyond the first at each sum. -/
theorem exists_weakSidon_subset_of_strictSumCount {S : Finset ℕ} {N : ℕ}
    (hS : S ⊆ range N) :
    ∃ T ⊆ S, IsWeakSidon (T : Set ℕ) ∧
      S.card - T.card ≤ ∑ s ∈ range (2 * N), (strictSumCount S s - 1) := by
  let pairs (s : ℕ) := (S ×ˢ S).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = s
  let keep (s : ℕ) : ℕ × ℕ := if h : (pairs s).Nonempty then h.choose else (0, 0)
  let bad (s : ℕ) := ((pairs s).erase (keep s)).image Prod.fst
  let deleted := (range (2 * N)).biUnion bad
  let T := S \ deleted
  have hsub : T ⊆ S := sdiff_subset
  have kept {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hab : a < b) :
      (a, b) = keep (a + b) := by
    by_contra hdiff
    have haN := mem_range.mp (hS (hsub ha))
    have hbN := mem_range.mp (hS (hsub hb))
    apply (mem_sdiff.mp ha).2
    apply mem_biUnion.mpr
    refine ⟨a + b, mem_range.mpr (by omega), ?_⟩
    apply mem_image_of_mem Prod.fst (a := (a, b))
    exact mem_erase.mpr ⟨hdiff, mem_filter.mpr ⟨mem_product.mpr ⟨hsub ha, hsub hb⟩, hab, rfl⟩⟩
  have sorted {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
      (min a b, max a b) = keep (a + b) := by
    rcases lt_or_gt_of_ne hab with h | h
    · simpa only [min_eq_left h.le, max_eq_right h.le] using kept ha hb h
    · simpa only [min_eq_right h.le, max_eq_left h.le, Nat.add_comm b a] using kept hb ha h
  refine ⟨T, hsub, ?_, ?_⟩
  · intro a ha b hb c hc d hd hab hcd hsum
    have h := (sorted ha hb hab).trans ((congrArg keep hsum).trans (sorted hc hd hcd).symm)
    obtain ⟨hmin, hmax⟩ := Prod.mk.inj h
    omega
  · have hcost (s : ℕ) : (bad s).card ≤ strictSumCount S s - 1 := by
      apply card_image_le.trans
      rw [strictSumCount_eq_card_pairs]
      change ((pairs s).erase (keep s)).card ≤ (pairs s).card - 1
      by_cases h : (pairs s).Nonempty
      · exact (card_erase_of_mem (by simpa [keep, h] using h.choose_spec)).le
      · simp [not_nonempty_iff_eq_empty.mp h]
    have hcard : S.card ≤ T.card + deleted.card := card_le_card_sdiff_add_card
    have hdeleted : deleted.card ≤ ∑ s ∈ range (2 * N), (strictSumCount S s - 1) :=
      card_biUnion_le.trans (sum_le_sum fun s _ => hcost s)
    omega

/-- Singleton sums below `2N` have distinct midpoints in the prefix below `N`. -/
private theorem card_singleton_targets_le_prefix (A : Set ℕ) (N : ℕ) :
    ((range (2 * N)).filter (fun s => sumRep A s = 1)).card ≤
      ((range N).filter (· ∈ A)).card := by
  let singles := (range (2 * N)).filter (fun s => sumRep A s = 1)
  have midpoint {s : ℕ} (hs : s ∈ singles) :
      2 * (s / 2) = s ∧ s / 2 ∈ (range N).filter (· ∈ A) := by
    obtain ⟨hsX, hr⟩ := mem_filter.mp hs
    obtain ⟨he, ha⟩ := (sumRep_odd_iff A s).mp (hr ▸ odd_one)
    have hsN := mem_range.mp hsX
    exact ⟨Nat.two_mul_div_two_of_even he, mem_filter.mpr ⟨mem_range.mpr (by omega), ha⟩⟩
  apply card_le_card_of_injOn (· / 2) (fun s hs => (midpoint hs).2)
  intro a ha b hb hab
  exact (midpoint ha).1.symm.trans ((congrArg (2 * ·) hab).trans (midpoint hb).1)

/-- One weak Sidon subset of the half-prefix controls both the number of
deletions and the signed first-moment deficit. The holes are counted locally. -/
theorem exists_weakSidon_subset_prefix_with_excess (A : Set ℕ) (N : ℕ) :
    ∃ T ⊆ (range N).filter (· ∈ A), IsWeakSidon (T : Set ℕ) ∧
      2 * (prefixCount A N - T.card) ≤ ∑ s ∈ range (2 * N), (sumRep A s - 2) ∧
      4 * N + prefixCount A N ≤ (∑ s ∈ range (2 * N), sumRep A s) +
        2 * ((range (2 * N)).filter (· ∉ A + A)).card + 2 * T.card := by
  let S := (range N).filter (· ∈ A)
  have hcard : S.card = prefixCount A N := by
    rw [← Set.ncard_coe_finset, prefixCount]
    congr 1
    ext a
    simp [S, and_comm]
  obtain ⟨T, hT, hweak, hcost⟩ := exists_weakSidon_subset_of_strictSumCount
    (show S ⊆ range N from filter_subset _ _)
  have point (s : ℕ) : 2 * (strictSumCount S s - 1) ≤ sumRep A s - 2 := by
    have hle : sumRep (S : Set ℕ) s ≤ sumRep A s := by
      rw [sumRep_def, sumRep_def]
      apply card_le_card
      intro p hp
      simp only [mem_filter, mem_coe, S] at hp ⊢
      exact ⟨hp.1, hp.2.1.2, hp.2.2.2⟩
    rw [sumRep_eq_twice_strictSumCount] at hle
    omega
  have hordered : 2 * (S.card - T.card) ≤ ∑ s ∈ range (2 * N), (sumRep A s - 2) := calc
    _ ≤ 2 * ∑ s ∈ range (2 * N), (strictSumCount S s - 1) := Nat.mul_le_mul_left 2 hcost
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun s _ => point s
  refine ⟨T, hT, hweak, hcard ▸ hordered, ?_⟩
  have hsum := sumRep_excess_balance A (2 * N)
  simp only [sumRep_eq_zero_iff_not_mem_add] at hsum
  have hone := card_singleton_targets_le_prefix A N
  change _ ≤ S.card at hone
  rw [← hcard]
  omega

end ErdosSwarm.Erdos28
