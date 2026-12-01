import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Finite moment approximation of unit products

Truncating the subset expansion of a product of unit complex numbers costs at
most the first omitted absolute moment.
-/

namespace ErdosSwarm.Erdos69

open Finset

/-- The subset expansion truncated to degrees strictly below the cutoff. -/
noncomputable def truncatedProduct {ι : Type*} (s : Finset ι) (z : ι → ℂ) (r : ℕ) : ℂ :=
  ∑ a ∈ s.powerset.filter (fun a ↦ a.card < r), (∏ i ∈ a, (z i - 1))

private theorem truncatedProduct_insert {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {i : ι} (hi : i ∉ s) (z : ι → ℂ) (r : ℕ) :
    truncatedProduct (insert i s) z (r + 1) =
      truncatedProduct s z (r + 1) + (z i - 1) * truncatedProduct s z r := by
  classical
  unfold truncatedProduct
  rw [powerset_insert, filter_union, sum_union]
  · congr 1
    rw [mul_sum]
    apply sum_bij (fun a _ ↦ a.erase i)
    · intro a ha
      have ham := mem_filter.mp ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ham.1
      have hib : i ∉ b := fun h ↦ hi (mem_powerset.mp hb h)
      simp_all [card_insert_of_notMem hib]
    · intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := mem_image.mp (mem_filter.mp ha).1
      obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_filter.mp hb).1
      have hiu : i ∉ u := fun h ↦ hi (mem_powerset.mp hu h)
      have hiv : i ∉ v := fun h ↦ hi (mem_powerset.mp hv h)
      simpa [hiu, hiv] using congrArg (insert i) hab
    · intro b hb
      have hib : i ∉ b := fun h ↦ hi (mem_powerset.mp (mem_filter.mp hb).1 h)
      refine ⟨insert i b, mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hb).1, ?_⟩, ?_⟩
      · simpa [card_insert_of_notMem hib] using (mem_filter.mp hb).2
      · simp [hib]
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_filter.mp ha).1
      have hib : i ∉ b := fun h ↦ hi (mem_powerset.mp hb h)
      simp [hib, prod_insert]
  · apply Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨b, _, rfl⟩ := mem_image.mp hb
    exact hi (mem_powerset.mp ha (mem_insert_self _ _))

/-- The truncation error is bounded by the absolute moment at the cutoff degree. -/
theorem norm_prod_sub_truncatedProduct_le {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (r : ℕ) :
    ‖(∏ i ∈ s, z i) - truncatedProduct s z r‖ ≤
      ∑ a ∈ s.powersetCard r, ∏ i ∈ a, ‖z i - 1‖ := by
  classical
  induction s using Finset.induction generalizing r with
  | empty =>
    cases r with
    | zero => simp [truncatedProduct]
    | succ r =>
      have hfilter : ({∅} : Finset (Finset ι)).filter (fun a ↦ a.card < r + 1) = {∅} := by simp
      rw [truncatedProduct, powerset_empty, hfilter]
      simpa only [prod_empty, sum_singleton, sub_self, norm_zero] using
        (sum_nonneg fun a (_ : a ∈ (∅ : Finset ι).powersetCard (r + 1)) ↦
          prod_nonneg fun j (_ : j ∈ a) ↦ norm_nonneg (z j - 1))
  | @insert i s hi ih =>
    have hzi := hz i (mem_insert_self _ _)
    have hzs : ∀ j ∈ s, ‖z j‖ ≤ 1 := fun j hj ↦ hz j (mem_insert_of_mem hj)
    cases r with
    | zero =>
      simpa [truncatedProduct, norm_prod] using
        (prod_le_one (s := insert i s) (f := fun j ↦ ‖z j‖) (fun _ _ ↦ norm_nonneg _) hz)
    | succ r =>
      rw [prod_insert hi, truncatedProduct_insert hi, powersetCard_succ_insert hi, sum_union]
      · have hrearrange :
            z i * (∏ j ∈ s, z j) - (truncatedProduct s z (r + 1) +
              (z i - 1) * truncatedProduct s z r) =
            z i * ((∏ j ∈ s, z j) - truncatedProduct s z (r + 1)) +
              (z i - 1) * (truncatedProduct s z (r + 1) - truncatedProduct s z r) := by ring
        rw [hrearrange]
        have hdiff : truncatedProduct s z (r + 1) - truncatedProduct s z r =
            ∑ a ∈ s.powersetCard r, (∏ j ∈ a, (z j - 1)) := by
          symm
          apply eq_sub_of_add_eq
          unfold truncatedProduct
          rw [← sum_union]
          · congr 1
            ext a
            simp only [mem_union, mem_powersetCard, mem_filter, mem_powerset]
            grind
          · rw [disjoint_left]
            simp only [mem_powersetCard, mem_filter]
            omega
        rw [hdiff]
        have himage :
            (∑ a ∈ (s.powersetCard r).image (insert i), ∏ j ∈ a, ‖z j - 1‖) =
              ‖z i - 1‖ * ∑ a ∈ s.powersetCard r, ∏ j ∈ a, ‖z j - 1‖ := by
          rw [sum_image, mul_sum]
          · apply sum_congr rfl
            intro a ha
            rw [prod_insert (fun h ↦ hi ((mem_powersetCard.mp ha).1 h))]
          · intro a ha b hb hab
            have hia : i ∉ a := fun h ↦ hi ((mem_powersetCard.mp ha).1 h)
            have hib : i ∉ b := fun h ↦ hi ((mem_powersetCard.mp hb).1 h)
            simpa [hia, hib] using congrArg (fun a : Finset ι ↦ a.erase i) hab
        rw [himage]
        apply (norm_add_le _ _).trans
        rw [norm_mul, norm_mul]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _))
        · exact (mul_le_of_le_one_left (norm_nonneg _) hzi).trans (ih hzs (r + 1))
        · simp only [norm_prod, le_refl]
      · rw [disjoint_left]
        intro a ha hb
        obtain ⟨b, _, rfl⟩ := mem_image.mp hb
        exact hi ((mem_powersetCard.mp ha).1 (mem_insert_self _ _))

end ErdosSwarm.Erdos69
