import ErdosSwarm.Erdos530Marginal.HPerfectMarginals
import ErdosSwarm.Erdos530Marginal.IndepTail

/-!
# Occupied classes after Bernoulli sampling for Erdős #530

For the lower bound in `experiments/erdos530/upper-flat-components/NOTES.md` §5, label each
site by its residue modulo the period of a cyclic Sidon set. The translate argument uses the
number of distinct labels retained. Here the labels can be arbitrary and the classes need
not have equal sizes. The lower tail holds simultaneously for all further removals, at a
cost of one per removed site, as in `upper-hosts/NOTES.md` Proposition 3.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Each lost class contains a removed site. -/
theorem card_image_le_sdiff_add (S D : Finset ℕ) (f : ℕ → α) :
    (S.image f).card ≤ ((S \ D).image f).card + D.card := by
  have hs : S ⊆ (S \ D) ∪ D := by
    intro x hx
    by_cases h : x ∈ D <;> simp [h, hx]
  have h := card_le_card (image_subset_image (f := f) hs)
  rw [image_union] at h
  exact h.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

private theorem neg_card_image_lipschitz (f : ℕ → α) (S : Finset ℕ) (v : ℕ) :
    |-(((insert v S).image f).card : ℝ) - -(((S.erase v).image f).card : ℝ)| ≤ 1 := by
  have hlo := card_le_card (image_subset_image (f := f)
    ((erase_subset v S).trans (subset_insert v S)))
  have hhi := card_image_le_sdiff_add (insert v S) {v} f
  rw [sdiff_singleton_eq_erase, erase_insert_eq_erase, card_singleton] at hhi
  rw [neg_sub_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hlo)),
    sub_le_iff_le_add']
  exact_mod_cast hhi

variable [Fintype α]

/-- Each class contributes its hit probability, including zero for an empty class. -/
theorem bern_card_image (U : Finset ℕ) (f : ℕ → α) (b : ℝ) :
    bern U b (fun S => ((S.image f).card : ℝ)) =
      ∑ y : α, (1 - (1 - b) ^ (U.filter fun x => f x = y).card) := by
  have h (y : α) : bern U b (fun S => if y ∈ S.image f then 1 else 0) =
      1 - (1 - b) ^ (U.filter fun x => f x = y).card := by
    rw [← bern_disjoint (filter_subset (fun x => f x = y) U) b, eq_sub_iff_add_eq,
      ← bern_add]
    refine (bern_congr U b (g := fun _ => 1) fun S hS => ?_).trans (bern_const U b 1)
    have he : Disjoint S (U.filter fun x => f x = y) ↔ y ∉ S.image f := by
      rw [disjoint_left]
      constructor
      · intro hd hy
        obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
        exact hd hx (mem_filter.mpr ⟨hS hx, hxy⟩)
      · intro hn x hx hy
        exact hn (mem_image.mpr ⟨x, hx, (mem_filter.mp hy).2⟩)
    simp only [he]
    by_cases hy : y ∈ S.image f <;> simp [hy]
  refine Eq.trans ?_ (sum_congr rfl fun y _ => h y)
  rw [← bern_sum]
  apply bern_congr
  intro S _
  rw [sum_boole, filter_mem_eq_inter, univ_inter]

/-- A uniform lower tail for the number of classes left after any further removals.
The set of removals may be chosen after seeing the sample. -/
theorem bern_card_image_sdiff_tail (U : Finset ℕ) (f : ℕ → α)
    {b t : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (ht : 0 ≤ t) :
    bern U b (fun S => if ∃ D : Finset ℕ, (((S \ D).image f).card : ℝ) + D.card + t ≤
        ∑ y : α, (1 - (1 - b) ^ (U.filter fun x => f x = y).card)
      then 1 else 0) ≤ Real.exp (-2 * t ^ 2 / U.card) := by
  let F := fun S : Finset ℕ => -((S.image f).card : ℝ)
  have hmean : bern U b F = -(∑ y : α, (1 - (1 - b) ^ (U.filter fun x => f x = y).card)) := by
    rw [← bern_card_image]
    simp [F, bern, sum_neg_distrib]
  refine le_trans (bern_mono U hb hb' ?_) (bounded_differences U F
    (fun S _ v _ => neg_card_image_lipschitz f S v) hb hb' ht)
  intro S _
  rw [hmean]
  split_ifs with h h' <;> try norm_num
  obtain ⟨D, hD⟩ := h
  have hc : ((S.image f).card : ℝ) ≤ ((S \ D).image f).card + (D.card : ℝ) := by
    exact_mod_cast card_image_le_sdiff_add S D f
  unfold F at h'
  linarith

/-- The same bound under the deletion law on any ambient host. Here `p` is the deletion
probability, so a class of size `m` is missed with probability `p ^ m`. -/
theorem prob_card_image_sdiff_tail {Ω U : Finset ℕ} (hU : U ⊆ Ω)
    (f : ℕ → α) (p : unitInterval) {t : ℝ} (ht : 0 ≤ t) :
    (deletionLaw Ω p).real {ω | ∃ D : Finset ℕ,
      ((((U \ deleted Ω ω) \ D).image f).card : ℝ) + D.card + t ≤
        ∑ y : α, (1 - (p : ℝ) ^ (U.filter fun x => f x = y).card)} ≤
      Real.exp (-2 * t ^ 2 / U.card) := by
  rw [prob_retained_event_eq_bern hU p (fun S => ∃ D : Finset ℕ,
    (((S \ D).image f).card : ℝ) + D.card + t ≤
      ∑ y : α, (1 - (p : ℝ) ^ (U.filter fun x => f x = y).card))]
  simpa only [sub_sub_cancel] using bern_card_image_sdiff_tail U f
    (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1) ht

end ErdosSwarm.Erdos530Marginal
