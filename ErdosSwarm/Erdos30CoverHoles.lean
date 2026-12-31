import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

/-!
# Uncovered points of a family of translates

A lower bound for covers missing exactly one point also controls the number
of holes when there are several. If no one translate covers all holes, we
can count twice the shortfall. This uses only incidences, and applies to
the one-point hypothesis in Singer.lean.
-/

namespace ErdosSwarm.Erdos30

open Finset

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- Points missed by the translates S − t for t in T. -/
def coverHoles (S T : Finset A) : Finset A :=
  univ.filter fun x => ∀ t ∈ T, x + t ∉ S

theorem mem_coverHoles {S T : Finset A} {x : A} :
    x ∈ coverHoles S T ↔ ∀ t ∈ T, x + t ∉ S := by
  simp [coverHoles]

variable {S : Finset A} {B : ℕ}

private theorem separate_holes (hS : IsSidon (S : Set A)) (hk : 2 ≤ S.card)
    (x z : A) (hne : x ≠ z) : ∃ t, x + t ∈ S ∧ z + t ∉ S := by
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hk
  by_contra! h
  have hs (a : A) (ha : a ∈ S) := h (a-x) (by rwa [add_sub_cancel])
  rcases hS _ hu _ hv _ (hs v hv) _ (hs u hu) (by abel) with hh | hh
  · exact huv hh.1
  · exact hne (add_right_cancel (show x + (u-x) = z + (u-x) by
      rw [add_sub_cancel]; exact hh.1))

/-- Cover all holes but one, spending at most one translate per extra hole. -/
theorem coverHoles_bound (hS : IsSidon (S : Set A)) (hk : 2 ≤ S.card)
    (hc : ∀ (T : Finset A) (z : A), (∀ x, (∀ t ∈ T, x + t ∉ S) ↔ x = z) → B ≤ T.card)
    (T : Finset A) (hn : (coverHoles S T).Nonempty) :
    B + 1 ≤ T.card + (coverHoles S T).card := by
  obtain ⟨z, hz⟩ := hn
  let R := (coverHoles S T).erase z
  choose! f hf hg using fun x (hx : x ∈ R) => separate_holes hS hk x z (mem_erase.mp hx).1
  have h := hc (T ∪ R.image f) z (by
    intro x
    constructor
    · intro h
      by_contra hne
      have hx : x ∈ R := mem_erase.mpr ⟨hne, mem_coverHoles.mpr
        fun t ht => h t (mem_union_left _ ht)⟩
      exact h (f x) (mem_union_right _ (mem_image_of_mem f hx)) (hf x hx)
    · rintro rfl t ht
      rcases mem_union.mp ht with ht | ht
      · exact mem_coverHoles.mp hz t ht
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
        exact hg y hy)
  have hr : R.card + 1 = (coverHoles S T).card := card_erase_add_one hz
  have := card_union_le T (R.image f)
  have hi : (R.image f).card ≤ R.card := card_image_le
  omega

private theorem holes_insert (S T : Finset A) (t : A) :
    coverHoles S (insert t T) = (coverHoles S T).filter fun x => x + t ∉ S := by
  ext x
  simp [mem_coverHoles, and_comm]

/-- If the holes are not collinear, their number is at least twice the
shortfall from the cost of a cover missing just one point. -/
theorem coverHoles_bound_of_noncollinear (hS : IsSidon (S : Set A)) (hk : 2 ≤ S.card)
    (hd : ∀ d : A, ∃ a ∈ S, ∃ b ∈ S, a - b = d)
    (hc : ∀ (T : Finset A) (z : A), (∀ x, (∀ t ∈ T, x + t ∉ S) ↔ x = z) → B ≤ T.card)
    (T : Finset A) (hn : ∀ t, ∃ x ∈ coverHoles S T, x + t ∉ S) :
    2 * B ≤ 2 * T.card + (coverHoles S T).card := by
  induction h : (coverHoles S T).card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    obtain ⟨x, hx, -⟩ := hn 0
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨y, hy, hya⟩ := hn (a-x)
    have hne : x ≠ y := by rintro rfl; exact hya (by rwa [add_sub_cancel])
    obtain ⟨u, hu, v, hv, huv⟩ := hd (x-y)
    let t := v-y
    have htwo : 2 ≤ ((coverHoles S T).filter fun w => w + t ∈ S).card := by
      refine one_lt_card.mpr ⟨x, mem_filter.mpr ⟨hx, ?_⟩, y, mem_filter.mpr ⟨hy, ?_⟩, hne⟩
      · rw [show x + t = u by unfold t; rw [sub_eq_iff_eq_add.mp huv]; abel]
        exact hu
      · simpa [t] using hv
    have hdrop : (coverHoles S (insert t T)).card + 2 ≤ n := by
      rw [holes_insert]
      have := card_filter_add_card_filter_not (s := coverHoles S T) (fun w => w + t ∈ S)
      omega
    have hsize := card_insert_le t T
    by_cases hnc : ∀ s, ∃ w ∈ coverHoles S (insert t T), w + s ∉ S
    · have := ih _ (by omega : (coverHoles S (insert t T)).card < n) _ hnc rfl
      omega
    · push Not at hnc
      obtain ⟨s, hs⟩ := hnc
      have bound (r : A) : B ≤ T.card + (coverHoles S (insert r T)).card := by
        obtain ⟨w, hw, hw'⟩ := hn r
        have hm : w ∈ coverHoles S (insert r T) := by
          rw [holes_insert]; exact mem_filter.mpr ⟨hw, hw'⟩
        have := coverHoles_bound hS hk hc _ ⟨w, hm⟩
        have := card_insert_le r T
        omega
      have ht := bound t
      have hs' := bound s
      have hsub : coverHoles S (insert t T) ⊆ (coverHoles S T).filter fun w => w + s ∈ S := by
        intro w hw
        refine mem_filter.mpr ⟨?_, hs w hw⟩
        rw [holes_insert] at hw
        exact (mem_filter.mp hw).1
      have := card_le_card hsub
      rw [holes_insert] at hs'
      have := card_filter_add_card_filter_not (s := coverHoles S T) (fun w => w + s ∈ S)
      omega

end ErdosSwarm.Erdos30
