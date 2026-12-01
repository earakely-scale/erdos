import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Card

/-!
# Counting for Erdős Problem 28

Each represented natural number up to `N` is the sum of an unordered pair, with repetition
allowed, from the initial segment of the basis.
-/

open scoped Pointwise

namespace ErdosSwarm.Erdos28

/-- The initial segment of a cofinite additive basis has enough unordered pairs to cover all
integers up to `N`, after subtracting the total number of exceptions. -/
theorem initialSegment_choose_bound (A : Set ℕ) (h : (A + A)ᶜ.Finite) (N : ℕ) :
    N + 1 ≤ ((A ∩ Set.Iic N).ncard + 1).choose 2 + (A + A)ᶜ.ncard := by
  classical
  have hfinite : (A ∩ Set.Iic N).Finite := (Set.finite_Iic N).subset Set.inter_subset_right
  let segment := hfinite.toFinset
  let pairSum : Sym2 ℕ → ℕ := Sym2.lift ⟨(· + ·), Nat.add_comm⟩
  have hcover : Finset.range (N + 1) ⊆ segment.sym2.image pairSum ∪ h.toFinset := by
    intro n hn
    have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    rw [Finset.mem_union]
    by_cases hmem : n ∈ A + A
    · obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hmem
      left
      apply Finset.mem_image.mpr
      refine ⟨s(a, b), Finset.mk_mem_sym2_iff.mpr ⟨?_, ?_⟩, rfl⟩
      · exact hfinite.mem_toFinset.mpr ⟨ha, Nat.le_trans (Nat.le_add_right _ _) hnN⟩
      · exact hfinite.mem_toFinset.mpr ⟨hb, Nat.le_trans (Nat.le_add_left _ _) hnN⟩
    · exact Or.inr (h.mem_toFinset.mpr hmem)
  calc
    N + 1 = (Finset.range (N + 1)).card := (Finset.card_range _).symm
    _ ≤ (segment.sym2.image pairSum ∪ h.toFinset).card := Finset.card_le_card hcover
    _ ≤ (segment.sym2.image pairSum).card + h.toFinset.card := Finset.card_union_le _ _
    _ ≤ segment.sym2.card + h.toFinset.card := Nat.add_le_add_right Finset.card_image_le _
    _ = ((A ∩ Set.Iic N).ncard + 1).choose 2 + (A + A)ᶜ.ncard := by
      rw [Finset.card_sym2, Set.ncard_eq_toFinset_card _ hfinite, Set.ncard_eq_toFinset_card _ h]

/-- The square of the size of the initial segment plus the total number of exceptions bounds
the number of integers up to `N`. -/
theorem initialSegment_sq_bound (A : Set ℕ) (h : (A + A)ᶜ.Finite) (N : ℕ) :
    N + 1 ≤ (A ∩ Set.Iic N).ncard ^ 2 + (A + A)ᶜ.ncard := by
  have choose_le_sq (m : ℕ) : (m + 1).choose 2 ≤ m ^ 2 := by
    rcases m with _ | m
    · decide
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    apply Nat.div_le_of_le_mul
    rw [pow_two]
    calc
      (m + 1 + 1) * (m + 1) ≤ (2 * (m + 1)) * (m + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((m + 1) * (m + 1)) := by ac_rfl
  exact (initialSegment_choose_bound A h N).trans (Nat.add_le_add_right (choose_le_sq _) _)

end ErdosSwarm.Erdos28
