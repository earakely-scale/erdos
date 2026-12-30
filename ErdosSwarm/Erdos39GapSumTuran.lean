import ErdosSwarm.Erdos30Turan
import Mathlib.Data.Nat.Nth

/-!
# The span of consecutive gaps in an infinite Sidon set (Erdős Problem 39)

Translate the endpoints of the gaps so that the first point is 1. The
Erdős–Turán bound from Problem 30 then applies to an interval whose length
is one more than the total span.
-/

namespace ErdosSwarm.Erdos39

open Finset

/-- The Erdős–Turán bound for a block of `k` consecutive gaps starting at any index `n`. -/
theorem le_sqrt_add_rpow_nth_add_sub_nth_of_isSidon {A : Set ℕ} (hA : IsSidon A)
    (hi : A.Infinite) (n k : ℕ) :
    (k : ℝ) ≤ √((Nat.nth (· ∈ A) (n + k) - Nat.nth (· ∈ A) n + 1 : ℕ) : ℝ) +
      ((Nat.nth (· ∈ A) (n + k) - Nat.nth (· ∈ A) n + 1 : ℕ) : ℝ) ^ (4⁻¹ : ℝ) := by
  let a := Nat.nth (· ∈ A)
  have ha : StrictMono a := Nat.nth_strictMono hi
  have hmem : ∀ i, a i ∈ A := Nat.nth_mem_of_infinite hi
  let g (i : ℕ) := a (n + i) - a n + 1
  have hshift (i : ℕ) : g i + a n = a (n + i) + 1 := by
    have := ha.monotone (Nat.le_add_right n i)
    unfold g
    omega
  have hg : StrictMono g := by
    intro i j hij
    have := ha (Nat.add_lt_add_left hij n)
    have := hshift i
    have := hshift j
    omega
  let S := (range (k + 1)).image g
  have hcard : S.card = k + 1 :=
    (card_image_of_injective _ hg.injective).trans (card_range _)
  have hsub : S ⊆ Icc 1 (g k) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨Nat.succ_pos _, hg.monotone (Nat.le_of_lt_succ (mem_range.mp hi))⟩
  have hsidon : IsSidon (S : Set ℕ) := by
    simp only [S, coe_image]
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ _ ⟨u, _, rfl⟩ _ ⟨v, _, rfl⟩ hsum
    have := hshift i
    have := hshift j
    have := hshift u
    have := hshift v
    have heq : a (n + i) + a (n + u) = a (n + j) + a (n + v) := by omega
    have := hA _ (hmem (n + i)) _ (hmem (n + j)) _ (hmem (n + u)) _ (hmem (n + v)) heq
    omega
  have h := Erdos30.card_le_sqrt_add_quarter_of_pos (Nat.succ_pos _) hsub hsidon
  rw [hcard, Nat.cast_add, Nat.cast_one] at h
  exact le_of_add_le_add_right h

end ErdosSwarm.Erdos39
