import ErdosSwarm

/-! # Square values and even outputs of odd aliquot inputs -/

namespace CheckAliquotSquares

open Finset ErdosSwarm.Erdos955
open Erdos955 (s)
open scoped Classical

example (k a : ℕ) : k * s a ≤ s (k * a) := mul_s_le_s_mul k a

example {n : ℕ} (hn : Odd n) (hs : Even (s n)) : IsSquare n :=
  isSquare_of_odd_of_even_s hn hs

example (X T : ℕ) : ((range X).filter (· ∈ Set.range (fun a : ℕ => s (a ^ 2)))).card ≤
    ((range X).filter (fun a => s a ≤ T)).card + X / (T + 1) :=
  card_aliquot_square_values_lt_le X T

example : (Set.range (fun a : ℕ => s (a ^ 2))).HasDensity 0 :=
  hasDensity_zero_range_aliquot_sq

example : {y : ℕ | Even y ∧ ∃ n, Odd n ∧ s n = y}.HasDensity 0 :=
  hasDensity_zero_even_aliquot_of_odd

example : s 0 = 0 ∧ s 1 = 0 ∧ s 15 = 9 ∧ s (3 ^ 2) = 4 ∧ s (9 ^ 2) = 40 := by
  decide +kernel

-- Scaling can give a strict inequality at noncoprime factors.
example : 3 * s 9 = 12 ∧ s (3 * 9) = 13 := by decide +kernel

example : (range 0).filter (· ∈ Set.range (fun a : ℕ => s (a ^ 2))) = ∅ := by simp

example : (range 1).filter (· ∈ Set.range (fun a : ℕ => s (a ^ 2))) = {0} := by
  rw [aliquot_square_values_lt_eq]
  decide +kernel

example : (range 8).filter (· ∈ Set.range (fun a : ℕ => s (a ^ 2))) = {0, 3, 4, 6} := by
  rw [aliquot_square_values_lt_eq]
  decide +kernel

private theorem square_values_nine :
    (range 9).filter (· ∈ Set.range (fun a : ℕ => s (a ^ 2))) = {0, 3, 4, 6, 8} := by
  rw [aliquot_square_values_lt_eq]
  decide +kernel

-- The positive even values below nine have odd witnesses 9, 25 and 49.
example : (range 9).filter (fun y => Even y ∧ ∃ n, Odd n ∧ s n = y) = {0, 4, 6, 8} := by
  ext y
  constructor
  · intro hy
    obtain ⟨hyX, he, n, hn, rfl⟩ := mem_filter.mp hy
    obtain ⟨a, ha⟩ := (isSquare_iff_exists_sq n).mp (isSquare_of_odd_of_even_s hn he)
    have hs : s n ∈ (range 9).filter (· ∈ Set.range (fun a : ℕ => s (a ^ 2))) :=
      mem_filter.mpr ⟨hyX, a, by rw [ha]⟩
    rw [square_values_nine] at hs
    rw [← (by decide : ({0, 3, 4, 6, 8} : Finset ℕ).filter Even = {0, 4, 6, 8})]
    exact mem_filter.mpr ⟨hs, he⟩
  · intro hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨by decide, by decide, 1, by decide, by decide +kernel⟩
    · exact mem_filter.mpr ⟨by decide, by decide, 9, by decide, by decide +kernel⟩
    · exact mem_filter.mpr ⟨by decide, by decide, 25, by decide, by decide +kernel⟩
    · exact mem_filter.mpr ⟨by decide, by decide, 49, by decide, by decide +kernel⟩

#print axioms mul_s_le_s_mul
#print axioms isSquare_of_odd_of_even_s
#print axioms aliquot_square_values_lt_eq
#print axioms card_aliquot_square_values_lt_le
#print axioms hasDensity_zero_range_aliquot_sq
#print axioms hasDensity_zero_even_aliquot_of_odd

end CheckAliquotSquares
