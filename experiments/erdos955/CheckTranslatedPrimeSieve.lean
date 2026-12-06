import ErdosSwarm

/-! Root-import checks for the translated prime sieve used in Erdős problem 955. -/

namespace CheckTranslatedPrimeSieve

open ErdosSwarm.Erdos955 Finset

-- The constants are fixed before choosing the location, length or prime threshold.
example : ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℕ, 2 ≤ Y₀ ∧ ∀ u H Y : ℕ, Y₀ ≤ Y →
    (((Ioc u (u + H)).filter fun p => p.Prime ∧ Y < p).card : ℝ) ≤
      C * ((H : ℝ) / Real.log Y + Real.sqrt Y) := by
  obtain ⟨C, hC, Y₀, hY₀, hbound⟩ := exists_prime_translated_interval_bound
  exact ⟨C, hC, Y₀, hY₀, fun u H Y hY => hbound Y hY u H⟩

example (u H : ℕ) {Y : ℕ} (hY : 2 ≤ Y) :
    (((Ioc u (u + H)).filter fun p => p.Prime ∧ Y < p).card : ℝ) ≤
      16 * H / Real.log Y + Real.sqrt Y :=
  card_prime_translated_interval_le hY u H

example (u Y : ℕ) : ((Ioc u (u + 0)).filter fun p => p.Prime ∧ Y < p) = ∅ := by simp

-- The start 5 is excluded and the endpoint 11 is included. Raising the
-- threshold first removes 7, then 11 itself.
example : ((Ioc 5 (5 + 6)).filter fun p => p.Prime ∧ 2 < p) = {7, 11} := by decide +kernel
example : ((Ioc 5 (5 + 6)).filter fun p => p.Prime ∧ 7 < p) = {11} := by decide +kernel
example : ((Ioc 5 (5 + 6)).filter fun p => p.Prime ∧ 11 < p) = ∅ := by decide +kernel

-- The rough-number estimate also counts composite survivors, such as 25.
private theorem rough_three (n : ℕ) :
    (∀ p : ℕ, p.Prime → p ≤ 3 → ¬p ∣ n) ↔ ¬2 ∣ n ∧ ¬3 ∣ n := by
  refine ⟨fun h => ⟨h 2 (by decide) (by decide), h 3 (by decide) le_rfl⟩, ?_⟩
  rintro ⟨h₂, h₃⟩ p hp hle
  have hp₂ := hp.two_le
  rcases (by omega : p = 2 ∨ p = 3) with rfl | rfl <;> assumption

open scoped Classical in
example :
    ((Ioc 20 (20 + 6)).filter fun n => ∀ p : ℕ, p.Prime → p ≤ 3 → ¬p ∣ n) = {23, 25} := by
  classical
  ext n
  simp only [mem_filter, rough_three]
  have hs : ((Ioc 20 (20 + 6)).filter fun m => ¬2 ∣ m ∧ ¬3 ∣ m) = {23, 25} := by
    decide +kernel
  simpa only [mem_filter] using Finset.ext_iff.mp hs n

open scoped Classical in
example (u H : ℕ) :
    (((Ioc u (u + H)).filter fun n => ∀ p : ℕ, p.Prime → p ≤ 3 → ¬p ∣ n).card : ℝ) ≤
      2 * H / Real.log 4 + (3 : ℝ) ^ 4 := by
  simpa only [Nat.cast_ofNat, show (3 : ℝ) + 1 = 4 by norm_num] using
    card_rough_translated_interval_le (by decide : 1 ≤ 3) u H

#print axioms card_rough_translated_interval_le
#print axioms card_prime_translated_interval_le
#print axioms exists_prime_translated_interval_bound

end CheckTranslatedPrimeSieve
