import ErdosSwarm

/-! Root-import checks for the small-prime part in the divisor-window estimate. -/

namespace CheckSmallPrimePart

open Finset ErdosSwarm.Erdos955

example (X Y : ℕ) (hY : 1 ≤ Y) :
    ∑ n ∈ Ioc 0 X, Real.log (smallPrimePart Y n) ≤ 4 * X * Real.log Y :=
  sum_log_smallPrimePart_le X hY

example (X Y : ℕ) (hY : 1 ≤ Y) {T : ℝ} (hT : 0 < T) :
    (((Ioc 0 X).filter fun n => T < Real.log (smallPrimePart Y n)).card : ℝ) ≤
      4 * X * Real.log Y / T :=
  card_filter_log_smallPrimePart_gt_le X hY hT

example {Y d n : ℕ} (hdn : d ∣ n) (hn : 0 < n) : smallPrimePart Y d ∣ smallPrimePart Y n :=
  smallPrimePart_dvd_of_dvd hdn hn

example {Y d : ℕ} (hd : 0 < d) (h : ∀ p : ℕ, p.Prime → p ∣ d → p ≤ Y) :
    smallPrimePart Y d = d :=
  smallPrimePart_eq_self hd h

example (n : ℕ) : smallPrimePart 1 n = 1 := by simp

example (X : ℕ) {T : ℝ} (hT : 0 < T) :
    ((Ioc 0 X).filter fun n => T < Real.log (smallPrimePart 1 n)) = ∅ := by
  simp [not_lt_of_ge hT.le]

-- 180 = 2² · 3² · 5. The cutoff includes a prime precisely at its own value.
example : smallPrimePart 2 180 = 4 := by decide +kernel
example : smallPrimePart 3 180 = 36 := by decide +kernel
example : smallPrimePart 5 180 = 180 := by decide +kernel

-- At equality the strict tail omits the input.
example : 180 ∉ (Ioc 0 180).filter (fun n => Real.log 4 < Real.log (smallPrimePart 2 n)) := by
  simp [show smallPrimePart 2 180 = 4 by decide +kernel]

-- The divisor 45 exceeds the entire 3-smooth part of 180.
example : ∃ p : ℕ, p.Prime ∧ p ∣ 45 ∧ 3 < p :=
  exists_prime_dvd_of_smallPrimePart_lt (n := 180) (by decide) (by decide) (by decide +kernel)

#print axioms sum_log_smallPrimePart_le
#print axioms card_filter_log_smallPrimePart_gt_le
#print axioms smallPrimePart_dvd_of_dvd
#print axioms smallPrimePart_eq_self
#print axioms exists_prime_dvd_of_smallPrimePart_lt

end CheckSmallPrimePart
