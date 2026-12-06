import ErdosSwarm.Erdos955CoprimeCofactor
import ErdosSwarm.Erdos955PrimeDivisorSieve
import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Aliquot values of squares and even aliquot values of odd inputs

Scaling the proper divisors gives `a * s a ≤ s (a ^ 2)`. Hence the values
`s (a ^ 2) < X` come from bases with small aliquot sum or from a short initial interval.
The finite-target preimage theorem makes the first part negligible.
For odd inputs, an even aliquot sum forces all prime exponents to be even.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped ArithmeticFunction.sigma Classical Topology

/-- The scaled proper divisors of a positive integer miss the divisor `1`
whenever the scale is greater than one. -/
theorem mul_s_lt_s_mul {k a : ℕ} (hk : 1 < k) (ha : 0 < a) : k * s a < s (k * a) := by
  have hk₀ : 0 < k := Nat.zero_lt_one.trans hk
  rw [s_eq_sum_properDivisors, s_eq_sum_properDivisors, mul_sum]
  calc
    _ = ∑ d ∈ a.properDivisors.image (k * ·), d :=
      (sum_image (f := id) (mul_right_injective₀ hk₀.ne').injOn).symm
    _ < _ := by
      refine sum_lt_sum_of_subset (i := 1) ?_ ?_ ?_ (by decide) (fun j _ _ => Nat.zero_le j)
      · intro d hd
        obtain ⟨e, he, rfl⟩ := mem_image.mp hd
        obtain ⟨hea, hlt⟩ := Nat.mem_properDivisors.mp he
        exact Nat.mem_properDivisors.mpr
          ⟨Nat.mul_dvd_mul_left k hea, Nat.mul_lt_mul_of_pos_left hlt hk₀⟩
      · exact Nat.one_mem_properDivisors_iff_one_lt.mpr (hk.trans_le (Nat.le_mul_of_pos_right k ha))
      · intro h
        obtain ⟨e, _, he⟩ := mem_image.mp h
        exact (Nat.not_dvd_of_pos_of_lt Nat.one_pos hk) (he ▸ dvd_mul_right k e)

/-- For positive `k`, each scaled proper divisor contributes to `s (k * a)`.
The inequality also holds at `k = 0`. -/
theorem mul_s_le_s_mul (k a : ℕ) : k * s a ≤ s (k * a) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [s_eq_sum_properDivisors]
  rcases k with _ | (_ | k)
  · simp
  · simp
  · exact (mul_s_lt_s_mul (by omega) ha).le

/-- At an odd input an even aliquot sum forces the input to be a square. -/
theorem isSquare_of_odd_of_even_s {n : ℕ} (hn : Odd n) (hs : Even (s n)) : IsSquare n := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hsum : Odd (∑ d ∈ n.divisors, d) := by
    rw [← ArithmeticFunction.sigma_one_apply, sigma_one_eq_s_add]
    exact hs.add_odd hn
  have hcard := (odd_sum_iff_odd_card_odd (s := n.divisors) id).mp hsum
  change Odd (n.divisors.filter Odd).card at hcard
  rw [filter_true_of_mem (fun d hd => hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd)),
    Nat.card_divisors hn0] at hcard
  rw [Nat.prod_primeFactors_pow_factorization hn0]
  apply isSquare_prod
  intro p hp
  have hpodd := hcard.of_dvd_nat (dvd_prod_of_mem (fun q => n.factorization q + 1) hp)
  exact (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hpodd)).isSquare_pow p

/-- Every value `s (a ^ 2) < X` already occurs at a base strictly below `X`. -/
theorem aliquot_square_values_lt_eq (X : ℕ) :
    (range X).filter (· ∈ Set.range (fun a : ℕ => s (a ^ 2))) =
      ((range X).image (fun a => s (a ^ 2))).filter (· < X) := by
  ext y
  simp only [mem_filter, mem_range, mem_image, Set.mem_range]
  constructor
  · rintro ⟨hy, a, rfl⟩
    refine ⟨?_, hy⟩
    by_cases ha : 1 < a
    · have hscale := (Nat.le_mul_of_pos_right a (s_pos_of_one_lt ha)).trans (mul_s_le_s_mul a a)
      exact ⟨a, (by simpa [pow_two] using hscale : a ≤ s (a ^ 2)).trans_lt hy, rfl⟩
    · refine ⟨0, (Nat.zero_le _).trans_lt hy, ?_⟩
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> decide
  · rintro ⟨⟨a, _, rfl⟩, hy⟩
    exact ⟨hy, a, rfl⟩

/-- The number of distinct values `s (a ^ 2) < X` is bounded by the number of
bases below `X` with aliquot sum at most `T`, plus at most `X / (T + 1)`. -/
theorem card_aliquot_square_values_lt_le (X T : ℕ) :
    ((range X).filter (· ∈ Set.range (fun a : ℕ => s (a ^ 2)))).card ≤
      ((range X).filter (fun a => s a ≤ T)).card + X / (T + 1) := by
  let f (a : ℕ) := s (a ^ 2)
  let small := (range X).filter (fun a => s a ≤ T)
  let short := Ioc 0 (X / (T + 1))
  rw [aliquot_square_values_lt_eq]
  have hsub : ((range X).image f).filter (· < X) ⊆ small.image f ∪ short.image f := by
    intro y hy
    obtain ⟨hy, hyX⟩ := mem_filter.mp hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    by_cases hsmall : s a ≤ T
    · exact mem_union_left _ (mem_image_of_mem f (mem_filter.mpr ⟨ha, hsmall⟩))
    · apply mem_union_right
      apply mem_image_of_mem
      apply mem_Ioc.mpr
      constructor
      · by_contra! ha
        simp [Nat.eq_zero_of_le_zero ha, _root_.Erdos955.s] at hsmall
      · apply (Nat.le_div_iff_mul_le (Nat.succ_pos T)).mpr
        calc
          a * (T + 1) ≤ a * s a := Nat.mul_le_mul_left _ (by omega)
          _ ≤ f a := by simpa [f, pow_two] using mul_s_le_s_mul a a
          _ ≤ X := hyX.le
  calc
    _ ≤ (small.image f ∪ short.image f).card := card_le_card hsub
    _ ≤ (small.image f).card + (short.image f).card := card_union_le _ _
    _ ≤ small.card + short.card := Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp [short, small]

/-- The range of the aliquot sum restricted to squares has natural density zero. -/
theorem hasDensity_zero_range_aliquot_sq :
    (Set.range (fun a : ℕ => s (a ^ 2))).HasDensity 0 := by
  apply tendsto_order.2
  refine ⟨fun b hb => .of_forall fun X => hb.trans_le (by positivity), ?_⟩
  intro ε hε
  obtain ⟨T, hT⟩ := exists_nat_gt (2 / ε)
  have hTpos : (0 : ℝ) < T + 1 := by positivity
  have hfrac : 1 / (T + 1 : ℝ) < ε / 2 := by
    apply (div_lt_iff₀ hTpos).mpr
    have := (div_lt_iff₀ hε).mp hT
    nlinarith
  have hsmall := preimage_hasDensity_zero_of_finite (Set.finite_Iic T)
  filter_upwards [hsmall.eventually_lt_const (half_pos hε), eventually_gt_atTop (0 : ℕ)]
    with X hsmallX hX
  have hXpos : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hquot : (↑(X / (T + 1)) : ℝ) / X ≤ 1 / (T + 1 : ℝ) := by
    apply (div_le_div_iff₀ hXpos hTpos).mpr
    rw [one_mul]
    exact_mod_cast Nat.div_mul_le_self X (T + 1)
  rw [partialDensity_eq_filter] at hsmallX ⊢
  change (((range X).filter (fun a => s a ≤ T)).card : ℝ) / X < ε / 2 at hsmallX
  have hcard := Nat.cast_le (α := ℝ).mpr (card_aliquot_square_values_lt_le X T)
  rw [Nat.cast_add] at hcard
  exact (div_le_div_of_nonneg_right hcard hXpos.le).trans_lt (by rw [add_div]; linarith)

/-- The even outputs of odd inputs under the aliquot sum have natural density zero. -/
theorem hasDensity_zero_even_aliquot_of_odd :
    {y : ℕ | Even y ∧ ∃ n, Odd n ∧ s n = y}.HasDensity 0 := by
  apply hasDensity_zero_of_arbitrarily_small_supersets
  intro ε hε
  refine ⟨_, 0, ?_, hasDensity_zero_range_aliquot_sq, hε⟩
  rintro y ⟨hy, n, hn, rfl⟩
  obtain ⟨a, rfl⟩ := (isSquare_iff_exists_sq n).mp (isSquare_of_odd_of_even_s hn hy)
  exact ⟨a, rfl⟩

end ErdosSwarm.Erdos955
