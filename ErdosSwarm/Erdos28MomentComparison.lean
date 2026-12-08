import ErdosSwarm.Erdos28RepresentationExcess

/-!
# Comparing power moments to weighted representation excess

At a target with at least four ordered representations, the power moment of
order `k ≥ 3` dominates the affine function of the weighted excess that agrees
with the moment at counts two and four. The only counts that can fall below
this comparison are zero, one and three. Missing sums account for zero.
The midpoint of each odd-count target lies in `A`. Every ordered pair of
these midpoints contributes to the first moment at the same cutoff.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset
open scoped Classical Pointwise

/-- Below any cutoff, the number of targets with odd representation count,
squared, is at most the total number of ordered representations. -/
theorem sq_card_odd_sumRep_le_sum (A : Set ℕ) (X : ℕ) :
    ((range X).filter (fun s => Odd (sumRep A s))).card ^ 2 ≤
      ∑ s ∈ range X, sumRep A s := by
  let D := (range X).filter (fun s => Odd (sumRep A s))
  have midpoint {s : ℕ} (hs : s ∈ D) : s < X ∧ Even s ∧ s / 2 ∈ A :=
    ⟨mem_range.mp (mem_filter.mp hs).1, (sumRep_odd_iff A s).mp (mem_filter.mp hs).2⟩
  have unique_midpoint : Set.InjOn (fun s : ℕ => s / 2) (D : Set ℕ) := by
    intro a ha b hb h
    exact (Nat.two_mul_div_two_of_even (midpoint ha).2.1).symm.trans <|
      (congrArg (2 * ·) h).trans (Nat.two_mul_div_two_of_even (midpoint hb).2.1)
  let total (p : ℕ × ℕ) := p.1 / 2 + p.2 / 2
  have hmaps : Set.MapsTo total ↑(D ×ˢ D) ↑(range X) := by
    rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    have haX := (midpoint ha).1
    have hbX := (midpoint hb).1
    exact mem_range.mpr (by dsimp [total]; omega)
  calc
    D.card ^ 2 = (D ×ˢ D).card := by rw [card_product, sq]
    _ = ∑ s ∈ range X, ((D ×ˢ D).filter (fun p => total p = s)).card :=
      card_eq_sum_card_fiberwise hmaps
    _ ≤ _ := by
      apply sum_le_sum
      intro s _
      rw [sumRep_def]
      apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1 / 2, p.2 / 2))
      · rintro ⟨a, b⟩ hp
        obtain ⟨hab, hs⟩ := mem_filter.mp hp
        obtain ⟨ha, hb⟩ := mem_product.mp hab
        exact mem_filter.mpr ⟨mem_antidiagonal.mpr hs, (midpoint ha).2.2, (midpoint hb).2.2⟩
      · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq heq
        obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp hp).1
        obtain ⟨hc, hd⟩ := mem_product.mp (mem_filter.mp hq).1
        change (a / 2, b / 2) = (c / 2, d / 2) at heq
        obtain ⟨hac, hbd⟩ := Prod.mk.inj heq
        exact Prod.ext (unique_midpoint ha hc hac) (unique_midpoint hb hd hbd)

/-- For counts `r ≥ 4`, the line through the values at two and four
lower-bounds the power moment as a function of `r * (r - 2)`. -/
theorem power_moment_comparison_of_four_le {k r : ℕ} (hk : 3 ≤ k) (hr : 4 ≤ r) :
    8 * 2 ^ k + (4 ^ k - 2 ^ k) * r * (r - 2) ≤ 8 * r ^ k := by
  have hpow : (2 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
  zify [hpow, show 2 ≤ r by omega]
  clear hpow
  have hr' : (4 : ℤ) ≤ r := by exact_mod_cast hr
  induction k, hk using Nat.le_induction with
  | base =>
    -- The cubic difference factors as 8 (r - 1)(r - 2)(r - 4).
    have hprod : (0 : ℤ) ≤ (r - 1) * (r - 2) * (r - 4) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    nlinarith only [hprod]
  | succ k hk ih =>
    -- After doubling the preceding inequality, it suffices to compare
    -- 4 r^k and 4^k r, since their difference is multiplied by 2 (r - 2).
    have hstep : (4 : ℤ) ^ k * r ≤ 4 * (r : ℤ) ^ k := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp only [pow_succ]
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hr' j)
        (by positivity : 0 ≤ 4 * (r : ℤ))
      linarith only [h]
    have hgain := mul_nonneg (by omega : (0 : ℤ) ≤ r - 2) (sub_nonneg.mpr hstep)
    simp only [pow_succ]
    linarith only [ih, hgain]

/-- A target has no ordered representations precisely when the sumset misses it. -/
theorem sumRep_eq_zero_iff_not_mem_add (A : Set ℕ) (s : ℕ) :
    sumRep A s = 0 ↔ s ∉ A + A := by
  rw [← not_iff_not, not_not]
  change sumRep A s ≠ 0 ↔ s ∈ A + A
  rw [← Nat.pos_iff_ne_zero, sumRep_def, card_pos]
  constructor
  · rintro ⟨⟨a, b⟩, hp⟩
    obtain ⟨hsum, ha, hb⟩ := mem_filter.mp hp
    exact Set.mem_add.mpr ⟨a, ha, b, hb, mem_antidiagonal.mp hsum⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), mem_filter.mpr ⟨mem_antidiagonal.mpr rfl, ha, hb⟩⟩

/-- Sum a scalar comparison with separate losses for missing and odd-count targets. -/
theorem sum_excess_comparison (A : Set ℕ) (X base slope oddLoss : ℕ) (f : ℕ → ℕ)
    (h : ∀ r, base + slope * (r * (r - 2)) ≤
      f r + (if r = 0 then base else 0) + (if Odd r then oddLoss else 0)) :
    base * X + slope * representationExcessMass A X ≤
      (∑ s ∈ range X, f (sumRep A s)) + base * ((range X).filter (· ∉ A + A)).card +
        oddLoss * ((range X).filter (fun s => Odd (sumRep A s))).card := by
  have hsum := sum_le_sum (s := range X) fun s _ => h (sumRep A s)
  simp_rw [sumRep_eq_zero_iff_not_mem_add] at hsum
  simpa only [representationExcessMass, sum_add_distrib, ← mul_sum, ← sum_filter,
    sum_const, card_range, smul_eq_mul, Nat.mul_comm X base, Nat.mul_comm _ base,
    Nat.mul_comm _ oddLoss] using hsum

/-- Finite comparison at every power `k ≥ 3`. The error counts missing sums
and targets with an odd representation count, both below the original cutoff. -/
theorem power_moment_comparison (A : Set ℕ) (X k : ℕ) (hk : 3 ≤ k) :
    8 * 2 ^ k * X + (4 ^ k - 2 ^ k) * representationExcessMass A X ≤
      8 * (∑ s ∈ range X, sumRep A s ^ k) +
        8 * 2 ^ k * ((range X).filter (· ∉ A + A)).card +
        8 * 4 ^ k * ((range X).filter (fun s => Odd (sumRep A s))).card := by
  rw [mul_sum]
  apply sum_excess_comparison A X (8 * 2 ^ k) (4 ^ k - 2 ^ k) (8 * 4 ^ k) (fun r => 8 * r ^ k)
  intro r
  by_cases hr : 4 ≤ r
  · have h := power_moment_comparison_of_four_le hk hr
    rw [mul_assoc (4 ^ k - 2 ^ k)] at h
    omega
  have hpow : (2 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> norm_num [Nat.odd_iff] <;> omega

/-- At order two, subtracting the weighted excess leaves `2r ≥ 4` for
`r ≥ 2`. A missing sum or a single representation covers the shortfall. -/
theorem square_moment_comparison (A : Set ℕ) (X : ℕ) :
    4 * X + representationExcessMass A X ≤ (∑ s ∈ range X, sumRep A s ^ 2) +
      4 * ((range X).filter (· ∉ A + A)).card +
      3 * ((range X).filter (fun s => Odd (sumRep A s))).card := by
  simpa only [one_mul] using sum_excess_comparison A X 4 1 3 (· ^ 2) (by
    intro r
    by_cases hr : 2 ≤ r
    · have h : 4 + r * (r - 2) ≤ r ^ 2 := by
        zify [hr]
        linarith only [show (2 : ℤ) ≤ r by exact_mod_cast hr]
      omega
    · rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> decide)

end ErdosSwarm.Erdos28
