import ErdosSwarm

/-! # Prime-free intervals `(x, x + c log x]` start at a positive lower density of `x` -/

open Filter Finset Real

namespace ErdosSwarm.Erdos5

open scoped Classical

/-- `primeFreeStarts c` is the displayed set: no prime `p > x` has `p ≤ x + c log x`. -/
example (c : ℝ) :
    primeFreeStarts c = {x : ℕ | ∀ p : ℕ, p.Prime → x < p → (x : ℝ) + c * Real.log x < p} :=
  rfl

/-- Transfer: mean excess above `b > c` gives positive lower density. -/
example {c b a : ℝ} (hc : 0 ≤ c) (hcb : c < b) (ha : 0 < a)
    (hexc : ∀ᶠ N : ℕ in atTop,
      a * N ≤ ∑ n ∈ range N, max (_root_.Erdos5.normalizedGap n - b) 0) :
    0 < ({x : ℕ | ∀ p : ℕ, p.Prime → x < p → (x : ℝ) + c * Real.log x < p}).lowerDensity
      Set.univ :=
  lowerDensity_primeFreeStarts_pos_of_sum_le hc hcb ha hexc

/-- Transfer, as an eventual linear lower bound on the literal counts. -/
example {c b a : ℝ} (hc : 0 ≤ c) (hcb : c < b) (ha : 0 < a)
    (hexc : ∀ᶠ N : ℕ in atTop,
      a * N ≤ ∑ n ∈ range N, max (_root_.Erdos5.normalizedGap n - b) 0) :
    ∃ θ > (0 : ℝ), ∀ᶠ x : ℕ in atTop, θ * x ≤
      (((range x).filter
        (fun y => ∀ p : ℕ, p.Prime → y < p → (y : ℝ) + c * Real.log y < p)).card : ℝ) :=
  exists_pos_eventually_mul_le_card_primeFreeStarts_of_sum_le hc hcb ha hexc

/-- Unconditional: for some `c > 1`, positive lower density. -/
example : ∃ c > (1 : ℝ),
    0 < ({x : ℕ | ∀ p : ℕ, p.Prime → x < p → (x : ℝ) + c * Real.log x < p}).lowerDensity
      Set.univ :=
  exists_one_lt_lowerDensity_primeFreeStarts_pos

/-- Unconditional, literal counts, for some `c > 1`. -/
example : ∃ c > (1 : ℝ), ∃ θ > (0 : ℝ), ∀ᶠ x : ℕ in atTop, θ * x ≤
    (((range x).filter
      (fun y => ∀ p : ℕ, p.Prime → y < p → (y : ℝ) + c * Real.log y < p)).card : ℝ) :=
  exists_one_lt_pos_eventually_mul_le_card_primeFreeStarts

/-- The case `c = 1`, as a lower density. -/
example : 0 < ({x : ℕ | ∀ p : ℕ, p.Prime → x < p → (x : ℝ) + Real.log x < p}).lowerDensity
    Set.univ := by
  simpa only [primeFreeStarts, one_mul] using lowerDensity_primeFreeStarts_one_pos

/-- The case `c = 1`, literal counts. -/
example : ∃ θ > (0 : ℝ), ∀ᶠ x : ℕ in atTop, θ * x ≤
    (((range x).filter
      (fun y => ∀ p : ℕ, p.Prime → y < p → (y : ℝ) + Real.log y < p)).card : ℝ) := by
  simpa only [one_mul] using exists_pos_eventually_mul_le_card_primeFreeStarts_one

/-- The density statement and the literal-count statement are equivalent for a fixed `c`:
a linear lower bound on the counts gives positive lower density, and positive lower density
gives a linear lower bound at every large cutoff. -/
example (c : ℝ) :
    0 < (primeFreeStarts c).lowerDensity Set.univ ↔
      ∃ θ > (0 : ℝ), ∀ᶠ x : ℕ in atTop, θ * x ≤
        (((range x).filter
          (fun y => ∀ p : ℕ, p.Prime → y < p → (y : ℝ) + c * Real.log y < p)).card : ℝ) := by
  constructor
  · intro h
    refine ⟨(primeFreeStarts c).lowerDensity Set.univ / 2, half_pos h, ?_⟩
    have hlt : (primeFreeStarts c).lowerDensity Set.univ / 2 <
        (primeFreeStarts c).lowerDensity Set.univ := half_lt_self h
    filter_upwards [eventually_lt_of_lt_liminf hlt
      (isBoundedUnder_of ⟨0, fun x => by simp only [ge_iff_le]; positivity⟩),
      eventually_gt_atTop 0] with x hx hx0
    rw [partialDensity_univ_eq, lt_div_iff₀ (by exact_mod_cast hx0)] at hx
    exact hx.le
  · rintro ⟨θ, hθ, h⟩
    exact lowerDensity_pos_of_eventually_mul_le_card hθ h

end ErdosSwarm.Erdos5

#print axioms ErdosSwarm.Erdos5.lowerDensity_primeFreeStarts_pos_of_sum_le
#print axioms ErdosSwarm.Erdos5.exists_pos_eventually_mul_le_card_primeFreeStarts_of_sum_le
#print axioms ErdosSwarm.Erdos5.exists_one_lt_lowerDensity_primeFreeStarts_pos
#print axioms ErdosSwarm.Erdos5.exists_one_lt_pos_eventually_mul_le_card_primeFreeStarts
#print axioms ErdosSwarm.Erdos5.lowerDensity_primeFreeStarts_one_pos
#print axioms ErdosSwarm.Erdos5.exists_pos_eventually_mul_le_card_primeFreeStarts_one
