import ErdosSwarm.Erdos28MomentComparison
import ErdosSwarm.Erdos28OneThirdExcess

/-!
# Lower power moments of ordered representations in a cofinite basis

The weighted representation excess is at least one third of the cutoff for
all sufficiently large cutoffs. The finite moment comparison has two error
terms. Cofiniteness bounds the number of missing sums. If the moment below
`X` is less than `c * X`, the number of sums with an odd representation count
is at most `√c * √X`. After division by `X`, both errors tend to zero along
these cutoffs.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Classical Pointwise Topology

/-- A cost that dominates the representation count inherits an eventual lower mean
from a finite comparison with weighted excess, missing sums and odd counts. -/
theorem eventually_le_sumRep_mean_of_comparison
    (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (cost : ℕ → ℕ) (hcost : ∀ r, r ≤ cost r)
    (base weight scale diagonal : ℕ)
    (hcompare : ∀ X : ℕ, base * X + weight * representationExcessMass A X ≤
      scale * (∑ s ∈ range X, cost (sumRep A s)) +
        base * ((range X).filter fun s => s ∉ A + A).card +
        diagonal * ((range X).filter fun s => Odd (sumRep A s)).card)
    {c : ℝ} (hc : (scale : ℝ) * c < base + (weight : ℝ) / 3) :
    ∀ᶠ X : ℕ in atTop, c ≤ ((∑ s ∈ range X, cost (sumRep A s) : ℕ) : ℝ) / X := by
  let holes := (A + A)ᶜ.ncard
  let B := (diagonal : ℝ) * Real.sqrt c
  have hsqrt : Tendsto (fun X : ℕ => 1 / Real.sqrt X) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 1
  have herr : Tendsto (fun X : ℕ => (B * Real.sqrt X + base * (holes : ℝ)) / X)
      atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, Real.sqrt_div_self', mul_zero, zero_add] using
      (hsqrt.const_mul B).add (tendsto_const_div_atTop_nhds_zero_nat (base * (holes : ℝ)))
  filter_upwards [eventually_one_third_le_excessMass_div A hA, eventually_gt_atTop 0,
    herr.eventually_lt_const (sub_pos.mpr hc)] with X hE hX herror
  have hpos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  by_contra! hsmall
  let M := ∑ s ∈ range X, cost (sumRep A s)
  let D := ((range X).filter fun s => Odd (sumRep A s)).card
  have hM : (M : ℝ) < c * X := (div_lt_iff₀ hpos).mp hsmall
  have hsq : D ^ 2 ≤ M := (sq_card_odd_sumRep_le_sum A X).trans <|
    sum_le_sum fun s _ => hcost (sumRep A s)
  have hD : (D : ℝ) ≤ Real.sqrt c * Real.sqrt X := by
    rw [← Real.sqrt_mul' c (Nat.cast_nonneg X)]
    exact Real.le_sqrt_of_sq_le ((show (D : ℝ) ^ 2 ≤ M by exact_mod_cast hsq).trans hM.le)
  have hholes : ((range X).filter fun s => s ∉ A + A).card ≤ holes := by
    rw [show holes = hA.toFinset.card from Set.ncard_eq_toFinset_card _ hA]
    exact card_le_card fun s hs => hA.mem_toFinset.mpr (mem_filter.mp hs).2
  have hfinite : (base : ℝ) * X + weight * (representationExcessMass A X : ℝ) ≤
      scale * (M : ℝ) + base * (holes : ℝ) + diagonal * (D : ℝ) := by
    exact_mod_cast (hcompare X).trans (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left base hholes) _) _)
  have hweight := mul_le_mul_of_nonneg_left ((le_div_iff₀ hpos).mp hE) (Nat.cast_nonneg weight)
  dsimp only [B] at herror
  linarith only [hfinite, hweight, mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg diagonal),
    mul_le_mul_of_nonneg_left hM.le (Nat.cast_nonneg scale), (div_lt_iff₀ hpos).mp herror]

/-- For a cofinite additive basis and any order `k ≥ 3`, every level below
`2^k + (4^k - 2^k)/24` eventually bounds the mean of the `k`th powers from below. -/
theorem eventually_le_sumRep_power_mean (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {k : ℕ} (hk : 3 ≤ k) {c : ℝ} (hc : c < (2 : ℝ) ^ k + (4 ^ k - 2 ^ k) / 24) :
    ∀ᶠ X : ℕ in atTop, c ≤ ((∑ s ∈ range X, sumRep A s ^ k : ℕ) : ℝ) / X := by
  apply eventually_le_sumRep_mean_of_comparison A hA (· ^ k) (Nat.le_self_pow (by omega : k ≠ 0))
    (8 * 2 ^ k) (4 ^ k - 2 ^ k) 8 (8 * 4 ^ k) (fun X => power_moment_comparison A X k hk)
  push_cast [Nat.cast_sub (Nat.pow_le_pow_left (by decide : 2 ≤ 4) k)]
  linarith only [hc]

/-- Every level below `13/3` eventually bounds the second representation mean
of a cofinite additive basis from below. -/
theorem eventually_le_sumRep_square_mean (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {c : ℝ} (hc : c < 13 / 3) :
    ∀ᶠ X : ℕ in atTop, c ≤ ((∑ s ∈ range X, sumRep A s ^ 2 : ℕ) : ℝ) / X := by
  apply eventually_le_sumRep_mean_of_comparison A hA (· ^ 2) (Nat.le_self_pow (by decide : 2 ≠ 0))
    4 1 1 3 (fun X => by simpa only [one_mul] using square_moment_comparison A X)
  norm_num at hc ⊢
  linarith only [hc]

end ErdosSwarm.Erdos28
