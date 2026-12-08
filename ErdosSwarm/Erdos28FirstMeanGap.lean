import ErdosSwarm.Erdos28CubicFirst
import ErdosSwarm.Erdos28FirstMeanPrefixes

/-!
# First representation means at cutoffs of bounded cubic mean

For a cofinite additive basis, each even multiplicity `m ≥ 2` gives an affine
lower bound on the cubic mean in terms of the first mean. If the cubic mean at
one sufficiently large cutoff is at most `K`, solving that inequality gives a
lower bound for the first mean at the same cutoff. Taking `m` large compared
with `K` makes this lower bound strictly greater than two.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise Topology

private theorem first_mean_slope_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < (m : ℝ) * (m + 2) - 4 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith only [sq_nonneg ((m : ℝ) - 2), hm']

/-- An upper bound on the cubic mean at one sufficiently large cutoff gives
the explicit lower bound for the first mean at that cutoff. -/
theorem eventually_le_first_mean_of_cubic_mean_le (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {m : ℕ} (hm : 2 ≤ m) (heven : Even m) {K b : ℝ}
    (hb : b < 2 + (8 + (2 * (m : ℝ) + 4) / 3 - K) / ((m : ℝ) * (m + 2) - 4)) :
    ∀ᶠ X : ℕ in atTop, ((∑ s ∈ range X, sumRep A s ^ 3 : ℕ) : ℝ) / X ≤ K →
      b ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X := by
  have hpos := first_mean_slope_pos hm
  have hlevel : K + ((m : ℝ) * (m + 2) - 4) * (b - 2) < 8 + (2 * (m : ℝ) + 4) / 3 := by
    have h := (lt_div_iff₀ hpos).mp (sub_lt_iff_lt_add'.mpr hb)
    linarith only [h]
  filter_upwards [eventually_le_cubic_add_first_mean A hA hm heven hlevel] with X hX hK
  by_contra! hsmall
  linarith only [hX, hK, mul_lt_mul_of_pos_left (sub_lt_sub_right hsmall 2) hpos]

/-- For each real cubic bound the gap above two can be chosen uniformly over
all cofinite bases. The starting cutoff may depend on the basis. -/
theorem exists_first_mean_gap_of_cubic_mean_le (K : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ A : Set ℕ, (A + A)ᶜ.Finite →
      ∀ᶠ X : ℕ in atTop, ((∑ s ∈ range X, sumRep A s ^ 3 : ℕ) : ℝ) / X ≤ K →
        2 + η ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X := by
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * K)
  let m := 2 * (n + 1)
  have hm : 2 ≤ m := by
    dsimp [m]
    omega
  have hnum : 0 < 8 + (2 * (m : ℝ) + 4) / 3 - K := by
    dsimp [m]
    push_cast
    linarith only [hn, Nat.cast_nonneg (α := ℝ) n]
  let gain := (8 + (2 * (m : ℝ) + 4) / 3 - K) / ((m : ℝ) * (m + 2) - 4)
  have hg : 0 < gain := div_pos hnum (first_mean_slope_pos hm)
  refine ⟨gain / 2, half_pos hg, fun A hA => ?_⟩
  apply eventually_le_first_mean_of_cubic_mean_le A hA hm (even_two_mul _)
  exact add_lt_add_right (half_lt_self hg) 2

/-- Along any sequence of cutoffs tending to infinity where the first means
tend to two, the cubic means tend to infinity. -/
theorem tendsto_cubic_mean_of_first_mean_tendsto_two (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    (X : ℕ → ℕ) (hX : Tendsto X atTop atTop)
    (hfirst : Tendsto (fun n => ((∑ s ∈ range (X n), sumRep A s : ℕ) : ℝ) / X n)
      atTop (𝓝 2)) :
    Tendsto (fun n => ((∑ s ∈ range (X n), sumRep A s ^ 3 : ℕ) : ℝ) / X n) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  obtain ⟨η, hη, hgap⟩ := exists_first_mean_gap_of_cubic_mean_le K
  have hsmall := hfirst.eventually_lt_const (lt_add_of_pos_right 2 hη)
  filter_upwards [hX.eventually (hgap A hA), hsmall] with n hgap_n hn
  exact le_of_lt (lt_of_not_ge fun hK => (not_le_of_gt hn) (hgap_n hK))

/-- An eventual bound on the cubic mean gives arbitrarily large dense prefixes
at each coefficient below the explicit threshold for `m`. -/
theorem frequently_prefixCount_gt_of_cubic_mean_le (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {m : ℕ} (hm : 2 ≤ m) (heven : Even m) {K : ℝ}
    (hK : ∀ᶠ X : ℕ in atTop, ((∑ s ∈ range X, sumRep A s ^ 3 : ℕ) : ℝ) / X ≤ K)
    {c : ℝ} (hc : 0 ≤ c)
    (hc2 : c ^ 2 <
      4 * (2 + (8 + (2 * (m : ℝ) + 4) / 3 - K) / ((m : ℝ) * (m + 2) - 4)) / Real.pi) :
    ∃ᶠ n : ℕ in atTop, c * Real.sqrt n < (prefixCount A n : ℝ) := by
  apply frequently_prefixCount_gt_of_sumRep_mean A ?_ hc hc2
  intro b hb
  filter_upwards [eventually_le_first_mean_of_cubic_mean_le A hA hm heven hb, hK]
    with X himp hbound using himp hbound

end ErdosSwarm.Erdos28
