import ErdosSwarm.Erdos28FourfoldMoments
import ErdosSwarm.Erdos28RepresentationExcess

/-!
# A lower first representation mean for a cofinite additive basis

Write `r(s)` for the number of ordered representations of `s` as a sum from
`A`. The three-endpoint prefix estimate gives a lower mean of at least `1/12`
for `r(s) * (r(s) - 2)`, with natural subtraction. If `r(s) ≤ M`, the mean
excess above two is therefore at least `1/(12M)` in the limit inferior.
Singleton representations occur only at diagonals. Under the same cap these
diagonals, together with the finitely many missing sums, have density zero.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise Topology

/-- Every level below `1/12` eventually bounds the normalized weighted excess
of the ordered representation counts of a cofinite basis. -/
theorem eventually_le_representationExcessMass_div (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {c : ℝ} (hc : c < 1 / 12) :
    ∀ᶠ X : ℕ in atTop, c ≤ (representationExcessMass A X : ℝ) / X := by
  apply eventually_le_mass_div_of_cutoff_bound _ hc
  apply eventually_cutoff_le_of_prefix_sq_bound A hA (representationExcessMass_mono A)
  intro N
  exact (two_mul_prefixCount_sq_le_representationExcessMass A N).trans (by omega)

/-- With a uniform representation cap the prefix has size at most `√(2MX)`. -/
private theorem tendsto_prefixCount_div_of_sumRep_le (A : Set ℕ) {M : ℕ}
    (hcap : ∀ s, sumRep A s ≤ M) :
    Tendsto (fun X : ℕ => (prefixCount A X : ℝ) / X) atTop (𝓝 0) := by
  have hlim : Tendsto (fun X : ℕ => Real.sqrt (2 * (M : ℝ)) / Real.sqrt X) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  refine squeeze_zero (fun X => by positivity) (fun X => ?_) hlim
  have hsquare : (prefixCount A X : ℝ) ^ 2 ≤ 2 * (X : ℝ) * M := by
    exact_mod_cast prefixCount_sq_le_of_sumRep_le A M X (fun s _ => hcap s)
  have hroot := Real.le_sqrt_of_sq_le hsquare
  rw [mul_right_comm (2 : ℝ), Real.sqrt_mul (by positivity)] at hroot
  calc
    (prefixCount A X : ℝ) / X ≤ Real.sqrt (2 * (M : ℝ)) * Real.sqrt X / X :=
      div_le_div_of_nonneg_right hroot (Nat.cast_nonneg X)
    _ = _ := by rw [mul_div_assoc, Real.sqrt_div_self', mul_one_div]

/-- Under a representation cap, a lower weighted-excess mean of `e` gives a
lower first mean of `2 + e/M`. Both bounds hold at every strictly smaller level. -/
theorem eventually_le_sumRep_mean_of_excess (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {M : ℕ} (hM : 0 < M) (hcap : ∀ s, sumRep A s ≤ M)
    {e : ℝ} (he : ∀ c : ℝ, c < e →
      ∀ᶠ X : ℕ in atTop, c ≤ (representationExcessMass A X : ℝ) / X)
    {b : ℝ} (hb : b < 2 + e / M) :
    ∀ᶠ X : ℕ in atTop, b ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X := by
  have hMpos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hgap : (b - 2) * (M : ℝ) < e :=
    (lt_div_iff₀ hMpos).mp (by linarith only [hb])
  obtain ⟨c, hbc, hc⟩ := exists_between hgap
  have hmargin : 0 < 2 + c / M - b := by
    have := (lt_div_iff₀ hMpos).mpr hbc
    linarith
  have herr : Tendsto (fun X : ℕ =>
      ((prefixCount A X : ℝ) + 2 * ((A + A)ᶜ.ncard : ℝ)) / X) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using (tendsto_prefixCount_div_of_sumRep_le A hcap).add
      (tendsto_const_div_atTop_nhds_zero_nat (2 * ((A + A)ᶜ.ncard : ℝ)))
  filter_upwards [he c hc,
    herr.eventually_lt_const hmargin, eventually_gt_atTop 0] with X hmass hsmall hX
  have hXpos : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  let excess := ∑ s ∈ range X, (sumRep A s - 2)
  have hweight : representationExcessMass A X ≤ M * excess := by
    unfold representationExcessMass excess
    rw [mul_sum]
    exact sum_le_sum fun s _ => Nat.mul_le_mul_right _ (hcap s)
  have hexcess : c / M * X ≤ (excess : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hMpos, mul_comm (excess : ℝ)]
    exact ((le_div_iff₀ hXpos).mp hmass).trans (by exact_mod_cast hweight)
  have hcover : 2 * (X : ℝ) + (excess : ℝ) ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) +
      (prefixCount A X : ℝ) + 2 * ((A + A)ᶜ.ncard : ℝ) := by
    exact_mod_cast ordered_pair_cover_with_excess A hA X
  apply (le_div_iff₀ hXpos).mpr
  linarith only [hcover, hexcess, (div_lt_iff₀ hXpos).mp hsmall]

/-- A cofinite basis whose ordered representation counts are bounded by a
positive `M` has eventual first mean above every `b < 2 + 1/(12M)`. -/
theorem eventually_le_sumRep_mean_of_cap (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {M : ℕ} (hM : 0 < M) (hcap : ∀ s, sumRep A s ≤ M)
    {b : ℝ} (hb : b < 2 + 1 / (12 * (M : ℝ))) :
    ∀ᶠ X : ℕ in atTop, b ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X := by
  apply eventually_le_sumRep_mean_of_excess A hA hM hcap
    (fun _ hc => eventually_le_representationExcessMass_div A hA hc)
  rwa [div_div]

end ErdosSwarm.Erdos28
