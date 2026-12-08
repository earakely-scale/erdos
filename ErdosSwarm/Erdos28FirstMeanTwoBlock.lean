import ErdosSwarm.Erdos28FirstMeanPrefixes
import ErdosSwarm.Erdos28TwoBlockExcess

/-!
# First representation means under a uniform cap for Erdős problem 28

Let `L` be the limit inferior of the mean number of ordered representations
of sums below `X`. With `a = √3 - 1`, the two-block estimate gives a lower
weighted-excess mean of at least `(2L - 5a)/(3a)`. For a cofinite basis with
representation cap `M`, charging that excess to the first mean gives
`2 + (2L - 5a)/(3aM) ≤ L`. Solving for `L` and applying the mean-to-prefix
estimate gives the two bounds below.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise

local notation "a" => (Real.sqrt 3 - 1)

/-- For a cofinite basis with representation cap `M ≥ 4`, each level below
`2 + (4 - 5a)/(3aM - 2)` eventually bounds the first mean from below. -/
theorem eventually_le_sumRep_mean_of_cap_twoBlock (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {M : ℕ} (hM : 4 ≤ M) (hcap : ∀ s, sumRep A s ≤ M)
    {b : ℝ} (hb : b < 2 + (4 - 5 * a) / (3 * a * M - 2)) :
    ∀ᶠ X : ℕ in atTop, b ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X := by
  let mean (X : ℕ) : ℝ := ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X
  let L := liminf mean atTop
  have below (d : ℝ) (hd : d < L) : ∀ᶠ X : ℕ in atTop, d ≤ mean X := by
    apply (eventually_lt_of_lt_liminf hd ?_).mono (fun _ h => h.le)
    exact isBoundedUnder_of ⟨0, fun X => by dsimp [mean]; positivity⟩
  have upper (X : ℕ) : mean X ≤ (M : ℝ) := by
    apply div_le_of_le_mul₀ (Nat.cast_nonneg X) (Nat.cast_nonneg M)
    have hs := sum_le_sum (s := range X) (fun s _ => hcap s)
    simpa [mul_comm] using (Nat.cast_le (α := ℝ)).mpr hs
  have hMpos : 0 < M := by omega
  have step : 2 + (2 * L - 5 * a) / (3 * a) / M ≤ L := by
    refine le_of_forall_lt_imp_le_of_dense fun d hd => ?_
    apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop upper)
    exact eventually_le_sumRep_mean_of_excess A hA hMpos hcap
      (fun _ hc => eventually_le_excessMass_div_of_sumRep_mean A below hc) hd
  have ha : (1 / 2 : ℝ) < a := by
    linarith only [Real.lt_sqrt_of_sq_lt (show (3 / 2 : ℝ) ^ 2 < 3 by norm_num)]
  have hden : 0 < 3 * a * M - 2 := by
    have hMfour : (4 : ℝ) ≤ M := by exact_mod_cast hM
    linarith only [ha, mul_le_mul_of_nonneg_left hMfour (by linarith : 0 ≤ 3 * a)]
  have hm : (2 * L - 5 * a) / (3 * a * M) ≤ L - 2 := by
    rw [← div_div]
    linarith only [step]
  have hfix : (4 - 5 * a) / (3 * a * M - 2) ≤ L - 2 := by
    apply (div_le_iff₀ hden).mpr
    linarith only [(div_le_iff₀ (by linarith only [hden] : 0 < 3 * a * M)).mp hm]
  exact below b (by linarith only [hb, hfix])

/-- The two-block first-mean bound gives arbitrarily large prefixes above
`c√n` for each squared coefficient below the stated threshold. -/
theorem frequently_prefixCount_gt_of_sumRep_cap_twoBlock (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {M : ℕ} (hM : 4 ≤ M) (hcap : ∀ s, sumRep A s ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (hcb : c ^ 2 < (4 / Real.pi) * (2 + (4 - 5 * a) / (3 * a * M - 2))) :
    ∃ᶠ n : ℕ in atTop, c * Real.sqrt n < (prefixCount A n : ℝ) := by
  apply frequently_prefixCount_gt_of_sumRep_mean A
    (fun _ hb => eventually_le_sumRep_mean_of_cap_twoBlock A hA hM hcap hb) hc
  rwa [div_mul_eq_mul_div] at hcb

end ErdosSwarm.Erdos28
