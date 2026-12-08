import ErdosSwarm

/-! Explicit same-cutoff estimates and their consequences for cofinite bases. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise Topology

variable (A : Set ℕ) (hA : (A + A)ᶜ.Finite)

example (K : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ B : Set ℕ, (B + B)ᶜ.Finite →
      ∀ᶠ X : ℕ in atTop, ((∑ s ∈ range X, sumRep B s ^ 3 : ℕ) : ℝ) / X ≤ K →
        2 + η ≤ ((∑ s ∈ range X, sumRep B s : ℕ) : ℝ) / X :=
  exists_first_mean_gap_of_cubic_mean_le K

example {m : ℕ} (hm : 2 ≤ m) (heven : Even m) {K b : ℝ}
    (hb : b < 2 + (8 + (2 * (m : ℝ) + 4) / 3 - K) / ((m : ℝ) * (m + 2) - 4)) :
    ∀ᶠ X : ℕ in atTop, ((∑ s ∈ range X, sumRep A s ^ 3 : ℕ) : ℝ) / X ≤ K →
      b ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X :=
  eventually_le_first_mean_of_cubic_mean_le A hA hm heven hb

-- At m = 6 and K = 11 the gain is exactly 7/132 before taking the strict level.
example {b : ℝ} (hb : b < 2 + 7 / 132) :
    ∀ᶠ X : ℕ in atTop, ((∑ s ∈ range X, sumRep A s ^ 3 : ℕ) : ℝ) / X ≤ 11 →
      b ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X := by
  apply eventually_le_first_mean_of_cubic_mean_le A hA (m := 6) (by decide) (by decide)
  norm_num at hb ⊢
  exact hb

example (X : ℕ → ℕ) (hX : Tendsto X atTop atTop)
    (hfirst : Tendsto (fun n => ((∑ s ∈ range (X n), sumRep A s : ℕ) : ℝ) / X n)
      atTop (𝓝 2)) :
    Tendsto (fun n => ((∑ s ∈ range (X n), sumRep A s ^ 3 : ℕ) : ℝ) / X n) atTop atTop :=
  tendsto_cubic_mean_of_first_mean_tendsto_two A hA X hX hfirst

example (hfirst : Tendsto (fun X : ℕ => ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X)
    atTop (𝓝 2)) :
    Tendsto (fun X : ℕ => ((∑ s ∈ range X, sumRep A s ^ 3 : ℕ) : ℝ) / X) atTop atTop :=
  tendsto_cubic_mean_of_first_mean_tendsto_two A hA id tendsto_id hfirst

example {m : ℕ} (hm : 2 ≤ m) (heven : Even m) {K : ℝ}
    (hK : ∀ᶠ X : ℕ in atTop, ((∑ s ∈ range X, sumRep A s ^ 3 : ℕ) : ℝ) / X ≤ K)
    {c : ℝ} (hc : 0 ≤ c)
    (hc2 : c ^ 2 <
      4 * (2 + (8 + (2 * (m : ℝ) + 4) / 3 - K) / ((m : ℝ) * (m + 2) - 4)) / Real.pi) :
    ∃ᶠ n : ℕ in atTop, c * Real.sqrt n < (prefixCount A n : ℝ) :=
  frequently_prefixCount_gt_of_cubic_mean_le A hA hm heven hK hc hc2

-- An eventual cubic bound of 11 gives prefixes above (161/100) √n.
example (hK : ∀ᶠ X : ℕ in atTop, ((∑ s ∈ range X, sumRep A s ^ 3 : ℕ) : ℝ) / X ≤ 11) :
    ∃ᶠ n : ℕ in atTop, (161 / 100 : ℝ) * Real.sqrt n < (prefixCount A n : ℝ) := by
  apply frequently_prefixCount_gt_of_cubic_mean_le A hA (m := 6) (by decide) (by decide) hK
    (by norm_num)
  apply (lt_div_iff₀ Real.pi_pos).2
  norm_num
  linarith only [Real.pi_lt_d2]

#print axioms eventually_le_first_mean_of_cubic_mean_le
#print axioms exists_first_mean_gap_of_cubic_mean_le
#print axioms tendsto_cubic_mean_of_first_mean_tendsto_two
#print axioms frequently_prefixCount_gt_of_cubic_mean_le
