import ErdosSwarm

/-! # Abel limits for Erdős problem 28, with a three-quarter-power scale -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Classical Pointwise Topology

section General

variable (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {X : ℕ → ℕ} {L : ℕ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hX : Tendsto X atTop atTop)
    (hlow : ∀ᶠ j in atTop, ((∑ s ∈ range (X j), sumRep A s : ℕ) : ℝ) ≤
      2 * X j + K * Real.sqrt (X j))
    (hL : ∀ j, 0 < L j)
    (hsmall : Tendsto (fun j => Real.sqrt (X j) / L j) atTop (𝓝 0))
    (hlarge : Tendsto (fun j => L j / (X j : ℝ)) atTop (𝓝 0))

include hA hK hX hlow hL hsmall hlarge

example :
    Tendsto (fun j => (∑ a ∈ (range (X j / 2)).filter (· ∈ A),
      (Real.exp (-1 / L j) : ℂ) ^ a) / (Real.sqrt (L j) : ℂ))
      atTop (𝓝 (Real.sqrt 2 : ℂ)) ∧
    ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ ≠ 1 →
      Tendsto (fun j => (∑ a ∈ (range (X j / 2)).filter (· ∈ A),
        (ζ * (Real.exp (-1 / L j) : ℂ)) ^ a) / (Real.sqrt (L j) : ℂ))
        atTop (𝓝 0) := by
  simpa only [basisPrefixSum, abelRadius, neg_div, one_div] using
    tendsto_abel_basisPrefixSum A hA hK hX hlow hL hsmall hlarge

example :
    Tendsto (fun j => (∑ a ∈ (range (X j / 2)).filter (fun a => a ∈ A ∧ Even a),
      Real.exp (-1 / L j) ^ a) / Real.sqrt (L j)) atTop (𝓝 (1 / Real.sqrt 2)) ∧
    Tendsto (fun j => (∑ a ∈ (range (X j / 2)).filter (fun a => a ∈ A ∧ Odd a),
      Real.exp (-1 / L j) ^ a) / Real.sqrt (L j)) atTop (𝓝 (1 / Real.sqrt 2)) := by
  simpa only [abelRadius, neg_div, one_div] using
    tendsto_abel_even_odd A hA hK hX hlow hL hsmall hlarge

end General

-- At L = X^(3/4) both scale ratios equal X^(-1/4). Test the nonreal phase i.
example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {X : ℕ → ℕ} (hpos : ∀ j, 0 < X j)
    (hX : Tendsto X atTop atTop) {K : ℝ} (hK : 0 ≤ K)
    (hlow : ∀ᶠ j in atTop, ((∑ s ∈ range (X j), sumRep A s : ℕ) : ℝ) ≤
      2 * X j + K * Real.sqrt (X j)) :
    Tendsto (fun j => basisPrefixSum A (X j / 2)
      (Complex.I * (Real.exp (-1 / (X j : ℝ) ^ (3/4 : ℝ)) : ℂ)) /
      (Real.sqrt ((X j : ℝ) ^ (3/4 : ℝ)) : ℂ)) atTop (𝓝 0) := by
  let L (j : ℕ) := (X j : ℝ) ^ (3/4 : ℝ)
  have hx (j : ℕ) : 0 < (X j : ℝ) := Nat.cast_pos.mpr (hpos j)
  have hL (j : ℕ) : 0 < L j := Real.rpow_pos_of_pos (hx j) _
  have ht : Tendsto (fun j => (X j : ℝ) ^ (-(1/4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
      (tendsto_natCast_atTop_atTop.comp hX)
  have hsmall : Tendsto (fun j => Real.sqrt (X j) / L j) atTop (𝓝 0) := by
    apply ht.congr
    intro j
    dsimp only [L]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (hx j)]
    norm_num
  have hlarge : Tendsto (fun j => L j / (X j : ℝ)) atTop (𝓝 0) := by
    apply ht.congr
    intro j
    calc
      _ = (X j : ℝ) ^ ((3/4 : ℝ) - 1) := by norm_num
      _ = L j / (X j : ℝ) := by simp only [L, Real.rpow_sub (hx j), Real.rpow_one]
  have hp := (tendsto_abel_basisPrefixSum A hA hK hX hlow hL hsmall hlarge).2
    Complex.I Complex.norm_I (by intro h; simpa using congrArg Complex.im h)
  simpa only [L, abelRadius, neg_div, one_div] using hp

#print axioms tendsto_abel_basisPrefixSum
#print axioms tendsto_abel_even_odd
