import ErdosSwarm

/-! Check S5 (`MainTwoThirds.lean`, t-460c5d2fe7) of the Erdős #530 marginal plan through the
root: `limsup ℓ(N)/√N ≤ √(2/3)`, assembled from S0–S4 with the retention `1/K` as a parameter. -/

open Filter

-- The limsup statement, verbatim against `Erdos530FC.ell`.
example : limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ Real.sqrt (2 / 3) :=
  ErdosSwarm.Erdos530Marginal.MainTwoThirds.limsup_le_sqrt_two_thirds

-- The eventual bound at retention `1/K`, restated.
example {K : ℕ} (hK : 2 ≤ K) {c : ℝ} (hc : Real.sqrt ((2 + 1 / (K : ℝ) ^ 3) / 3) < c) :
    ∀ᶠ N : ℕ in atTop, (Erdos530FC.ell N : ℝ) < c * Real.sqrt N :=
  ErdosSwarm.Erdos530Marginal.MainTwoThirds.eventually_ell_lt hK hc

-- An instance: Main82's retention `1/64` at `c = 41/50` (`41/50 > √((2 + 1/64³)/3) ≈ 0.81650`).
example : ∀ᶠ N : ℕ in atTop, (Erdos530FC.ell N : ℝ) < 41 / 50 * Real.sqrt N :=
  ErdosSwarm.Erdos530Marginal.MainTwoThirds.eventually_ell_lt (K := 64) (by norm_num) (by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num)

-- The new limsup constant improves Main82's `41/50`.
example : Real.sqrt (2 / 3) < 41 / 50 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- info: 'ErdosSwarm.Erdos530Marginal.MainTwoThirds.limsup_le_sqrt_two_thirds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.MainTwoThirds.limsup_le_sqrt_two_thirds

/-- info: 'ErdosSwarm.Erdos530Marginal.MainTwoThirds.eventually_ell_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.MainTwoThirds.eventually_ell_lt
