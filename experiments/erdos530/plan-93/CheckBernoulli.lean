import ErdosSwarm

/-!
# Checks for the 93/100 Bernoulli deletion bound

The boundary case evaluates the square root at the first allowed host size.
-/

open ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93

example (h : EdgeRows) (M : ℕ) (hm : (2 : ℝ) ^ 166 ≤ Real.sqrt M) :
    ((M : ℝ) + 1) * (deletionLaw (host M) delta).real
      {ω | containsSidon (survivors M ω) (target M)} < Real.exp (-Real.sqrt M / 10 ^ 10) :=
  large_event_exp_of_edge_rows h hm

example (h : EdgeRows) :
    ((2 : ℝ) ^ 332 + 1) * (deletionLaw (host (2 ^ 332)) delta).real
      {ω | containsSidon (survivors (2 ^ 332) ω) (target (2 ^ 332))} <
        Real.exp (-((2 : ℝ) ^ 166) / 10 ^ 10) := by
  have hs : Real.sqrt ((2 ^ 332 : ℕ) : ℝ) = (2 : ℝ) ^ 166 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show 332 = 166 * 2 from rfl, pow_mul,
      Real.sqrt_sq (by positivity)]
  have hb := large_event_exp_of_edge_rows h (show LargeHost (2 ^ 332) from hs.ge)
  rw [hs] at hb
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb

/-- info: 'ErdosSwarm.Erdos530Gap93.count_rate_with_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_rate_with_slack

/-- info: 'ErdosSwarm.Erdos530Gap93.large_event_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms large_event_le_exp

/-- info: 'ErdosSwarm.Erdos530Gap93.large_event_exp_of_edge_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms large_event_exp_of_edge_rows
