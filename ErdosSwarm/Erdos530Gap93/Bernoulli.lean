import ErdosSwarm.Erdos530Gap93.Main93

/-!
# Large Sidon sets under Bernoulli deletion at 93/100

For the independent deletions of the 93/100 row, the probability that a target survives,
multiplied by `M + 1`, is smaller than `exp (-√M / 10^10)`. The factor `M + 1` is the
reciprocal of the lower bound on the binomial mode mass in `exact_size_mass`.
The proof uses the container union bound of Phal and Gemini and the count and tilt
estimates of `experiments/erdos530/upper-slope2/NOTES.md`, §6.
-/

namespace ErdosSwarm.Erdos530Gap93

open MeasureTheory ErdosSwarm.Erdos530Gap

/-- With the edge rows, a target survives with probability below
`exp (-√M / 10^10) / (M + 1)` on every large host. -/
theorem large_event_exp_of_edge_rows (h : EdgeRows) {M : ℕ} (hm : LargeHost M) :
    ((M : ℝ) + 1) * (deletionLaw (host M) delta).real
      {ω | containsSidon (survivors M ω) (target M)} < Real.exp (-Real.sqrt M / 10 ^ 10) := by
  have hpos : 0 < (M : ℝ) + 1 := by positivity
  have hbad := large_event_le_exp outer_cover final_rules (finite_width_of_edge_rows h)
    (leaf_tail Erdos530Gap78.indepTail_holds tilt_rate) hm
  refine (mul_le_mul_of_nonneg_left hbad hpos.le).trans_lt ?_
  rw [← Real.exp_log hpos, ← Real.exp_add, Real.exp_lt_exp]
  linarith only [count_rate_with_slack hm]

end ErdosSwarm.Erdos530Gap93
