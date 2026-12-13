import ErdosSwarm

/-! Check the surviving-target probability, rounded window and concentration rate through the root. -/

namespace ErdosSwarm.Erdos530Marginal

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap94 (Cover)
open scoped Classical

-- Supply the window from the proved marginal lemmas. Only the cover and terminal budget remain.
example {M : ℕ} (hm : LargeHost M) (hk : Cover M (target M) (24 * m M) (outerCost M))
    (hb : TerminalBudget) :
    (deletionLaw (host M) delta).real {ω | containsSidon (survivors M ω) (target M)} <
      1 / ((M : ℝ) + 1) := by
  apply large_event_of_cover hm hk hb
  intro G U V D sel hU hpack hs W hW
  have hq0 : 0 < q := by norm_num [q, delta]
  have hq1 : q < 1 := by norm_num [q, delta]
  apply marginal_window_of_sq (Nat.cast_pos.mp (Real.sqrt_pos.mp hm.sqrt_pos)) hU hpack hs hq0 hq1 hW
  intro w
  apply squared_marginals_of_threshold G w U hs hq0 hq1
  intro u hu0 hu1
  exact threshold_bound_of_mean G w U hs hq0 hq1 hu0 hu1
    (fun w' T _ ha0 ha1 => weighted_graph_mean_of_lowering G w' T ha0 ha1
      fun S => weighted_lowering G w' S)
    fun _ _ f => bern_thin U f

example {M : ℕ} (hm : LargeHost M) :
    let W := ⌈eps * M⌉₊
    0 < W ∧ eps * M ≤ (W : ℝ) ∧ (W : ℝ) ≤ 2 * eps * M :=
  window_width_bounds hm

-- The width really rounds up on hosts of size 10^8 n + 1.
example (n : ℕ) : ⌈eps * ((10 ^ 8 * n + 1 : ℕ) : ℝ)⌉₊ = n + 1 := by
  apply (Nat.ceil_eq_iff (Nat.succ_ne_zero n)).2
  simp only [Nat.succ_sub_one, Nat.cast_succ, Nat.cast_mul, Nat.cast_pow, eps]
  constructor <;> linarith

example {M : ℕ} (hm : LargeHost M) :
    Real.exp (-2 * ((3 / 10000 : ℝ) * Real.sqrt M) ^ 2 / (24 * Real.sqrt M)) =
      Real.exp (-(3 / 400000000 : ℝ) * Real.sqrt M) :=
  congrArg Real.exp (leaf_tail_exponent hm)

/-- info: 'ErdosSwarm.Erdos530Marginal.large_event_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms large_event_of_cover

end ErdosSwarm.Erdos530Marginal
