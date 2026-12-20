import FormalConjectures.ErdosProblems.«1087»

/-! Elementary counting bounds for the degenerate four-point subsets in Erdős problem #1087. -/

namespace ErdosSwarm.Erdos1087Small

/-- There are at most `n.choose 4` degenerate four-point subsets among `n` points. -/
theorem f_le_choose_four (n : ℕ) : Erdos1087.f n ≤ n.choose 4 := by
  unfold Erdos1087.f
  apply csSup_le'
  rintro m ⟨P, rfl, rfl⟩
  exact Erdos1087.degenerateCount_le P

/-- Fewer than four points have no degenerate four-point subset. -/
theorem f_eq_zero_of_lt_four {n : ℕ} (hn : n < 4) : Erdos1087.f n = 0 := by
  exact Nat.eq_zero_of_le_zero ((Nat.choose_eq_zero_of_lt hn) ▸ f_le_choose_four n)

end ErdosSwarm.Erdos1087Small
