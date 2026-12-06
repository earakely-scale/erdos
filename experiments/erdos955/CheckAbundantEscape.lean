import ErdosSwarm

/-! Root-import checks for escape from abundant aliquot starts. -/

namespace CheckAbundantEscape

open ErdosSwarm.Erdos955 Filter
open _root_.Erdos955 (s)
open scoped Topology

private abbrev exceptions (k : ℕ) (C : ℝ) : Set ℕ :=
  {n | n < s n ∧ (s^[k] n : ℝ) ≤ C * n}

example {k : ℕ} (hk : 0 < k) {C c : ℝ} (hc : 1 < c) (hC : C ≤ c ^ k) :
    (exceptions k C).upperDensity ≤
      {n : ℕ | 1 < (s n : ℝ) / n ∧ (s n : ℝ) / n ≤ c}.upperDensity :=
  upperDensity_aliquotEscapeExceptions_le hk hc hC

example (g : ℕ → ℝ) (hg : ∀ c > (1 : ℝ), ∀ᶠ k : ℕ in atTop, g k ≤ c ^ k) :
    Tendsto (fun k => (exceptions k (g k)).upperDensity) atTop (𝓝 0) :=
  tendsto_upperDensity_aliquotEscapeExceptions g hg

example (d : ℕ) :
    Tendsto (fun k => (exceptions k ((k : ℝ) ^ d)).upperDensity) atTop (𝓝 0) := by
  apply tendsto_upperDensity_aliquotEscapeExceptions
  intro c hc
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt d hc).eventually_lt_const
    zero_lt_one] with k hk
  exact ((div_lt_one (pow_pos (zero_lt_one.trans hc) k)).mp hk).le

example (C : ℝ) :
    {n : ℕ | n < s n ∧ ∀ k : ℕ, (s^[k] n : ℝ) ≤ C * n}.HasDensity 0 :=
  hasDensity_zero_abundant_bounded_aliquot_orbit C

example (k : ℕ) (C : ℝ) : 0 ∉ aliquotEscapeExceptions k C ∧
    6 ∉ aliquotEscapeExceptions k C := by
  simp [aliquotEscapeExceptions, show s 0 = 0 by decide, _root_.Erdos955.s_six]

private theorem amicable : s 220 = 284 ∧ s 284 = 220 := by decide +kernel

example : aliquotRatio 220 = 71 / 55 ∧
    220 ∈ {n : ℕ | 1 < aliquotRatio n ∧ aliquotRatio n ≤ 71 / 55} := by
  norm_num [Set.mem_ofPred_eq, aliquotRatio, amicable.1]

-- The scale 71/55 is attained on the first step. At time two, 220 returns
-- exactly to the starting value, while 284 fails the strict abundance test.
example : 220 ∈ aliquotEscapeExceptions 1 (71 / 55) ∧
    220 ∉ aliquotEscapeExceptions 1 1 ∧
    220 ∈ aliquotEscapeExceptions 2 1 ∧
    220 ∉ aliquotEscapeExceptions 2 (219 / 220) ∧
    284 ∉ aliquotEscapeExceptions 2 1 := by
  norm_num [aliquotEscapeExceptions, Function.iterate_succ_apply', amicable.1, amicable.2]

#print axioms aliquotEscapeExceptions
#print axioms upperDensity_aliquotEscapeExceptions_le
#print axioms tendsto_upperDensity_aliquotEscapeExceptions
#print axioms hasDensity_zero_abundant_bounded_aliquot_orbit

end CheckAbundantEscape
