import ErdosSwarm.Erdos5Asym
import FormalConjectures.ErdosProblems.«5»

/-!
# Unbounded normalized prime gaps

The composite-run construction gives gaps above every normalized threshold arbitrarily far out.
-/

open Filter

namespace ErdosSwarm.Erdos5

/-- Every natural threshold for the normalized prime gap is attained or exceeded arbitrarily far out. -/
theorem frequently_large_normalizedGap (k : ℕ) :
    ∃ᶠ n : ℕ in atTop, (k : ℝ) ≤ _root_.Erdos5.normalizedGap n := by
  rw [frequently_atTop]
  intro N
  let j := max 2 N
  have hprimeMono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  obtain ⟨X, hX⟩ := eventually_atTop.mp (exists_composite_run (2 * k))
  let x := max (max X 3) (Nat.nth Nat.Prime j)
  obtain ⟨m, hxm, hlogm, hrun⟩ := hX x (by dsimp [x]; omega)
  have hm : 3 ≤ m := by dsimp [x] at hxm; omega
  obtain ⟨n, _, hprev, hnext, hgap⟩ := primeGap_of_composite_run hm hrun
  have hj : j ≤ n := by
    have hp : Nat.nth Nat.Prime j < Nat.nth Nat.Prime (n + 1) := by
      dsimp [x] at hxm
      omega
    have := hprimeMono.lt_iff_lt.mp hp
    omega
  have hn2 : 2 ≤ n := (le_max_left 2 N).trans hj
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hnm : n ≤ m :=
    (Nat.le_nth fun hf => (Nat.infinite_setOfPred_prime.not_finite hf).elim).trans hprev
  have hlog : Real.log (n : ℝ) ≤ 2 * x :=
    (Real.log_le_log (by positivity) (by exact_mod_cast hnm)).trans hlogm
  refine ⟨n, (le_max_right 2 N).trans hj, ?_⟩
  rw [_root_.Erdos5.normalizedGap, le_div_iff₀ hlogn]
  calc
    (k : ℝ) * Real.log (n : ℝ) ≤ k * (2 * x) :=
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)
    _ = ((2 * k * x : ℕ) : ℝ) := by push_cast; ring
    _ ≤ primeGap n := by exact_mod_cast hgap.le

end ErdosSwarm.Erdos5
