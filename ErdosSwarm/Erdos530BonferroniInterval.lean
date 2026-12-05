import ErdosSwarm.Erdos530Bonferroni
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

/-!
# The sixth-order Bonferroni bound on the prime interval

For the polynomial `P₆(z) = ∑_{j=1}^6 (-1)^(j+1) z^j / j!` of
§3 of `experiments/erdos530/lower-middle-energy2/box-occupancy/POISSON.md`,
we prove `127/200 < x * P₆(1/x²)` throughout `[17/20, 15/16]`.
In the reciprocal coordinate `y = 1/x` it suffices to prove positivity of
the polynomial `P₆(y²) - (127/200)y`. It is concave for `y ≥ 1`.
-/

namespace ErdosSwarm.Erdos530Bonferroni

open Polynomial Set

private noncomputable def marginPoly : ℝ[X] :=
  X ^ 2 - C (1 / 2) * X ^ 4 + C (1 / 6) * X ^ 6 - C (1 / 24) * X ^ 8 +
    C (1 / 120) * X ^ 10 - C (1 / 720) * X ^ 12 - C (127 / 200) * X

private theorem marginPoly_eval (y : ℝ) :
    marginPoly.eval y = bonferroniSum 6 (fun j => (y ^ 2) ^ j / j.factorial) - 127 / 200 * y := by
  norm_num [marginPoly, bonferroniSum, Finset.sum_range_succ, Nat.factorial_succ]
  ring

private theorem marginPoly_concave : ConcaveOn ℝ (Ici 1) (fun y => marginPoly.eval y) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    marginPoly.differentiable.continuous.continuousOn
    (fun y _ => marginPoly.hasDerivWithinAt y _)
    (fun y _ => marginPoly.derivative.hasDerivWithinAt y _) ?_
  intro y hy
  have hy₁ : 1 ≤ y := interior_subset hy
  let u := y ^ 2
  have hu : 0 ≤ u := sq_nonneg y
  have hsign : 0 ≤ 2 * u - 1 := by dsimp [u]; nlinarith only [hy₁, sq_nonneg (y - 1)]
  calc
    marginPoly.derivative.derivative.eval y =
        -(2 * ((2 * u - 1) * ((1 - u / 2) ^ 2 + u ^ 2 * ((u - 2) ^ 2 + 2) / 24) +
          u ^ 5 / 120)) := by
      norm_num [u, marginPoly, derivative_C_mul_X_pow, derivative_X_pow, derivative_C_mul_X]
      ring
    _ ≤ 0 := neg_nonpos.mpr (by positivity)

/-- The sixth-order occupancy polynomial gives a strict uniform lower bound on the
prime interval used for Sidon extraction from a largest digit level. -/
theorem lt_mul_bonferroniSum_six {x : ℝ} (hx₁ : 17 / 20 ≤ x) (hx₂ : x ≤ 15 / 16) :
    127 / 200 < x * bonferroniSum 6 (fun j => (1 / x ^ 2) ^ j / j.factorial) := by
  have hx : 0 < x := by linarith
  have hy : 1 / x ∈ Icc (16 / 15 : ℝ) (20 / 17) :=
    ⟨(le_div_iff₀ hx).2 (by linarith), (div_le_iff₀ hx).2 (by linarith)⟩
  have hmin := marginPoly_concave.min_le_of_mem_Icc (by norm_num [mem_Ici])
    (by norm_num [mem_Ici]) hy
  have hpos : 0 < marginPoly.eval (1 / x) :=
    (lt_min (by norm_num [marginPoly]) (by norm_num [marginPoly])).trans_le hmin
  have hdiv : (127 / 200) / x < bonferroniSum 6 (fun j => (1 / x ^ 2) ^ j / j.factorial) := by
    simpa only [marginPoly_eval, sub_pos, div_pow, one_pow, mul_one_div] using hpos
  simpa only [mul_comm x] using (div_lt_iff₀ hx).mp hdiv

end ErdosSwarm.Erdos530Bonferroni
