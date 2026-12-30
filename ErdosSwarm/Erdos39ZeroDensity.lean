import ErdosSwarm.Erdos39LogLiminf
import ErdosSwarm.Erdos329
import FormalConjecturesForMathlib.Data.Set.Density

/-!
# Natural density of Sidon sets (Erdős Problem 39)

Translation by one sends the prefix below `N` to the positive prefix through `N`.
The square-root density bound for the translated set gives an upper bound
of `2 / √N` for the original set's partial natural density.
-/

namespace ErdosSwarm.Erdos39

open Filter

/-- Every Sidon set of natural numbers has natural density zero. -/
theorem hasDensity_zero_of_isSidon {A : Set ℕ} (hA : IsSidon A) : A.HasDensity 0 := by
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  refine squeeze_zero (fun n => by positivity) (fun n => ?_)
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (2 : ℝ))
  have h := Erdos329.sidon_density_le (Erdos530.isSidon_image_add_left 1 hA) n
  rw [_root_.Erdos329.sqrtPartialDensity, ncard_shift_one_inter_Icc] at h
  simpa only [Function.comp_apply, div_div, Real.mul_self_sqrt (Nat.cast_nonneg n)] using
    div_le_div_of_nonneg_right h (Real.sqrt_nonneg (n : ℝ))

end ErdosSwarm.Erdos39
