import ErdosSwarm.Erdos530Bertrand

/-!
# A limit inferior for the Sidon subset guarantee in Erdős Problem 530

Dohyun Park's Theorem 2 gives the coefficient `6√7/49` for all sizes. The bound
`ell_ge_bertrand` gives this coefficient with additive loss `64/49`. Dividing
by `√N` makes this loss tend to zero. [Park, Theorem 2](https://doi.org/10.5281/zenodo.24528338)
-/

namespace ErdosSwarm.Erdos530Mono

open Filter Erdos530FC

/-- Bertrand's postulate gives the unconditional lower bound `6√7/49` for the limit
inferior of `ell N / √N`. -/
theorem liminf_ell_div_sqrt_ge :
    6 * Real.sqrt 7 / 49 ≤ liminf (fun N : ℕ => (ell N : ℝ) / Real.sqrt N) atTop := by
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < Real.sqrt N := hsqrt.eventually_gt_atTop 0
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => (ell N : ℝ) / Real.sqrt N) := by
    simpa only [Real.norm_natCast, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using
      (Asymptotics.isBigO_iff_isBoundedUnder_le_div (hpos.mono fun _ h => h.ne')).mp
        Erdos530Real.erdos_530_parts_i.isBigO
  apply le_of_forall_sub_le
  intro ε hε
  apply le_liminf_of_le hbdd.isCoboundedUnder_ge
  filter_upwards [hsqrt.eventually_ge_atTop (64 / 49 / ε), hpos] with N hN hs
  apply (le_div_iff₀ hs).mpr
  rw [sub_mul]
  exact (sub_le_sub_left ((div_le_iff₀' hε).mp hN) _).trans (ell_ge_bertrand N)

end ErdosSwarm.Erdos530Mono
