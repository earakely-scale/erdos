import ErdosSwarm.Erdos530Limsup

/-!
# Limsup bounds from eventual bounds at every larger coefficient (Erdős #530, S0)

S0 of the split (38234) of t-460c5d2fe7, task t-eb72a522bf:

* `limsup_le_of_forall_gt`: if `ℓ(N) < c √N` eventually for every `c > c₀`, then
  `limsup ℓ(N)/√N ≤ c₀`;
* `exists_K_of_gt`: for every `c > √(2/3)` there is a retention `1/K` with `K ≥ 64` and
  `√((2 + 1/K³)/3) < c`. Since `K · dq (1/K) = (2 + 1/K³)/3`, this picks the retention for the
  limsup `√(2/3)` assembled in `MainTwoThirds.lean`.
-/

namespace ErdosSwarm.Erdos530Marginal

open Filter
open scoped Topology

/-- If `ℓ(N) < c √N` holds from some point on for every `c > c₀`, the limsup of `ℓ(N)/√N` is at
most `c₀`. -/
theorem limsup_le_of_forall_gt {c₀ : ℝ}
    (h : ∀ c > c₀, ∃ N₀ : ℕ, ∀ N ≥ N₀, (Erdos530FC.ell N : ℝ) < c * Real.sqrt N) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ c₀ :=
  le_of_forall_gt_imp_ge_of_dense fun c hc =>
    let ⟨_, hN₀⟩ := h c hc
    Erdos530Limsup.limsup_ell_div_sqrt_le_of_gap hN₀

/-- Every `c > √(2/3)` exceeds `√((2 + 1/K³)/3)` for some `K ≥ 64`. -/
theorem exists_K_of_gt {c : ℝ} (hc : Real.sqrt (2 / 3) < c) :
    ∃ K : ℕ, 64 ≤ K ∧ Real.sqrt ((2 + 1 / (K : ℝ) ^ 3) / 3) < c := by
  have h0 : Tendsto (fun K : ℕ => 1 / (K : ℝ) ^ 3) atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop (α := ℝ) (n := 3) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    refine h.congr fun K => ?_
    simp
  have ht : Tendsto (fun K : ℕ => Real.sqrt ((2 + 1 / (K : ℝ) ^ 3) / 3)) atTop
      (𝓝 (Real.sqrt (2 / 3))) := by
    simpa using ((h0.const_add 2).div_const 3).sqrt
  exact ((eventually_ge_atTop 64).and (ht.eventually (gt_mem_nhds hc))).exists

end ErdosSwarm.Erdos530Marginal
