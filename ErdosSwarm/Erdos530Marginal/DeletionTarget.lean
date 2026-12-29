import ErdosSwarm.Erdos530Marginal.CliqueTight

/-!
# Erdős #530 P9ex: only leaves with a large independent Sidon set matter

The conditional `1/√2` theorem asks every final leaf to become clique-tight after few deletions.
In its union bound a leaf only occurs if a surviving Sidon target lies in it, apart from `o(√M)`
recorded sites. So the hypothesis is needed only for leaves whose live set contains a Sidon set
that is independent in the leaf's graph and has at least `√M / √(2K)` sites, at retention `1/K`.

* `limsup_le_of_deletion_target`: the conditional theorem for these leaves. As in
  `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, Theorem 1, the leaf may also
  be assumed to have more than `δ √K √M` live sites, and clique-tightness is needed only up to a
  factor `1 + δ`.

**Not Lean-checked:** the deletion hypothesis for the remaining leaves, which is open. No
unconditional bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only leaves with a large independent Sidon set matter.** Suppose that for every `δ > 0` there
are infinitely many `K` such that every final leaf with more than `δ √K √M` live sites, among them
an independent Sidon set `S` with `√M ≤ √(2K) |S|`, becomes clique-tight up to a factor `1 + δ` in
the box of side `b (2 - b)`, `b = 1/K`, after deleting `δ √K √M` vertices. Then
`limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is open. -/
theorem limsup_le_of_deletion_target
    (h : ∀ δ : ℚ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        (∃ S ⊆ P.live, IsSidon (S : Set ℕ) ∧ P.graph.IsIndepSet (S : Set ℕ) ∧
          m M ≤ Real.sqrt (2 * K) * S.card) →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (1 + δ)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_forall_gt fun c hc => ?_
  have hs2 : 0 < Real.sqrt 2 := by positivity
  -- a small rational `δ`
  have hlim : Tendsto (fun δ : ℝ => Real.sqrt ((1 + δ) / 2) + δ) (𝓝 0) (𝓝 (1 / Real.sqrt 2)) := by
    have : Continuous fun δ : ℝ => Real.sqrt ((1 + δ) / 2) + δ := by fun_prop
    simpa [Real.sqrt_inv] using this.tendsto 0
  obtain ⟨ρ, hρ, hρc⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (gt_mem_nhds hc))
  obtain ⟨δ, hδ0, hδρ⟩ := exists_rat_btwn hρ
  have hδ1 := hρc (y := (δ : ℝ)) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hδ0])
  have hδq : 0 < δ := by exact_mod_cast hδ0
  have h1 : Tendsto (fun K : ℕ => Real.sqrt ((1 + δ) / (2 - 1 / (K : ℝ))) + δ) atTop
      (𝓝 (Real.sqrt ((1 + δ) / 2) + δ)) := by
    have := ((tendsto_const_nhds (x := 1 + (δ : ℝ))).div
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 2) (by norm_num)).sqrt.add_const
        (δ : ℝ)
    rwa [sub_zero] at this
  obtain ⟨K, hK, hK2, hKc⟩ := ((h δ hδq).and_eventually
    ((eventually_ge_atTop 2).and (h1.eventually (gt_mem_nhds hδ1)))).exists
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK0
  have hK1 : 0 < 2 - 1 / (K : ℝ) := by
    have : 1 / (K : ℝ) < 2 := by
      rw [div_lt_iff₀ hK0]
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK2
      linarith
    linarith
  have hc' : 0 ≤ (1 + (δ : ℝ)) * ((1 / (K : ℝ)) / (2 - 1 / (K : ℝ))) := by positivity
  refine eventually_atTop.mp (eventually_ell_lt_of_deletion_target hK2 (ε := δ * Real.sqrt K)
    (τ := 1 / Real.sqrt 2 / Real.sqrt K) (by positivity) hc' (lt_of_eq_of_lt ?_ hKc)
    (div_lt_div_of_pos_right hc hsK) fun A hA => ?_)
  · rw [← Real.sqrt_mul hc', mul_div_cancel_right₀ _ hsK.ne']
    congr 2
    field_simp
  filter_upwards [hK A hA] with M hM C hC hcard P hP hS
  rcases le_or_gt (P.live.card : ℝ) (δ * Real.sqrt K * m M) with hs | hs
  · refine ⟨P.live, subset_rfl, hs, fun sel _ w => ?_⟩
    rw [sdiff_self, bot_eq_empty, sum_empty]
    exact mul_nonneg hc' (Nat.cast_nonneg _)
  · obtain ⟨S, hS1, hS2, hS3, hS4⟩ := hS
    obtain ⟨X, hX, hXc, hp⟩ := hM C hC hcard P hP hs ⟨S, hS1, hS2, hS3, by
      rw [div_div, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at hS4
      rw [Real.sqrt_mul zero_le_two, mul_comm]
      exact hS4⟩
    refine ⟨X, hX, hXc, fun sel hsel w => ?_⟩
    have := sum_sq_marg_approxCliqueTight sdiff_subset (by positivity : (0 : ℚ) < 1 + δ) hp hK2
      le_rfl hsel w
    push_cast at this
    exact this

end ErdosSwarm.Erdos530Marginal
