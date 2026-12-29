import ErdosSwarm.Erdos530Marginal.CliqueTight

/-!
# Erdős #530 P9ex, P9ey: only leaves with many disjoint independent Sidon sets matter

The conditional `1/√2` theorem asks every final leaf to become clique-tight after few deletions.
In its union bound a leaf only matters if surviving Sidon targets often lie in it, apart from
`o(√M)` recorded sites. Colour the live sites at random with `K` colours: each colour class is a
random subset at retention `1/K`. So a leaf that matters contains `K` pairwise disjoint Sidon sets,
independent in its graph, with at least `√(K/2) √M` sites in total.

* `limsup_le_of_deletion_disjoint_sidon`: the conditional theorem for these leaves, with
  clique-tightness only up to a factor `1 + δ`.
* `limsup_le_of_deletion_target`: a corollary, for leaves with more than `δ √K √M` live sites (as in
  `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, Theorem 1) and one independent
  Sidon set of at least `√M / √(2K)` sites.

**Not Lean-checked:** the deletion hypothesis for the remaining leaves, which is open. No
unconditional bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only leaves with `K` disjoint independent Sidon sets matter.** Suppose that for every small
`δ > 0` there are infinitely many `K` such that every final leaf whose live set contains pairwise
disjoint independent Sidon sets `S₁, …, S_K` with `∑ |Sᵢ| ≥ √(K/2) √M` becomes clique-tight up to a
factor `1 + δ` in the box of side `b (2 - b)`, `b = 1/K`, after deleting `δ √K √M` vertices. Then
`limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is open. -/
theorem limsup_le_of_deletion_disjoint_sidon
    (h : ∀ δ : ℚ, 0 < δ → δ < 1 / 2 → ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (∃ S : Fin K → Finset ℕ,
          (∀ i, S i ⊆ P.live ∧ IsSidon (S i : Set ℕ) ∧ P.graph.IsIndepSet (S i : Set ℕ)) ∧
          Pairwise (fun i j => Disjoint (S i) (S j)) ∧
          Real.sqrt (K / 2) * m M ≤ ∑ i, ((S i).card : ℝ)) →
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
  obtain ⟨δ, hδ0, hδρ⟩ := exists_rat_btwn (lt_min hρ one_half_pos)
  obtain ⟨hδρ, hδ2⟩ := lt_min_iff.1 hδρ
  have hδ1 := hρc (y := (δ : ℝ)) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hδ0])
  have hδq : 0 < δ := by exact_mod_cast hδ0
  have hδ2 : δ < 1 / 2 := by exact_mod_cast (by simpa using hδ2 : (δ : ℝ) < (1 / 2 : ℚ))
  have h1 : Tendsto (fun K : ℕ => Real.sqrt ((1 + δ) / (2 - 1 / (K : ℝ))) + δ) atTop
      (𝓝 (Real.sqrt ((1 + δ) / 2) + δ)) := by
    have := ((tendsto_const_nhds (x := 1 + (δ : ℝ))).div
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 2) (by norm_num)).sqrt.add_const
        (δ : ℝ)
    rwa [sub_zero] at this
  obtain ⟨K, hK, hK2, hKc⟩ := ((h δ hδq hδ2).and_eventually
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
  refine eventually_atTop.mp (eventually_ell_lt_of_deletion_sidon hK2 (ε := δ * Real.sqrt K)
    (τ := 1 / Real.sqrt 2 / Real.sqrt K) (by positivity) hc' (lt_of_eq_of_lt ?_ hKc)
    (div_lt_div_of_pos_right hc hsK) fun A hA => ?_)
  · rw [← Real.sqrt_mul hc', mul_div_cancel_right₀ _ hsK.ne']
    congr 2
    field_simp
  filter_upwards [hK A hA] with M hM C hC hcard P hP hS
  obtain ⟨S, hS, hSd, hSc⟩ := hS
  obtain ⟨X, hX, hXc, hp⟩ := hM C hC hcard P hP ⟨S, hS, hSd, by
    refine le_of_eq_of_le ?_ hSc
    rw [← mul_assoc, Real.sqrt_div hK0.le]
    congr 1
    field_simp
    rw [Real.sq_sqrt hK0.le]⟩
  refine ⟨X, hX, hXc, fun sel hsel w => ?_⟩
  have := sum_sq_marg_approxCliqueTight sdiff_subset (by positivity : (0 : ℚ) < 1 + δ) hp hK2
    le_rfl hsel w
  push_cast at this
  exact this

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
  refine limsup_le_of_deletion_disjoint_sidon fun δ hδ hδ2 =>
    ((h δ hδ).and_eventually (eventually_gt_atTop 0)).mono fun K ⟨hK', hK⟩ A hA => ?_
  filter_upwards [hK' A hA, eventually_gt_atTop 0] with M hM hM0 C hC hcard P hP ⟨S, hS, hSd, hSc⟩
  have hm0 : 0 < m M := Real.sqrt_pos.mpr (by exact_mod_cast hM0)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hsK := Real.sqrt_pos.mpr hK0
  have hδ' : (δ : ℝ) < 1 / 2 := by simpa using (Rat.cast_lt (K := ℝ)).2 hδ2
  have hs : Real.sqrt (2 * K) * Real.sqrt (K / 2) = K := by
    rw [← Real.sqrt_mul (by positivity), show 2 * (K : ℝ) * (K / 2) = K ^ 2 by ring,
      Real.sqrt_sq hK0.le]
  have hhalf : 1 / 2 * Real.sqrt K ≤ Real.sqrt (K / 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hK0.le]
    linarith
  -- the sets are disjoint, so the leaf is large
  refine hM C hC hcard P hP ?_ ?_
  · refine lt_of_lt_of_le ?_ (hSc.trans ?_)
    · exact mul_lt_mul_of_pos_right (lt_of_lt_of_le (mul_lt_mul_of_pos_right hδ' hsK) hhalf) hm0
    · rw [← Nat.cast_sum, ← card_biUnion fun i _ j _ hij => hSd hij]
      exact_mod_cast card_le_card (biUnion_subset.2 fun i _ => (hS i).1)
  -- one of them has at least the average size
  · obtain ⟨i, -, hi⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin K)))
      (f := fun _ => m M) (g := fun i => Real.sqrt (2 * K) * (S i).card)
      ⟨⟨0, hK⟩, mem_univ _⟩ (by
        rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc (K : ℝ) * m M = Real.sqrt (2 * K) * (Real.sqrt (K / 2) * m M) := by
              rw [← mul_assoc, hs]
          _ ≤ _ := by gcongr)
    exact ⟨S i, (hS i).1, (hS i).2.1, (hS i).2.2, hi⟩

end ErdosSwarm.Erdos530Marginal
