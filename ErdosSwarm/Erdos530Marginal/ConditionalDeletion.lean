import ErdosSwarm.Erdos530Marginal.MainTwoThirds

/-!
# Deleting few vertices to reach the clique value gives `1/√2` (Erdős #530, conditional)

Theorem 1 of `experiments/erdos530/upper-marginal-sharp/terminal/CONDITIONAL.md`. Suppose every
final leaf has a set `X` of at most `ε√M` live sites such that every selection rule satisfies
`∑_{v ∉ X} w_v p_v² ≤ c α_w` with the clique constant `c = b/(2 − b)`, `b = 1/K`. The marginal
window then runs on the live set without `X`, and `X` adds at most `bε√M` to the mean, so the
coefficient at retention `1/K` is `1/√(2 − 1/K) + ε/√K`. As `K → ∞` it tends to `1/√2`.

**Conditional.** The deletion hypothesis is not proved; the unconditional constant stays
`√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).

* `TerminalPacking.mono`: the terminal hypotheses pass to subsets;
* `mean_le_of_deletion`: the bound on the marginal sum;
* `eventually_ell_lt_of_deletion_sidon`: the bound at one retention, for any constant, with the
  hypothesis only for leaves that contain `K` disjoint independent Sidon sets of large total size;
* `eventually_ell_lt_of_deletion_sidon_host`, `eventually_ell_lt_of_deletion_host`: the hypothesis is
  needed only for hosts of at most `A√M` sites, for one `A` of order `√K`;
* `eventually_ell_lt_of_deletion_const`: the same with the hypothesis for all leaves;
* `eventually_ell_lt_of_deletion`: the same at the clique constant;
* `limsup_le_of_deletion`: the limsup bound.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- The terminal hypotheses pass to subsets of the live set. -/
theorem TerminalPacking.mono {M : ℕ} {G : SimpleGraph ℕ} {U Y : Finset ℕ} {V D : ℝ}
    (hT : TerminalPacking M G U V D) (hY : Y ⊆ U) : TerminalPacking M G Y V D := by
  intro S hS hI
  obtain ⟨hV, A, g, hm, hD⟩ := hT S (hS.trans hY) hI
  refine ⟨hV, A ∩ ((Y \ S) ×ˢ S), g, ?_, ?_⟩
  · obtain ⟨-, hd, hi⟩ := hm
    exact ⟨inter_subset_right, fun p hp => hd p (mem_inter.1 hp).1,
      fun p hp r hr => hi p (mem_inter.1 hp).1 r (mem_inter.1 hr).1⟩
  · have hsub : ((Y \ S) ×ˢ S) \ (A ∩ ((Y \ S) ×ˢ S)) ⊆ ((U \ S) ×ˢ S) \ A := by
      intro x hx
      obtain ⟨hx, hxA⟩ := mem_sdiff.1 hx
      exact mem_sdiff.2 ⟨product_subset_product_left (sdiff_subset_sdiff hY subset_rfl) hx,
        fun h => hxA (mem_inter.2 ⟨h, hx⟩)⟩
    exact le_trans (by exact_mod_cast card_le_card hsub) hD

/-- The mean bound after deleting `X`: the marginal window on `U \ X` at the coefficient `δ`,
plus at most `b` for each site of `X`. -/
theorem mean_le_of_deletion {M : ℕ} (hM : 0 < M) {G : SimpleGraph ℕ} {U X : Finset ℕ}
    {V D b δ η ε : ℝ} (hU : U ⊆ host M) (hT : TerminalPacking M G U V D)
    (hb0 : 0 < b) (hb1 : b < 1) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hB : ((U.card : ℝ) + 2 * V + D) / M < η ^ 2) (hX : X ⊆ U)
    (hXc : (X.card : ℝ) ≤ ε * m M) {sel : Finset ℕ → Finset ℕ} (hsel : Selection G U sel)
    (hsq : ∀ w : ℕ → ℕ, ∑ v ∈ U \ X, (w v : ℝ) * marg U b sel v ^ 2 ≤
      δ * alphaW G w (U \ X)) :
    ∑ v ∈ U, marg U b sel v ≤
      (1 + η) * Real.sqrt δ * m M + Real.sqrt (δ * (1 + η)) + b * ε * m M := by
  have hYU : U \ X ⊆ U := sdiff_subset
  have hYcard : (((U \ X).card : ℕ) : ℝ) ≤ U.card := by exact_mod_cast card_le_card hYU
  have hB' : (((U \ X).card : ℝ) + 2 * V + D) / M < η ^ 2 :=
    lt_of_le_of_lt (by gcongr) hB
  have h1 := LargeEventK.marginal_sum_le hM hδ hη hB'
    (MarginalWindowProof.window_core (W := ⌈η * M⌉₊) (hYU.trans hU)
      (LargeEventK.window_pos hM hη) hδ
      (fun v _ => MarginalWindowProof.marg_nonneg U hb0.le hb1.le sel v) hsq
      fun _ hA => endpoint_weight (hYU.trans hU) (hT.mono hYU) hA)
  have h2 : ∑ v ∈ X, marg U b sel v ≤ b * ε * m M := by
    calc ∑ v ∈ X, marg U b sel v ≤ ∑ _v ∈ X, b :=
          sum_le_sum fun v hv => (marg_mem_Icc hsel hb0.le hb1.le (hX hv)).2
      _ = b * X.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ b * (ε * m M) := by gcongr
      _ = _ := by ring
  rw [← sum_sdiff hX]
  linarith

/-- One retention `1/K` and any constant `δ` in the marginal inequality: under the deletion
hypothesis `ℓ(N) < c √N` eventually, for every `c > √δ √K + ε/√K`. The hypothesis is needed only for
leaves that contain `K` pairwise disjoint independent Sidon sets with at least `K τ √M` sites in
total, for any `τ < c/√K`: otherwise the mean size of the largest retained independent Sidon set is
at most `τ √M` (`exists_disjoint_sidon`). It is also needed only for hosts of at most `A √M` sites,
for one `A` of order `√K`. -/
theorem eventually_ell_lt_of_deletion_sidon_host {K : ℕ} (hK : 2 ≤ K) {ε δ c τ A : ℝ} (hε : 0 ≤ ε)
    (hδ0 : 0 ≤ δ) (hc : Real.sqrt δ * Real.sqrt K + ε / Real.sqrt K < c)
    (hτ : τ < c / Real.sqrt K)
    (hAle : c / Real.sqrt K / 2 + 1 + 3 / (c / Real.sqrt K / 2) ≤ A)
    (hdel : ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (∃ S : Fin K → Finset ℕ,
          (∀ i, S i ⊆ P.live ∧ IsSidon (S i : Set ℕ) ∧ P.graph.IsIndepSet (S i : Set ℕ)) ∧
          Pairwise (fun i j => Disjoint (S i) (S j)) ∧
          K * (τ * m M) ≤ ∑ i, ((S i).card : ℝ)) →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ ε * m M ∧
          ∀ sel : Finset ℕ → Finset ℕ, Selection P.graph P.live sel → ∀ w : ℕ → ℕ,
            ∑ v ∈ P.live \ X, (w v : ℝ) * marg P.live (1 / (K : ℝ)) sel v ^ 2 ≤
              δ * alphaW P.graph w (P.live \ X)) :
    ∀ᶠ N : ℕ in atTop, (Erdos530FC.ell N : ℝ) < c * Real.sqrt N := by
  have hKpos : 0 < K := by omega
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK0
  have hsKsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK0.le
  set b : ℝ := 1 / (K : ℝ) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b < 1 := by rw [hb, div_lt_one hK0]; exact hK1
  have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc
  set κ := c / Real.sqrt K with hκ
  have hκ0 : 0 < κ := div_pos hc0 hsK
  set e := Real.sqrt δ with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hlt : e + b * ε < κ := by
    have h1 : e = e * Real.sqrt K / Real.sqrt K := (mul_div_cancel_right₀ _ hsK.ne').symm
    have h2 : b * ε = ε / Real.sqrt K / Real.sqrt K := by
      rw [div_div, ← pow_two, hsKsq, hb]; ring
    rw [h1, h2, ← add_div, hκ]
    exact div_lt_div_of_pos_right hc hsK
  set s := min (κ - (e + b * ε)) (κ - τ) with hs
  have hs0 : 0 < s := lt_min (sub_pos.mpr hlt) (sub_pos.mpr hτ)
  have hs1 : e + b * ε + s ≤ κ := by linarith [min_le_left (κ - (e + b * ε)) (κ - τ)]
  have hs2 : τ + s ≤ κ := by linarith [min_le_right (κ - (e + b * ε)) (κ - τ)]
  set η := s / (3 * (e + 1)) with hη
  have hη0 : 0 < η := by positivity
  set g := s / 3 with hg
  have hg0 : 0 < g := by positivity
  have hηe : η * e ≤ s / 3 := by
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set σ := κ / 2 with hσ
  have hσ0 : 0 < σ := by positivity
  have hσκ : σ < κ := by rw [hσ]; linarith
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hAle
  have hAm : 2 < σ * (A - σ - 1) := by
    have h1 : σ * (3 / σ) = 3 := mul_div_cancel₀ _ hσ0.ne'
    have h2 : σ * (3 / σ) ≤ σ * (A - σ - 1) := by
      gcongr
      linarith
    linarith
  have hκc : κ ^ 2 * K ≤ c ^ 2 := by
    rw [hκ, div_pow, hsKsq, div_mul_cancel₀ _ hK0.ne']
  refine MainTwoThirds.ell_lt_of_large_event hKpos hc0.le hκ0.le hκc ?_
  have hrsmall := (tendsto_record_rate A).eventually (gt_mem_nhds (by positivity : 0 < s / 6))
  have hmlarge : ∀ᶠ M : ℕ in atTop, 6 * Real.sqrt (δ * (1 + η)) / s ≤ m M :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [OuterCoverK.outer_cover_eventually hσ0 hσκ hAm,
    terminal_budget_eventually hA0 hη0,
    leaf_count_eventually hA0 (by positivity : 0 < 2 * g ^ 2 / A)
      OuterCoverK.outerCost_div_sqrt_tendsto, hdel, hrsmall, hmlarge,
    eventually_gt_atTop 0] with M hcov hbud hleaf hD hr hmM hM
  have hm0 : 0 ≤ m M := Real.sqrt_nonneg _
  refine LargeEventK.large_event_of_sidonNum hM (HostK.deltaK K) (g := g)
    (r := 12 * A / m M ^ (1 / 8 : ℝ))
    (a := max ((1 + η) * e * m M + Real.sqrt (δ * (1 + η)) + b * ε * m M) (τ * m M)) hA0 hg0 ?_
    hcov (fun C hC hcard P hP => ?_) (fun _ => hleaf)
  · have h1 := mul_le_mul_of_nonneg_right hr.le hm0
    have h2 : Real.sqrt (δ * (1 + η)) ≤ s / 6 * m M := by
      rw [div_le_iff₀ hs0] at hmM
      linarith
    have h3 := mul_le_mul_of_nonneg_right hηe hm0
    have h4 := mul_le_mul_of_nonneg_right hs1 hm0
    have h5 := mul_le_mul_of_nonneg_right hs2 hm0
    have h6 := mul_nonneg hs0.le hm0
    rw [hg, add_right_comm, ← le_sub_iff_add_le']
    exact max_le (by linarith) (by linarith)
  · obtain ⟨V, D, hT, hB, hf⟩ := hbud hC hcard P hP
    refine ⟨hf, ?_⟩
    rw [HostK.one_sub_deltaK K]
    by_contra! hlarge
    obtain ⟨S, hS, hSd, hSc⟩ := exists_disjoint_sidon hKpos hlarge
    obtain ⟨X, hX, hXc, hsq⟩ := hD C hC hcard P hP ⟨S, hS, hSd,
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hK0.le).trans hSc.le⟩
    refine absurd (bern_sidonNum_le fun sel hsel => ?_) hlarge.not_ge
    exact (mean_le_of_deletion hM ((Erdos530Gap93.live_subset_of_mem_leavesT hP).trans hC) hT hb0
      hb1 hδ0 hη0 hB hX hXc hsel (hsq sel hsel)).trans (le_max_left _ _)

/-- The same with the hypothesis for hosts of `O(√M)` sites with any constant. -/
theorem eventually_ell_lt_of_deletion_sidon {K : ℕ} (hK : 2 ≤ K) {ε δ c τ : ℝ} (hε : 0 ≤ ε)
    (hδ0 : 0 ≤ δ) (hc : Real.sqrt δ * Real.sqrt K + ε / Real.sqrt K < c)
    (hτ : τ < c / Real.sqrt K)
    (hdel : ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (∃ S : Fin K → Finset ℕ,
          (∀ i, S i ⊆ P.live ∧ IsSidon (S i : Set ℕ) ∧ P.graph.IsIndepSet (S i : Set ℕ)) ∧
          Pairwise (fun i j => Disjoint (S i) (S j)) ∧
          K * (τ * m M) ≤ ∑ i, ((S i).card : ℝ)) →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ ε * m M ∧
          ∀ sel : Finset ℕ → Finset ℕ, Selection P.graph P.live sel → ∀ w : ℕ → ℕ,
            ∑ v ∈ P.live \ X, (w v : ℝ) * marg P.live (1 / (K : ℝ)) sel v ^ 2 ≤
              δ * alphaW P.graph w (P.live \ X)) :
    ∀ᶠ N : ℕ in atTop, (Erdos530FC.ell N : ℝ) < c * Real.sqrt N := by
  have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < K))
  exact eventually_ell_lt_of_deletion_sidon_host hK hε hδ0 hc hτ le_rfl (hdel _ (by positivity))

/-- One retention `1/K` and any constant `δ` in the marginal inequality: under the deletion
hypothesis `ℓ(N) < c √N` eventually, for every `c > √δ √K + ε/√K`. -/
theorem eventually_ell_lt_of_deletion_const {K : ℕ} (hK : 2 ≤ K) {ε δ c : ℝ} (hε : 0 ≤ ε)
    (hδ0 : 0 ≤ δ) (hc : Real.sqrt δ * Real.sqrt K + ε / Real.sqrt K < c)
    (hdel : ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ ε * m M ∧
          ∀ sel : Finset ℕ → Finset ℕ, Selection P.graph P.live sel → ∀ w : ℕ → ℕ,
            ∑ v ∈ P.live \ X, (w v : ℝ) * marg P.live (1 / (K : ℝ)) sel v ^ 2 ≤
              δ * alphaW P.graph w (P.live \ X)) :
    ∀ᶠ N : ℕ in atTop, (Erdos530FC.ell N : ℝ) < c * Real.sqrt N :=
  eventually_ell_lt_of_deletion_sidon hK hε hδ0 hc
    (div_pos (lt_of_le_of_lt (by positivity) hc) (Real.sqrt_pos.mpr (by positivity)))
    fun A hA => (hdel A hA).mono fun _ h C hC hcard P hP _ => h C hC hcard P hP

/-- One retention `1/K`: under the deletion hypothesis for hosts of at most `A √M` sites, for one `A`
of order `√K`, `ℓ(N) < c √N` eventually, for every `c > 1/√(2 − 1/K) + ε/√K`. -/
theorem eventually_ell_lt_of_deletion_host {K : ℕ} (hK : 2 ≤ K) {ε c A : ℝ} (hε : 0 ≤ ε)
    (hc : 1 / Real.sqrt (2 - 1 / (K : ℝ)) + ε / Real.sqrt K < c)
    (hA : c / Real.sqrt K / 2 + 1 + 3 / (c / Real.sqrt K / 2) ≤ A)
    (hdel : ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ ε * m M ∧
          ∀ sel : Finset ℕ → Finset ℕ, Selection P.graph P.live sel → ∀ w : ℕ → ℕ,
            ∑ v ∈ P.live \ X, (w v : ℝ) * marg P.live (1 / (K : ℝ)) sel v ^ 2 ≤
              (1 / (K : ℝ)) / (2 - 1 / (K : ℝ)) * alphaW P.graph w (P.live \ X)) :
    ∀ᶠ N : ℕ in atTop, (Erdos530FC.ell N : ℝ) < c * Real.sqrt N := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK1 : 1 / (K : ℝ) < 2 := by
    rw [div_lt_iff₀ hK0]
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc
  refine eventually_ell_lt_of_deletion_sidon_host hK hε
    (div_nonneg (by positivity) (by linarith)) (lt_of_eq_of_lt ?_ hc)
    (div_pos hc0 (Real.sqrt_pos.mpr hK0)) hA
    (hdel.mono fun _ h C hC hcard P hP _ => h C hC hcard P hP)
  rw [← Real.sqrt_mul (div_nonneg (by positivity) (by linarith)), div_mul_eq_mul_div,
    one_div_mul_cancel hK0.ne', Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- One retention `1/K`: under the deletion hypothesis `ℓ(N) < c √N` eventually, for every
`c > 1/√(2 − 1/K) + ε/√K`. -/
theorem eventually_ell_lt_of_deletion {K : ℕ} (hK : 2 ≤ K) {ε c : ℝ} (hε : 0 ≤ ε)
    (hc : 1 / Real.sqrt (2 - 1 / (K : ℝ)) + ε / Real.sqrt K < c)
    (hdel : ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ ε * m M ∧
          ∀ sel : Finset ℕ → Finset ℕ, Selection P.graph P.live sel → ∀ w : ℕ → ℕ,
            ∑ v ∈ P.live \ X, (w v : ℝ) * marg P.live (1 / (K : ℝ)) sel v ^ 2 ≤
              (1 / (K : ℝ)) / (2 - 1 / (K : ℝ)) * alphaW P.graph w (P.live \ X)) :
    ∀ᶠ N : ℕ in atTop, (Erdos530FC.ell N : ℝ) < c * Real.sqrt N := by
  have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < K))
  exact eventually_ell_lt_of_deletion_host hK hε hc le_rfl (hdel _ (by positivity))

/-- **Conditional deletion theorem** (CONDITIONAL.md, Theorem 1). Fix `ε ≥ 0`. If for infinitely
many `K` every final leaf has a set `X` of at most `ε√M` live sites outside which every rule has
the clique value at retention `1/K`, then `limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is open. -/
theorem limsup_le_of_deletion {ε : ℝ} (hε : 0 ≤ ε)
    (hdel : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ ε * m M ∧
          ∀ sel : Finset ℕ → Finset ℕ, Selection P.graph P.live sel → ∀ w : ℕ → ℕ,
            ∑ v ∈ P.live \ X, (w v : ℝ) * marg P.live (1 / (K : ℝ)) sel v ^ 2 ≤
              (1 / (K : ℝ)) / (2 - 1 / (K : ℝ)) * alphaW P.graph w (P.live \ X)) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_forall_gt fun c hc => ?_
  have hinv : Tendsto (fun K : ℕ => 1 / (K : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun K : ℕ => 1 / Real.sqrt (2 - 1 / (K : ℝ))) atTop
      (𝓝 (1 / Real.sqrt 2)) := by
    have := (hinv.const_sub 2).sqrt
    rw [sub_zero] at this
    exact tendsto_const_nhds.div this (by positivity)
  have h2 : Tendsto (fun K : ℕ => ε / Real.sqrt K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h3 := h1.add h2
  rw [add_zero] at h3
  obtain ⟨K, hdelK, hK, hKc⟩ := (hdel.and_eventually
    ((eventually_ge_atTop 2).and (h3.eventually (gt_mem_nhds hc)))).exists
  exact eventually_atTop.mp (eventually_ell_lt_of_deletion hK hε hKc hdelK)

end ErdosSwarm.Erdos530Marginal
