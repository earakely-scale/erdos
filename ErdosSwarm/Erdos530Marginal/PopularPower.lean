import ErdosSwarm.Erdos530Marginal.PopularBall

/-!
# Erdős #530 P9gq: popular components are cliques for a threshold `m^(1 - η)`

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, questions (P1) and (P2) of
§7. In leaves of bounded average degree, P9gm (`PopularComponent.lean`) gives clique components
outside an exceptional set. An edge is popular if at least `⌈c m⌉` ordered adjacent pairs of live
sites share its difference or its sum, where `m = √M`. Question (P2) concerns the remaining edges.
Lowering the threshold lets us include more edges in the popular graph.

**Lean-checked here**, with `θ_R = ⌈m^(1 - 1/(8R)) / (128 A)⌉` (`powerThreshold`).
Fix `R ≥ 1` and `A, ε > 0`. Both clique estimates hold for all sufficiently large `M`.
* `exists_ballCliques_power`: In every final leaf of average degree at most
  `m^(1/(8R))` of a host of at most `A m` sites, for every `d`, all but `(√(48 d + 24) + ε) m` live
  sites have more than `d` neighbours along edges that are popular for `θ_R`, and their popular balls
  of radius `R` are cliques of `G`. The threshold does not depend on the average degree.
* `exists_componentCliques_power`: if the average degree is at most a constant `D` and
  `2 D A ≤ ε R`, then all but `(√(48 d + 24) + ε) m` live sites lie in components of the graph of edges
  popular for `θ_R` that are cliques of at least `d + 2` sites.
* `popularOn_anti`: lowering the threshold only adds edges. So each of these cliques is a union of
  components for any larger threshold, and those components are completely joined in `G`.
* `limsup_le_of_deletion_components_power`: in the deletion hypothesis of
  `limsup_le_of_deletion_band_host` one may assume this for leaves of average degree at most `D K`, for
  any function `D`.

**Proof.** The first statement is `exists_ballCliques` (P9gn) for the degree bound `m^(1/(8R))`, which
may be larger than the actual average degree. For the second, at most `max D 0 · A m / R` sites have
`R` or more neighbours. At a site with fewer neighbours whose popular ball is a clique, this ball
contains the whole popular component.

Edges whose labels are shared by fewer than `θ_R` pairs are still uncontrolled, and
`η = 1/(8R)` tends to `0` as `D` grows. (P1) for growing average degree, (P2) and the deletion hypothesis
stay open, and no unconditional bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap Refinement.Accounting
  ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds live_subset_of_mem_leavesT)
open scoped Classical Topology

/-- The threshold `⌈m^(1 - 1/(8R)) / (128 A)⌉`, `m = √M`. -/
noncomputable def powerThreshold (A : ℝ) (R M : ℕ) : ℕ :=
  ⌈m M ^ (1 - 1 / (8 * R) : ℝ) / (128 * A)⌉₊

/-- **Lowering the threshold only adds popular edges.** -/
theorem popularOn_anti (G : SimpleGraph ℕ) (U : Finset ℕ) {θ θ' : ℕ} (h : θ' ≤ θ) :
    popularOn G U θ ≤ popularOn G U θ' :=
  fun _ _ ⟨hx, hy, hG, hp⟩ => ⟨hx, hy, hG, hp.imp fun _ => h.trans⟩

/-- **Popular balls are cliques for one threshold `m^(1 - 1/(8R))`.** Fix `R ≥ 1`, `A > 0` and `ε > 0`.
Eventually in `M`: in every final leaf of average degree at most `m^(1/(8R))` of a host of at most `A m`
sites, for every `d`, all but `(√(48 d + 24) + ε) m` live sites have more than `d` popular neighbours
for `powerThreshold A R M`, and their popular balls of radius `R` are cliques. -/
theorem exists_ballCliques_power {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) {R : ℕ} (hR : 0 < R) :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (#C : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (degreeSum P.graph P.live : ℝ) ≤ m M ^ (1 / (8 * R) : ℝ) * #P.live → ∀ d : ℕ,
          ∃ B ⊆ P.live, (#B : ℝ) ≤ (Real.sqrt (48 * d + 24) + ε) * m M ∧
            BallCliques P.graph P.live B (powerThreshold A R M) R (d + 1) := by
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  filter_upwards [exists_ballCliques hA hε hR,
    TerminalBudgetA.tendsto_mu.eventually_ge_atTop (1 : ℝ)] with M h1 hμ C hC hcard P hP hdeg d
  have hm1 : 1 ≤ m M := by
    rw [← TerminalBudgetA.mu_pow_eight M]
    exact one_le_pow₀ hμ
  have hm0 : 0 < m M := by linarith
  have hpow : (m M ^ (1 / (8 * R) : ℝ)) ^ R = m M ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    congr 1
    field_simp
  have hθ : m M / (128 * A * m M ^ (1 / (8 * R) : ℝ)) =
      m M ^ (1 - 1 / (8 * R) : ℝ) / (128 * A) := by
    rw [Real.rpow_sub hm0, Real.rpow_one, div_div, mul_comm (128 * A)]
  have h2 := h1 C hC hcard P hP _ (Real.one_le_rpow hm1 (by positivity)) hpow.le hdeg d
  rwa [hθ] at h2

/-- **Popular components are cliques for the threshold `m^(1 - 1/(8R))`.** Let `A, ε > 0`, `R ≥ 1` and
`2 D A ≤ ε R`. Eventually in `M`: in every final leaf of average degree at most `D` of a host of at most
`A m` sites, for every `d`, all but `(√(48 d + 24) + ε) m` live sites lie in a component of the graph of
edges that are popular for `powerThreshold A R M` that is a clique with at least `d + 2` sites. -/
theorem exists_componentCliques_power {A D ε : ℝ} (hA : 0 < A) (hε : 0 < ε) {R : ℕ} (hR : 0 < R)
    (hDR : 2 * (D * A) ≤ ε * R) :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (#C : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (degreeSum P.graph P.live : ℝ) ≤ D * #P.live → ∀ d : ℕ,
          ∃ B ⊆ P.live, (#B : ℝ) ≤ (Real.sqrt (48 * d + 24) + ε) * m M ∧
            ComponentCliques P.graph P.live B (powerThreshold A R M) (d + 2) := by
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hm : Tendsto m atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [exists_ballCliques_power hA (half_pos hε) hR,
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (8 * R))).comp hm).eventually_ge_atTop
      (max D 0)] with M h1 hD C hC hcard P hP hdeg d
  have hm0 : 0 ≤ m M := Real.sqrt_nonneg _
  set θ := powerThreshold A R M
  have hE : (degreeSum P.graph P.live : ℝ) ≤ max D 0 * #P.live :=
    hdeg.trans (by gcongr; exact le_max_left _ _)
  obtain ⟨B₁, hB₁, hB₁c, h2⟩ := h1 C hC hcard P hP (hE.trans (by gcongr; exact hD)) d
  have hlive : (#P.live : ℝ) ≤ A * m M :=
    le_trans (by exact_mod_cast card_le_card (live_subset_of_mem_leavesT hP)) hcard
  set B₂ := P.live.filter fun v => R ≤ #(P.live.filter (P.graph.Adj v)) with hB₂
  have hc2 : (#B₂ : ℝ) ≤ ε / 2 * m M := by
    have h3 : #B₂ * R ≤ degreeSum P.graph P.live :=
      (card_nsmul_le_sum B₂ (fun v => #(P.live.filter (P.graph.Adj v))) R fun v hv =>
        (mem_filter.1 hv).2).trans (sum_le_sum_of_subset (filter_subset _ _))
    have h4 : max D 0 * A ≤ ε / 2 * R := by
      rcases max_cases D 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · linarith
      · rw [zero_mul]; positivity
    refine le_of_mul_le_mul_right ?_ hR0
    calc (#B₂ : ℝ) * R ≤ degreeSum P.graph P.live := by exact_mod_cast h3
      _ ≤ max D 0 * (A * m M) := hE.trans (by gcongr)
      _ = max D 0 * A * m M := by ring
      _ ≤ ε / 2 * R * m M := by gcongr
      _ = _ := by ring
  have hB : ∀ v ∈ P.live \ (B₁ ∪ B₂), v ∈ P.live \ B₁ ∧ v ∈ P.live ∧
      #(P.live.filter (P.graph.Adj v)) < R := by
    intro v hv
    obtain ⟨hv, h3⟩ := mem_sdiff.1 hv
    rw [mem_union, not_or] at h3
    exact ⟨mem_sdiff.2 ⟨hv, h3.1⟩, hv, not_le.1 fun h => h3.2 (mem_filter.2 ⟨hv, h⟩)⟩
  refine ⟨B₁ ∪ B₂, union_subset hB₁ (filter_subset _ _), ?_, fun v hv => ?_, fun v hv => ?_⟩
  · have h3 : (#(B₁ ∪ B₂) : ℝ) ≤ #B₁ + #B₂ := by exact_mod_cast card_union_le _ _
    linarith
  · obtain ⟨hv₁, -, h3⟩ := hB v hv
    exact h2.isClique_component hv₁ h3
  · obtain ⟨hv₁, hv, -⟩ := hB v hv
    have h3 : v ∉ popularNbrs P.graph P.live θ v := fun h => (mem_filter.1 h).2.1.ne rfl
    have h4 : insert v (popularNbrs P.graph P.live θ v) ⊆
        P.live.filter ((popularOn P.graph P.live θ).Reachable v) := by
      refine insert_subset (mem_filter.2 ⟨hv, .refl _⟩) fun w hw => ?_
      obtain ⟨hw, h⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨hw, SimpleGraph.Adj.reachable
        (show (popularOn P.graph P.live θ).Adj v w from ⟨hv, hw, h⟩)⟩
    have h5 : (#(popularNbrs P.graph P.live θ v) : ℝ) + 1 ≤
        #(P.live.filter ((popularOn P.graph P.live θ).Reachable v)) := by
      have := card_le_card h4
      rw [card_insert_of_notMem h3] at this
      exact_mod_cast this
    linarith [h2.card v hv₁]

/-- **Leaves of bounded average degree may be assumed to have clique components for a threshold
`m^(1 - η)`.** As `limsup_le_of_deletion_components`, with `powerThreshold (10 √K) R M` in place of
`⌈c m⌉`: the deletion hypothesis has to hold for some `R ≥ 1` with `60 D K ≤ δ R`. Here `D` is any
function of `K`. The hypothesis is open for these leaves and for leaves of larger average degree. -/
theorem limsup_le_of_deletion_components_power (D : ℕ → ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∃ R : ℕ, 0 < R ∧ 60 * D K ≤ δ * R ∧
      ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ 10 * Real.sqrt K * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        ((degreeSum P.graph P.live : ℝ) ≤ D K * #P.live →
          ∃ B ⊆ P.live, (B.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
            ComponentCliques P.graph P.live B (powerThreshold (10 * Real.sqrt K) R M)
              (δ ^ 2 * K / 200)) →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          CliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ)))
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  have hs : Tendsto (fun K : ℕ => Real.sqrt K) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine limsup_le_of_deletion_band_host fun δ hδ => ((h δ hδ).and_eventually
    (hs.eventually_ge_atTop (1 + 30 / δ))).mono fun K ⟨⟨R, hR, hDR, hK⟩, hK1⟩ => ?_
  set s := Real.sqrt K with hsdef
  have hs30 : 30 ≤ δ * s := by
    have : 30 / δ ≤ s := by linarith
    rw [div_le_iff₀ hδ] at this
    linarith
  have hs0 : 0 < s := by
    have : 0 < 30 / δ := by positivity
    linarith
  have hsK : s ^ 2 = K := Real.sq_sqrt (Nat.cast_nonneg K)
  set d := ⌊δ ^ 2 * K / 200⌋₊
  have hd : (d : ℝ) ≤ δ ^ 2 * K / 200 := Nat.floor_le (by positivity)
  have hd2 : δ ^ 2 * K / 200 ≤ d + 2 := by linarith [Nat.lt_floor_add_one (δ ^ 2 * K / 200)]
  have hDR' : 2 * (D K * (10 * s)) ≤ δ * s / 3 * R := by
    have := mul_le_mul_of_nonneg_right hDR hs0.le
    linarith
  filter_upwards [hK, exists_componentCliques_power (by positivity : 0 < 10 * s)
    (by positivity : 0 < δ * s / 3) hR hDR'] with M h1 h2 C hC hcard P hP hlt
  refine h1 C hC hcard P hP hlt fun hdeg => ?_
  obtain ⟨B, hB, hBc, h3⟩ := h2 C hC hcard P hP hdeg d
  refine ⟨B, hB, hBc.trans ?_, h3.clique, fun v hv => hd2.trans (h3.card v hv)⟩
  have h4 : Real.sqrt (48 * d + 24) ≤ 2 / 3 * (δ * s) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h5 : δ ^ 2 * K = (δ * s) ^ 2 := by rw [mul_pow, hsK]
    rw [h5] at hd
    nlinarith
  have : 0 ≤ m M := Real.sqrt_nonneg _
  gcongr
  linarith

end ErdosSwarm.Erdos530Marginal
