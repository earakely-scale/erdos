import ErdosSwarm.Erdos530Marginal.PopularComponent

/-!
# Erdős #530 P9gn: popular balls are cliques when the average degree is a small power of `m`

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, question (P1) of §7. In
general leaves, popular paths of at most three edges close up in `G` (`PopularPath.lean`, P9gk). In
leaves of bounded average degree all popular paths do (`PopularComponent.lean`, P9gm). This file treats
average degrees between these cases.

**Lean-checked here**, with `m = √M`:
* `exists_ballCliques`: fix `R`, `A`, `ε`. In every final leaf of average degree at most `D`, where
  `D ^ R ≤ m^(1/8)`, of a host of at most `A m` sites, all but `(√(48 d + 24) + ε) m` live sites `v`
  have more than `d` popular neighbours, and the sites at popular distance at most `R` from `v` form a
  clique of `G`. Here an edge is popular for `θ = ⌈m / (128 A D)⌉`.
* `BallCliques.adj_of_length_le`: so two distinct sites joined by a popular walk of at most `2 R` edges
  are adjacent, unless the middle vertex is one of the exceptional sites.
* `BallCliques.isClique_component`: the popular component of a site that is not exceptional and has fewer
  than `R` neighbours is a clique.
* `limsup_le_of_deletion_balls`: in the deletion hypothesis of `limsup_le_of_deletion_band_host` one may
  assume this, with `R` any function of `K`.

**Proof.** At most `256 A² D²` labels are popular. So walks of at most `R` steps have `O(D^(2R))`
composite labels, pairs of them `O(D^(4R)) = O(m^(1/2))`, and at most `140 L²` ordered pairs of
non-adjacent sites have a given label. As `L ~ m^(1/8)`, this is `O(m^(3/4)) = o(m)`.

For `R = 2` this covers popular paths of four edges, which P9gk does not reach, but only for average
degree at most `m^(1/16)`. A final leaf may have degrees up to `L ~ m^(1/8)`. Longer popular paths, and
so (P1), stay open when the average degree grows with `M`, and so do (P2) and the deletion hypothesis.
No unconditional bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap Refinement.Accounting
  ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds live_subset_of_mem_leavesT)
open scoped Classical Topology

/-- Outside `B`, every site of `U` has at least `D` popular neighbours, and the sites that it reaches by
popular walks of at most `R` edges form a clique of `G`. -/
structure BallCliques (G : SimpleGraph ℕ) (U B : Finset ℕ) (θ R : ℕ) (D : ℝ) : Prop where
  clique : ∀ v ∈ U \ B, G.IsClique {x | ∃ p : (popularOn G U θ).Walk v x, p.length ≤ R}
  card : ∀ v ∈ U \ B, D ≤ #(popularNbrs G U θ v)

namespace BallCliques
variable {G : SimpleGraph ℕ} {U B : Finset ℕ} {θ R : ℕ} {D : ℝ}

/-- **Popular walks of at most `2 R` edges close up**, unless their middle vertex is exceptional. -/
theorem adj_of_length_le (h : BallCliques G U B θ R D) {a b : ℕ} (ha : a ∈ U)
    (p : (popularOn G U θ).Walk a b) (hp : p.length ≤ 2 * R) (hB : p.getVert (p.length / 2) ∉ B)
    (hab : a ≠ b) : G.Adj a b := by
  refine h.clique _ (mem_sdiff.2 ⟨mem_of_walk ha (p.take _), hB⟩)
    ⟨(p.take (p.length / 2)).reverse, ?_⟩ ⟨p.drop (p.length / 2), ?_⟩ hab
  · rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.take_length]
    omega
  · rw [SimpleGraph.Walk.drop_length]
    omega

/-- **The popular component of a site with fewer than `R` neighbours is a clique**, unless the site is
exceptional. -/
theorem isClique_component (h : BallCliques G U B θ R D) {v : ℕ} (hv : v ∈ U \ B)
    (hdeg : #(U.filter (G.Adj v)) < R) : G.IsClique {x | (popularOn G U θ).Reachable v x} := by
  refine Erdos530Marginal.isClique_component (mem_sdiff.1 hv).1 (fun hw => ?_) hdeg
  obtain ⟨-, a, b, hab, hn, ha, hb⟩ := mem_filter.1 hw
  exact hn (h.clique v hv ha hb hab)

end BallCliques

/-- **Popular balls are cliques for small average degree.** Fix `R ≥ 1`, `A > 0` and `ε > 0`. Eventually
in `M`: in every final leaf of average degree at most `D`, `D ^ R ≤ m^(1/8)`, of a host of at most `A m`
sites, for every `d`, all but `(√(48 d + 24) + ε) m` live sites have more than `d` popular neighbours,
`θ = ⌈m / (128 A D)⌉`, and their popular balls of radius `R` are cliques. -/
theorem exists_ballCliques {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) {R : ℕ} (hR : 0 < R) :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (#C : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ D : ℝ, 1 ≤ D → D ^ R ≤ m M ^ (1 / 8 : ℝ) →
          (degreeSum P.graph P.live : ℝ) ≤ D * #P.live → ∀ d : ℕ,
            ∃ B ⊆ P.live, (#B : ℝ) ≤ (Real.sqrt (48 * d + 24) + ε) * m M ∧
              BallCliques P.graph P.live B ⌈m M / (128 * A * D)⌉₊ R (d + 1) := by
  set N : ℝ := 1 + 256 * A ^ 2 with hN
  have hN0 : 0 < N := by positivity
  filter_upwards [card_popularDegree_le_of_mul_le,
    TerminalBudgetA.tendsto_mu.eventually_ge_atTop (1024 : ℝ),
    TerminalBudgetA.tendsto_mu.eventually_ge_atTop (64 * A),
    TerminalBudgetA.tendsto_mu.eventually_ge_atTop (N ^ (2 * R) * 560 / ε)]
    with M h1 hμ hμA hμN C hC hcard P hP D hD hDR hdeg d
  have hμ8 := TerminalBudgetA.mu_pow_eight M
  set θ := ⌈m M / (128 * A * D)⌉₊ with hθ
  set x := m M ^ (1 / 8 : ℝ) with hx
  have hx1 : 1 ≤ x := le_trans (by norm_num) hμ
  have hx0 : 0 < x := by linarith
  have hL2 : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
    have := (Nat.ceil_lt_add_one hx0.le).le
    linarith
  have hm0 : 0 < m M := by rw [← hμ8]; positivity
  have hD0 : 0 < D := by linarith
  have hDx : D ≤ x := (le_self_pow₀ hD hR.ne').trans hDR
  have hlive : (#P.live : ℝ) ≤ A * m M :=
    le_trans (by exact_mod_cast card_le_card (live_subset_of_mem_leavesT hP)) hcard
  have hS : (degreeSum P.graph P.live : ℝ) ≤ D * A * m M := by
    rw [mul_assoc]
    exact hdeg.trans (by gcongr)
  -- the threshold is small against the degree sum
  have hθS : 32 * (θ : ℝ) * degreeSum P.graph P.live ≤ m M ^ 2 := by
    have h2 : (θ : ℝ) ≤ m M / (128 * A * D) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h3 : 64 * A * D ≤ m M := by
      calc _ ≤ x * x := by gcongr
        _ = x ^ 2 := by ring
        _ ≤ x ^ 8 := pow_le_pow_right₀ hx1 (by norm_num)
        _ = _ := hμ8
    have h4 : m M / (128 * A * D) * (D * A) = m M / 128 := by field_simp
    calc _ ≤ 32 * (m M / (128 * A * D) + 1) * (D * A * m M) := by gcongr
      _ = 1 / 4 * m M ^ 2 + 1 / 2 * (64 * A * D) * m M := by linear_combination 32 * m M * h4
      _ ≤ 1 / 4 * m M ^ 2 + 1 / 2 * m M * m M := by gcongr
      _ ≤ _ := by nlinarith
  -- few labels are popular
  have hΛ : (#(popularLabels P.graph P.live θ) : ℝ) ≤ 256 * A ^ 2 * D ^ 2 := by
    have h2 := mul_card_popularLabels_le P.graph P.live θ
    have h3 : #(adjPairs P.graph P.live) = degreeSum P.graph P.live := by
      simp only [degreeSum, adjPairs, card_eq_sum_ones, sum_filter, sum_product]
    rw [h3] at h2
    have h4 : (#(popularLabels P.graph P.live θ) : ℝ) * (m M / (128 * A * D)) ≤
        2 * (D * A * m M) := by
      calc _ ≤ (#(popularLabels P.graph P.live θ) : ℝ) * θ := by gcongr; exact Nat.le_ceil _
        _ ≤ degreeSum P.graph P.live * 2 := by exact_mod_cast h2
        _ ≤ _ := by linarith
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h4
    refine le_of_mul_le_mul_right (h4.trans_eq ?_) hm0
    ring
  set B₁ := P.live.filter fun v => #(popularNbrs P.graph P.live θ v) ≤ d with hB₁
  set B₂ := walkBad P.graph P.live θ R with hB₂
  have hc2 : (#B₂ : ℝ) ≤ ε * m M := by
    have h2 := card_walkBad_le (Nat.ceil_pos.2 hx0) hP θ R
    have h3 : 1 + (#(popularLabels P.graph P.live θ) : ℝ) ≤ N * D ^ 2 := by
      have : 1 ≤ D ^ 2 := one_le_pow₀ hD
      rw [hN]
      linarith
    rw [div_le_iff₀ hε] at hμN
    calc (#B₂ : ℝ) ≤ (1 + (#(popularLabels P.graph P.live θ) : ℝ)) ^ (2 * R) *
          (140 * (⌈x⌉₊ : ℝ) ^ 2) := by exact_mod_cast h2
      _ ≤ (N * D ^ 2) ^ (2 * R) * (140 * (2 * x) ^ 2) := by gcongr
      _ = N ^ (2 * R) * 560 * (D ^ R) ^ 4 * x ^ 2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * (2 * R) = R * 4 by ring]
        ring
      _ ≤ (x * ε) * x ^ 4 * x ^ 2 := by gcongr
      _ = ε * x ^ 7 := by ring
      _ ≤ ε * x ^ 8 := by gcongr; norm_num
      _ = _ := by rw [hμ8]
  refine ⟨B₁ ∪ B₂, union_subset (filter_subset _ _) (filter_subset _ _), ?_, ?_⟩
  · have h2 := h1 C hC P hP θ hθS d
    have h3 : (#(B₁ ∪ B₂) : ℝ) ≤ #B₁ + #B₂ := by exact_mod_cast card_union_le _ _
    linarith
  · refine ⟨fun v hv a ha b hb hab => ?_, fun v hv => ?_⟩ <;>
      obtain ⟨hv, h2⟩ := mem_sdiff.1 hv <;> rw [mem_union, not_or] at h2
    · by_contra hn
      exact h2.2 (mem_filter.2 ⟨hv, a, b, hab, hn, ha, hb⟩)
    · have : d < #(popularNbrs P.graph P.live θ v) :=
        not_le.1 fun h => h2.1 (mem_filter.2 ⟨hv, h⟩)
      exact_mod_cast this

/-- **In leaves of small average degree, popular balls may be assumed to be cliques.** As
`limsup_le_of_deletion_band_host`, but the deletion hypothesis is asked only for leaves with this
property: if the average degree is at most `D` with `D ^ R ≤ m^(1/8)`, `R = R K`, then outside at most
`δ √K m` sites every live site has at least `δ² K / 200` popular neighbours and its popular ball of
radius `R` is a clique. Here `R` is any function of `K`. The deletion hypothesis is open. -/
theorem limsup_le_of_deletion_balls (R : ℕ → ℕ) (hR : ∀ K, 0 < R K)
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ 10 * Real.sqrt K * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        (∀ D : ℝ, 1 ≤ D → D ^ R K ≤ m M ^ (1 / 8 : ℝ) →
          (degreeSum P.graph P.live : ℝ) ≤ D * #P.live →
          ∃ B ⊆ P.live, (B.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
            BallCliques P.graph P.live B ⌈m M / (128 * (10 * Real.sqrt K) * D)⌉₊ (R K)
              (δ ^ 2 * K / 200)) →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          CliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ)))
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  have hs : Tendsto (fun K : ℕ => Real.sqrt K) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine limsup_le_of_deletion_band_host fun δ hδ => ((h δ hδ).and_eventually
    (hs.eventually_ge_atTop (1 + 30 / δ))).mono fun K ⟨hK, hK1⟩ => ?_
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
  have hd2 : δ ^ 2 * K / 200 ≤ d + 1 := (Nat.lt_floor_add_one _).le
  filter_upwards [hK, exists_ballCliques (by positivity : 0 < 10 * s)
    (by positivity : 0 < δ * s / 3) (hR K)] with M h1 h2 C hC hcard P hP hlt
  refine h1 C hC hcard P hP hlt fun D hD hDR hdeg => ?_
  obtain ⟨B, hB, hBc, h3⟩ := h2 C hC hcard P hP D hD hDR hdeg d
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
