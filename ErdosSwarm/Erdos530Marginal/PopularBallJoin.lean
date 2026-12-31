import ErdosSwarm.Erdos530Marginal.PopularBall
import ErdosSwarm.Erdos530Marginal.PopularJoin

/-!
# Joining popular balls at growing average degree (Erdős #530, P9gp)

See question (P2) in §7 of `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`.
`PopularJoin.lean` (P9go) treats edges between popular components in leaves of bounded average degree.
This file does the same for the popular balls of `PopularBall.lean` (P9gn), where the average degree may
grow with `M`.

Fix `R ≥ 1` and `A, ε > 0`. Put `m = √M` and `θ = ⌈m / (128 A D)⌉`. For all sufficiently large `M`
we obtain the following bounds.
* `exists_card_joinBad_le` gives a constant `C'` such that in every final leaf of
  average degree at most `D ≥ 1` of a host of at most `A m` sites, at most `ε m` sites are in `joinBad` for
  `θ`, `R` and the second threshold `θ' = ⌈C' D^(8 R + 1) m^(1/4)⌉`.
* If also `D ^ R ≤ m^(1/8)`, then `exists_joinedBalls` shows that for every `d`, outside at most
  `(√(48 d + 24) + ε) m` live sites, the popular balls of radius `R` are cliques of `G`, their centres
  have more than `d` popular neighbours, and two of the balls are completely joined as soon as one edge
  between them has a label shared by at least `θ'` ordered pairs of adjacent live sites.
* `JoinedBalls.isClique_union_components` gives the same conclusion for the popular components of
  centres with fewer than `R` neighbours in the live graph.
* `limsup_le_of_deletion_joinedBalls` allows this extra structure in the deletion hypothesis of
  `limsup_le_of_deletion_balls` for any positive radius function of `K`.

**Proof.** At most `256 A² D²` labels reach `θ` and at most `2 A D m / θ'` reach `θ'`. By
`card_joinBad_le` this leaves `O(D^(8 R + 1) m L² / θ')` sites, and `L ~ m^(1/8)`.

The second threshold is below `θ` only if `D^(8 R + 2)` is less than a constant times `m^(3/4)`.
When `θ' ≥ θ`, the joining criterion covers only edges that are already popular. The argument leaves
edges with both label counts below `θ'` uncontrolled and does not establish transitivity of complete
joins. (P1), (P2) and the deletion hypothesis stay open. No unconditional bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap Refinement.Accounting
  ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds live_subset_of_mem_leavesT)
open scoped Classical Topology

private theorem joinBad_subset (G : SimpleGraph ℕ) (U : Finset ℕ) (θ θ' R : ℕ) : joinBad G U θ θ' R ⊆ U :=
  filter_subset _ _

/-- `BallCliques`, and two of the balls are completely joined if some edge between them has a label shared
by at least `θ'` ordered pairs of adjacent sites. -/
structure JoinedBalls (G : SimpleGraph ℕ) (U B : Finset ℕ) (θ θ' R : ℕ) (D : ℝ) : Prop
    extends BallCliques G U B θ R D where
  join : ∀ v ∈ U \ B, ∀ w ∈ U \ B, ∀ x y,
    (∃ p : (popularOn G U θ).Walk v x, p.length ≤ R) →
    (∃ p : (popularOn G U θ).Walk w y, p.length ≤ R) → (popularOn G U θ').Adj x y →
      G.IsClique ({z | ∃ p : (popularOn G U θ).Walk v z, p.length ≤ R} ∪
        {z | ∃ p : (popularOn G U θ).Walk w z, p.length ≤ R})

/-- **Balls that are cliques become joined balls** once the sites of `joinBad` are exceptional too. -/
theorem BallCliques.joinedBalls {G : SimpleGraph ℕ} {U B : Finset ℕ} {θ R : ℕ} {D : ℝ}
    (h : BallCliques G U B θ R D) (θ' : ℕ) :
    JoinedBalls G U (B ∪ joinBad G U θ θ' R) θ θ' R D := by
  have hB : ∀ v ∈ U \ (B ∪ joinBad G U θ θ' R), v ∈ U \ B ∧ v ∉ joinBad G U θ θ' R := by
    intro v hv
    obtain ⟨hv, h2⟩ := mem_sdiff.1 hv
    rw [mem_union, not_or] at h2
    exact ⟨mem_sdiff.2 ⟨hv, h2.1⟩, h2.2⟩
  refine ⟨⟨fun v hv => h.clique v (hB v hv).1, fun v hv => h.card v (hB v hv).1⟩, ?_⟩
  intro v hv w hw x y hx ⟨r, hr⟩ hxy
  obtain ⟨hv, hbad⟩ := hB v hv
  -- A missing cross edge would put v in joinBad. The walk from y to b goes via w.
  have key : ∀ a b, (∃ p : (popularOn G U θ).Walk v a, p.length ≤ R) →
      (∃ p : (popularOn G U θ).Walk w b, p.length ≤ R) → a ≠ b → G.Adj a b := by
    intro a b ha ⟨s, hs⟩ hab
    by_contra hn
    refine hbad (mem_filter.2 ⟨(mem_sdiff.1 hv).1, a, b, hab, hn, ha, x, y, hxy, hx,
      r.reverse.append s, ?_⟩)
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  rintro a (ha | ha) b (hb | hb) hab
  · exact h.clique v hv ha hb hab
  · exact key a b ha hb hab
  · exact (key b a hb ha hab.symm).symm
  · exact h.clique w (hB w hw).1 ha hb hab

/-- **Two popular components are completely joined** if an edge between them reaches the second threshold
and each contains a site that is not exceptional and has fewer than `R` neighbours. -/
theorem JoinedBalls.isClique_union_components {G : SimpleGraph ℕ} {U B : Finset ℕ} {θ θ' R : ℕ} {D : ℝ}
    (h : JoinedBalls G U B θ θ' R D) {v w x y : ℕ} (hv : v ∈ U \ B) (hw : w ∈ U \ B)
    (hdv : #(U.filter (G.Adj v)) < R) (hdw : #(U.filter (G.Adj w)) < R)
    (hx : (popularOn G U θ).Reachable v x) (hy : (popularOn G U θ).Reachable w y)
    (hxy : (popularOn G U θ').Adj x y) :
    G.IsClique ({z | (popularOn G U θ).Reachable v z} ∪ {z | (popularOn G U θ).Reachable w z}) := by
  have short : ∀ u ∈ U \ B, #(U.filter (G.Adj u)) < R → ∀ z, (popularOn G U θ).Reachable u z →
      ∃ p : (popularOn G U θ).Walk u z, p.length ≤ R := by
    intro u hu hd z hz
    refine exists_short_walk (mem_sdiff.1 hu).1 (fun hb => ?_) hd hz
    obtain ⟨-, a, b, hab, hn, ha, hb⟩ := mem_filter.1 hb
    exact hn (h.clique u hu ha hb hab)
  exact (h.join v hv w hw x y (short v hv hdv x hx) (short w hw hdw y hy) hxy).subset
    (Set.union_subset_union (fun z hz => short v hv hdv z hz) fun z hz => short w hw hdw z hz)

/-- At most `2 S / r` labels are shared by at least `t ≥ r` ordered pairs of adjacent sites, `S` a bound
for the degree sum. -/
private theorem card_popularLabels_le_div {G : SimpleGraph ℕ} {U : Finset ℕ} {S r : ℝ} {t : ℕ}
    (hS : (degreeSum G U : ℝ) ≤ S) (hr : 0 < r) (hrt : r ≤ t) :
    (#(popularLabels G U t) : ℝ) ≤ 2 * S / r := by
  have h2 := mul_card_popularLabels_le G U t
  have h3 : #(adjPairs G U) = degreeSum G U := by
    simp only [degreeSum, adjPairs, card_eq_sum_ones, sum_filter, sum_product]
  rw [h3] at h2
  rw [le_div_iff₀ hr]
  calc _ ≤ (#(popularLabels G U t) : ℝ) * t := by gcongr
    _ ≤ degreeSum G U * 2 := by exact_mod_cast h2
    _ ≤ _ := by linarith

/-- **Few sites see an open walk with one edge of the second threshold, for any average degree.** Fix `R`,
`A > 0` and `ε > 0`. There is a constant `C'` such that, eventually in `M`, in every final leaf of average
degree at most `D ≥ 1` of a host of at most `A m` sites, `joinBad` has at most `ε m` sites for the
thresholds `⌈m / (128 A D)⌉` and `⌈C' D^(8 R + 1) m^(1/4)⌉`. -/
theorem exists_card_joinBad_le {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) (R : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (#C : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ D : ℝ, 1 ≤ D → (degreeSum P.graph P.live : ℝ) ≤ D * #P.live →
          (#(joinBad P.graph P.live ⌈m M / (128 * A * D)⌉₊
            ⌈C' * D ^ (8 * R + 1) * m M ^ (1 / 4 : ℝ)⌉₊ R) : ℝ) ≤ ε * m M := by
  set N : ℝ := 1 + 256 * A ^ 2 with hN
  have hN0 : 0 < N := by positivity
  -- The 4R popular steps cost D^(8R), and the degree sum costs one more factor D.
  set C' : ℝ := N ^ (4 * R) * 1120 * A / ε with hC'
  have hC0 : 0 < C' := by positivity
  refine ⟨C', hC0, ?_⟩
  filter_upwards [TerminalBudgetA.tendsto_mu.eventually_ge_atTop (1 : ℝ)]
    with M hx1 C hC hcard P hP D hD hdeg
  have hμ8 := TerminalBudgetA.mu_pow_eight M
  have hquart : m M ^ (1 / 4 : ℝ) = (m M ^ (1 / 8 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]
    norm_num
  rw [hquart]
  set x := m M ^ (1 / 8 : ℝ) with hx
  set θ := ⌈m M / (128 * A * D)⌉₊ with hθ
  set θ' := ⌈C' * D ^ (8 * R + 1) * x ^ 2⌉₊ with hθ'
  have hx0 : 0 < x := by linarith
  have hL2 : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
    have := (Nat.ceil_lt_add_one hx0.le).le
    linarith
  have hm0 : 0 < m M := by rw [← hμ8]; positivity
  have hD0 : 0 < D := by linarith
  have hlive : (#P.live : ℝ) ≤ A * m M :=
    le_trans (by exact_mod_cast card_le_card (live_subset_of_mem_leavesT hP)) hcard
  have hS : (degreeSum P.graph P.live : ℝ) ≤ D * A * m M := by
    rw [mul_assoc]
    exact hdeg.trans (by gcongr)
  have hΛ : 1 + (#(popularLabels P.graph P.live θ) : ℝ) ≤ N * D ^ 2 := by
    have h2 := card_popularLabels_le_div hS (by positivity) (Nat.le_ceil (m M / (128 * A * D)))
    have h3 : 2 * (D * A * m M) / (m M / (128 * A * D)) = 256 * A ^ 2 * D ^ 2 := by
      field_simp
      norm_num
    have : 1 ≤ D ^ 2 := one_le_pow₀ hD
    rw [h3] at h2
    rw [hN]
    linarith
  have hΛ' := card_popularLabels_le_div hS (by positivity)
    (Nat.le_ceil (C' * D ^ (8 * R + 1) * x ^ 2))
  have h2 := card_joinBad_le (Nat.ceil_pos.2 hx0) hP θ θ' R
  calc (#(joinBad P.graph P.live θ θ' R) : ℝ)
      ≤ (1 + (#(popularLabels P.graph P.live θ) : ℝ)) ^ (4 * R) *
        #(popularLabels P.graph P.live θ') * (140 * (⌈x⌉₊ : ℝ) ^ 2) := by exact_mod_cast h2
    _ ≤ (N * D ^ 2) ^ (4 * R) * (2 * (D * A * m M) / (C' * D ^ (8 * R + 1) * x ^ 2)) *
        (140 * (2 * x) ^ 2) := by gcongr
    _ = N ^ (4 * R) * 1120 * A / C' * m M := by
      rw [mul_pow, ← pow_mul, show 2 * (4 * R) = 8 * R by ring, pow_succ]
      field_simp
      ring
    _ = ε * m M := by
      rw [hC']
      field_simp

/-- **Popular balls are cliques, joined completely or only by edges with rare labels.** Fix `R ≥ 1`,
`A > 0` and `ε > 0`. For some constant `C'` and all sufficiently large `M`, in every final leaf of average
degree at most `D ≥ 1`, `D ^ R ≤ m^(1/8)`, of a host of at most `A m` sites, for every `d`, `JoinedBalls` holds
outside at most `(√(48 d + 24) + ε) m` live sites, with thresholds `⌈m / (128 A D)⌉` and
`⌈C' D^(8 R + 1) m^(1/4)⌉`. -/
theorem exists_joinedBalls {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) {R : ℕ} (hR : 0 < R) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (#C : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ D : ℝ, 1 ≤ D → D ^ R ≤ m M ^ (1 / 8 : ℝ) →
          (degreeSum P.graph P.live : ℝ) ≤ D * #P.live → ∀ d : ℕ,
            ∃ B ⊆ P.live, (#B : ℝ) ≤ (Real.sqrt (48 * d + 24) + ε) * m M ∧
              JoinedBalls P.graph P.live B ⌈m M / (128 * A * D)⌉₊
                ⌈C' * D ^ (8 * R + 1) * m M ^ (1 / 4 : ℝ)⌉₊ R (d + 1) := by
  obtain ⟨C', hC', h1⟩ := exists_card_joinBad_le hA (half_pos hε) R
  refine ⟨C', hC', ?_⟩
  filter_upwards [h1, exists_ballCliques hA (half_pos hε) hR]
    with M h1 h2 C hC hcard P hP D hD hDR hdeg d
  obtain ⟨B, hB, hBc, h3⟩ := h2 C hC hcard P hP D hD hDR hdeg d
  refine ⟨_, union_subset hB (joinBad_subset _ _ _ _ _), ?_, h3.joinedBalls _⟩
  have h4 := h1 C hC hcard P hP D hD hdeg
  refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  linarith

/-- **In leaves of small average degree, popular balls may be assumed to be cliques that are joined
completely or only by edges with rare labels.** As `limsup_le_of_deletion_balls`, with `JoinedBalls` in
place of `BallCliques` and twice as many exceptional sites. The deletion hypothesis has to hold for every
`C' > 0`. It is open. -/
theorem limsup_le_of_deletion_joinedBalls (R : ℕ → ℕ) (hR : ∀ K, 0 < R K)
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∀ C' : ℝ, 0 < C' → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ 10 * Real.sqrt K * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        (∀ D : ℝ, 1 ≤ D → D ^ R K ≤ m M ^ (1 / 8 : ℝ) →
          (degreeSum P.graph P.live : ℝ) ≤ D * #P.live →
          ∃ B ⊆ P.live, (B.card : ℝ) ≤ 2 * δ * Real.sqrt K * m M ∧
            JoinedBalls P.graph P.live B ⌈m M / (128 * (10 * Real.sqrt K) * D)⌉₊
              ⌈C' * D ^ (8 * R K + 1) * m M ^ (1 / 4 : ℝ)⌉₊ (R K) (δ ^ 2 * K / 200)) →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          CliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ)))
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_balls R hR fun δ hδ => ((h δ hδ).and_eventually
    (eventually_gt_atTop 0)).mono fun K ⟨hK, hK0⟩ => ?_
  have hs0 : 0 < Real.sqrt K := Real.sqrt_pos.2 (Nat.cast_pos.2 hK0)
  obtain ⟨C', hC', h1⟩ := exists_card_joinBad_le (by positivity : 0 < 10 * Real.sqrt K)
    (by positivity : 0 < δ * Real.sqrt K) (R K)
  filter_upwards [hK C' hC', h1] with M h2 h1 C hC hcard P hP hlt hballs
  refine h2 C hC hcard P hP hlt fun D hD hDR hdeg => ?_
  obtain ⟨B, hB, hBc, h3⟩ := hballs D hD hDR hdeg
  refine ⟨_, union_subset hB (joinBad_subset _ _ _ _ _), ?_, h3.joinedBalls _⟩
  have h4 := h1 C hC hcard P hP D hD hdeg
  refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  linarith

end ErdosSwarm.Erdos530Marginal
