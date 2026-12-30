import ErdosSwarm.Erdos530HeavyLabel
import ErdosSwarm.Erdos530Marginal.LargeLeaf

/-!
# Erdős #530 P9gd: large subsets of a final leaf span many edges

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, Theorem 4(c), which bounds
the average degree of a final leaf with `u m` sites below by `(u² - 4)/6 - o(1)`, `m = √M`. Here the
bound is proved for every subset of the live sites, with `1/12` in place of `1/6`. For `X ⊆ P.live`
let `D(X)` be the degree sum of the graph on `X`, so `D(X)` is twice its number of edges.

**Lean-checked here:**
* `two_mul_card_additiveQuadruples_le`: twice the number of additive four-sets of `X` is at most twice
  the number of those without an edge, plus `3 #X` for each edge.
* `card_cube_le_of_mem_leavesT`: for each `ε > 0`, eventually in `M`, all subsets `X` of all final leaves
  satisfy `#X³ ≤ m² (12 D(X) + 4 #X) + ε m³`.
* `card_le_of_degree_le`: eventually, a set `X` of live sites whose induced graph has average degree at
  most `d` has at most `√(12 d + 5) m` sites, for all `d ≥ 0` at once.
* `le_degreeSum_of_card_ge`: eventually, if `#X ≥ u m`, then `12 D(X) ≥ (u² - 5) #X`.
* `limsup_le_of_deletion_spread`: in the deletion hypothesis of `limsup_le_of_deletion_band` one may
  assume that every set of at least `δ √K m` live sites induces average degree at least
  `(δ² K - 5)/12`.

**Proof.** A set of `n` sites in `[1, M]` has at least about `n⁴ / (16 M)` additive four-sets
(`four_set_count_sum`). Few of them have no edge (`final_quadruples`), also inside `X`. An edge and a
third site lie in at most three four-sets, and each four-set on the edge is counted at two sites.

This gives no upper bound on the number of sites or edges. The deletion hypothesis for the remaining
leaves is open, and no unconditional bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap Refinement.Accounting
  ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds live_subset_of_mem_leavesT final_quadruples
  final_degree)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples adjacentPairs)
open ErdosSwarm.Erdos530Gap78 (risingPairs two_mul_card_risingPairs)
open scoped Classical Topology

open private exists_quadruple ncard_le_of_image from ErdosSwarm.Erdos530StoppedLeaves

/-- The degree sum of the graph on `X`, which is twice its number of edges. -/
noncomputable def degreeSum (G : SimpleGraph ℕ) (X : Finset ℕ) : ℕ :=
  ∑ v ∈ X, #(X.filter (G.Adj v))

theorem two_mul_card_risingPairs_eq (G : SimpleGraph ℕ) (X : Finset ℕ) :
    2 * #(risingPairs G X) = degreeSum G X := by
  rw [two_mul_card_risingPairs, degreeSum]
  simp only [adjacentPairs, card_eq_sum_ones, sum_filter, sum_product]

/-- A pair of sites lies in at most `3 #X / 2` additive four-sets of `X`. -/
theorem two_mul_card_incident_le (X : Finset ℕ) {e : Finset ℕ} (he : #e = 2) :
    2 * #(incident (quads X) e) ≤ 3 * #X := by
  have h := card_mul_le_card_mul (s := incident (quads X) e) (t := X \ e) (m := 2) (n := 3)
    (fun t v => v ∈ t) (fun t ht => ?_) fun v hv => ?_
  · have := card_le_card (sdiff_subset : X \ e ⊆ X)
    omega
  · obtain ⟨hq, het⟩ := mem_filter.1 ht
    obtain ⟨htX, h4⟩ := quads_uniform X t hq
    have h2 : #(t \ e) = 2 := by rw [card_sdiff_of_subset het, h4, he]
    rw [← h2]
    exact card_le_card fun v hv => mem_filter.2
      ⟨mem_sdiff.2 ⟨htX (mem_sdiff.1 hv).1, (mem_sdiff.1 hv).2⟩, (mem_sdiff.1 hv).1⟩
  · refine (card_le_card fun t ht => ?_).trans (quads_triple_degree X (insert v e)
      (by rw [card_insert_of_notMem (mem_sdiff.1 hv).2, he]))
    obtain ⟨ht, hvt⟩ := mem_filter.1 ht
    obtain ⟨hq, het⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨hq, insert_subset hvt het⟩

/-- **Four-sets are counted at their edges.** -/
theorem two_mul_card_additiveQuadruples_le (G : SimpleGraph ℕ) (X : Finset ℕ) :
    2 * #(additiveQuadruples X) ≤ 2 * #(edgeFreeQuadruples G X) + #(risingPairs G X) * (3 * #X) := by
  have h := card_additiveQuadruples_le_of_loads (G := G) (U := X) (T := 3 * #X / 2)
    fun v _ w _ hvw => by
      have := two_mul_card_incident_le X (card_pair hvw.ne)
      omega
  have h2 := Nat.mul_le_mul_left #(risingPairs G X) (Nat.div_mul_le_self (3 * #X) 2)
  rw [← mul_assoc] at h2
  omega

private theorem card_live_mul_pred_sq_le {M : ℕ} (P : Leaf) (hP : P.live ⊆ Icc 1 M) :
    (#P.live * (#P.live - 1)) ^ 2 ≤
      16 * M * #(additiveQuadruples P.live) + 4 * M * (#P.live * (#P.live - 1)) := by
  have hU : leafLive P ⊆ Icc 1 (M : ℤ) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    have := mem_Icc.1 (hP ha)
    rw [Nat.castEmbedding_apply, mem_Icc]
    omega
  have h1 := four_set_count_sum hU
  have h2 : {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ leafLive P}.ncard ≤
      #(additiveQuadruples P.live) :=
    ncard_le_of_image (additiveQuadruples P.live) (fun k =>
      ({k.1, k.2.1, k.2.2.1, k.2.2.2} : Finset ℕ).map (Nat.castEmbedding : ℕ ↪ ℤ))
      fun A hA => exists_quadruple hA.1 hA.2
  have hc : #(leafLive P) = #P.live := card_map _
  rw [hc] at h1
  exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _)

/-- `four_set_count_sum` for sets of naturals. -/
theorem card_mul_pred_sq_le {M : ℕ} {X : Finset ℕ} (hX : X ⊆ Icc 1 M) :
    (#X * (#X - 1)) ^ 2 ≤ 16 * M * #(additiveQuadruples X) + 4 * M * (#X * (#X - 1)) :=
  card_live_mul_pred_sq_le ⟨∅, X, ⊥⟩ hX

/-- **Every subset of a final leaf, explicit form.** For `n = #X` sites of a final leaf with
parameter `L ≥ 1024`: `n (n - 1)² ≤ M (16384 L³ + 12 D(X) + 4 n)`. -/
theorem card_mul_pred_sq_le_of_mem_leavesT {M L : ℕ} (hL : 1024 ≤ L) {C : Finset ℕ} {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) {X : Finset ℕ} (hX : X ⊆ P.live)
    (hM : X ⊆ Icc 1 M) :
    #X * (#X - 1) ^ 2 ≤ M * (16384 * L ^ 3 + 12 * degreeSum P.graph X + 4 * #X) := by
  rcases Nat.eq_zero_or_pos #X with h0 | h0
  · simp [h0]
  have h1 := card_mul_pred_sq_le hM
  have h2 := two_mul_card_additiveQuadruples_le P.graph X
  have h3 : #(edgeFreeQuadruples P.graph X) ≤ 1024 * #X * L ^ 3 := by
    exact_mod_cast final_quadruples hL hP hX
  have h4 := two_mul_card_risingPairs_eq P.graph X
  refine Nat.le_of_mul_le_mul_left ?_ h0
  have h5 : 16 * #(additiveQuadruples X) ≤ #X * (16384 * L ^ 3 + 12 * degreeSum P.graph X) := by
    rw [← h4]
    linarith
  have h6 := Nat.mul_le_mul_left M h5
  have h7 : 4 * M * (#X * (#X - 1)) ≤ 4 * M * (#X * #X) := by gcongr; omega
  calc _ = (#X * (#X - 1)) ^ 2 := by ring
    _ ≤ _ := h1
    _ ≤ _ := by linarith

/-- **Large sets of live sites span many edges.** For every `ε > 0`, eventually in `M`, every set `X`
of live sites of every final leaf satisfies `#X³ ≤ m² (12 D(X) + 4 #X) + ε m³`. -/
theorem card_cube_le_of_mem_leavesT {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M,
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊), ∀ X ⊆ P.live,
        (#X : ℝ) ^ 3 ≤ m M ^ 2 * (12 * degreeSum P.graph X + 4 * #X) + ε * m M ^ 3 := by
  filter_upwards [TerminalBudgetA.tendsto_mu.eventually_ge_atTop ((2 : ℝ) ^ 64),
    TerminalBudgetA.tendsto_mu.eventually_ge_atTop (800000 / ε)] with M hμ hμε C hC P hP X hX
  have hμ8 := TerminalBudgetA.mu_pow_eight M
  set x := m M ^ (1 / 8 : ℝ) with hx
  set L := ⌈x⌉₊ with hLdef
  have hx1 : 1 ≤ x := le_trans (by norm_num) hμ
  have hL1 : x ≤ L := Nat.le_ceil _
  have hL2 : (L : ℝ) ≤ 2 * x := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le
    linarith
  have hL : 1024 ≤ L := by
    have : (1024 : ℝ) ≤ L := le_trans (le_trans (by norm_num) hμ) hL1
    exact_mod_cast this
  have hLr : (1 : ℝ) ≤ L := hx1.trans hL1
  have hM2 : m M ^ 2 = M := Real.sq_sqrt (Nat.cast_nonneg M)
  have hm1 : 1 ≤ m M := by rw [← hμ8]; exact one_le_pow₀ hx1
  have key := card_mul_pred_sq_le_of_mem_leavesT hL hP hX
    (hX.trans ((live_subset_of_mem_leavesT hP).trans hC))
  have hD : degreeSum P.graph X ≤ #X * L := by
    refine (sum_le_card_nsmul X _ L fun v hv => ?_).trans_eq (smul_eq_mul ..)
    exact (card_le_card (filter_subset_filter _ hX)).trans (final_degree hL hP v (hX hv))
  -- the error term
  have herr : 100000 * (L : ℝ) ^ 3 ≤ ε * m M := by
    have a : (L : ℝ) ^ 3 ≤ 8 * x ^ 3 := by
      have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ L) hL2 3
      linarith [mul_pow 2 x 3]
    have b : 800000 ≤ ε * x ^ 5 := by
      rw [div_le_iff₀ hε] at hμε
      nlinarith [le_self_pow₀ hx1 (by norm_num : (5 : ℕ) ≠ 0)]
    calc _ ≤ 800000 * x ^ 3 := by linarith
      _ ≤ ε * x ^ 5 * x ^ 3 := by gcongr
      _ = ε * x ^ 8 := by ring
      _ = _ := by rw [hμ8]
  rcases Nat.eq_zero_or_pos #X with h0 | h0
  · rw [h0]
    rw [Nat.cast_zero, zero_pow three_ne_zero]
    positivity
  have key' : (#X : ℝ) * (#X - 1) ^ 2 ≤
      m M ^ 2 * (16384 * L ^ 3 + 12 * degreeSum P.graph X + 4 * #X) := by
    rw [hM2]
    have := (Nat.cast_le (α := ℝ)).2 key
    push_cast [Nat.cast_sub (show 1 ≤ #X from h0)] at this
    exact this
  have hD' : (degreeSum P.graph X : ℝ) ≤ #X * L := by exact_mod_cast hD
  have hn1 : (1 : ℝ) ≤ #X := by exact_mod_cast h0
  generalize (degreeSum P.graph X : ℝ) = D at *
  generalize (#X : ℝ) = n at *
  generalize (L : ℝ) = l at *
  generalize m M = a at *
  have hl3 : l ≤ l ^ 3 := le_self_pow₀ hLr (by norm_num)
  have hl1 : 1 ≤ l ^ 3 := one_le_pow₀ hLr
  have h1 : (n - 1) ^ 2 ≤ a ^ 2 * (16400 * l ^ 3) := by
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < n)
    calc _ ≤ _ := key'
      _ ≤ a ^ 2 * (n * (16400 * l ^ 3)) := by gcongr; nlinarith
      _ = _ := by ring
  have h2 : 2 * n ^ 2 ≤ a ^ 2 * (70000 * l ^ 3) := by
    have h3 : 1 ≤ a ^ 2 * l ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) hl1
    nlinarith [sq_nonneg (n - 2)]
  have h4 : a ^ 2 * (100000 * l ^ 3) ≤ a ^ 2 * (ε * a) := by gcongr
  have h5 : 0 ≤ a ^ 2 * l ^ 3 := by positivity
  nlinarith

/-- **Sparse sets of live sites are small.** Eventually in `M`: for every `d ≥ 0`, a set `X` of live
sites of a final leaf whose induced graph has average degree at most `d` has at most `√(12 d + 5) m`
sites. -/
theorem card_le_of_degree_le :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M,
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊), ∀ X ⊆ P.live, ∀ d : ℝ, 0 ≤ d →
        (degreeSum P.graph X : ℝ) ≤ d * #X → (#X : ℝ) ≤ Real.sqrt (12 * d + 5) * m M := by
  filter_upwards [card_cube_le_of_mem_leavesT one_pos] with M hM C hC P hP X hX d hd hD
  have h := hM C hC P hP X hX
  have ha : 0 ≤ m M := Real.sqrt_nonneg _
  have hn : (0 : ℝ) ≤ #X := Nat.cast_nonneg _
  generalize (degreeSum P.graph X : ℝ) = D at *
  generalize (#X : ℝ) = n at *
  generalize m M = a at *
  rcases le_or_gt n a with hna | hna
  · refine hna.trans (le_mul_of_one_le_left ha (Real.one_le_sqrt.2 (by linarith)))
  · have hn0 : 0 < n := ha.trans_lt hna
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine le_of_mul_le_mul_right ?_ hn0
    have h1 : a ^ 2 * (12 * D) ≤ a ^ 2 * (12 * (d * n)) := by gcongr
    have h2 : a ^ 2 * a ≤ a ^ 2 * n := by gcongr
    linarith

/-- **Average degree of a large set.** Eventually in `M`: for every `u ≥ 0`, a set `X` of at least
`u m` live sites of a final leaf has `12 D(X) ≥ (u² - 5) #X`. -/
theorem le_degreeSum_of_card_ge :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M,
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊), ∀ X ⊆ P.live, ∀ u : ℝ, 0 ≤ u →
        u * m M ≤ #X → (u ^ 2 - 5) * #X ≤ 12 * degreeSum P.graph X := by
  filter_upwards [card_cube_le_of_mem_leavesT one_pos, eventually_ge_atTop 1]
    with M hM hM1 C hC P hP X hX u hu huX
  have h := hM C hC P hP X hX
  have ha : 0 < m M := Real.sqrt_pos.2 (by exact_mod_cast hM1)
  have hn : (0 : ℝ) ≤ #X := Nat.cast_nonneg _
  have hD : (0 : ℝ) ≤ degreeSum P.graph X := Nat.cast_nonneg _
  generalize (degreeSum P.graph X : ℝ) = D at *
  generalize (#X : ℝ) = n at *
  generalize m M = a at *
  rcases le_or_gt a n with hna | hna
  · refine le_of_mul_le_mul_left ?_ (by positivity : 0 < a ^ 2)
    have h1 : (u * a) ^ 2 * n ≤ n ^ 2 * n := by gcongr
    have h2 : a ^ 2 * a ≤ a ^ 2 * n := by gcongr
    linarith
  · have h1 : u < 1 := lt_of_mul_lt_mul_right (by linarith) ha.le
    nlinarith

/-- **Only leaves in which every large set spans many edges matter.** As
`limsup_le_of_deletion_band`, but the deletion hypothesis is asked only of leaves with more than
`δ √K m` live sites in which every set `X` of at least `δ √K m` live sites satisfies
`12 D(X) ≥ (δ² K - 5) #X`. The hypothesis for these leaves is open. -/
theorem limsup_le_of_deletion_spread
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        (∀ X ⊆ P.live, δ * Real.sqrt K * m M ≤ #X →
          (δ ^ 2 * K - 5) * #X ≤ 12 * (degreeSum P.graph X : ℝ)) →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          CliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ)))
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_band fun δ hδ => (h δ hδ).mono fun K hK A hA => ?_
  filter_upwards [hK A hA, le_degreeSum_of_card_ge] with M hM hl C hC hcard P hP hs
  refine hM C hC hcard P hP hs fun X hX hXc => ?_
  have h1 := hl C hC P hP X hX _ (by positivity) hXc
  rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)] at h1

end ErdosSwarm.Erdos530Marginal
