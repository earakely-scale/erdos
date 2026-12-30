import ErdosSwarm.Erdos530Marginal.CliqueTight

/-!
# Erdős #530 P9er: which final leaves matter in the conditional `1/√2` theorem

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, Theorem 1 and the
second case of Theorem 3, for the refiner's final leaves themselves.

* `card_live_le_of_loads`: eventually in `M`, if every edge of a final leaf lies in at most
  `κ m / L` additive four-sets of its live set, then the live set has at most `(4 + 3 κ) m` sites.
  The constant differs from the paper's `2 + 2 κ^(1/3)`; only its independence of `K` is used.
* `limsup_le_of_deletion_band_host`: in the next item, only hosts of at most `10 √K m` sites matter.
* `limsup_le_of_deletion_band`: the deletion hypothesis is needed only for leaves with more than
  `δ √K m` live sites, for each fixed `δ > 0`.
* `limsup_le_of_deletion_heavy`: among those, only for leaves with an edge in more than `κ m / L`
  additive four-sets, for any fixed `κ`.

**Not Lean-checked:** the deletion hypothesis for the remaining leaves, which is open. No
unconditional bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap Refinement.Accounting
  ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds live_subset_of_mem_leavesT final_quadruples
  final_degree)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples adjacentPairs)
open ErdosSwarm.Erdos530Gap78 (risingPairs two_mul_card_risingPairs)
open scoped Classical Topology

/-- The additive four-sets of `U` with an edge are counted at their edges. -/
theorem card_additiveQuadruples_le_of_loads {G : SimpleGraph ℕ} {U : Finset ℕ} {T : ℕ}
    (hT : ∀ v ∈ U, ∀ w ∈ U, G.Adj v w → (incident (quads U) {v, w}).card ≤ T) :
    (additiveQuadruples U).card ≤ (edgeFreeQuadruples G U).card + (risingPairs G U).card * T := by
  let bad := (quads U).filter fun q : Finset ℕ => ¬ G.IsIndepSet (q : Set ℕ)
  have cover : bad ⊆ (risingPairs G U).biUnion fun p => incident (quads U) {p.1, p.2} := by
    intro t ht
    obtain ⟨hq, hbad⟩ := mem_filter.mp ht
    have hsub := (quads_uniform U t hq).1
    have key {a b : ℕ} (ha : a ∈ t) (hb : b ∈ t) (hab : a < b) (h : G.Adj a b) :
        t ∈ (risingPairs G U).biUnion fun p => incident (quads U) {p.1, p.2} :=
      mem_biUnion.mpr ⟨(a, b), mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hsub ha, hsub hb⟩, h⟩, hab⟩,
        mem_filter.mpr ⟨hq, insert_subset ha (singleton_subset_iff.mpr hb)⟩⟩
    simp only [SimpleGraph.IsIndepSet, Set.Pairwise, not_forall, not_not] at hbad
    obtain ⟨a, ha, b, hb, hne, hab⟩ := hbad
    rcases lt_or_gt_of_ne hne with h | h
    · exact key ha hb h hab
    · exact key hb ha h (G.adj_symm hab)
  calc _ = (edgeFreeQuadruples G U).card + bad.card := by
        rw [← card_quads, Erdos530Gap93.card_edgeFreeQuadruples_eq_filter_quads]
        exact (card_filter_add_card_filter_not (s := quads U) _).symm
    _ ≤ _ := Nat.add_le_add_left ((card_le_card cover).trans
      (card_biUnion_le_card_mul _ _ _ fun p hp => by
        obtain ⟨h1, -⟩ := mem_filter.mp hp
        obtain ⟨h2, h3⟩ := mem_filter.mp h1
        exact hT _ (mem_product.mp h2).1 _ (mem_product.mp h2).2 h3)) _

/-- **Bounded loads force a small leaf.** Eventually in `M`: if every edge of a final leaf lies in
at most `κ m / L` additive four-sets of the live set, `L = ⌈m^(1/8)⌉`, then the live set has at most
`(4 + 3 κ) m` sites. -/
theorem card_live_le_of_loads {κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M,
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (∀ v ∈ P.live, ∀ w ∈ P.live, P.graph.Adj v w →
          (⌈m M ^ (1 / 8 : ℝ)⌉₊ : ℝ) * (incident (quads P.live) {v, w}).card ≤ κ * m M) →
        (P.live.card : ℝ) ≤ (4 + 3 * κ) * m M := by
  filter_upwards [TerminalBudgetA.tendsto_mu.eventually_ge_atTop ((2 : ℝ) ^ 64),
    eventually_ge_atTop 1] with M hμ hM C hC P hP hload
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
  have hL0 : (0 : ℝ) < L := by linarith
  have hm0 : 0 ≤ m M := Real.sqrt_nonneg _
  set T := ⌊κ * m M / L⌋₊ with hT
  have hTle : (L : ℝ) * T ≤ κ * m M := by
    have := Nat.floor_le (by positivity : 0 ≤ κ * m M / L)
    rw [le_div_iff₀ hL0] at this
    linarith
  have hq := card_additiveQuadruples_le_of_loads (G := P.graph) (U := P.live) (T := T)
    fun v hv w hw h => Nat.le_floor (by
      rw [le_div_iff₀ hL0]
      linarith [hload v hv w hw h])
  have hr : 2 * (risingPairs P.graph P.live).card ≤ P.live.card * L := calc
    _ = (adjacentPairs P.graph P.live).card := two_mul_card_risingPairs _ _
    _ = ∑ v ∈ P.live, (P.live.filter (P.graph.Adj v)).card := by
      simp only [adjacentPairs, card_eq_sum_ones, sum_filter, sum_product]
    _ ≤ ∑ _ ∈ P.live, L := sum_le_sum fun v hv => final_degree hL hP v hv
    _ = _ := by simp
  have hfree := final_quadruples hL hP (subset_refl P.live)
  have hw := card_le_sqrt_add_sqrt_of_differenceExcess hM
    ((live_subset_of_mem_leavesT hP).trans hC) fun u => differenceExcess_le P.live u
  set n : ℝ := (P.live.card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hq' : ((additiveQuadruples P.live).card : ℝ) ≤
      (edgeFreeQuadruples P.graph P.live).card + (risingPairs P.graph P.live).card * (T : ℝ) := by
    exact_mod_cast hq
  have hr' : 2 * ((risingPairs P.graph P.live).card : ℝ) ≤ n * L := by
    rw [hn]; exact_mod_cast hr
  have h1 : 2 * (((risingPairs P.graph P.live).card : ℝ) * T) ≤ n * (κ * m M) := by
    have a := mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α := ℝ) T)
    have b := mul_le_mul_of_nonneg_left hTle hn0
    linarith
  have h2 : 6144 * (L : ℝ) ^ 3 + 3 ≤ 2 * m M := by
    have a : (L : ℝ) ^ 3 ≤ 8 * x ^ 3 := by
      have := pow_le_pow_left₀ hL0.le hL2 3
      linarith [mul_pow 2 x 3]
    have b : (49152 : ℝ) ≤ x ^ 5 :=
      le_trans (le_trans (by norm_num) hμ) (le_self_pow₀ hx1 (by norm_num))
    have c : 49152 * x ^ 3 ≤ x ^ 8 := by
      rw [show x ^ 8 = x ^ 5 * x ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right b (by positivity)
    have d : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ hx1
    rw [← hμ8]
    linarith
  have h3 : n + 2 * ((P.live.card + 3 * (additiveQuadruples P.live).card : ℕ) : ℝ) ≤
      n * ((2 + 3 * κ) * m M) := by
    have a := mul_le_mul_of_nonneg_left h2 hn0
    push_cast
    rw [← hn]
    linarith
  have h4 : Real.sqrt (n * ((2 + 3 * κ) * m M)) ≤ (n + (2 + 3 * κ) * m M) / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith [sq_nonneg (n - (2 + 3 * κ) * m M)]
  have h5 := hw.trans (add_le_add_right ((Real.sqrt_le_sqrt h3).trans h4) _)
  change n ≤ m M + _ at h5
  linarith

/-- **Only leaves with more than `δ √K m` sites matter, in hosts of at most `10 √K m` sites.** Suppose
that for every `δ > 0` there are infinitely many `K` such that every final leaf with more than
`δ √K m` live sites, in a host of at most `10 √K m` sites, becomes clique-tight in the box of side
`b (2 - b)`, `b = 1/K`, after deleting `δ √K m` vertices. Then `limsup ℓ(N)/√N ≤ 1/√2`. -/
theorem limsup_le_of_deletion_band_host
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ 10 * Real.sqrt K * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          CliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ)))
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_forall_gt fun c hc => ?_
  set δ := (c - 1 / Real.sqrt 2) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have h1 : Tendsto (fun K : ℕ => 1 / Real.sqrt (2 - 1 / (K : ℝ))) atTop
      (𝓝 (1 / Real.sqrt 2)) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 2 |>.sqrt
    rw [sub_zero] at this
    exact tendsto_const_nhds.div this (by positivity)
  have hs : Tendsto (fun K : ℕ => Real.sqrt K) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK, hK2, hKc, hKs⟩ := ((h δ hδ0).and_eventually ((eventually_ge_atTop 2).and
    ((h1.eventually (gt_mem_nhds (by rw [hδ]; linarith : 1 / Real.sqrt 2 < c - δ))).and
      (hs.eventually_ge_atTop (1 + c))))).exists
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < K))
  have hc7 : 7 / 10 < c := by
    refine lt_trans ?_ hc
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hA : c / Real.sqrt K / 2 + 1 + 3 / (c / Real.sqrt K / 2) ≤ 10 * Real.sqrt K := by
    have h2 : c / Real.sqrt K / 2 ≤ 1 / 2 := by
      have : c / Real.sqrt K ≤ 1 := (div_le_one hsK).2 (by linarith)
      linarith
    have h3 : 3 / (c / Real.sqrt K / 2) ≤ 60 / 7 * Real.sqrt K := by
      rw [show 3 / (c / Real.sqrt K / 2) = 6 * Real.sqrt K / c by field_simp; norm_num,
        div_le_iff₀ (by linarith)]
      nlinarith
    have h4 : 17 / 10 ≤ Real.sqrt K := by linarith
    linarith
  refine eventually_atTop.mp (eventually_ell_lt_of_deletion_host hK2 (ε := δ * Real.sqrt K)
    (by positivity) (by rw [mul_div_cancel_right₀ _ hsK.ne']; linarith) hA ?_)
  filter_upwards [hK] with M hM C hC hcard P hP
  rcases le_or_gt (P.live.card : ℝ) (δ * Real.sqrt K * m M) with hs | hs
  · refine ⟨P.live, subset_rfl, hs, fun sel _ w => ?_⟩
    have hb : (1 / (K : ℝ)) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (by omega : 0 < K))]
      exact_mod_cast (by omega : 1 ≤ K)
    rw [sdiff_self, bot_eq_empty, sum_empty]
    exact mul_nonneg (div_nonneg (by positivity) (by linarith)) (Nat.cast_nonneg _)
  · obtain ⟨X, hX, hXc, hp⟩ := hM C hC hcard P hP hs
    exact ⟨X, hX, hXc, fun sel hsel w =>
      sum_sq_marg_cliqueTight sdiff_subset hp hK2 le_rfl hsel w⟩

/-- **Only leaves with more than `δ √K m` sites matter.** Suppose that for every `δ > 0` there are
infinitely many `K` such that every final leaf with more than `δ √K m` live sites becomes
clique-tight in the box of side `b (2 - b)`, `b = 1/K`, after deleting `δ √K m` vertices. Then
`limsup ℓ(N)/√N ≤ 1/√2`. -/
theorem limsup_le_of_deletion_band
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          CliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ)))
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_band_host fun δ hδ => ((h δ hδ).and_eventually
    (eventually_gt_atTop 0)).mono fun K hK => hK.1 _ ?_
  have : (0 : ℝ) < K := by exact_mod_cast hK.2
  positivity

/-- **Only large leaves with a heavily loaded edge matter.** The same for any fixed `κ`, with the
deletion hypothesis only for leaves that also have an edge in more than `κ m / L` additive
four-sets of the live set, `L = ⌈m^(1/8)⌉`. -/
theorem limsup_le_of_deletion_heavy {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        (∃ v ∈ P.live, ∃ w ∈ P.live, P.graph.Adj v w ∧
          κ * m M < (⌈m M ^ (1 / 8 : ℝ)⌉₊ : ℝ) * (incident (quads P.live) {v, w}).card) →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          CliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ)))
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_band fun δ hδ => ?_
  have hlarge : ∀ᶠ K : ℕ in atTop, (4 + 3 * κ) / δ ≤ Real.sqrt K :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine ((h δ hδ).and_eventually hlarge).mono fun K ⟨hK, hKl⟩ A hA => ?_
  rw [div_le_iff₀ hδ] at hKl
  filter_upwards [hK A hA, card_live_le_of_loads hκ] with M hM hl C hC hcard P hP hs
  refine hM C hC hcard P hP hs ?_
  by_contra hno
  push Not at hno
  have h1 := hl C hC P hP hno
  have h2 := mul_le_mul_of_nonneg_right hKl (Real.sqrt_nonneg (M : ℝ))
  change (4 + 3 * κ) * m M ≤ _ * m M at h2
  linarith

end ErdosSwarm.Erdos530Marginal
