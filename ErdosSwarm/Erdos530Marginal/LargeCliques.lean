import ErdosSwarm.Erdos530Marginal.PopularClique
import ErdosSwarm.Erdos530Marginal.SubsetDegree

/-!
# Erdős #530 P9gi: almost all sites of a large final leaf lie in large cliques

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, Theorems 4 and 5. An edge is
popular if at least `θ` ordered pairs of adjacent live sites share its difference or its sum
(`PopularClique.lean`). `SubsetDegree.lean` bounds the edges of every set of live sites from below.
Here the same bound is proved for the popular edges alone, and combined with P9gg.

**Lean-checked here**, with `m = √M`:
* `card_edgeFree_popular_le`: a set of `n` live sites has at most `2 n L (θ + 140 L²)` additive
  four-sets that contain an edge but no popular edge.
* `card_cube_le_popular`: the bound `#X³ ≤ m² (12 D(X) + 4 #X) + ε m³` of `SubsetDegree.lean`, with
  `D(X)` counting only popular edges, if `θ_M / m^(7/8) → 0`.
* `card_popularDegree_le`: at most `√(12 D + 5) m` live sites have at most `D` popular neighbours.
* `card_smallCliqueSites_le`: if the host has `O(m)` sites, then at most `(√(12 D + 5) + ε) m` live
  sites lie in no clique of at least `D + 2` live sites.
* `card_live_le_of_no_clique`: so a final leaf without a clique of `D + 2` live sites has at most
  `(√(12 D + 5) + ε) m` live sites.
* `limsup_le_of_deletion_cliques`: in the deletion hypothesis of `limsup_le_of_deletion_band` one may
  assume that all but `δ √K m` live sites lie in cliques of at least `δ² K / 48` live sites.

**Proof.** Two sites of an additive four-set have the same difference or the same sum as the other two.
An unpopular edge shares each of its two labels with fewer than `θ` ordered pairs of adjacent sites
and with at most `140 L²` ordered pairs of non-adjacent sites. So few four-sets have only unpopular
edges, and the others are counted at their popular edges. By P9gg almost every site forms a clique
with its popular neighbours, for `θ` above `m^(3/4)`. The two conditions on `θ` hold together for
`θ = ⌈m^(13/16)⌉`.

The cliques of different sites may overlap, and edges between them are not controlled. The deletion
hypothesis for the remaining leaves is open, and no unconditional bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap Refinement.Accounting
  ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds live_subset_of_mem_leavesT final_quadruples
  final_degree)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap78 (risingPairs)
open scoped Classical Topology

theorem Popular.symm {G : SimpleGraph ℕ} {U : Finset ℕ} {θ x y : ℕ} (h : Popular G U θ x y) :
    Popular G U θ y x := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, hb.trans (card_le_card_of_injOn Prod.swap (fun p hp => ?_)
    Prod.swap_injective.injOn)⟩
  obtain ⟨hp, hl⟩ := mem_filter.1 (mem_coe.1 hp)
  obtain ⟨hp, ha⟩ := mem_filter.1 hp
  obtain ⟨h1, h2⟩ := mem_product.1 hp
  refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨h2, h1⟩, ha.symm⟩, ?_⟩)
  cases b <;> simp only [pairLabel, Prod.fst_swap, Prod.snd_swap, if_true, if_false,
    Bool.false_eq_true] at hl ⊢ <;> linarith

/-- The graph of the popular edges. -/
def popularGraph (G : SimpleGraph ℕ) (U : Finset ℕ) (θ : ℕ) : SimpleGraph ℕ where
  Adj x y := G.Adj x y ∧ Popular G U θ x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- Any two sites of an additive four-set share a label with the other two. -/
private lemma exists_partner {a b c d v w : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h : a + d = b + c) (hv : v ∈ ({a, b, c, d} : Finset ℕ)) (hw : w ∈ ({a, b, c, d} : Finset ℕ))
    (hvw : v ≠ w) : ∃ β, ∃ x ∈ ({a, b, c, d} : Finset ℕ), ∃ y ∈ ({a, b, c, d} : Finset ℕ),
      x ≠ y ∧ pairLabel β (x, y) = pairLabel β (v, w) ∧ ({a, b, c, d} : Finset ℕ) = {v, w, x, y} := by
  have key : ∀ β x y, x ∈ ({a, b, c, d} : Finset ℕ) → y ∈ ({a, b, c, d} : Finset ℕ) → x ≠ y →
      pairLabel β (x, y) = pairLabel β (v, w) → ({a, b, c, d} : Finset ℕ) = {v, w, x, y} → _ :=
    fun β x y hx hy h1 h2 h3 => (⟨β, x, hx, y, hy, h1, h2, h3⟩ : ∃ β, ∃ x ∈ ({a, b, c, d} : Finset ℕ),
      ∃ y ∈ ({a, b, c, d} : Finset ℕ), x ≠ y ∧ pairLabel β (x, y) = pairLabel β (v, w) ∧
        ({a, b, c, d} : Finset ℕ) = {v, w, x, y})
  simp only [mem_insert, mem_singleton] at hv hw
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl
  all_goals try exact absurd rfl hvw
  · refine key true c d ?_ ?_ ?_ ?_ ?_
    all_goals first | (simp; done) | omega | (simp [pairLabel]; omega)
  · refine key true b d ?_ ?_ ?_ ?_ ?_
    all_goals first | (simp; done) | omega | (simp [pairLabel]; omega) | (ext; simp; tauto)
  · refine key false b c ?_ ?_ ?_ ?_ ?_
    all_goals first | (simp; done) | omega | (simp [pairLabel]; omega) | (ext; simp; tauto)
  · refine key true d c ?_ ?_ ?_ ?_ ?_
    all_goals first | (simp; done) | omega | (simp [pairLabel]; omega) | (ext; simp; tauto)
  · refine key false a d ?_ ?_ ?_ ?_ ?_
    all_goals first | (simp; done) | omega | (simp [pairLabel]; omega) | (ext; simp; tauto)
  · refine key true a c ?_ ?_ ?_ ?_ ?_
    all_goals first | (simp; done) | omega | (simp [pairLabel]; omega) | (ext; simp; tauto)
  · refine key true d b ?_ ?_ ?_ ?_ ?_
    all_goals first | (simp; done) | omega | (simp [pairLabel]; omega) | (ext; simp; tauto)
  · refine key false a d ?_ ?_ ?_ ?_ ?_
    all_goals first | (simp; done) | omega | (simp [pairLabel]; omega) | (ext; simp; tauto)
  · refine key true a b ?_ ?_ ?_ ?_ ?_
    all_goals first | (simp; done) | omega | (simp [pairLabel]; omega) | (ext; simp; tauto)
  · refine key false b c ?_ ?_ ?_ ?_ ?_
    all_goals first | (simp; done) | omega | (simp [pairLabel]; omega) | (ext; simp; tauto)
  · refine key true c a ?_ ?_ ?_ ?_ ?_
    all_goals first | (simp; done) | omega | (simp [pairLabel]; omega) | (ext; simp; tauto)
  · refine key true b a ?_ ?_ ?_ ?_ ?_
    all_goals first | (simp; done) | omega | (simp [pairLabel]; omega) | (ext; simp; tauto)

/-- **Few four-sets have an edge but no popular edge**, in terms of the degree sum of the graph on
`X`. -/
theorem card_edgeFree_popular_le_degreeSum {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) {X : Finset ℕ} (hX : X ⊆ P.live) (θ : ℕ) :
    #(edgeFreeQuadruples (popularGraph P.graph P.live θ) X) ≤
      #(edgeFreeQuadruples P.graph X) + 2 * degreeSum P.graph X * (θ + 140 * L ^ 2) := by
  set A := (adjPairs P.graph X).filter fun p => ¬ Popular P.graph P.live θ p.1 p.2 with hA
  let F (e : (ℕ × ℕ) × Bool) := (P.live ×ˢ P.live).filter fun p =>
    p.1 ≠ p.2 ∧ pairLabel e.2 p = pairLabel e.2 e.1
  have hF : ∀ e ∈ A ×ˢ (univ : Finset Bool), #(F e) ≤ θ + 140 * L ^ 2 := by
    rintro ⟨⟨v, w⟩, b⟩ he
    have h1 := (mem_filter.1 (mem_product.1 he).1).2
    have h2 : #(labelEdges P.graph P.live (b, pairLabel b (v, w))) ≤ θ := by
      by_contra h
      exact h1 ⟨b, (not_le.1 h).le⟩
    refine (card_le_card (t := labelEdges P.graph P.live (b, pairLabel b (v, w)) ∪ _)
      fun p hp => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add h2
        (card_nonedge_label_le (by omega : 0 < L) hP b (pairLabel b (v, w)))))
    obtain ⟨hp, hne, hl⟩ := mem_filter.1 hp
    by_cases ha : P.graph.Adj p.1 p.2
    · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨hp, ha⟩, hl⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hp, hne, ha, hl⟩)
  have hAc : #A ≤ degreeSum P.graph X := by
    refine (card_filter_le _ _).trans_eq ?_
    simp only [degreeSum, adjPairs, card_eq_sum_ones, sum_filter, sum_product]
  have hT : #((A ×ˢ (univ : Finset Bool)).sigma F) ≤ 2 * degreeSum P.graph X * (θ + 140 * L ^ 2) := by
    rw [card_sigma]
    refine (sum_le_card_nsmul _ _ _ hF).trans ?_
    rw [card_product, card_univ, Fintype.card_bool, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hD : #(edgeFreeQuadruples (popularGraph P.graph P.live θ) X \ edgeFreeQuadruples P.graph X) ≤
      #((A ×ˢ (univ : Finset Bool)).sigma F) := by
    refine card_le_card_of_forall_subsingleton
      (fun q t => ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℕ) =
        {t.1.1.1, t.1.1.2, t.2.1, t.2.2}) (fun q hq => ?_) fun t _ q hq r hr => ?_
    · obtain ⟨hq, hq'⟩ := mem_sdiff.1 hq
      obtain ⟨hqX, hfree⟩ := mem_filter.1 hq
      have hnot : ¬ P.graph.IsIndepSet
          (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℕ) : Set ℕ) :=
        fun h => hq' (mem_filter.2 ⟨hqX, h⟩)
      obtain ⟨a, b, c, d⟩ := q
      obtain ⟨ha, hb, hc, hd, h1, h2, h3, h4⟩ := mem_additiveQuadruples.1 hqX
      dsimp only at hfree hnot ⊢
      have hS : ({a, b, c, d} : Finset ℕ) ⊆ X := by
        simp [insert_subset_iff, ha, hb, hc, hd]
      rw [SimpleGraph.IsIndepSet, Set.Pairwise] at hnot
      push Not at hnot
      obtain ⟨v, hv, w, hw, hvw, hadj⟩ := hnot
      rw [mem_coe] at hv hw
      have hunp : ¬ Popular P.graph P.live θ v w := fun h =>
        hfree (mem_coe.2 hv) (mem_coe.2 hw) hvw ⟨hadj, h⟩
      obtain ⟨β, x, hx, y, hy, hxy, hl, he⟩ := exists_partner h1 h2 h3 h4 hv hw hvw
      exact ⟨⟨((v, w), β), (x, y)⟩, mem_sigma.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨mem_filter.2
        ⟨mem_product.2 ⟨hS hv, hS hw⟩, hadj⟩, hunp⟩, mem_univ _⟩, mem_filter.2
        ⟨mem_product.2 ⟨hX (hS hx), hX (hS hy)⟩, hxy, hl⟩⟩, he⟩
    · exact injOn_of_card_image_eq (card_quads X) (mem_filter.1 (mem_sdiff.1 hq.1).1).1
        (mem_filter.1 (mem_sdiff.1 hr.1).1).1 (hq.2.trans hr.2.symm)
  have h1 := card_le_card_sdiff_add_card
    (s := edgeFreeQuadruples (popularGraph P.graph P.live θ) X) (t := edgeFreeQuadruples P.graph X)
  omega

/-- **Few four-sets have an edge but no popular edge.** -/
theorem card_edgeFree_popular_le {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) {X : Finset ℕ} (hX : X ⊆ P.live) (θ : ℕ) :
    #(edgeFreeQuadruples (popularGraph P.graph P.live θ) X) ≤
      #(edgeFreeQuadruples P.graph X) + 2 * (#X * L) * (θ + 140 * L ^ 2) := by
  have hD : degreeSum P.graph X ≤ #X * L := by
    refine (sum_le_card_nsmul X _ L fun v hv => ?_).trans_eq (smul_eq_mul ..)
    exact (card_le_card (filter_subset_filter _ hX)).trans (final_degree hL hP v (hX hv))
  refine (card_edgeFree_popular_le_degreeSum hL hP hX θ).trans ?_
  gcongr

/-- **Every subset of a final leaf, with popular edges only, explicit form.** -/
theorem card_mul_pred_sq_le_popular {M L : ℕ} (hL : 1024 ≤ L) {C : Finset ℕ} {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) {X : Finset ℕ} (hX : X ⊆ P.live)
    (hM : X ⊆ Icc 1 M) (θ : ℕ) :
    #X * (#X - 1) ^ 2 ≤ M * (20864 * L ^ 3 + 32 * (L * θ) +
      12 * degreeSum (popularGraph P.graph P.live θ) X + 4 * #X) := by
  rcases Nat.eq_zero_or_pos #X with h0 | h0
  · simp [h0]
  have h1 := card_mul_pred_sq_le hM
  have h2 := two_mul_card_additiveQuadruples_le (popularGraph P.graph P.live θ) X
  have h3 : #(edgeFreeQuadruples P.graph X) ≤ 1024 * #X * L ^ 3 := by
    exact_mod_cast final_quadruples hL hP hX
  have h3' := card_edgeFree_popular_le hL hP hX θ
  have h4 := two_mul_card_risingPairs_eq (popularGraph P.graph P.live θ) X
  refine Nat.le_of_mul_le_mul_left ?_ h0
  have h5 : 16 * #(additiveQuadruples X) ≤ #X * (20864 * L ^ 3 + 32 * (L * θ) +
      12 * degreeSum (popularGraph P.graph P.live θ) X) := by
    rw [← h4]
    linarith
  have h6 := Nat.mul_le_mul_left M h5
  have h7 : 4 * M * (#X * (#X - 1)) ≤ 4 * M * (#X * #X) := by gcongr; omega
  calc _ = (#X * (#X - 1)) ^ 2 := by ring
    _ ≤ _ := h1
    _ ≤ _ := by linarith

/-- **Large sets of live sites span many popular edges.** Let `θ_M / m^(7/8) → 0`. For every `ε > 0`,
eventually in `M`, every set `X` of live sites of every final leaf satisfies
`#X³ ≤ m² (12 D(X) + 4 #X) + ε m³`, where `D(X)` counts only popular edges. -/
theorem card_cube_le_popular {θ : ℕ → ℕ}
    (hθ : Tendsto (fun M : ℕ => (θ M : ℝ) / m M ^ (7 / 8 : ℝ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M,
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊), ∀ X ⊆ P.live,
        (#X : ℝ) ^ 3 ≤ m M ^ 2 *
          (12 * degreeSum (popularGraph P.graph P.live (θ M)) X + 4 * #X) + ε * m M ^ 3 := by
  filter_upwards [TerminalBudgetA.tendsto_mu.eventually_ge_atTop ((2 : ℝ) ^ 64),
    TerminalBudgetA.tendsto_mu.eventually_ge_atTop (3200000 / ε),
    hθ.eventually (gt_mem_nhds (by positivity : 0 < ε / 800))] with M hμ hμε hT C hC P hP X hX
  have hμ8 := TerminalBudgetA.mu_pow_eight M
  have hm0 : 0 ≤ m M := Real.sqrt_nonneg _
  have hμ7 : m M ^ (7 / 8 : ℝ) = (m M ^ (1 / 8 : ℝ)) ^ 7 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]
    norm_num
  rw [hμ7] at hT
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
  have key := card_mul_pred_sq_le_popular hL hP hX
    (hX.trans ((live_subset_of_mem_leavesT hP).trans hC)) (θ M)
  have hD : degreeSum (popularGraph P.graph P.live (θ M)) X ≤ #X * L := by
    refine (sum_le_card_nsmul X _ L fun v hv => ?_).trans_eq (smul_eq_mul ..)
    refine (card_le_card fun w hw => ?_).trans (final_degree hL hP v (hX hv))
    exact mem_filter.2 ⟨hX (mem_filter.1 hw).1, (mem_filter.1 hw).2.1⟩
  -- the two error terms
  have herr : 200000 * (L : ℝ) ^ 3 + 200 * (L * θ M) ≤ ε * m M := by
    have a : (L : ℝ) ^ 3 ≤ 8 * x ^ 3 := by
      have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ L) hL2 3
      linarith [mul_pow 2 x 3]
    have b : 3200000 ≤ ε * x ^ 5 := by
      rw [div_le_iff₀ hε] at hμε
      nlinarith [le_self_pow₀ hx1 (by norm_num : (5 : ℕ) ≠ 0)]
    have c : 200000 * (L : ℝ) ^ 3 ≤ ε / 2 * x ^ 8 := by
      calc _ ≤ 3200000 / 2 * x ^ 3 := by linarith
        _ ≤ ε * x ^ 5 / 2 * x ^ 3 := by gcongr
        _ = _ := by ring
    have d : (θ M : ℝ) ≤ ε / 800 * x ^ 7 := ((div_lt_iff₀ (by positivity)).1 hT).le
    have e : (L : ℝ) * θ M ≤ 2 * x * (ε / 800 * x ^ 7) := by gcongr
    rw [← hμ8]
    linarith
  rcases Nat.eq_zero_or_pos #X with h0 | h0
  · rw [h0]
    rw [Nat.cast_zero, zero_pow three_ne_zero]
    positivity
  have key' : (#X : ℝ) * (#X - 1) ^ 2 ≤ m M ^ 2 * (20864 * L ^ 3 + 32 * (L * θ M) +
      12 * degreeSum (popularGraph P.graph P.live (θ M)) X + 4 * #X) := by
    rw [hM2]
    have := (Nat.cast_le (α := ℝ)).2 key
    push_cast [Nat.cast_sub (show 1 ≤ #X from h0)] at this
    exact this
  have hD' : (degreeSum (popularGraph P.graph P.live (θ M)) X : ℝ) ≤ #X * L := by exact_mod_cast hD
  have hn1 : (1 : ℝ) ≤ #X := by exact_mod_cast h0
  have ht0 : (0 : ℝ) ≤ L * θ M := by positivity
  generalize (degreeSum (popularGraph P.graph P.live (θ M)) X : ℝ) = D at *
  generalize (#X : ℝ) = n at *
  generalize (L : ℝ) * θ M = t at *
  generalize (L : ℝ) = l at *
  generalize m M = a at *
  have hl3 : l ≤ l ^ 3 := le_self_pow₀ hLr (by norm_num)
  have hl1 : 1 ≤ l ^ 3 := one_le_pow₀ hLr
  have h1 : (n - 1) ^ 2 ≤ a ^ 2 * (20880 * l ^ 3 + 32 * t) := by
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < n)
    calc _ ≤ _ := key'
      _ ≤ a ^ 2 * (n * (20880 * l ^ 3 + 32 * t)) := by gcongr; nlinarith
      _ = _ := by ring
  have h2 : 2 * n ^ 2 ≤ a ^ 2 * (90000 * l ^ 3 + 128 * t) := by
    have h3 : 1 ≤ a ^ 2 * l ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) hl1
    nlinarith [sq_nonneg (n - 2)]
  have h4 : a ^ 2 * (200000 * l ^ 3 + 200 * t) ≤ a ^ 2 * (ε * a) := by gcongr
  have h5 : 0 ≤ a ^ 2 * l ^ 3 := by positivity
  have h6 : 0 ≤ a ^ 2 * t := by positivity
  nlinarith

/-- **Few sites have a small popular degree.** Let `θ_M / m^(7/8) → 0`. Eventually in `M`: for every `D`,
at most `√(12 D + 5) m` live sites of a final leaf have at most `D` popular neighbours. -/
theorem card_popularDegree_le {θ : ℕ → ℕ}
    (hθ : Tendsto (fun M : ℕ => (θ M : ℝ) / m M ^ (7 / 8 : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M,
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊), ∀ D : ℕ,
        (#(P.live.filter fun v => #(popularNbrs P.graph P.live (θ M) v) ≤ D) : ℝ) ≤
          Real.sqrt (12 * D + 5) * m M := by
  filter_upwards [card_cube_le_popular hθ one_pos] with M hM C hC P hP D
  set X := P.live.filter fun v => #(popularNbrs P.graph P.live (θ M) v) ≤ D
  have h := hM C hC P hP X (filter_subset _ _)
  have hD : (degreeSum (popularGraph P.graph P.live (θ M)) X : ℝ) ≤ D * #X := by
    have : degreeSum (popularGraph P.graph P.live (θ M)) X ≤ #X * D := by
      refine (sum_le_card_nsmul X _ D fun v hv => ?_).trans_eq (smul_eq_mul ..)
      refine (card_le_card fun w hw => ?_).trans (mem_filter.1 hv).2
      exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hw).1).1, (mem_filter.1 hw).2⟩
    rw [mul_comm]
    exact_mod_cast this
  have ha : 0 ≤ m M := Real.sqrt_nonneg _
  have hn : (0 : ℝ) ≤ #X := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  generalize (degreeSum (popularGraph P.graph P.live (θ M)) X : ℝ) = S at *
  generalize (#X : ℝ) = n at *
  generalize (D : ℝ) = d at *
  generalize m M = a at *
  rcases le_or_gt n a with hna | hna
  · refine hna.trans (le_mul_of_one_le_left ha (Real.one_le_sqrt.2 (by linarith)))
  · have hn0 : 0 < n := ha.trans_lt hna
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine le_of_mul_le_mul_right ?_ hn0
    have h1 : a ^ 2 * (12 * S) ≤ a ^ 2 * (12 * (d * n)) := by gcongr
    have h2 : a ^ 2 * a ≤ a ^ 2 * n := by gcongr
    linarith

/-- The live sites in no clique of at least `k` live sites. -/
noncomputable def smallCliqueSites (G : SimpleGraph ℕ) (U : Finset ℕ) (k : ℕ) : Finset ℕ :=
  U.filter fun v => ∀ Q ⊆ U, v ∈ Q → G.IsClique (Q : Set ℕ) → #Q < k

private lemma tendsto_threshold :
    Tendsto (fun M : ℕ => (⌈m M ^ (13 / 16 : ℝ)⌉₊ : ℝ) / m M ^ (3 / 4 : ℝ)) atTop atTop ∧
    Tendsto (fun M : ℕ => (⌈m M ^ (13 / 16 : ℝ)⌉₊ : ℝ) / m M ^ (7 / 8 : ℝ)) atTop (𝓝 0) := by
  have hm : Tendsto m atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h16 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp hm
  constructor
  · refine tendsto_atTop_mono' _ ?_ h16
    filter_upwards [hm.eventually_gt_atTop 0] with M hM
    rw [Function.comp_apply, le_div_iff₀ (by positivity), ← Real.rpow_add hM]
    norm_num
    exact Nat.le_ceil _
  · have h0 := h16.inv_tendsto_atTop.const_mul 2
    rw [mul_zero] at h0
    refine squeeze_zero' (.of_forall fun M => by positivity) ?_ h0
    filter_upwards [hm.eventually_ge_atTop 1] with M hM
    have hM0 : 0 < m M := by linarith
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ m M ^ (13 / 16 : ℝ))).le
    have h2 : 1 ≤ m M ^ (13 / 16 : ℝ) := Real.one_le_rpow hM (by norm_num)
    rw [div_le_iff₀ (by positivity), Pi.inv_apply, Function.comp_apply, ← Real.rpow_neg hM0.le,
      mul_assoc, ← Real.rpow_add hM0]
    norm_num
    linarith

/-- **Almost all sites of a large final leaf lie in large cliques.** For all `A` and `ε > 0`, eventually
in `M`: in every final leaf of every host of at most `A m` sites, and for every `D`, at most
`(√(12 D + 5) + ε) m` live sites lie in no clique of at least `D + 2` live sites. -/
theorem card_smallCliqueSites_le {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (#C : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊), ∀ D : ℕ,
        (#(smallCliqueSites P.graph P.live (D + 2)) : ℝ) ≤ (Real.sqrt (12 * D + 5) + ε) * m M := by
  filter_upwards [card_popularDegree_le tendsto_threshold.2,
    eventually_card_popularBad_le tendsto_threshold.1 hA hε] with M h1 h2 C hC hcard P hP D
  set θ := ⌈m M ^ (13 / 16 : ℝ)⌉₊
  have hsub : smallCliqueSites P.graph P.live (D + 2) ⊆
      (P.live.filter fun v => #(popularNbrs P.graph P.live θ v) ≤ D) ∪
        popularBad P.graph P.live θ := by
    intro v hv
    obtain ⟨hv, h⟩ := mem_filter.1 hv
    by_cases hb : v ∈ popularBad P.graph P.live θ
    · exact mem_union_right _ hb
    · refine mem_union_left _ (mem_filter.2 ⟨hv, ?_⟩)
      have h3 := h (insert v (popularNbrs P.graph P.live θ v))
        (insert_subset hv (filter_subset _ _)) (mem_insert_self _ _)
        (by rw [coe_insert]; exact isClique_insert_popularNbrs hv hb)
      rw [card_insert_of_notMem fun h => (mem_filter.1 h).2.1.ne rfl] at h3
      omega
  have h3 : (#(smallCliqueSites P.graph P.live (D + 2)) : ℝ) ≤ _ :=
    (Nat.cast_le.2 ((card_le_card hsub).trans (card_union_le _ _))).trans_eq (Nat.cast_add _ _)
  linarith [h1 C hC P hP D, h2 C hcard P hP]

/-- **Leaves without large cliques are small.** Eventually in `M`, a final leaf without a clique of
`D + 2` live sites has at most `(√(12 D + 5) + ε) m` live sites, for all `D` at once. -/
theorem card_live_le_of_no_clique {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (#C : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊), ∀ D : ℕ,
        (∀ Q ⊆ P.live, P.graph.IsClique (Q : Set ℕ) → #Q < D + 2) →
        (#P.live : ℝ) ≤ (Real.sqrt (12 * D + 5) + ε) * m M := by
  filter_upwards [card_smallCliqueSites_le hA hε] with M hM C hC hcard P hP D h
  have h1 := hM C hC hcard P hP D
  rwa [smallCliqueSites, filter_true_of_mem fun v _ Q hQ _ hc => h Q hQ hc] at h1

/-- **Only leaves covered by large cliques matter.** As `limsup_le_of_deletion_band`, but the deletion
hypothesis is asked only of leaves with more than `δ √K m` live sites in which at most `δ √K m` live
sites lie in no clique of at least `δ² K / 48` live sites. The hypothesis for these leaves is open. -/
theorem limsup_le_of_deletion_cliques
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        (#(smallCliqueSites P.graph P.live ⌈δ ^ 2 * K / 48⌉₊) : ℝ) ≤ δ * Real.sqrt K * m M →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          CliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ)))
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_band fun δ hδ => ((h δ hδ).and_eventually
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (100 / δ ^ 2))).mono fun K hK A hA => ?_
  obtain ⟨hK, hKδ⟩ := hK
  filter_upwards [hK A hA, card_smallCliqueSites_le hA one_pos] with M hM hl C hC hcard P hP hs
  refine hM C hC hcard P hP hs ((Nat.cast_le.2 (card_le_card ?_)).trans
    ((hl C hC hcard P hP ⌊δ ^ 2 * K / 48⌋₊).trans ?_))
  · refine fun v hv => mem_filter.2 ⟨(mem_filter.1 hv).1, fun Q hQ hvQ hc => ?_⟩
    have h1 := (mem_filter.1 hv).2 Q hQ hvQ hc
    have h2 := Nat.ceil_le_floor_add_one (δ ^ 2 * K / 48 : ℝ)
    omega
  · refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [div_le_iff₀ (by positivity)] at hKδ
    have h1 : (⌊δ ^ 2 * (K : ℝ) / 48⌋₊ : ℝ) ≤ δ ^ 2 * K / 48 := Nat.floor_le (by positivity)
    have h2 : (10 : ℝ) ≤ δ * Real.sqrt K := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
      linarith
    have h3 : Real.sqrt (12 * (⌊δ ^ 2 * (K : ℝ) / 48⌋₊ : ℝ) + 5) ≤ 9 / 10 * (δ * Real.sqrt K) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
      linarith
    linarith

end ErdosSwarm.Erdos530Marginal
