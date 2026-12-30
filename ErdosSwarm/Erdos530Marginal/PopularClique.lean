import ErdosSwarm.Erdos530LabelLoads
import ErdosSwarm.Erdos530StoppedLeaves
import ErdosSwarm.Erdos530Marginal.TerminalBudgetA

/-!
# Erdős #530 P9gg: the popular neighbours of almost every site form a clique

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, Theorem 5 for paths of two
edges, with a free threshold `θ` for popularity. A pair of sites has two labels, its difference and
its sum. An edge is popular if at least `θ` ordered pairs of adjacent live sites share one of its two
labels (`Popular`).

**Lean-checked here**, for a final leaf with `n` live sites and parameter `L`:
* `mul_card_popularLabels_le`: at most `2 n L / θ` labels are popular.
* `sq_mul_card_popularBad_le`: at most `560 n² L⁴ / θ²` sites have two popular neighbours that are
  not adjacent to each other.
* `isClique_insert_popularNbrs`: every other site forms a clique with its popular neighbours.
* `eventually_card_popularBad_le`: if `θ_M / m^(3/4) → ∞`, `m = √M`, and the host has at most `A m`
  sites, then there are at most `ε m` exceptional sites, for every `ε > 0` and all large `M`.

**Proof.** Every pair has one difference and one sum, and there are at most `n L` ordered pairs of
adjacent sites. This bounds the number of popular labels. The labels of `(v, x)` and `(v, y)` determine
the difference or the sum of `x` and `y`. At most `140 L²` ordered pairs of non-adjacent sites have a
given label (`Erdos530LabelLoads.lean`), and `x` with its label determines `v`.

Edges that are not popular are not controlled here. The deletion hypothesis for the conditional
`1/√2` bound is open, and no bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530HPerfect ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds live_subset_of_mem_leavesT final_degree)
open scoped Classical Topology

/-- The label of an ordered pair of sites: its difference for `true`, its sum for `false`. -/
def pairLabel (b : Bool) (p : ℕ × ℕ) : ℤ := if b then (p.2 : ℤ) - p.1 else (p.1 : ℤ) + p.2

/-- The ordered pairs of adjacent sites of `U`. -/
noncomputable def adjPairs (G : SimpleGraph ℕ) (U : Finset ℕ) : Finset (ℕ × ℕ) :=
  (U ×ˢ U).filter fun p => G.Adj p.1 p.2

/-- The ordered pairs of adjacent sites of `U` with a given label. A difference has a sign, and an
edge is counted twice at its sum. -/
noncomputable def labelEdges (G : SimpleGraph ℕ) (U : Finset ℕ) (l : Bool × ℤ) : Finset (ℕ × ℕ) :=
  (adjPairs G U).filter fun p => pairLabel l.1 p = l.2

/-- At least `θ` ordered pairs of adjacent sites of `U` share the difference or the sum of
`(x, y)`. -/
def Popular (G : SimpleGraph ℕ) (U : Finset ℕ) (θ x y : ℕ) : Prop :=
  ∃ b, θ ≤ #(labelEdges G U (b, pairLabel b (x, y)))

/-- The labels shared by at least `θ` ordered pairs of adjacent sites of `U`. -/
noncomputable def popularLabels (G : SimpleGraph ℕ) (U : Finset ℕ) (θ : ℕ) : Finset (Bool × ℤ) :=
  ((univ ×ˢ (U ×ˢ U)).image fun q : Bool × ℕ × ℕ => (q.1, pairLabel q.1 q.2)).filter fun l =>
    θ ≤ #(labelEdges G U l)

/-- The neighbours of `v` in `U` along popular edges. -/
noncomputable def popularNbrs (G : SimpleGraph ℕ) (U : Finset ℕ) (θ v : ℕ) : Finset ℕ :=
  U.filter fun x => G.Adj v x ∧ Popular G U θ v x

/-- The sites with two popular neighbours that are not adjacent to each other. -/
noncomputable def popularBad (G : SimpleGraph ℕ) (U : Finset ℕ) (θ : ℕ) : Finset ℕ :=
  U.filter fun v => ∃ x ∈ popularNbrs G U θ v, ∃ y ∈ popularNbrs G U θ v, x ≠ y ∧ ¬ G.Adj x y

/-- **Few labels are popular.** -/
theorem mul_card_popularLabels_le (G : SimpleGraph ℕ) (U : Finset ℕ) (θ : ℕ) :
    #(popularLabels G U θ) * θ ≤ #(adjPairs G U) * 2 := by
  refine card_mul_le_card_mul (fun (l : Bool × ℤ) (p : ℕ × ℕ) => pairLabel l.1 p = l.2)
    (fun l hl => (mem_filter.1 hl).2) fun p _ => ?_
  refine (card_le_card (t := univ.image fun b => (b, pairLabel b p)) fun l hl => ?_).trans
    (card_image_le.trans (by simp))
  exact mem_image.2 ⟨l.1, mem_univ _, Prod.ext rfl (mem_filter.1 hl).2⟩

/-- **Every other site forms a clique with its popular neighbours.** -/
theorem isClique_insert_popularNbrs {G : SimpleGraph ℕ} {U : Finset ℕ} {θ v : ℕ} (hv : v ∈ U)
    (h : v ∉ popularBad G U θ) : G.IsClique (insert v (popularNbrs G U θ v) : Set ℕ) := by
  refine SimpleGraph.IsClique.insert (fun x hx y hy hxy => ?_) fun x hx _ =>
    (mem_filter.1 (mem_coe.1 hx)).2.1
  by_contra hn
  exact h (mem_filter.2 ⟨hv, x, mem_coe.1 hx, y, mem_coe.1 hy, hxy, hn⟩)

/-- At most `70 L²` pairs `x < y` of non-adjacent live sites have a given label. -/
private lemma card_nonedge_lt_le {C : Finset ℕ} {L : ℕ} (hL : 0 < L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) (b : Bool) (c : ℤ) :
    #((P.live ×ˢ P.live).filter fun p => p.1 < p.2 ∧ ¬ P.graph.Adj p.1 p.2 ∧ pairLabel b p = c) ≤
      70 * L ^ 2 := by
  obtain ⟨R, hR⟩ := exists_isStopped_of_mem_leavesT hL hP
  have hfin : (nonedgePairs (leafGraph P) (leafLive P)).Finite :=
    ((leafLive P ×ˢ leafLive P).finite_toSet).subset fun p hp => mem_coe.2 (mem_product.2 hp.1)
  have key : ∀ S ⊆ nonedgePairs (leafGraph P) (leafLive P),
      (∀ p : ℕ × ℕ, ((p.1 : ℤ), (p.2 : ℤ)) ∈ nonedgePairs (leafGraph P) (leafLive P) →
        pairLabel b p = c → ((p.1 : ℤ), (p.2 : ℤ)) ∈ S) →
      #((P.live ×ˢ P.live).filter fun p => p.1 < p.2 ∧ ¬ P.graph.Adj p.1 p.2 ∧ pairLabel b p = c) ≤
        S.ncard := by
    intro S hS h
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))) (fun p hp => ?_)
      (fun p _ q _ h => ?_) (hfin.subset hS)
    · obtain ⟨hp, hlt, hn, hc⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨h1, h2⟩ := mem_product.1 hp
      exact h p ⟨⟨mem_map_of_mem Nat.castEmbedding h1, mem_map_of_mem Nat.castEmbedding h2⟩,
        Int.ofNat_lt.2 hlt,
        fun h => hn ((SimpleGraph.map_adj_apply (f := (Nat.castEmbedding : ℕ ↪ ℤ))).1 h)⟩ hc
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (Int.ofNat_inj.1 h1) (Int.ofNat_inj.1 h2)
  cases b
  · have h1 := key {p ∈ nonedgePairs (leafGraph P) (leafLive P) | p.1 + p.2 = c}
      (fun p hp => hp.1) fun p hp hc => ⟨hp, by simpa [pairLabel] using hc⟩
    have h2 := ncard_nonedge_sum_le hR c
    nlinarith
  · have h1 := key {p ∈ nonedgePairs (leafGraph P) (leafLive P) | p.2 - p.1 = c}
      (fun p hp => hp.1) fun p hp hc => ⟨hp, by simpa [pairLabel] using hc⟩
    have h2 := ncard_nonedge_diff_le hR c
    nlinarith

/-- At most `140 L²` ordered pairs of distinct non-adjacent live sites have a given label. -/
theorem card_nonedge_label_le {C : Finset ℕ} {L : ℕ} (hL : 0 < L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) (b : Bool) (c : ℤ) :
    #((P.live ×ˢ P.live).filter fun p => p.1 ≠ p.2 ∧ ¬ P.graph.Adj p.1 p.2 ∧ pairLabel b p = c) ≤
      140 * L ^ 2 := by
  have h1 := card_nonedge_lt_le hL hP b c
  have h2 := card_nonedge_lt_le hL hP b (if b then -c else c)
  have h3 : ((P.live ×ˢ P.live).filter fun p =>
      p.1 ≠ p.2 ∧ ¬ P.graph.Adj p.1 p.2 ∧ pairLabel b p = c) ⊆
      ((P.live ×ˢ P.live).filter fun p =>
        p.1 < p.2 ∧ ¬ P.graph.Adj p.1 p.2 ∧ pairLabel b p = c) ∪
      ((P.live ×ˢ P.live).filter fun p => p.1 < p.2 ∧ ¬ P.graph.Adj p.1 p.2 ∧
        pairLabel b p = if b then -c else c).image Prod.swap := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hp, hne, hn, hc⟩ := mem_filter.1 hp
    obtain ⟨hx, hy⟩ := mem_product.1 hp
    rcases lt_or_gt_of_ne hne with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hp, h, hn, hc⟩)
    · refine mem_union_right _ (mem_image.2 ⟨(y, x), mem_filter.2
        ⟨mem_product.2 ⟨hy, hx⟩, h, fun e => hn e.symm, ?_⟩, rfl⟩)
      subst hc
      cases b
      · simp [pairLabel, add_comm]
      · simp [pairLabel]
  have h4 := (card_le_card h3).trans (card_union_le _ _)
  have h5 := h4.trans (Nat.add_le_add_left card_image_le _)
  omega

/-- **Few exceptional sites, explicit form.** -/
theorem sq_mul_card_popularBad_le {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) (θ : ℕ) :
    θ ^ 2 * #(popularBad P.graph P.live θ) ≤ 560 * #P.live ^ 2 * L ^ 4 := by
  set Λ := popularLabels P.graph P.live θ with hΛ
  -- the sites with non-adjacent neighbours along two given labels
  let D (l : (Bool × ℤ) × Bool × ℤ) := P.live.filter fun v => ∃ x ∈ P.live, ∃ y ∈ P.live,
    pairLabel l.1.1 (v, x) = l.1.2 ∧ pairLabel l.2.1 (v, y) = l.2.2 ∧ x ≠ y ∧ ¬ P.graph.Adj x y
  have hD : ∀ l ∈ Λ ×ˢ Λ, #(D l) ≤ 140 * L ^ 2 := by
    rintro ⟨⟨b, c⟩, b', c'⟩ -
    refine le_trans ?_ (card_nonedge_label_le (by omega : 0 < L) hP (b == b')
      (if b = b' then c' - c else c + c'))
    refine card_le_card_of_forall_subsingleton (fun v p => pairLabel b (v, p.1) = c)
      (fun v hv => ?_) fun p _ v hv w hw => ?_
    · obtain ⟨-, x, hx, y, hy, h1, h2, hne, hn⟩ := mem_filter.1 hv
      refine ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hne, hn, ?_⟩, h1⟩
      dsimp only at h1 h2
      subst h1 h2
      cases b <;> cases b' <;> simp [pairLabel] <;> ring
    · have h : pairLabel b (v, p.1) = pairLabel b (w, p.1) := hv.2.trans hw.2.symm
      cases b <;> simpa [pairLabel] using h
  have hsub : popularBad P.graph P.live θ ⊆ (Λ ×ˢ Λ).biUnion D := by
    intro v hv
    obtain ⟨hv, x, hx, y, hy, hne, hn⟩ := mem_filter.1 hv
    obtain ⟨hx, -, b, hb⟩ := mem_filter.1 hx
    obtain ⟨hy, -, b', hb'⟩ := mem_filter.1 hy
    have hmem : ∀ z ∈ P.live, ∀ b, θ ≤ #(labelEdges P.graph P.live (b, pairLabel b (v, z))) →
        (b, pairLabel b (v, z)) ∈ Λ := fun z hz b h => mem_filter.2 ⟨mem_image.2
      ⟨(b, v, z), mem_product.2 ⟨mem_univ _, mem_product.2 ⟨hv, hz⟩⟩, rfl⟩, h⟩
    exact mem_biUnion.2 ⟨((b, pairLabel b (v, x)), b', pairLabel b' (v, y)),
      mem_product.2 ⟨hmem x hx b hb, hmem y hy b' hb'⟩,
      mem_filter.2 ⟨hv, x, hx, y, hy, rfl, rfl, hne, hn⟩⟩
  have h1 := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ hD)
  rw [card_product] at h1
  have h2 : #Λ * θ ≤ 2 * (#P.live * L) := by
    have h3 : #(adjPairs P.graph P.live) ≤ #P.live * L := by
      have h4 : #(adjPairs P.graph P.live) = ∑ v ∈ P.live, #(P.live.filter (P.graph.Adj v)) := by
        simp only [adjPairs, card_eq_sum_ones, sum_filter, sum_product]
      rw [h4]
      exact sum_le_card_nsmul _ _ _ (final_degree hL hP)
    have h4 := mul_card_popularLabels_le P.graph P.live θ
    rw [← hΛ] at h4
    omega
  calc θ ^ 2 * #(popularBad P.graph P.live θ) ≤ θ ^ 2 * (#Λ * #Λ * (140 * L ^ 2)) :=
        Nat.mul_le_mul_left _ h1
    _ = (#Λ * θ) ^ 2 * (140 * L ^ 2) := by ring
    _ ≤ (2 * (#P.live * L)) ^ 2 * (140 * L ^ 2) := by gcongr
    _ = _ := by ring

/-- **The popular neighbours of almost every site form a clique.** Let `θ_M / m^(3/4) → ∞`, `m = √M`.
For all `A` and `ε > 0`, eventually in `M`, every final leaf of every host of at most `A m` sites has
at most `ε m` sites with two popular neighbours that are not adjacent to each other. -/
theorem eventually_card_popularBad_le {θ : ℕ → ℕ}
    (hθ : Tendsto (fun M : ℕ => (θ M : ℝ) / m M ^ (3 / 4 : ℝ)) atTop atTop) {A ε : ℝ} (hA : 0 < A)
    (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop, ∀ C : Finset ℕ, (#C : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (#(popularBad P.graph P.live (θ M)) : ℝ) ≤ ε * m M := by
  filter_upwards [TerminalBudgetA.tendsto_mu.eventually_ge_atTop (1024 : ℝ),
    hθ.eventually_ge_atTop (1 + 8960 * A ^ 2 / ε)] with M hμ hT C hC P hP
  have hμ8 := TerminalBudgetA.mu_pow_eight M
  have hm0 : 0 ≤ m M := Real.sqrt_nonneg _
  have hμ6 : m M ^ (3 / 4 : ℝ) = (m M ^ (1 / 8 : ℝ)) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]
    norm_num
  rw [hμ6] at hT
  set x := m M ^ (1 / 8 : ℝ) with hx
  have hx0 : 0 < x := by linarith
  have hL : 1024 ≤ ⌈x⌉₊ := by exact_mod_cast hμ.trans (Nat.le_ceil x)
  have hL2 : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
    have := (Nat.ceil_lt_add_one hx0.le).le
    linarith
  set b := (#(popularBad P.graph P.live (θ M)) : ℝ) with hb'
  set T := 8960 * A ^ 2 / ε with hTdef
  have hT0 : 0 < T := by positivity
  have h1 : (θ M : ℝ) ^ 2 * b ≤ 560 * (#P.live : ℝ) ^ 2 * (⌈x⌉₊ : ℝ) ^ 4 := by
    rw [hb']
    exact_mod_cast sq_mul_card_popularBad_le hL hP (θ M)
  have hn : (#P.live : ℝ) ≤ A * x ^ 8 := by
    rw [hμ8]
    exact le_trans (by exact_mod_cast card_le_card (live_subset_of_mem_leavesT hP)) hC
  have h2 : (1 + T) * x ^ 6 ≤ θ M := (le_div_iff₀ (by positivity)).1 hT
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have h3 : T * x ^ 12 * b ≤ T * x ^ 12 * (ε * x ^ 8) := by
    calc T * x ^ 12 * b ≤ ((1 + T) * x ^ 6) ^ 2 * b := by
          refine mul_le_mul_of_nonneg_right ?_ hb
          have : 0 ≤ (1 + T + T ^ 2) * x ^ 12 := by positivity
          nlinarith
      _ ≤ (θ M : ℝ) ^ 2 * b := by gcongr
      _ ≤ 560 * (#P.live : ℝ) ^ 2 * (⌈x⌉₊ : ℝ) ^ 4 := h1
      _ ≤ 560 * (A * x ^ 8) ^ 2 * (2 * x) ^ 4 := by gcongr
      _ = 8960 * A ^ 2 * x ^ 20 := by ring
      _ = T * x ^ 12 * (ε * x ^ 8) := by rw [hTdef]; field_simp
  rw [← hμ8]
  exact le_of_mul_le_mul_left h3 (by positivity)

end ErdosSwarm.Erdos530Marginal
