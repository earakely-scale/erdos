import ErdosSwarm.Erdos530Marginal.CliqueRelative
import ErdosSwarm.Erdos530Marginal.PopularClique

/-!
# Erdős #530 P9gh: only unpopular edges count in the few-sites criterion

`CliqueRelative.lean` (P9gf) charges a site only for its neighbours outside one clique, which may be
chosen freely. `PopularClique.lean` (P9gg) shows that, for all but `o(m)` sites of a final leaf, the
neighbours along popular edges form such a clique, `m = √M`. So only neighbours along unpopular
edges remain. An edge is unpopular if fewer than `θ` ordered pairs of adjacent live sites share its
difference, and fewer than `θ` share its sum, where `θ_M / m^(3/4) → ∞`.

* `relPackingSites_subset_union`: a site counted by P9gf is one of the exceptional sites of P9gg, or
  has more than `C K` unpopular neighbours, or more than `K / (8 s (r + 1))` pairwise disjoint cliques
  of `r + 1` unpopular neighbours (`unpopularPackingSites`).
* `limsup_le_of_deletion_unpopular`: in the conditional `1/√2` bound, deletions are needed only for
  weightings with more than an `η_K / 2`-fraction on such sites.
* `limsup_le_of_few_unpopular`: at most `η_K ε_K m` such sites in every final leaf, for infinitely
  many `K`, would give `limsup ℓ(N)/√N ≤ 1/√2`.

Whether final leaves satisfy the few-sites hypothesis is open, and so is the deletion hypothesis. No
unconditional bound changes: the upper bound on the limsup stays `√(2/3)`.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- The neighbours of `v` in `U` along unpopular edges. -/
noncomputable def unpopularNbrs (G : SimpleGraph ℕ) (U : Finset ℕ) (θ v : ℕ) : Finset ℕ :=
  U.filter fun x => G.Adj v x ∧ ¬ Popular G U θ v x

/-- The sites with more than `C K` unpopular neighbours, or more than `K / (8 s (r + 1))` pairwise
disjoint cliques of `r + 1` unpopular neighbours. -/
noncomputable def unpopularPackingSites (r C s K θ : ℕ) (G : SimpleGraph ℕ) (U : Finset ℕ) :
    Finset ℕ :=
  U.filter fun v => C * K < #(unpopularNbrs G U θ v) ∨
    ∃ P, IsCliquePacking G (unpopularNbrs G U θ v) (r + 1) P ∧ K < 8 * s * ((r + 1) * #P)

/-- A nonnegative weight of a union is at most the sum of the two weights. -/
private lemma sum_union_le {w : ℕ → ℝ} (hw : ∀ v, 0 ≤ w v) (X Y : Finset ℕ) :
    ∑ v ∈ X ∪ Y, w v ≤ ∑ v ∈ X, w v + ∑ v ∈ Y, w v := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun v _ => hw v)

/-- The condition of `relPackingSites` for one clique `Q`, with the neighbours outside `Q` listed as
a set `N`. -/
private lemma packing_of_mem_relPackingSites {V : Type*} {r C s K : ℕ} {G : SimpleGraph V}
    {Z Q N : Finset V} {v : V} (hv : v ∈ relPackingSites r C s K G Z) (hQZ : Q ⊆ Z)
    (hQ : G.IsClique (Q : Set V)) (hvQ : v ∈ Q)
    (hN : ∀ x, x ∈ N ↔ (x ∈ Z ∧ G.Adj v x) ∧ x ∉ Q) :
    C * K < #N ∨ ∃ P, IsCliquePacking G N (r + 1) P ∧ K < 8 * s * ((r + 1) * #P) := by
  have e : Z.filter (G.Adj v) \ Q = N := by
    ext x
    rw [hN]
    exact (@mem_sdiff _ (_) _ _ _).trans (and_congr_left' mem_filter)
  rw [← e]
  exact (mem_filter.1 hv).2 Q hQZ hQ hvQ

/-- **Only unpopular neighbours remain.** -/
theorem relPackingSites_subset_union (r C s K θ : ℕ) (G : SimpleGraph ℕ) (U : Finset ℕ) :
    relPackingSites r C s K G U ⊆ popularBad G U θ ∪ unpopularPackingSites r C s K θ G U := by
  intro v hv
  have hvU : v ∈ U := relPackingSites_subset hv
  by_cases hb : v ∈ popularBad G U θ
  · exact mem_union_left _ hb
  have hsub : popularNbrs G U θ v ⊆ U := filter_subset _ _
  have hN : ∀ x, x ∈ unpopularNbrs G U θ v ↔
      (x ∈ U ∧ G.Adj v x) ∧ x ∉ insert v (popularNbrs G U θ v) := fun x => by
    simp only [mem_filter, mem_insert, popularNbrs, unpopularNbrs, not_or, not_and]
    exact ⟨fun ⟨hx, ha, hp⟩ => ⟨⟨hx, ha⟩, ha.ne', fun _ _ => hp⟩,
      fun ⟨⟨hx, ha⟩, _, hp⟩ => ⟨hx, ha, hp hx ha⟩⟩
  have h1 := packing_of_mem_relPackingSites hv (insert_subset hvU hsub)
    (by rw [coe_insert]; exact isClique_insert_popularNbrs hvU hb) (mem_insert_self _ _) hN
  refine mem_union_right _ ?_
  rw [unpopularPackingSites, mem_filter]
  exact ⟨hvU, h1⟩

/-- **Only sites with many unpopular neighbours matter.** Let `θ_M / m^(3/4) → ∞`, let `s_K ≥ 1` and
`GrowthOK (r K) ((C K + 1) s_K) K` hold for every large `K`, let `ε_K / √K → 0`, `η_K → 0`,
`a_K → 1` and `a_K ≥ 1 + 1/s_K`, with `ε_K` and `η_K` positive. Suppose that, for infinitely many
`K`, every final leaf has the following property. Let `0 ≤ w ≤ 1` be a weighting of the live sites
of total at least `ε_K m` that puts more than an `η_K`-fraction of it on the sites failing the local
Reed condition, and more than an `η_K / 2`-fraction on `unpopularPackingSites (r K) (C K) s_K K θ_M`.
Then some set `X` of live sites carries at most an `η_K`-fraction of the weight, and the graph
without `X` is `(b (2 - b), a_K)`-clique-tight, `b = 1/K`. Under these assumptions
`limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is open. -/
theorem limsup_le_of_deletion_unpopular {θ : ℕ → ℕ}
    (hθ : Tendsto (fun M : ℕ => (θ M : ℝ) / m M ^ (3 / 4 : ℝ)) atTop atTop) {r C₀ s : ℕ → ℕ}
    (hs : ∀ᶠ K in atTop, 0 < s K)
    (hrC : ∀ᶠ K in atTop, GrowthOK (r K) ((C₀ K + 1) * s K) K) {ε : ℕ → ℝ} {a η : ℕ → ℚ}
    (hε : ∀ K, 0 < ε K) (ha : ∀ K, 1 + 1 / (s K : ℚ) ≤ a K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) → ε K * m M ≤ ∑ v ∈ P.live, w v →
        η K * ∑ v ∈ P.live, w v <
          ∑ v ∈ localExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph P.live, w v →
        η K / 2 * ∑ v ∈ P.live, w v <
          ∑ v ∈ unpopularPackingSites (r K) (C₀ K) (s K) K (θ M) P.graph P.live, w v →
        ∃ X ⊆ P.live, ∑ v ∈ X, w v ≤ η K * ∑ v ∈ P.live, w v ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_relPacking hs hrC hε ha hη hlim halim hηlim
    (h.mono fun K hK A hA => ?_)
  have hη' : (0 : ℝ) < η K := by exact_mod_cast hη K
  filter_upwards [hK A hA, eventually_card_popularBad_le hθ hA
    (mul_pos (half_pos hη') (hε K))] with M hM hbad C hC hcard P hP w hw0 hw1 hwB h1 h2
  refine hM C hC hcard P hP w hw0 hw1 hwB h1 ?_
  -- the exceptional sites of P9gg carry at most half of the allowed weight
  have h3 : ∑ v ∈ popularBad P.graph P.live (θ M), w v ≤ η K / 2 * ∑ v ∈ P.live, w v := by
    calc ∑ v ∈ popularBad P.graph P.live (θ M), w v
        ≤ #(popularBad P.graph P.live (θ M)) := by
          simpa using sum_le_card_nsmul _ _ (1 : ℝ) fun v _ => hw1 v
      _ ≤ η K / 2 * ε K * m M := hbad C hcard P hP
      _ = η K / 2 * (ε K * m M) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hwB (half_pos hη').le
  have h4 := (sum_le_sum_of_subset_of_nonneg
    (relPackingSites_subset_union (r K) (C₀ K) (s K) K (θ M) P.graph P.live)
    fun v _ _ => hw0 v).trans (sum_union_le hw0 _ _)
  linarith

/-- **Few such sites suffice.** Let `θ_M / m^(3/4) → ∞` and `s_K → ∞`, and let
`GrowthOK (r K) ((C K + 1) s_K) K` hold for every large `K`. Let `ε_K / √K → 0` and `η_K → 0`, both
positive. If, for infinitely many `K`, every final leaf has at most `η_K ε_K m` sites in
`unpopularPackingSites (r K) (C K) s_K K θ_M`, then `limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is
open. -/
theorem limsup_le_of_few_unpopular {θ : ℕ → ℕ}
    (hθ : Tendsto (fun M : ℕ => (θ M : ℝ) / m M ^ (3 / 4 : ℝ)) atTop atTop) {r C₀ s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop)
    (hrC : ∀ᶠ K in atTop, GrowthOK (r K) ((C₀ K + 1) * s K) K) {ε : ℕ → ℝ} {η : ℕ → ℚ}
    (hε : ∀ K, 0 < ε K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (#(unpopularPackingSites (r K) (C₀ K) (s K) K (θ M) P.graph P.live) : ℝ) ≤
          η K * (ε K * m M)) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_few_relPacking (η := fun K => 2 * η K) hs hrC hε
    (fun K => mul_pos two_pos (hη K)) hlim (by simpa using hηlim.const_mul 2)
    (h.mono fun K hK A hA => ?_)
  have hη' : (0 : ℝ) < η K := by exact_mod_cast hη K
  filter_upwards [hK A hA, eventually_card_popularBad_le hθ hA (mul_pos hη' (hε K))]
    with M hM hbad C hC hcard P hP
  have h1 := hM C hC hcard P hP
  have h2 := hbad C hcard P hP
  have h3 : (#(relPackingSites (r K) (C₀ K) (s K) K P.graph P.live) : ℝ) ≤
      #(popularBad P.graph P.live (θ M)) +
        #(unpopularPackingSites (r K) (C₀ K) (s K) K (θ M) P.graph P.live) := by
    exact_mod_cast (card_le_card (relPackingSites_subset_union (r K) (C₀ K) (s K) K (θ M)
      P.graph P.live)).trans (card_union_le _ _)
  push_cast
  linarith

end ErdosSwarm.Erdos530Marginal
