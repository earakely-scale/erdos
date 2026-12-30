import ErdosSwarm.Erdos530Marginal.PopularPath

/-!
# Erdős #530 P9gl: a few disjoint cliques cover almost all of a large final leaf

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, §5. This uses the subgraph `H`
of popular edges from `PopularPath.lean` (P9gk), where paths of three edges close up in `G`.

**Lean-checked here**, with `m = √M`:
* `PathClosed.exists_coreCover`: there are disjoint cliques, the neighbourhoods in `H` of some sites,
  such that every site that is not exceptional is adjacent in `G` to all (other) sites of one of them.
* `exists_coreCover`: in hosts of at most `a √K m` sites, `K` large, at most `200 a m / (δ² √K)` disjoint
  cliques of at least `δ² K / 200` sites do this for all but `δ √K m` live sites.
* `CoreCover.exists_dominating`: so one site from each clique dominates all sites that are not
  exceptional.
* `limsup_le_of_deletion_cores`: in the deletion hypothesis of `limsup_le_of_deletion_band_host` one may
  assume such a cover.

**Proof.** Take a maximal set `I` of sites that are not exceptional and have pairwise disjoint
neighbourhoods in `H`. Any other such site `v` has a common neighbour `w` in `H` with some `i ∈ I`, so
for each neighbour `q` of `i` the path `q, i, w, v` closes up: `v` is `q` or adjacent to `q`. This also
holds if `w` is exceptional. The neighbourhoods are disjoint and large, so `I` is small.

Two sites covered by the same clique need not be adjacent: in `H` they are joined by paths of four
edges, which are not controlled. So this is not a partition into cliques (for that, with about `m`
cliques, see `CliquePartition.lean`, P9gj). The deletion hypothesis is open, and no unconditional bound
for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds live_subset_of_mem_leavesT)
open scoped Classical Topology

/-- The sites of `U` outside `B` are covered by the disjoint cliques `Q i`, `i ∈ I`, of at least `D`
sites each: every such site is adjacent in `G` to all sites of some `Q i`, except to itself if it lies
in `Q i`. Sites covered by the same `Q i` need not be adjacent. -/
structure CoreCover (G : SimpleGraph ℕ) (U B I : Finset ℕ) (Q : ℕ → Finset ℕ) (D : ℝ) : Prop where
  subset : ∀ i ∈ I, Q i ⊆ U
  card : ∀ i ∈ I, D ≤ #(Q i)
  clique : ∀ i ∈ I, G.IsClique (Q i : Set ℕ)
  disjoint : (I : Set ℕ).PairwiseDisjoint Q
  cover : ∀ v ∈ U \ B, ∃ i ∈ I, ∀ q ∈ Q i, q ≠ v → G.Adj v q

/-- There are at most `#U / D` cliques in the cover. -/
theorem CoreCover.card_mul_le {G : SimpleGraph ℕ} {U B I : Finset ℕ} {Q : ℕ → Finset ℕ} {D : ℝ}
    (h : CoreCover G U B I Q D) : #I * D ≤ #U := by
  have h1 : #(I.biUnion Q) ≤ #U := card_le_card (biUnion_subset.2 h.subset)
  rw [card_biUnion h.disjoint] at h1
  calc (#I : ℝ) * D = ∑ _i ∈ I, D := by simp
    _ ≤ ∑ i ∈ I, (#(Q i) : ℝ) := sum_le_sum h.card
    _ ≤ #U := by exact_mod_cast h1

/-- **One site of each clique dominates.** If `D > 0`, there is a set of at most `#I` sites such that
every site of `U` outside `B` lies in it or has a neighbour in it. -/
theorem CoreCover.exists_dominating {G : SimpleGraph ℕ} {U B I : Finset ℕ} {Q : ℕ → Finset ℕ}
    {D : ℝ} (h : CoreCover G U B I Q D) (hD : 0 < D) :
    ∃ T ⊆ U, #T ≤ #I ∧ ∀ v ∈ U \ B, v ∈ T ∨ ∃ t ∈ T, G.Adj v t := by
  have hne : ∀ i ∈ I, (Q i).Nonempty := fun i hi =>
    card_pos.1 (by exact_mod_cast hD.trans_le (h.card i hi))
  choose! t ht using hne
  refine ⟨I.image t, image_subset_iff.2 fun i hi => h.subset i hi (ht i hi), card_image_le,
    fun v hv => ?_⟩
  obtain ⟨i, hi, hq⟩ := h.cover v hv
  rcases eq_or_ne (t i) v with he | he
  · exact .inl (he ▸ mem_image_of_mem t hi)
  · exact .inr ⟨t i, mem_image_of_mem t hi, hq _ (ht i hi) he⟩

/-- **Closed paths give few disjoint cliques that cover.** Take a maximal set of sites outside `B` with
pairwise disjoint neighbourhoods in `H`. -/
theorem PathClosed.exists_coreCover {G H : SimpleGraph ℕ} {U B : Finset ℕ} {D : ℝ}
    (h : PathClosed G H U B D) :
    ∃ I ⊆ U \ B, CoreCover G U B I (fun i => U.filter (H.Adj i)) D := by
  obtain ⟨I, hI, hmax⟩ := exists_max_image ((U \ B).powerset.filter fun I : Finset ℕ =>
    (I : Set ℕ).PairwiseDisjoint fun i => U.filter (H.Adj i)) Finset.card ⟨∅, by simp⟩
  obtain ⟨hIU, hdis⟩ := mem_filter.1 hI
  rw [mem_powerset] at hIU
  refine ⟨I, hIU, fun _ _ => filter_subset _ _, fun i hi => h.degree i (hIU hi),
    fun i hi => (h.clique i (hIU hi)).subset (Set.subset_insert _ _), hdis, fun v hv => ?_⟩
  by_cases hvI : v ∈ I
  · exact ⟨v, hvI, fun q hq _ => h.le (mem_filter.1 hq).2⟩
  -- by maximality `v` has a common neighbour `w` with some `i ∈ I`
  obtain ⟨i, hi, hw⟩ : ∃ i ∈ I, ¬ Disjoint (U.filter (H.Adj v)) (U.filter (H.Adj i)) := by
    by_contra! hd
    have h1 := hmax (insert v I) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hv hIU), ?_⟩)
    · rw [card_insert_of_notMem hvI] at h1
      omega
    · rw [coe_insert]
      exact hdis.insert fun i hi _ => hd i hi
  obtain ⟨w, hw1, hw2⟩ := not_disjoint_iff.1 hw
  obtain ⟨hwU, hvw⟩ := mem_filter.1 hw1
  refine ⟨i, hi, fun q hq hqv => ?_⟩
  obtain ⟨hqU, hiq⟩ := mem_filter.1 hq
  exact (h.path i (hIU hi) q hqU w hwU v (mem_sdiff.1 hv).1 hiq (mem_filter.1 hw2).2 hvw.symm
    hqv).symm

/-- **A few disjoint cliques cover almost all of a large final leaf.** For every `a, δ > 0` and all
large `K`, eventually in `M`: in every final leaf of every host of at most `a √K m` sites there are at
most `200 a m / (δ² √K)` disjoint cliques of at least `δ² K / 200` live sites each, such that all but at
most `δ √K m` live sites are adjacent to all (other) sites of one of them. -/
theorem exists_coreCover {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (#C : ℝ) ≤ a * Real.sqrt K * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∃ B ⊆ P.live, (#B : ℝ) ≤ δ * Real.sqrt K * m M ∧
          ∃ I ⊆ P.live, (#I : ℝ) ≤ 200 * a / (δ ^ 2 * Real.sqrt K) * m M ∧
            ∃ Q, CoreCover P.graph P.live B I Q (δ ^ 2 * K / 200) := by
  filter_upwards [exists_pathClosed ha hδ, eventually_gt_atTop 0] with K hK hK0
  filter_upwards [hK] with M hM C hC hcard P hP
  obtain ⟨H, B, hB, hBc, hH⟩ := hM C hC hcard P hP
  obtain ⟨I, hI, hQ⟩ := hH.exists_coreCover
  refine ⟨B, hB, hBc, I, hI.trans sdiff_subset, ?_, _, hQ⟩
  have h1 : (#P.live : ℝ) ≤ a * Real.sqrt K * m M :=
    le_trans (by exact_mod_cast card_le_card (live_subset_of_mem_leavesT hP)) hcard
  have h2 := hQ.card_mul_le.trans h1
  have hs : 0 < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hK0)
  have hsK : (K : ℝ) = Real.sqrt K * Real.sqrt K := (Real.mul_self_sqrt (Nat.cast_nonneg K)).symm
  generalize Real.sqrt K = s at *
  rw [hsK] at h2
  refine le_of_mul_le_mul_right (h2.trans_eq ?_) (by positivity : 0 < δ ^ 2 * (s * s) / 200)
  field_simp

/-- **Only leaves covered by few disjoint cliques matter.** As `limsup_le_of_deletion_band_host`, but the
deletion hypothesis is asked only of leaves with a cover as in `exists_coreCover`, by at most
`2000 m / (δ² √K)` disjoint cliques. The hypothesis for these leaves is open. -/
theorem limsup_le_of_deletion_cores
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ 10 * Real.sqrt K * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        (∃ B ⊆ P.live, (B.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          ∃ I ⊆ P.live, (I.card : ℝ) ≤ 2000 / (δ ^ 2 * Real.sqrt K) * m M ∧
            ∃ Q, CoreCover P.graph P.live B I Q (δ ^ 2 * K / 200)) →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          CliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ)))
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_band_host fun δ hδ => ((h δ hδ).and_eventually
    (exists_coreCover (by norm_num : (0 : ℝ) < 10) hδ)).mono fun K hK => ?_
  filter_upwards [hK.1, hK.2] with M h1 h2 C hC hcard P hP hs
  have h3 := h2 C hC hcard P hP
  norm_num only at h3
  exact h1 C hC hcard P hP hs h3

end ErdosSwarm.Erdos530Marginal
