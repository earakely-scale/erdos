import ErdosSwarm.Erdos530Gap.IntervalSharp
import ErdosSwarm.Erdos530Marginal.LargeCliques

/-!
# Erdős #530 P9gj: every final leaf splits into about √M cliques

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, §5. An edge is popular if at
least `θ` ordered pairs of adjacent live sites share its difference or its sum (`PopularClique.lean`).

**Lean-checked here**, with `m = √M`:
* `exists_cliquePartition`: the live sites split into cliques, one for each site of a set `I` without
  popular edges and one for each exceptional site of P9gg.
* `card_le_of_popular_indep`: if `θ_M / m^(7/8) → 0`, a set of live sites without popular edges has at
  most `(1 + ε) m` sites. For independent sets of the whole graph this was known (`AlphaUpper.lean`).
* `exists_cliquePartition_card_le`: if the host has `O(m)` sites, every final leaf splits into at most
  `(1 + ε) m` cliques, however many live sites it has.
* `CliquePartition.sum_le`: so weights with sum at most `1` on every clique have total at most
  `(1 + ε) m`.
* `limsup_le_of_deletion_partition`: in the deletion hypothesis of `limsup_le_of_deletion_band` one may
  assume such a partition.

**Proof.** Take a maximal set `I` of non-exceptional sites without popular edges. Every other
non-exceptional site has a popular neighbour in `I`, and by P9gg a site of `I` forms a clique with its
popular neighbours. By P9gi few additive four-sets of `I` contain an edge, and few contain none. So the
sharp interval bound for sets with few additive four-sets applies to `I`. The conditions on `θ` hold
for `θ = ⌈m^(13/16)⌉`.

Edges between different cliques of the partition are not controlled. The deletion hypothesis is open,
and no unconditional bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds live_subset_of_mem_leavesT final_quadruples)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples)
open scoped Classical Topology

/-- `U` splits into cliques of `G`, one for each site of `I`: the class of `i` is the set of the
`v ∈ U` with `f v = i`. -/
def CliquePartition (G : SimpleGraph ℕ) (U I : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ v ∈ U, f v ∈ I) ∧ ∀ i, G.IsClique ((U.filter fun v => f v = i : Finset ℕ) : Set ℕ)

/-- **A maximal set without popular edges gives a clique partition.** The sites in `popularBad` are
classes of their own, and every other site joins a popular neighbour in the maximal set. -/
theorem exists_cliquePartition (G : SimpleGraph ℕ) (U : Finset ℕ) (θ : ℕ) :
    ∃ I ⊆ U, (popularGraph G U θ).IsIndepSet (I : Set ℕ) ∧
      ∃ f, CliquePartition G U (I ∪ popularBad G U θ) f := by
  set B := popularBad G U θ with hB
  obtain ⟨I, hI, hmax⟩ := exists_max_image ((U \ B).powerset.filter fun I : Finset ℕ =>
    (popularGraph G U θ).IsIndepSet (I : Set ℕ)) card ⟨∅, by simp⟩
  obtain ⟨hIU, hind⟩ := mem_filter.1 hI
  rw [mem_powerset] at hIU
  have hex : ∀ v ∈ U, v ∉ I → v ∉ B → ∃ i ∈ I, (popularGraph G U θ).Adj i v := by
    intro v hv hvI hvB
    by_contra! h
    have h1 := hmax (insert v I) (mem_filter.2 ⟨mem_powerset.2
      (insert_subset (mem_sdiff.2 ⟨hv, hvB⟩) hIU), ?_⟩)
    · rw [card_insert_of_notMem hvI] at h1
      omega
    · rw [coe_insert]
      exact Set.pairwise_insert.2 ⟨hind, fun i hi _ => ⟨fun h2 => h i hi h2.symm, h i hi⟩⟩
  let f v := if h : ∃ i ∈ I, (popularGraph G U θ).Adj i v then
    if v ∈ I ∪ B then v else h.choose else v
  have hf : ∀ v ∈ U, f v = v ∧ v ∈ I ∪ B ∨ f v ∈ I ∧ (popularGraph G U θ).Adj (f v) v := by
    intro v hv
    by_cases h1 : v ∈ I ∪ B
    · exact .inl ⟨by simp only [f, h1, if_true, dite_eq_ite, ite_self], h1⟩
    · rw [mem_union, not_or] at h1
      have h := hex v hv h1.1 h1.2
      have h2 : f v = h.choose := by
        simp only [f, dif_pos h, mem_union, h1.1, h1.2, or_self, if_false]
      exact .inr (h2 ▸ h.choose_spec)
  refine ⟨I, hIU.trans sdiff_subset, hind, f, fun v hv => ?_, fun i => ?_⟩
  · rcases hf v hv with h | h
    · exact h.1.symm ▸ h.2
    · exact mem_union_left _ h.1
  · by_cases hi : i ∈ I
    · obtain ⟨hiU, hiB⟩ := mem_sdiff.1 (hIU hi)
      refine (isClique_insert_popularNbrs hiU hiB).subset fun v hv => ?_
      obtain ⟨hvU, rfl⟩ := mem_filter.1 (mem_coe.1 hv)
      rcases hf v hvU with h | h
      · exact .inl h.1.symm
      · exact .inr (mem_coe.2 (mem_filter.2 ⟨hvU, h.2⟩))
    · intro v hv w hw hvw
      obtain ⟨hvU, hv⟩ := mem_filter.1 (mem_coe.1 hv)
      obtain ⟨hwU, hw⟩ := mem_filter.1 (mem_coe.1 hw)
      rcases hf v hvU with h | h
      · rcases hf w hwU with h' | h'
        · exact absurd (h.1.symm.trans (hv.trans (hw.symm.trans h'.1))) hvw
        · exact absurd (hw ▸ h'.1) hi
      · exact absurd (hv ▸ h.1) hi

/-- **A set without popular edges has few additive four-sets.** -/
theorem card_additiveQuadruples_le_of_indep {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) {I : Finset ℕ} (hI : I ⊆ P.live) {θ : ℕ}
    (hind : (popularGraph P.graph P.live θ).IsIndepSet (I : Set ℕ)) :
    #(additiveQuadruples I) ≤ #I * (1304 * L ^ 3 + 2 * (L * θ)) := by
  have h1 : #(additiveQuadruples I) ≤ #(edgeFreeQuadruples (popularGraph P.graph P.live θ) I) := by
    refine card_le_card fun q hq => mem_filter.2 ⟨hq, hind.mono ?_⟩
    obtain ⟨a, b, c, d⟩ := q
    obtain ⟨ha, hb, hc, hd, -⟩ := mem_additiveQuadruples.1 hq
    simp [Set.insert_subset_iff, ha, hb, hc, hd]
  have h2 := card_edgeFree_popular_le hL hP hI θ
  have h3 : #(edgeFreeQuadruples P.graph I) ≤ 1024 * #I * L ^ 3 := by
    exact_mod_cast final_quadruples hL hP hI
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ 1024 * #I * L ^ 3 + 2 * (#I * L) * (θ + 140 * L ^ 2) := by gcongr
    _ = _ := by ring

/-- **Sets without popular edges have at most `(1 + ε) m` sites.** Let `θ_M / m^(7/8) → 0`. -/
theorem card_le_of_popular_indep {θ : ℕ → ℕ}
    (hθ : Tendsto (fun M : ℕ => (θ M : ℝ) / m M ^ (7 / 8 : ℝ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M,
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊), ∀ I ⊆ P.live,
        (popularGraph P.graph P.live (θ M)).IsIndepSet (I : Set ℕ) → (#I : ℝ) ≤ (1 + ε) * m M := by
  obtain ⟨η, hη, hη1, hη2, hη3⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ 4 ∧ 8 * η ≤ ε ^ 2 :=
    ⟨min ε (min 4 (ε ^ 2 / 8)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), by
        linarith [(min_le_right ε (min 4 (ε ^ 2 / 8))).trans (min_le_right _ _)]⟩
  filter_upwards [TerminalBudgetA.tendsto_mu.eventually_ge_atTop ((2 : ℝ) ^ 64),
    TerminalBudgetA.tendsto_mu.eventually_ge_atTop (200000 / η), eventually_ge_atTop 1,
    hθ.eventually (gt_mem_nhds (by positivity : 0 < η / 64))] with M hμ hμη hM hT C hC P hP I hI hind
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
  have hm1 : 0 < m M := by rw [← hμ8]; positivity
  set R : ℝ := 1304 * L ^ 3 + 2 * (L * θ M) with hR
  have hR0 : 0 ≤ R := by positivity
  have hRm : 3 + 8 * R ≤ η * m M := by
    have a : (L : ℝ) ^ 3 ≤ 8 * x ^ 3 := by
      have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ L) hL2 3
      linarith [mul_pow 2 x 3]
    have b : 200000 ≤ η * x ^ 5 := by
      rw [div_le_iff₀ hη] at hμη
      nlinarith [le_self_pow₀ hx1 (by norm_num : (5 : ℕ) ≠ 0)]
    have c : 200000 * x ^ 3 ≤ η * x ^ 5 * x ^ 3 := by gcongr
    have d : (θ M : ℝ) ≤ η / 64 * x ^ 7 := ((div_lt_iff₀ (by positivity)).1 hT).le
    have e : (L : ℝ) * θ M ≤ 2 * x * (η / 64 * x ^ 7) := by gcongr
    have f : 1 ≤ x ^ 3 := one_le_pow₀ hx1
    rw [← hμ8]
    linarith
  have key := card_div_sqrt_le_of_additiveQuadruples_le hM
    (hI.trans ((live_subset_of_mem_leavesT hP).trans hC)) hR0
    (by rw [hR]; exact_mod_cast card_additiveQuadruples_le_of_indep hL hP hI hind)
  dsimp only at key
  change (#I : ℝ) / m M ≤ 1 + (2 + Real.sqrt (1 + 8 * R) + 4 * R) / (2 * m M) +
    Real.sqrt ((2 + Real.sqrt (1 + 8 * R) + 4 * R) / m M +
      (2 + Real.sqrt (1 + 8 * R) + 4 * R) ^ 2 / (4 * m M ^ 2)) at key
  have hs : Real.sqrt (1 + 8 * R) ≤ 1 + 4 * R :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg R]⟩
  set S := 2 + Real.sqrt (1 + 8 * R) + 4 * R
  have hS0 : 0 ≤ S := by positivity
  have ht0 : 0 ≤ S / m M := by positivity
  have ht : S / m M ≤ η := (div_le_iff₀ hm1).2 (by linarith)
  have e1 : S / (2 * m M) = S / m M / 2 := by field_simp
  have e2 : S ^ 2 / (4 * m M ^ 2) = (S / m M) ^ 2 / 4 := by field_simp
  rw [e1, e2] at key
  have h4 : Real.sqrt (S / m M + (S / m M) ^ 2 / 4) ≤ ε / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  exact (div_le_iff₀ hm1).1 (by linarith)

open private tendsto_threshold from ErdosSwarm.Erdos530Marginal.LargeCliques in
/-- **Every final leaf splits into at most `(1 + ε) m` cliques.** For all `A` and `ε > 0`, eventually in
`M`, in every final leaf of every host of at most `A m` sites. -/
theorem exists_cliquePartition_card_le {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M, (#C : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∃ I ⊆ P.live, (#I : ℝ) ≤ (1 + ε) * m M ∧ ∃ f, CliquePartition P.graph P.live I f := by
  filter_upwards [card_le_of_popular_indep tendsto_threshold.2 (half_pos hε),
    eventually_card_popularBad_le tendsto_threshold.1 hA (half_pos hε)] with M h1 h2 C hC hcard P hP
  obtain ⟨I, hI, hind, f, hf⟩ := exists_cliquePartition P.graph P.live ⌈m M ^ (13 / 16 : ℝ)⌉₊
  refine ⟨I ∪ popularBad P.graph P.live ⌈m M ^ (13 / 16 : ℝ)⌉₊,
    union_subset hI (filter_subset _ _), ?_, f, hf⟩
  have h3 : (#(I ∪ popularBad P.graph P.live ⌈m M ^ (13 / 16 : ℝ)⌉₊) : ℝ) ≤ _ :=
    (Nat.cast_le.2 (card_union_le _ _)).trans_eq (Nat.cast_add _ _)
  linarith [h1 C hC P hP I hI hind, h2 C hcard P hP]

/-- **The clique rows bound the total weight.** Weights that add up to at most `1` on every clique of
live sites add up to at most `#I` on all live sites, if these split into `#I` cliques. -/
theorem CliquePartition.sum_le {G : SimpleGraph ℕ} {U I : Finset ℕ} {f : ℕ → ℕ}
    (hf : CliquePartition G U I f) {x : ℕ → ℝ}
    (hx : ∀ Q ⊆ U, G.IsClique (Q : Set ℕ) → ∑ v ∈ Q, x v ≤ 1) : ∑ v ∈ U, x v ≤ #I := by
  rw [← sum_fiberwise_of_maps_to hf.1]
  exact (sum_le_card_nsmul _ _ _ fun i _ => hx _ (filter_subset _ _) (hf.2 i)).trans_eq (by simp)

/-- **Only leaves that split into few cliques matter.** As `limsup_le_of_deletion_band`, but the deletion
hypothesis is asked only of leaves that split into at most `(1 + δ) m` cliques. The hypothesis for
these leaves is open. -/
theorem limsup_le_of_deletion_partition
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        (∃ I ⊆ P.live, (#I : ℝ) ≤ (1 + δ) * m M ∧ ∃ f, CliquePartition P.graph P.live I f) →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          CliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ)))
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_band fun δ hδ => (h δ hδ).mono fun K hK A hA => ?_
  filter_upwards [hK A hA, exists_cliquePartition_card_le hA hδ] with M hM hl C hC hcard P hP hs
  exact hM C hC hcard P hP hs (hl C hC hcard P hP)

end ErdosSwarm.Erdos530Marginal
