import ErdosSwarm.Erdos530Marginal.CliqueGrowth

/-!
# Erdős #530 P9fx: failing sites have many disjoint cliques among their neighbours

Suppose `GrowthOK r C K` and `a ≥ 3/4`. Consider a vertex with at most `C K` neighbours.
Remove a maximal family of disjoint cliques of size `r + 1` from its neighbourhood
(`exists_disjoint_cliques`). The remaining cliques have size at most `r`, so the occupancy
estimate of `CliqueGrowth.lean` costs at most `1/2` there. If the removed cliques cover at
most `K / 8` vertices, those vertices cost at most another `1/4`.

Thus every vertex failing the occupancy condition lies in `packingSites r C K G Z`. It has
more than `C K` neighbours or more than `K / (8 (r + 1))` disjoint cliques of size `r + 1`
among its neighbours (`occupancyExcess_subset_packingSites`). These sites belong to
`cliqueSites` (`packingSites_subset_cliqueSites`). Counting incidences with the vertices of
a set `S` of the second kind gives at least `K #S / (8 (r + 1) (r + 2))` cliques of size
`r + 2` in `G[Z]` (`mul_card_le_card_cliques`).

For `limsup_le_of_deletion_packing` and its logarithmic specialization, the deletion
hypothesis is needed only for weightings that put more than an `η_K`-fraction of their
weight on `packingSites` and more than an `η_K`-fraction on sites failing the local Reed
condition. The hypothesis for these remaining weightings is open. No unconditional bound
changes. The upper bound on the limsup remains `√(2/3)`
(`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph Filter
open scoped Classical Topology
variable {V : Type*}

/-- A family of pairwise disjoint cliques of `G`, each with `n` vertices, all in `N`. -/
def IsCliquePacking (G : SimpleGraph V) (N : Finset V) (n : ℕ) (P : Finset (Finset V)) : Prop :=
  (∀ Q ∈ P, Q ⊆ N ∧ G.IsClique (Q : Set V) ∧ Q.card = n) ∧
    (P : Set (Finset V)).PairwiseDisjoint id

/-- **A maximal packing.** `N` contains pairwise disjoint cliques of `n ≥ 1` vertices such that the
rest of `N` has no clique of `n` vertices. -/
theorem exists_disjoint_cliques (G : SimpleGraph V) (N : Finset V) {n : ℕ} (hn : 0 < n) :
    ∃ P, IsCliquePacking G N n P ∧
      ∀ Q ⊆ N \ P.biUnion id, G.IsClique (Q : Set V) → Q.card < n := by
  obtain ⟨P, hP, hmax⟩ := exists_max_image (N.powerset.powerset.filter (IsCliquePacking G N n)) card
    ⟨∅, mem_filter.2 ⟨by simp, by simp [IsCliquePacking]⟩⟩
  obtain ⟨-, hPc, hPd⟩ := mem_filter.1 hP
  refine ⟨P, ⟨hPc, hPd⟩, fun Q hQ hQc => ?_⟩
  by_contra hlt
  obtain ⟨R, hRQ, hR⟩ := exists_subset_card_eq (not_lt.1 hlt)
  have hRN : R ⊆ N \ P.biUnion id := hRQ.trans hQ
  have hdis : ∀ S ∈ P, Disjoint R S := fun S hS => disjoint_left.2 fun x hxR hxS =>
    (mem_sdiff.1 (hRN hxR)).2 (mem_biUnion.2 ⟨S, hS, hxS⟩)
  have hRP : R ∉ P := fun h => by
    have h0 : R = ∅ := disjoint_self.1 (hdis R h)
    rw [h0, card_empty] at hR
    omega
  have hnew : IsCliquePacking G N n (insert R P) := by
    refine ⟨fun S hS => ?_, ?_⟩
    · rcases mem_insert.1 hS with rfl | hS
      · exact ⟨hRN.trans sdiff_subset, hQc.subset (coe_subset.2 hRQ), hR⟩
      · exact hPc S hS
    · rw [coe_insert]
      exact hPd.insert fun S hS _ => hdis S hS
  have := hmax (insert R P) (mem_filter.2 ⟨mem_powerset.2 fun S hS =>
    mem_powerset.2 (hnew.1 S hS).1, hnew⟩)
  rw [card_insert_of_notMem hRP] at this
  omega

/-- `v` has more than `d` neighbours in `Z`, or more than `K / (8 (r + 1))` pairwise disjoint
cliques of `r + 1` neighbours in `Z`. -/
def ManyOrPacking (r d K : ℕ) (G : SimpleGraph V) (Z : Finset V) (v : V) : Prop :=
  d < (Z.filter (G.Adj v)).card ∨
    ∃ P, IsCliquePacking G (Z.filter (G.Adj v)) (r + 1) P ∧ K < 8 * ((r + 1) * P.card)

/-- The vertices of `G[Z]` with more than `C K` neighbours there, or with more than
`K / (8 (r + 1))` pairwise disjoint cliques of `r + 1` neighbours. -/
noncomputable def packingSites (r C K : ℕ) (G : SimpleGraph V) (Z : Finset V) : Finset V :=
  Z.filter fun v => ManyOrPacking r (C * K) K G Z v

/-- These sites are among those of `CliqueOccupancy.lean`. -/
lemma packingSites_subset_cliqueSites {r C K : ℕ} {G : SimpleGraph V} {Z : Finset V} :
    packingSites r C K G Z ⊆ cliqueSites r C K G Z := fun v hv => by
  obtain ⟨hvZ, hv⟩ := mem_filter.1 hv
  refine mem_filter.2 ⟨hvZ, hv.imp id ?_⟩
  rintro ⟨P, hP, hK⟩
  obtain ⟨Q, hQ⟩ : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hK
  obtain ⟨h1, h2, h3⟩ := hP.1 Q hQ
  exact ⟨Q, h1, h2, by omega⟩

/-- **Failing sites have many disjoint cliques.** If `GrowthOK r C K` and `a ≥ 3/4`, then each
vertex that fails the occupancy condition for `(b (2 - b), a)`, `b = 1/K`, has more than `C K`
neighbours or more than `K / (8 (r + 1))` pairwise disjoint cliques of `r + 1` neighbours. -/
theorem occupancyExcess_subset_packingSites [hdec : DecidableEq V] (G : SimpleGraph V)
    (Z : Finset V) {r C K : ℕ} {a : ℚ} (h : GrowthOK r C K) (ha : 3 / 4 ≤ a) :
    occupancyExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) a G Z ⊆ packingSites r C K G Z := by
  obtain rfl : hdec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  intro v hv
  obtain ⟨hvZ, hv⟩ := mem_filter.1 hv
  refine mem_filter.2 ⟨hvZ, ?_⟩
  by_contra hcon
  obtain ⟨hdeg, hpack⟩ := not_or.1 hcon
  have hK : 0 < K := lt_of_lt_of_le (by positivity) h
  obtain ⟨P, hP, hrest⟩ := exists_disjoint_cliques G (Z.filter (G.Adj v)) (Nat.succ_pos r)
  have hPK : 8 * ((r + 1) * P.card) ≤ K := not_lt.1 fun h => hpack ⟨P, hP, h⟩
  have hocc := localOccupancy_of_clique_le (Nat.succ_pos (16 * C)) fun Q hQ hQc =>
    Nat.lt_succ_iff.1 (hrest Q hQ hQc)
  refine hv ⟨_, _, by positivity, _, sdiff_subset, hocc, ?_⟩
  have hd : ((Z.filter (G.Adj v) \ P.biUnion id).card : ℚ) ≤ C * K := by
    exact_mod_cast (card_le_card sdiff_subset).trans (not_lt.1 hdeg)
  -- Charge the removed neighbours at full cost. Their union has size at most K / 8.
  have hE : ((Z.filter (G.Adj v) \ (Z.filter (G.Adj v) \ P.biUnion id)).card : ℚ) ≤ K / 8 := by
    have h1 : (Z.filter (G.Adj v) \ (Z.filter (G.Adj v) \ P.biUnion id)).card ≤ P.card * (r + 1) :=
      (card_le_card (by rw [sdiff_sdiff_right_self]; exact inter_subset_right)).trans
        (card_biUnion_le_card_mul _ _ _ fun Q hQ => (hP.1 Q hQ).2.2.le)
    have h2 : 8 * (Z.filter (G.Adj v) \ (Z.filter (G.Adj v) \ P.biUnion id)).card ≤ K := by
      refine (Nat.mul_le_mul_left 8 h1).trans ?_
      rwa [mul_comm P.card]
    have h3 : (8 : ℚ) * (Z.filter (G.Adj v) \ (Z.filter (G.Adj v) \ P.biUnion id)).card ≤ K := by
      exact_mod_cast h2
    linarith
  have hK' : (0 : ℚ) < K := by exact_mod_cast hK
  have hrow := occupancy_row_le (C := C) hK' (Nat.cast_nonneg _) (by exact_mod_cast h)
    (Nat.cast_nonneg _) hd
  have h4 : (1 : ℚ) / K * (2 - 1 / K) ≤ 1 / K * 2 :=
    mul_le_mul_of_nonneg_left (by linarith [(by positivity : (0 : ℚ) < 1 / K)]) (by positivity)
  have h5 := mul_le_mul hE h4 (mul_nonneg (by positivity) (by
    rw [sub_nonneg, div_le_iff₀ hK']
    have : (1 : ℚ) ≤ K := by exact_mod_cast hK
    linarith)) (by positivity)
  have h6 : (K : ℚ) / 8 * (1 / K * 2) = 1 / 4 := by field_simp; norm_num
  rw [h6] at h5
  rw [add_mul]
  linarith

/-- **Counting cliques.** If each vertex of `S ⊆ Z` has more than `K / (8 (r + 1))` disjoint
cliques of `r + 1` neighbours in `Z`, then `G[Z]` has at least `K #S / (8 (r + 1) (r + 2))`
cliques of `r + 2` vertices. -/
theorem mul_card_le_card_cliques {G : SimpleGraph V} {S Z : Finset V} {r K : ℕ} (hSZ : S ⊆ Z)
    (hS : ∀ v ∈ S, ∃ P, IsCliquePacking G (Z.filter (G.Adj v)) (r + 1) P ∧
      K < 8 * ((r + 1) * P.card)) :
    K * S.card ≤ 8 * (r + 1) * (r + 2) *
      ((Z.powersetCard (r + 2)).filter fun Q : Finset V => G.IsClique (Q : Set V)).card := by
  let T : Finset (Finset V) :=
    (Z.powersetCard (r + 2)).filter fun Q => G.IsClique (Q : Set V)
  -- Adjoining v sends each packed neighbour clique to a distinct clique containing v.
  have hv : ∀ v ∈ S, K ≤ 8 * (r + 1) * (T.filter fun Q => v ∈ Q).card := fun v hvS => by
    obtain ⟨P, hP, hK⟩ := hS v hvS
    have hnot : ∀ Q ∈ P, v ∉ Q := fun Q hQ h =>
      G.irrefl (mem_filter.1 ((hP.1 Q hQ).1 h)).2
    have hle : P.card ≤ (T.filter fun Q => v ∈ Q).card := by
      refine card_le_card_of_injOn (fun Q : Finset V => insert v Q) (fun Q hQ => ?_)
        fun Q hQ R hR h => ?_
      · obtain ⟨h1, h2, h3⟩ := hP.1 Q hQ
        refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2
          ⟨insert_subset (hSZ hvS) (h1.trans (filter_subset _ _)), ?_⟩, ?_⟩, mem_insert_self _ _⟩)
        · rw [card_insert_of_notMem (hnot Q hQ), h3]
        · rw [coe_insert]
          exact h2.insert fun u hu _ => (mem_filter.1 (h1 hu)).2
      · rw [← erase_insert (hnot Q hQ), ← erase_insert (hnot R hR)]
        exact congrArg (fun U => U.erase v) h
    calc K ≤ 8 * ((r + 1) * P.card) := hK.le
      _ = 8 * (r + 1) * P.card := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hle
  -- Each resulting clique contributes at most once per vertex, hence at most r + 2 times.
  have hcount : ∑ v ∈ S, (T.filter fun Q => v ∈ Q).card ≤ T.card * (r + 2) := by
    calc ∑ v ∈ S, (T.filter fun Q => v ∈ Q).card
        = ∑ Q ∈ T, (S.filter fun v => v ∈ Q).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v Q => v ∈ Q)
      _ ≤ T.card * (r + 2) := sum_le_card_nsmul _ _ _ fun Q hQ => by
          have h1 : S.filter (fun v => v ∈ Q) ⊆ Q := fun v hv => (mem_filter.1 hv).2
          exact (card_le_card h1).trans (mem_powersetCard.1 (mem_filter.1 hQ).1).2.le
  calc K * S.card = ∑ _v ∈ S, K := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ S, 8 * (r + 1) * (T.filter fun Q => v ∈ Q).card := sum_le_sum hv
    _ = 8 * (r + 1) * ∑ v ∈ S, (T.filter fun Q => v ∈ Q).card := by rw [mul_sum]
    _ ≤ 8 * (r + 1) * (T.card * (r + 2)) := Nat.mul_le_mul_left _ hcount
    _ = _ := by ring

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only sites with many disjoint cliques matter.** Let `GrowthOK (r K) (C K) K` hold for every
large `K`, let `ε_K / √K → 0`, `a_K → 1` and `η_K → 0`, with `ε_K` and `η_K` positive. Suppose that,
for infinitely many `K`, every final leaf has the following property. Let `0 ≤ w ≤ 1` be a weighting
of the live sites of total at least `ε_K m` that puts more than an `η_K`-fraction of it on the sites
failing the local Reed condition, and more than an `η_K`-fraction on the sites with more than
`C_K K` neighbours or more than `K / (8 (r_K + 1))` pairwise disjoint cliques of `r_K + 1`
neighbours. Then some set `X` of live sites carries at most an `η_K`-fraction of the weight, and the
graph without `X` is `(b (2 - b), a_K)`-clique-tight, `b = 1/K`. Under these assumptions
`limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is open. -/
theorem limsup_le_of_deletion_packing {r C₀ : ℕ → ℕ}
    (hrC : ∀ᶠ K in atTop, GrowthOK (r K) (C₀ K) K) {ε : ℕ → ℝ} {a η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
    (ha : ∀ K, 0 < a K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) → ε K * m M ≤ ∑ v ∈ P.live, w v →
        η K * ∑ v ∈ P.live, w v <
          ∑ v ∈ localExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph P.live, w v →
        η K * ∑ v ∈ P.live, w v < ∑ v ∈ packingSites (r K) (C₀ K) K P.graph P.live, w v →
        ∃ X ⊆ P.live, ∑ v ∈ X, w v ≤ η K * ∑ v ∈ P.live, w v ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_occupancy hε ha hη hlim halim hηlim
    ((h.and_eventually (hrC.and (halim.eventually
      (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))))).mono fun K hK A hA => ?_)
  obtain ⟨hK, hG, haK⟩ := hK
  have haK' : (3 / 4 : ℚ) < a K := by
    have : (((3 / 4 : ℚ)) : ℝ) < a K := by push_cast; exact haK
    exact_mod_cast this
  filter_upwards [hK A hA] with M hM C hC hcard P hP w hw0 hw1 hwB h1 h2
  exact hM C hC hcard P hP w hw0 hw1 hwB h1
    (h2.trans_le (sum_le_sum_of_subset_of_nonneg
      (occupancyExcess_subset_packingSites P.graph P.live hG haK'.le) fun v _ _ => hw0 v))

/-- **Disjoint cliques of size about `log K / log log K`.** `limsup_le_of_deletion_packing` for a
fixed `C` and `r_K = ⌊log K / ((64 C + 4) log log K)⌋`. The hypothesis is open. -/
theorem limsup_le_of_deletion_packing_log (C₀ : ℕ) {ε : ℕ → ℝ} {a η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
    (ha : ∀ K, 0 < a K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) → ε K * m M ≤ ∑ v ∈ P.live, w v →
        η K * ∑ v ∈ P.live, w v <
          ∑ v ∈ localExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph P.live, w v →
        η K * ∑ v ∈ P.live, w v <
          ∑ v ∈ packingSites ⌊Real.log K / ((64 * C₀ + 4) * Real.log (Real.log K))⌋₊ C₀ K
            P.graph P.live, w v →
        ∃ X ⊆ P.live, ∑ v ∈ X, w v ≤ η K * ∑ v ∈ P.live, w v ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 :=
  limsup_le_of_deletion_packing (C₀ := fun _ => C₀) (eventually_growthOK_log C₀)
    hε ha hη hlim halim hηlim h

end ErdosSwarm.Erdos530Marginal
