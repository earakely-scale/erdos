import ErdosSwarm.Erdos530Marginal.DegreeGrowth

/-!
# Erdős #530 P9gf: only neighbours outside a clique count

The occupancy condition of `OccupancyCore.lean` (P9fs) charges every neighbour of a vertex `v`, so a
vertex in one large clique fails it, although cliques are harmless. Here the neighbours in one
clique `Q` containing `v` are charged together, by the clique row of `Q`, at total cost at most `1`.

* `ApproxCliqueTight.of_cliqueOccupancy`: if every vertex satisfies `CliqueOccupancyRestorable δ a`,
  the graph is `(δ, a)`-clique-tight.
* `cliqueOccupancyExcess_subset`: let `a ≥ 1 + 1/s` and `GrowthOK r ((C + 1) s) K`. A vertex failing
  this condition for `(b (2 - b), a)`, `b = 1/K`, lies in `relPackingSites r C s K`: outside every
  clique containing it, it has more than `C K` neighbours, or more than `K / (8 s (r + 1))` pairwise
  disjoint cliques of `r + 1` neighbours.
* `lt_mul_card_sdiff_of_mem_relPackingSites`: such a vertex has more than `K / (8 s)` neighbours
  outside every clique containing it. So there is none in a disjoint union of cliques.
* `limsup_le_of_deletion_relPacking`, `limsup_le_of_few_relPacking`: for the conditional `1/√2`
  bound only final leaves with more than `η_K ε_K m` such sites matter.
  `limsup_le_of_few_relPacking_log` is the case of fixed `r` and `C`, with `s_K` of order
  `log K / log log K`.

**Proof.** In `div_mem_stab_of_occupancy_sum_le` the weights are arbitrary, so the neighbours in `Q`
cost at most the weight of `Q`, which is at most `1`. The other neighbours are treated as in
`CliquePacking.lean` (P9fx), with `1/s` in place of a constant as the allowance.

Whether every final leaf has at most `η_K ε_K m` such sites is open, and so is the deletion
hypothesis. No unconditional bound changes: the upper bound on the limsup stays `√(2/3)`.
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph Filter
open scoped Classical Topology
variable {V : Type*}

/-- The occupancy condition with the neighbours in one clique `Q` containing `v` charged together:
`min(1, #Q δ) + (α + β #T + #((N(v) \ T) \ Q)) δ ≤ a` for some set `T` of neighbours of `v` with
`LocalOccupancy G T α β`. -/
def CliqueOccupancyRestorable (δ a : ℚ) (G : SimpleGraph V) (Z : Finset V) (v : V) : Prop :=
  ∃ Q ⊆ Z, G.IsClique (Q : Set V) ∧ v ∈ Q ∧ ∃ α β : ℚ, 0 ≤ β ∧ ∃ T ⊆ Z.filter (G.Adj v),
    LocalOccupancy G T α β ∧
      min 1 (Q.card * δ) + (α + β * T.card + ((Z.filter (G.Adj v) \ T) \ Q).card) * δ ≤ a

lemma CliqueOccupancyRestorable.mono {δ a : ℚ} {G : SimpleGraph V} {Z W : Finset V} {v : V}
    (hδ : 0 ≤ δ) (hZW : Z ⊆ W) (hv : v ∈ Z) (h : CliqueOccupancyRestorable δ a G W v) :
    CliqueOccupancyRestorable δ a G Z v := by
  obtain ⟨Q, -, hQ, hvQ, α, β, hβ, T, hT, hocc, hd⟩ := h
  refine ⟨Q ∩ Z, inter_subset_right, hQ.subset (coe_subset.2 inter_subset_left),
    mem_inter.2 ⟨hvQ, hv⟩, α, β, hβ, T ∩ Z, fun u hu => ?_, hocc.mono inter_subset_left,
    le_trans ?_ hd⟩
  · obtain ⟨huT, huZ⟩ := mem_inter.1 hu
    exact mem_filter.2 ⟨huZ, (mem_filter.1 (hT huT)).2⟩
  · have h0 : ((Q ∩ Z).card : ℚ) ≤ Q.card := by exact_mod_cast card_le_card inter_subset_left
    have h1 : ((T ∩ Z).card : ℚ) ≤ T.card := by exact_mod_cast card_le_card inter_subset_left
    have h2 : (((Z.filter (G.Adj v) \ (T ∩ Z)) \ (Q ∩ Z)).card : ℚ) ≤
        ((W.filter (G.Adj v) \ T) \ Q).card := by
      have hsub : (Z.filter (G.Adj v) \ (T ∩ Z)) \ (Q ∩ Z) ⊆ (W.filter (G.Adj v) \ T) \ Q := by
        intro u hu
        obtain ⟨hu, huQ⟩ := mem_sdiff.1 hu
        obtain ⟨hu, huT⟩ := mem_sdiff.1 hu
        obtain ⟨huZ, huv⟩ := mem_filter.1 hu
        exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_filter.2 ⟨hZW huZ, huv⟩,
          fun h => huT (mem_inter.2 ⟨h, huZ⟩)⟩, fun h => huQ (mem_inter.2 ⟨h, huZ⟩)⟩
      exact_mod_cast card_le_card hsub
    have h3 := mul_le_mul_of_nonneg_left h1 hβ
    exact add_le_add (min_le_min le_rfl (mul_le_mul_of_nonneg_right h0 hδ))
      (mul_le_mul_of_nonneg_right (by linarith) hδ)

/-- **All vertices satisfy the condition.** Then `G[Y]` is `(δ, a)`-clique-tight. -/
theorem ApproxCliqueTight.of_cliqueOccupancy {G : SimpleGraph V} {δ a : ℚ} (ha : 0 < a)
    {Y : Finset V} (h : ∀ v ∈ Y, CliqueOccupancyRestorable δ a G Y v) :
    ApproxCliqueTight δ a (G.induce (Y : Set V)) := by
  intro x h0 h1 hcl
  choose Q hQY hQ hvQ α β hβ T hT hocc hd using h
  have hY : ∀ v : ↥(Y : Set V), v.1 ∈ Y := fun v => mem_coe.1 v.2
  have hcard : 0 ≤ δ → ∀ (B : Finset ↥(Y : Set V)) (C : Finset V), (∀ u ∈ B, u.1 ∈ C) →
      ∑ u ∈ B, x u ≤ C.card * δ := by
    intro hδ B C hBC
    have h2 : B.card ≤ C.card := by
      rw [← card_map (Function.Embedding.subtype _)]
      refine card_le_card fun z hz => ?_
      obtain ⟨u, hu, rfl⟩ := mem_map.1 hz
      exact hBC u hu
    have h3 : ∑ u ∈ B, x u ≤ B.card * δ := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun u _ => h1 u
    exact h3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hδ)
  refine div_mem_stab_of_occupancy_sum_le ha h0
    (fun v => univ.filter fun u => u.1 ∈ T v.1 (hY v)) (fun v => α v.1 (hY v))
    (fun v => β v.1 (hY v)) (fun v => hβ _ _) (fun v u hu => ?_) (fun v => ?_) fun v => ?_
  · exact (mem_filter.1 (hT _ _ (mem_filter.1 hu).2)).2
  · exact (hocc v.1 (hY v)).induce fun u hu => (mem_filter.1 hu).2
  · have hδ : 0 ≤ δ := (h0 v).trans (h1 v)
    have e1 := mul_le_mul_of_nonneg_left (h1 v) (hocc v.1 (hY v)).nonneg
    have e2 := mul_le_mul_of_nonneg_left (hcard hδ (univ.filter fun u => u.1 ∈ T v.1 (hY v))
      (T v.1 (hY v)) fun u hu => (mem_filter.1 hu).2) (hβ v.1 (hY v))
    -- the neighbours in `Q` cost at most the weight of `Q`
    have e3 : ∀ R : Finset ↥(Y : Set V), (∀ u ∈ R, G.Adj v.1 u.1 ∧ u.1 ∉ T v.1 (hY v)) →
        ∑ u ∈ R, x u ≤ min 1 ((Q v.1 (hY v)).card * δ) +
          ((Y.filter (G.Adj v.1) \ T v.1 (hY v)) \ Q v.1 (hY v)).card * δ := fun R hR => by
      rw [← sum_filter_add_sum_filter_not R fun u => u.1 ∈ Q v.1 (hY v)]
      refine add_le_add (le_min (hcl _ fun u hu w hw huw => ?_)
        (hcard hδ _ _ fun u hu => (mem_filter.1 hu).2)) (hcard hδ _ _ fun u hu => ?_)
      · exact hQ v.1 (hY v) (mem_filter.1 (mem_coe.1 hu)).2 (mem_filter.1 (mem_coe.1 hw)).2
          fun e => huw (Subtype.ext e)
      · obtain ⟨huR, huQ⟩ := mem_filter.1 hu
        exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_filter.2 ⟨hY u, (hR u huR).1⟩, (hR u huR).2⟩, huQ⟩
    refine (add_le_add (add_le_add e1 e2) (e3 _ ?_)).trans
      (le_trans (le_of_eq ?_) (hd v.1 (hY v)))
    · intro u hu
      obtain ⟨h2, h3⟩ := (@mem_sdiff _ (_) _ _ _).1 hu
      exact ⟨(mem_filter.1 h2).2, fun h => h3 (mem_filter.2 ⟨mem_univ _, h⟩)⟩
    · ring

/-- The vertices of `G[Z]` that fail the condition. -/
noncomputable def cliqueOccupancyExcess (δ a : ℚ) (G : SimpleGraph V) (Z : Finset V) : Finset V :=
  Z.filter fun v => ¬ CliqueOccupancyRestorable δ a G Z v

/-- Deleting them, and any other vertices, makes `G[Z]` clique-tight up to the factor `a`. -/
theorem approxCliqueTight_sdiff_of_cliqueOccupancyExcess_subset [hdec : DecidableEq V]
    {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 0 < a) {Z X : Finset V}
    (hX : cliqueOccupancyExcess δ a G Z ⊆ X) :
    ApproxCliqueTight δ a (G.induce ((Z \ X : Finset V) : Set V)) := by
  obtain rfl : hdec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact .of_cliqueOccupancy ha fun v hv => by
    obtain ⟨hvZ, hv'⟩ := mem_sdiff.1 hv
    exact CliqueOccupancyRestorable.mono hδ sdiff_subset hv
      (not_not.1 fun hc => hv' (hX (mem_filter.2 ⟨hvZ, hc⟩)))

/-- The vertices of `G[Z]` that have, outside every clique of `G[Z]` containing them, more than
`C K` neighbours or more than `K / (8 s (r + 1))` pairwise disjoint cliques of `r + 1`
neighbours. -/
noncomputable def relPackingSites (r C s K : ℕ) (G : SimpleGraph V) (Z : Finset V) : Finset V :=
  Z.filter fun v => ∀ Q ⊆ Z, G.IsClique (Q : Set V) → v ∈ Q →
    C * K < (Z.filter (G.Adj v) \ Q).card ∨
      ∃ P, IsCliquePacking G (Z.filter (G.Adj v) \ Q) (r + 1) P ∧ K < 8 * s * ((r + 1) * P.card)

lemma relPackingSites_subset {r C s K : ℕ} {G : SimpleGraph V} {Z : Finset V} :
    relPackingSites r C s K G Z ⊆ Z := filter_subset _ _

/-- **Such a vertex is far from being in one clique.** It has more than `K / (8 s)` neighbours
outside every clique containing it. -/
theorem lt_mul_card_sdiff_of_mem_relPackingSites {r C s K : ℕ} (hC : 0 < C) (hs : 0 < s)
    {G : SimpleGraph V} {Z Q : Finset V} {v : V} (hv : v ∈ relPackingSites r C s K G Z)
    (hQZ : Q ⊆ Z) (hQ : G.IsClique (Q : Set V)) (hvQ : v ∈ Q) :
    K < 8 * s * (Z.filter (G.Adj v) \ Q).card := by
  rcases (mem_filter.1 hv).2 Q hQZ hQ hvQ with h | ⟨P, hP, hK⟩
  · have h1 : K ≤ C * K := Nat.le_mul_of_pos_left K hC
    exact (h1.trans_lt h).trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  · refine hK.trans_le (Nat.mul_le_mul_left _ ?_)
    have h1 : (P.biUnion id).card = P.card * (r + 1) :=
      (card_biUnion hP.2).trans (sum_const_nat fun R hR => (hP.1 R hR).2.2)
    rw [mul_comm, ← h1]
    exact card_le_card (biUnion_subset.2 fun R hR => (hP.1 R hR).1)

/-- A vertex whose neighbours form a clique is not in `relPackingSites`. -/
theorem notMem_relPackingSites_of_isClique {r C s K : ℕ} (hC : 0 < C) (hs : 0 < s)
    {G : SimpleGraph V} {Z : Finset V} {v : V}
    (h : G.IsClique (Z.filter (G.Adj v) : Set V)) : v ∉ relPackingSites r C s K G Z := fun hv => by
  have h1 := lt_mul_card_sdiff_of_mem_relPackingSites hC hs hv
    (insert_subset (mem_filter.1 hv).1 (filter_subset (G.Adj v) Z))
    (by rw [coe_insert]; exact h.insert fun u hu _ => (mem_filter.1 (mem_coe.1 hu)).2)
    (mem_insert_self _ _)
  rw [sdiff_eq_empty_iff_subset.2 (subset_insert _ _), card_empty, mul_zero] at h1
  exact absurd h1 (Nat.not_lt_zero _)

/-- `GrowthOK` leaves room for a factor `s`. -/
lemma mul_pow_le_of_growthOK {r C s K : ℕ} (h : GrowthOK r ((C + 1) * s) K) :
    8 * s * (16 * ((r + 1) * (16 * (C * s) + 1))) ^ (2 * ((r + 1) * (16 * (C * s) + 1))) ≤ K := by
  refine le_trans ?_ h
  rcases s.eq_zero_or_pos with rfl | hs
  · simp
  obtain ⟨k, hk⟩ : ∃ k, k = (r + 1) * (16 * (C * s) + 1) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = (r + 1) * (16 * ((C + 1) * s) + 1) := ⟨_, rfl⟩
  have hkj : k + s ≤ j := by
    rw [hk, hj]
    nlinarith [Nat.zero_le (r * s)]
  rw [← hk, ← hj, mul_assoc]
  refine Nat.mul_le_mul_left 8 ?_
  calc s * (16 * k) ^ (2 * k) ≤ (16 * j) * (16 * j) ^ (2 * k) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    _ = (16 * j) ^ (2 * k + 1) := by rw [pow_succ, mul_comm]
    _ ≤ (16 * j) ^ (2 * j) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Failing sites have many neighbours or cliques outside every clique.** If
`GrowthOK r ((C + 1) s) K`, `s ≥ 1` and `a ≥ 1 + 1/s`, then each vertex failing the condition for
`(b (2 - b), a)`, `b = 1/K`, lies in `relPackingSites r C s K`. -/
theorem cliqueOccupancyExcess_subset (G : SimpleGraph V) (Z : Finset V) {r C s K : ℕ} {a : ℚ}
    (hs : 0 < s) (h : GrowthOK r ((C + 1) * s) K) (ha : 1 + 1 / (s : ℚ) ≤ a) :
    cliqueOccupancyExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) a G Z ⊆
      relPackingSites r C s K G Z := by
  intro v hv
  obtain ⟨hvZ, hv⟩ := mem_filter.1 hv
  refine mem_filter.2 ⟨hvZ, fun Q hQZ hQ hvQ => ?_⟩
  by_contra hcon
  obtain ⟨hdeg, hpack⟩ := not_or.1 hcon
  have hK : 0 < K := lt_of_lt_of_le (by positivity) h
  have hK' : (0 : ℚ) < K := by exact_mod_cast hK
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  set N := Z.filter (G.Adj v) \ Q with hN
  obtain ⟨P, hP, hrest⟩ := exists_disjoint_cliques G N (Nat.succ_pos r)
  have hPK : 8 * s * ((r + 1) * P.card) ≤ K := not_lt.1 fun h => hpack ⟨P, hP, h⟩
  have hocc := localOccupancy_of_clique_le (Nat.succ_pos (16 * (C * s))) fun R hR hRc =>
    Nat.lt_succ_iff.1 (hrest R hR hRc)
  refine hv ⟨Q, hQZ, hQ, hvQ, _, _, by positivity, N \ P.biUnion id,
    sdiff_subset.trans sdiff_subset, hocc, ?_⟩
  -- the constant, the sparse neighbours and the packed ones cost at most `K / (8 s)` each
  have h1 : (((16 * ((r + 1) * (16 * (C * s) + 1))) ^ (2 * ((r + 1) * (16 * (C * s) + 1))) : ℕ) : ℚ)
      ≤ K / (8 * s) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast mul_pow_le_of_growthOK h
  have h2 : 2 / ((16 * (C * s) + 1 : ℕ) : ℚ) * (N \ P.biUnion id).card ≤ K / (8 * s) := by
    have hd : ((N \ P.biUnion id).card : ℚ) ≤ C * K := by
      exact_mod_cast (card_le_card sdiff_subset).trans (not_lt.1 hdeg)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have := mul_le_mul_of_nonneg_right hd hs'.le
    nlinarith
  have h3 : ((((Z.filter (G.Adj v)) \ (N \ P.biUnion id)) \ Q).card : ℚ) ≤ K / (8 * s) := by
    have h4 : ((Z.filter (G.Adj v)) \ (N \ P.biUnion id)) \ Q ⊆ P.biUnion id := fun u hu => by
      obtain ⟨hu, huQ⟩ := mem_sdiff.1 hu
      obtain ⟨hu, huN⟩ := mem_sdiff.1 hu
      by_contra hc
      exact huN (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hu, huQ⟩, hc⟩)
    have h5 := (card_le_card h4).trans
      (card_biUnion_le_card_mul _ _ _ fun R hR => (hP.1 R hR).2.2.le)
    rw [le_div_iff₀ (by positivity), mul_comm]
    have h6 : 8 * s * (((Z.filter (G.Adj v)) \ (N \ P.biUnion id)) \ Q).card ≤ K :=
      (Nat.mul_le_mul_left (8 * s) h5).trans ((congrArg (8 * s * ·) (mul_comm _ _)).trans_le hPK)
    exact_mod_cast h6
  have hδ : (1 : ℚ) / K * (2 - 1 / K) ≤ 2 / K := by
    have : (0 : ℚ) < 1 / K := by positivity
    calc (1 : ℚ) / K * (2 - 1 / K) ≤ 1 / K * 2 := mul_le_mul_of_nonneg_left (by linarith) this.le
      _ = 2 / K := by ring
  have h7 : (K : ℚ) / (8 * s) * 3 * (2 / K) ≤ 1 / s := by
    have : (K : ℚ) / (8 * s) * 3 * (2 / K) = 3 / 4 * (1 / s) := by field_simp; norm_num
    rw [this]
    have : (0 : ℚ) < 1 / s := by positivity
    linarith
  refine le_trans (add_le_add (min_le_left _ _) ?_) ha
  exact (mul_le_mul_of_nonneg_left hδ (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans h7)

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only sites with many neighbours outside every clique matter.** Let `s_K ≥ 1` and
`GrowthOK (r K) ((C K + 1) s_K) K` hold for every large `K`, let `ε_K / √K → 0`, `η_K → 0`,
`a_K → 1` and `a_K ≥ 1 + 1/s_K`, with `ε_K` and `η_K` positive. Suppose that, for infinitely many
`K`, every final leaf has the following property. Let `0 ≤ w ≤ 1` be a weighting of the live sites
of total at least `ε_K m` that puts more than an `η_K`-fraction of it on the sites failing the local
Reed condition, and more than an `η_K`-fraction on `relPackingSites (r K) (C K) s_K K`. Then some
set `X` of live sites carries at most an `η_K`-fraction of the weight, and the graph without `X` is
`(b (2 - b), a_K)`-clique-tight, `b = 1/K`. Under these assumptions `limsup ℓ(N)/√N ≤ 1/√2`. The
hypothesis is open. -/
theorem limsup_le_of_deletion_relPacking {r C₀ s : ℕ → ℕ} (hs : ∀ᶠ K in atTop, 0 < s K)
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
        η K * ∑ v ∈ P.live, w v <
          ∑ v ∈ relPackingSites (r K) (C₀ K) (s K) K P.graph P.live, w v →
        ∃ X ⊆ P.live, ∑ v ∈ X, w v ≤ η K * ∑ v ∈ P.live, w v ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  have ha0 : ∀ K, 0 < a K := fun K =>
    lt_of_lt_of_le (by positivity : (0 : ℚ) < 1 + 1 / (s K : ℚ)) (ha K)
  refine limsup_le_of_deletion_occupancy hε ha0 hη hlim halim hηlim
    ((h.and_eventually (hs.and (hrC.and (eventually_gt_atTop 0)))).mono fun K hK A hA => ?_)
  obtain ⟨hK, hs0, hG, hK0⟩ := hK
  have hδ : (0 : ℚ) ≤ (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) := by
    have h1 : (1 : ℚ) / K ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hK0)]
      exact_mod_cast hK0
    exact mul_nonneg (by positivity) (by linarith)
  filter_upwards [hK A hA] with M hM C hC hcard P hP w hw0 hw1 hwB h1 _
  rcases lt_or_ge (η K * ∑ v ∈ P.live, w v)
    (∑ v ∈ relPackingSites (r K) (C₀ K) (s K) K P.graph P.live, w v) with h2 | h2
  · exact hM C hC hcard P hP w hw0 hw1 hwB h1 h2
  · have h3 := cliqueOccupancyExcess_subset (r := r K) (C := C₀ K) (s := s K) (K := K) (a := a K)
      P.graph P.live hs0 hG (ha K)
    have h5 := approxCliqueTight_sdiff_of_cliqueOccupancyExcess_subset hδ (ha0 K) h3
    exact ⟨_, relPackingSites_subset, h2, h5⟩

/-- **Few such sites suffice.** Let `s_K → ∞` and let `GrowthOK (r K) ((C K + 1) s_K) K` hold for
every large `K`. Let `ε_K / √K → 0` and `η_K → 0`, both positive. If, for infinitely many `K`, every
final leaf has at most `η_K ε_K m` sites in `relPackingSites (r K) (C K) s_K K`, then
`limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is open. -/
theorem limsup_le_of_few_relPacking {r C₀ s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hrC : ∀ᶠ K in atTop, GrowthOK (r K) ((C₀ K + 1) * s K) K) {ε : ℕ → ℝ} {η : ℕ → ℚ}
    (hε : ∀ K, 0 < ε K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ((relPackingSites (r K) (C₀ K) (s K) K P.graph P.live).card : ℝ) ≤ η K * (ε K * m M)) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  have halim : Tendsto (fun K => ((1 + 1 / (s K : ℚ) : ℚ) : ℝ)) atTop (𝓝 1) := by
    have h1 := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hs).const_add 1
    rw [add_zero] at h1
    refine h1.congr fun K => ?_
    simp
  refine limsup_le_of_deletion_relPacking (hs.eventually_gt_atTop 0) hrC hε (fun _ => le_rfl) hη
    hlim halim hηlim (h.mono fun K hK A hA => ?_)
  filter_upwards [hK A hA] with M hM C hC hcard P hP w hw0 hw1 hwB _ h2
  -- A site carries at most one unit of weight.
  have hη' : (0 : ℝ) ≤ η K := by exact_mod_cast (hη K).le
  have h3 : ∑ v ∈ relPackingSites (r K) (C₀ K) (s K) K P.graph P.live, w v ≤
      (relPackingSites (r K) (C₀ K) (s K) K P.graph P.live).card := by
    refine (sum_le_sum fun v _ => hw1 v).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, mul_one]
  exact absurd ((h2.trans_le h3).trans_le (hM C hC hcard P hP))
    (not_lt.2 (mul_le_mul_of_nonneg_left hwB hη'))

/-- `limsup_le_of_few_relPacking` for fixed `r` and `C`, with
`s_K = ⌊⌊log K / (128 (r + 1) log log K)⌋ / (C + 1)⌋`. The hypothesis is open. -/
theorem limsup_le_of_few_relPacking_log (r C₀ : ℕ) {ε : ℕ → ℝ} {η : ℕ → ℚ}
    (hε : ∀ K, 0 < ε K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ((relPackingSites r C₀
          (⌊Real.log K / (128 * (r + 1) * Real.log (Real.log K))⌋₊ / (C₀ + 1)) K
            P.graph P.live).card : ℝ) ≤ η K * (ε K * m M)) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  have h1 : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
    have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero, ?_⟩
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_pos (Real.log_pos hx) (by linarith)
    exact h2.inv_tendsto_nhdsGT_zero.congr fun x => by simp [inv_div]
  have h3 := (h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atTop_div_const
    (by positivity : (0 : ℝ) < 128 * (r + 1))
  have h4 : Tendsto (fun K : ℕ => ⌊Real.log K / (128 * (r + 1) * Real.log (Real.log K))⌋₊)
      atTop atTop := by
    refine tendsto_nat_floor_atTop.comp (h3.congr fun K => ?_)
    simp only [Function.comp_apply]
    rw [div_div, mul_comm]
  refine limsup_le_of_few_relPacking (r := fun _ => r) (C₀ := fun _ => C₀)
    ((Nat.tendsto_div_const_atTop C₀.succ_ne_zero).comp h4) ?_ hε hη hlim hηlim h
  filter_upwards [eventually_growthOK_degree r] with K hK
  -- `GrowthOK` is monotone in the degree factor
  have h5 := Nat.mul_div_le ⌊Real.log K / (128 * (r + 1) * Real.log (Real.log K))⌋₊ (C₀ + 1)
  refine le_trans ?_ hK
  have h6 := Nat.mul_le_mul_left (r + 1) (Nat.succ_le_succ (Nat.mul_le_mul_left 16 h5))
  exact Nat.mul_le_mul_left 8 ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 h6) _).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left 2 h6)))

end ErdosSwarm.Erdos530Marginal
