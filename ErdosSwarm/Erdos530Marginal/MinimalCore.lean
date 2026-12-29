import ErdosSwarm.Erdos530CliqueSum
import ErdosSwarm.Erdos530Marginal.CliqueCore

/-!
# Erdős #530 P9fh: only disjoint minimal obstructions matter

A set `M` is a *minimal obstruction* if `G[M]` is not `(δ, a)`-clique-tight, but `G[Z]` is for every
proper subset `Z` of `M`. Deleting a maximal disjoint family of them from `U` leaves a clique-tight
graph. So the deletion hypothesis is needed only for leaves in which disjoint minimal obstructions
cover more vertices than may be deleted.

* `ApproxCliqueTight.of_clique_cover`: gluing two graphs along a clique keeps clique-tightness, with
  the same `δ` and `a`.
* `MinObstruction.eq_or_eq_of_clique_cover`: a minimal obstruction has no separating clique. With
  the empty clique this says that it is connected.
* `MinObstruction.cliqueDense`: every vertex of a minimal obstruction `M` has many neighbours in `M`
  outside each clique of `M` that contains it.
* `exists_disjoint_minObstructions`: `U` contains disjoint minimal obstructions whose removal leaves
  a clique-tight graph.
* `limsup_le_of_deletion_minObstruction`: the conditional `1/√2` bound needs deletions only where
  such a family has more than `ε_K m` vertices in total.

The deletion hypothesis for the remaining leaves is open. The unconditional upper bound on the
limsup stays `√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [DecidableEq V]

/-- `G[M]` is not `(δ, a)`-clique-tight, but `G[Z]` is for every proper subset `Z` of `M`. -/
def MinObstruction (δ a : ℚ) (G : SimpleGraph V) (M : Finset V) : Prop :=
  ¬ ApproxCliqueTight δ a (G.induce (M : Set V)) ∧
    ∀ Z ⊂ M, ApproxCliqueTight δ a (G.induce (Z : Set V))

/-- **Gluing along a clique.** Let `Y = A ∪ B`, where `A ∩ B` is a clique and no edge joins `A \ B`
to `B \ A`. If `G[A]` and `G[B]` are `(δ, a)`-clique-tight, then so is `G[Y]`. -/
theorem ApproxCliqueTight.of_clique_cover {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ)
    {A B : Finset V} (hK : G.IsClique ((A ∩ B : Finset V) : Set V))
    (hsep : ∀ u ∈ A \ B, ∀ w ∈ B \ A, ¬ G.Adj u w)
    (hA : ApproxCliqueTight δ a (G.induce (A : Set V)))
    (hB : ApproxCliqueTight δ a (G.induce (B : Set V))) :
    ApproxCliqueTight δ a (G.induce ((A ∪ B : Finset V) : Set V)) := by
  intro x h0 h1 h2
  let T : Finset V → Set ((A ∪ B : Finset V) : Set V) := fun S => {v | v.1 ∈ S}
  have side : ∀ S : Finset V, ApproxCliqueTight δ a (G.induce (S : Set V)) →
      (fun v : T S => x v / a) ∈ stab ((G.induce ((A ∪ B : Finset V) : Set V)).induce (T S)) := by
    intro S hS
    let f : (G.induce ((A ∪ B : Finset V) : Set V)).induce (T S) ↪g G.induce (S : Set V) :=
      { toFun := fun v => ⟨v.1.1, v.2⟩
        inj' := fun u w e => Subtype.ext (Subtype.ext (Subtype.mk.inj e))
        map_rel_iff' := Iff.rfl }
    refine hS.of_embedding f hδ (fun v => x v) (fun v => h0 v) (fun v => h1 v) fun K hK => ?_
    have := h2 (K.map (Function.Embedding.subtype _)) (by
      intro p hp q hq hpq
      obtain ⟨p, hp', rfl⟩ := mem_map.1 (mem_coe.1 hp)
      obtain ⟨q, hq', rfl⟩ := mem_map.1 (mem_coe.1 hq)
      exact hK hp' hq' fun e => hpq (by rw [e]))
    rwa [sum_map] at this
  refine mem_stab_of_clique_cover (A := T A) (B := T B) ?_ ?_ ?_ (side A hA) (side B hB)
  · exact Set.eq_univ_of_forall fun v => mem_union.1 (mem_coe.1 v.2)
  · exact fun u hu w hw huw => hK (mem_coe.2 (mem_inter.2 hu)) (mem_coe.2 (mem_inter.2 hw))
      (Subtype.val_injective.ne huw)
  · exact fun u hu w hw => hsep u (mem_sdiff.2 hu) w (mem_sdiff.2 hw)

/-- **No separating clique.** If a minimal obstruction `M` is covered by `A` and `B`, where `A ∩ B`
is a clique and no edge joins `A \ B` to `B \ A`, then `A` or `B` is all of `M`. -/
theorem MinObstruction.eq_or_eq_of_clique_cover {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ)
    {M A B : Finset V} (h : MinObstruction δ a G M) (hAB : A ∪ B = M)
    (hK : G.IsClique ((A ∩ B : Finset V) : Set V))
    (hsep : ∀ u ∈ A \ B, ∀ w ∈ B \ A, ¬ G.Adj u w) : A = M ∨ B = M := by
  by_contra hc
  push Not at hc
  have hA : A ⊂ M := (hAB ▸ subset_union_left : A ⊆ M).ssubset_of_ne hc.1
  have hB : B ⊂ M := (hAB ▸ subset_union_right : B ⊆ M).ssubset_of_ne hc.2
  have := ApproxCliqueTight.of_clique_cover hδ hK hsep (h.2 A hA) (h.2 B hB)
  rw [hAB] at this
  exact h.1 this

/-- No vertex of a minimal obstruction can be restored: each one has many neighbours outside every
clique containing it. -/
theorem MinObstruction.cliqueDense {G : SimpleGraph V} {δ a : ℚ} (ha : 0 < a) {M : Finset V}
    (h : MinObstruction δ a G M) : CliqueDense δ a G M := fun _ hv ⟨_, hQM, hQ, hvQ, hd⟩ =>
  h.1 (.of_erase_of_clique ha hv hQM hQ hvQ hd (h.2 _ (erase_ssubset hv)))

omit [DecidableEq V] in
/-- A graph that is not clique-tight contains a minimal obstruction. -/
theorem exists_minObstruction {G : SimpleGraph V} {δ a : ℚ} (Y : Finset V)
    (h : ¬ ApproxCliqueTight δ a (G.induce (Y : Set V))) : ∃ M ⊆ Y, MinObstruction δ a G M := by
  induction Y using Finset.strongInduction with
  | H Y ih =>
    by_cases hY : ∀ Z ⊂ Y, ApproxCliqueTight δ a (G.induce (Z : Set V))
    · exact ⟨Y, subset_rfl, h, hY⟩
    · push Not at hY
      obtain ⟨Z, hZ, hn⟩ := hY
      obtain ⟨M, hM, hMin⟩ := ih Z hZ hn
      exact ⟨M, hM.trans hZ.1, hMin⟩

/-- **A maximal disjoint family.** `U` contains pairwise disjoint minimal obstructions such that
`G[U]` without their union is `(δ, a)`-clique-tight. -/
theorem exists_disjoint_minObstructions (G : SimpleGraph V) (δ a : ℚ) (U : Finset V) :
    ∃ F : Finset (Finset V), (∀ M ∈ F, M ⊆ U ∧ MinObstruction δ a G M) ∧
      (F : Set (Finset V)).PairwiseDisjoint id ∧
      ApproxCliqueTight δ a (G.induce ((U \ F.biUnion id : Finset V) : Set V)) := by
  obtain ⟨F, hF, hmax⟩ := exists_max_image
    ((U.powerset.filter (MinObstruction δ a G)).powerset.filter fun F : Finset (Finset V) =>
      (F : Set (Finset V)).PairwiseDisjoint id) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp⟩⟩
  obtain ⟨hFU, hFd⟩ := mem_filter.1 hF
  rw [mem_powerset] at hFU
  refine ⟨F, fun M hM => ?_, hFd, ?_⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 (hFU hM)
    exact ⟨mem_powerset.1 h1, h2⟩
  by_contra hn
  obtain ⟨M, hM, hMin⟩ := exists_minObstruction _ hn
  have hdis : ∀ N ∈ F, Disjoint M N := fun N hN => disjoint_left.2 fun v hv hvN =>
    (mem_sdiff.1 (hM hv)).2 (mem_biUnion.2 ⟨N, hN, hvN⟩)
  have hne : M ≠ ∅ := by
    rintro rfl
    refine hMin.1 fun x _ _ _ => subset_convexHull ℚ _ ⟨∅, by simp, funext fun v => ?_⟩
    exact absurd v.2 (by simp)
  have hnot : M ∉ F := fun h => hne (disjoint_self.1 (hdis M h))
  have hle := hmax (insert M F) (mem_filter.2 ⟨mem_powerset.2 (insert_subset
    (mem_filter.2 ⟨mem_powerset.2 (hM.trans sdiff_subset), hMin⟩) hFU), by
      rw [coe_insert]
      exact hFd.insert fun N hN _ => hdis N hN⟩)
  rw [card_insert_of_notMem hnot] at hle
  omega

/-- **Deletions are needed only for many disjoint obstructions.** Suppose that `U` becomes
`(δ, a)`-clique-tight after deleting at most `B` vertices whenever it contains disjoint minimal
obstructions with more than `B` vertices in total. Then it does so in any case. -/
theorem exists_deletion_of_minObstructions {G : SimpleGraph V} {δ a : ℚ} {B : ℝ} (U : Finset V)
    (h : ∀ F : Finset (Finset V), (∀ M ∈ F, M ⊆ U ∧ MinObstruction δ a G M) →
      (F : Set (Finset V)).PairwiseDisjoint id → B < ∑ M ∈ F, (M.card : ℝ) →
      ∃ X ⊆ U, (X.card : ℝ) ≤ B ∧ ApproxCliqueTight δ a (G.induce ((U \ X : Finset V) : Set V))) :
    ∃ X ⊆ U, (X.card : ℝ) ≤ B ∧ ApproxCliqueTight δ a (G.induce ((U \ X : Finset V) : Set V)) := by
  obtain ⟨F, hF, hFd, ht⟩ := exists_disjoint_minObstructions G δ a U
  rcases lt_or_ge B (∑ M ∈ F, (M.card : ℝ)) with hB | hB
  · exact h F hF hFd hB
  · refine ⟨F.biUnion id, biUnion_subset.2 fun M hM => (hF M hM).1, le_trans (le_of_eq ?_) hB, ht⟩
    rw [card_biUnion hFd]
    push_cast
    rfl

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only leaves with many disjoint minimal obstructions matter.** Let `ε_K / √K → 0` and
`a_K → 1`. Suppose that, for infinitely many `K`, every final leaf containing pairwise disjoint
minimal obstructions to `(b (2 - b), a_K)`-clique-tightness, `b = 1/K`, with more than `ε_K m` live
sites in total becomes `(b (2 - b), a_K)`-clique-tight after deleting at most `ε_K m` live sites.
Then `limsup ℓ(N)/√N ≤ 1/√2`. Each obstruction is clique-dense (`MinObstruction.cliqueDense`) and
has no separating clique (`MinObstruction.eq_or_eq_of_clique_cover`). The hypothesis is open. -/
theorem limsup_le_of_deletion_minObstruction {ε : ℕ → ℝ} {a : ℕ → ℚ} (hε : ∀ K, 0 ≤ ε K)
    (ha : ∀ K, 0 < a K) (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ F : Finset (Finset ℕ), (∀ Z ∈ F, Z ⊆ P.live ∧
          MinObstruction ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph Z) →
        (F : Set (Finset ℕ)).PairwiseDisjoint id → ε K * m M < ∑ Z ∈ F, (Z.card : ℝ) →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ ε K * m M ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_approx hε ha hlim halim (h.mono fun K hK A hA => ?_)
  filter_upwards [hK A hA] with M hM C hC hcard P hP
  exact exists_deletion_of_minObstructions P.live fun F hF hFd hB => hM C hC hcard P hP F hF hFd hB

end ErdosSwarm.Erdos530Marginal
