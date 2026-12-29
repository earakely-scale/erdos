import ErdosSwarm.Erdos530Marginal.ApproxCliqueTight
import ErdosSwarm.Erdos530Marginal.DenseCore

/-!
# Erdős #530 P9ff — Restoring vertices with few neighbours outside a clique

`DenseCore.lean` restores a vertex of small degree. A vertex of large degree can be restored as
well if few of its neighbours lie outside one clique `Q` that contains it. The clique row bounds
the weight of `Q` by `1`, and each other neighbour has weight at most `δ`.

* `ApproxCliqueTight.of_erase_of_clique` restores `v` if
  `min 1 (#Q δ) + #(N(v) \ Q) δ ≤ a` for some clique `Q ∋ v`. The case `Q = {v}` gives
  `ApproxCliqueTight.of_erase` when `δ ≤ 1`.
* `CliqueRestorable δ a G Z v` is this condition in `G[Z]`, and `CliqueDense δ a G Z` says that it
  holds for no vertex of `Z`.
* For `δ > 0`, `approxCliqueTight_of_near_cliques` gives `(δ, a)`-clique-tightness if every vertex
  has at most `(a - 1) / δ` neighbours outside some clique containing it.
* `exists_deletion_of_cliqueDense` and `limsup_le_of_deletion_cliqueDense` restrict the deletion
  hypothesis to clique-dense sets, both for a finite graph and in the conditional `1/√2` bound.

The deletion hypothesis for clique-dense sets remains open. The unconditional upper bound on the
limsup stays `√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [DecidableEq V]

/-- `v` lies in a clique `Q` of `G[Z]` such that the bound `min 1 (#Q δ)` for the weight of `Q` and
the bound `δ` for each neighbour of `v` in `Z \ Q` add up to at most `a`. -/
def CliqueRestorable (δ a : ℚ) (G : SimpleGraph V) (Z : Finset V) (v : V) : Prop :=
  ∃ Q ⊆ Z, G.IsClique (Q : Set V) ∧ v ∈ Q ∧
    min 1 (Q.card * δ) + ((Z.filter (G.Adj v)) \ Q).card * δ ≤ a

/-- No vertex of `Z` is restorable in `G[Z]`. For every clique `Q ∋ v` in `Z`, the vertex `v` has so
many neighbours in `Z \ Q` that the two bounds add up to more than `a`. -/
def CliqueDense (δ a : ℚ) (G : SimpleGraph V) (Z : Finset V) : Prop :=
  ∀ v ∈ Z, ¬ CliqueRestorable δ a G Z v

/-- A restorable vertex stays restorable in every smaller set that contains it. -/
lemma CliqueRestorable.mono {δ a : ℚ} {G : SimpleGraph V} {Z W : Finset V} {v : V} (hδ : 0 ≤ δ)
    (hZW : Z ⊆ W) (hv : v ∈ Z) (h : CliqueRestorable δ a G W v) : CliqueRestorable δ a G Z v := by
  obtain ⟨Q, -, hQ, hvQ, hd⟩ := h
  refine ⟨Q ∩ Z, inter_subset_right, hQ.subset (coe_subset.2 inter_subset_left),
    mem_inter.2 ⟨hvQ, hv⟩, le_trans ?_ hd⟩
  have h1 : ((Q ∩ Z).card : ℚ) ≤ Q.card := by exact_mod_cast card_le_card inter_subset_left
  have h2 : (((Z.filter (G.Adj v)) \ (Q ∩ Z)).card : ℚ) ≤ ((W.filter (G.Adj v)) \ Q).card := by
    refine Nat.cast_le.2 (card_le_card fun u hu => ?_)
    obtain ⟨hu, huQ⟩ := mem_sdiff.1 hu
    obtain ⟨huZ, hadj⟩ := mem_filter.1 hu
    exact mem_sdiff.2 ⟨mem_filter.2 ⟨hZW huZ, hadj⟩, fun h => huQ (mem_inter.2 ⟨h, huZ⟩)⟩
  exact add_le_add (min_le_min_left 1 (mul_le_mul_of_nonneg_right h1 hδ))
    (mul_le_mul_of_nonneg_right h2 hδ)

/-- The clique row of `Q ∋ v` and the box bound the total weight of `v` and its neighbours by
`min 1 (#Q δ) + #(N(v) \ Q) δ`. -/
lemma sum_neighbor_le_of_clique {G : SimpleGraph V} {δ : ℚ} {Y Q : Finset V} {v : V} (hv : v ∈ Y)
    (hQY : Q ⊆ Y) (hQ : G.IsClique (Q : Set V)) (hvQ : v ∈ Q) {x : ↥(Y : Set V) → ℚ}
    (h0 : ∀ u, 0 ≤ x u) (h1 : ∀ u, x u ≤ δ)
    (h2 : ∀ K : Finset (Y : Set V), (G.induce (Y : Set V)).IsClique (K : Set (Y : Set V)) →
      ∑ u ∈ K, x u ≤ 1) :
    x ⟨v, hv⟩ + ∑ u ∈ (G.induce (Y : Set V)).neighborFinset ⟨v, hv⟩, x u ≤
      min 1 (Q.card * δ) + ((Y.filter (G.Adj v)) \ Q).card * δ := by
  -- Extend `x` by zero, so that all sums run over subsets of `V`.
  let y : V → ℚ := fun u => if hu : u ∈ Y then x ⟨u, hu⟩ else 0
  have hy : ∀ u : (Y : Set V), y u = x u := fun u => dif_pos (mem_coe.1 u.2)
  have hy0 : ∀ u, 0 ≤ y u := fun u => by
    by_cases hu : u ∈ Y
    · simpa only [y, dif_pos hu] using h0 ⟨u, hu⟩
    · simp only [y, dif_neg hu, le_refl]
  have hyδ : ∀ u ∈ Y, y u ≤ δ := fun u hu => by simpa only [y, dif_pos hu] using h1 ⟨u, hu⟩
  have hsum : ∀ S ⊆ Y, ∑ u ∈ S, y u ≤ S.card * δ := fun S hS => by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul S y δ fun u hu => hyδ u (hS hu)
  have hN : ∑ u ∈ (G.induce (Y : Set V)).neighborFinset ⟨v, hv⟩, x u =
      ∑ u ∈ Y.filter (G.Adj v), y u := by
    refine sum_bij (fun u _ => (u : V)) (fun u hu => ?_) (fun _ _ _ _ e => Subtype.ext e)
      (fun u hu => ?_) fun u _ => (hy u).symm
    · exact mem_filter.2 ⟨u.2, ((G.induce (Y : Set V)).mem_neighborFinset _ _).1 hu⟩
    · exact ⟨⟨u, (mem_filter.1 hu).1⟩,
        ((G.induce (Y : Set V)).mem_neighborFinset _ _).2 (mem_filter.1 hu).2, rfl⟩
  have hK : ∑ u ∈ Q, y u ≤ 1 := by
    have e : ∑ u ∈ Q, y u = ∑ u ∈ Q.preimage (Subtype.val : ↥(Y : Set V) → V)
        Subtype.val_injective.injOn, x u := by
      rw [← sum_preimage _ Q Subtype.val_injective.injOn y fun u hu hu' =>
        absurd ⟨⟨u, hQY hu⟩, rfl⟩ hu']
      exact sum_congr rfl fun u _ => hy u
    rw [e]
    exact h2 _ fun p hp q hq hpq => hQ (mem_preimage.1 (mem_coe.1 hp))
      (mem_preimage.1 (mem_coe.1 hq)) (Subtype.val_injective.ne hpq)
  have hsub : insert v (Y.filter (G.Adj v)) ⊆ Q ∪ ((Y.filter (G.Adj v)) \ Q) := by
    rw [union_sdiff_self_eq_union]
    exact insert_subset (mem_union_left _ hvQ) subset_union_right
  calc x ⟨v, hv⟩ + ∑ u ∈ (G.induce (Y : Set V)).neighborFinset ⟨v, hv⟩, x u
      = ∑ u ∈ insert v (Y.filter (G.Adj v)), y u := by
        rw [hN, sum_insert (by simp), ← hy ⟨v, hv⟩]
    _ ≤ ∑ u ∈ Q ∪ ((Y.filter (G.Adj v)) \ Q), y u :=
        sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hy0 u
    _ = ∑ u ∈ Q, y u + ∑ u ∈ (Y.filter (G.Adj v)) \ Q, y u := sum_union disjoint_sdiff
    _ ≤ _ := add_le_add (le_min hK (hsum Q hQY))
        (hsum _ (sdiff_subset.trans (filter_subset _ _)))

/-- **A vertex with few neighbours outside a clique costs nothing.** Let `v` lie in a clique `Q` of
`G[Y]` with `min 1 (#Q δ) + #(N(v) \ Q) δ ≤ a`. If `G[Y]` without `v` is `(δ, a)`-clique-tight, then
so is `G[Y]`. -/
theorem ApproxCliqueTight.of_erase_of_clique {G : SimpleGraph V} {δ a : ℚ} (ha : 0 < a)
    {Y Q : Finset V} {v : V} (hv : v ∈ Y) (hQY : Q ⊆ Y) (hQ : G.IsClique (Q : Set V)) (hvQ : v ∈ Q)
    (hd : min 1 (Q.card * δ) + ((Y.filter (G.Adj v)) \ Q).card * δ ≤ a)
    (h : ApproxCliqueTight δ a (G.induce ((Y.erase v : Finset V) : Set V))) :
    ApproxCliqueTight δ a (G.induce (Y : Set V)) :=
  .of_erase_of_sum_le ha hv
    (fun _ h0 h1 h2 => (sum_neighbor_le_of_clique hv hQY hQ hvQ h0 h1 h2).trans hd) h

/-- **Deletions are needed only in clique-dense sets.** Suppose every clique-dense `W ⊆ U` with more
than `B` vertices becomes `(δ, a)`-clique-tight after deleting at most `B` vertices. Then so does
`U`. -/
theorem exists_deletion_of_cliqueDense {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 0 < a)
    {B : ℝ} (U : Finset V) (h : ∀ W ⊆ U, B < W.card → CliqueDense δ a G W →
      ∃ X ⊆ W, (X.card : ℝ) ≤ B ∧ ApproxCliqueTight δ a (G.induce ((W \ X : Finset V) : Set V))) :
    ∃ X ⊆ U, (X.card : ℝ) ≤ B ∧ ApproxCliqueTight δ a (G.induce ((U \ X : Finset V) : Set V)) := by
  refine exists_deletion_of_core hδ (R := CliqueRestorable δ a G)
    (fun Z W hZW v hv hr => hr.mono hδ hZW hv) (fun Z v hv ⟨Q, hQZ, hQ, hvQ, hd⟩ =>
      .of_erase_of_clique ha hv hQZ hQ hvQ hd) U h

/-- **Near-cliques.** If every vertex `v` of `Y` lies in a clique `Q` of `G[Y]` with
`1 + #(N(v) \ Q) δ ≤ a`, then `G[Y]` is `(δ, a)`-clique-tight. -/
theorem approxCliqueTight_of_near_cliques {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 0 < a)
    (Y : Finset V) (h : ∀ v ∈ Y, ∃ Q ⊆ Y, G.IsClique (Q : Set V) ∧ v ∈ Q ∧
      1 + ((Y.filter (G.Adj v)) \ Q).card * δ ≤ a) :
    ApproxCliqueTight δ a (G.induce (Y : Set V)) := by
  refine .of_core (R := CliqueRestorable δ a G)
    (fun Z v hv ⟨Q, hQZ, hQ, hvQ, hd⟩ => .of_erase_of_clique ha hv hQZ hQ hvQ hd) Y
    fun Z hZ hD => ?_
  rcases Z.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact .induce_empty
  · obtain ⟨Q, hQY, hQ, hvQ, hd⟩ := h v (hZ hv)
    exact absurd (CliqueRestorable.mono hδ hZ hv
      ⟨Q, hQY, hQ, hvQ, (add_le_add_left (min_le_left _ _) _).trans hd⟩) (hD v hv)

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only clique-dense sets of live sites matter.** Let `ε_K / √K → 0` and `a_K → 1`. Suppose that,
for infinitely many `K`, every clique-dense set `W` of more than `ε_K m` live sites of a final leaf
becomes `(b (2 - b), a_K)`-tight, `b = 1/K`, after deleting at most `ε_K m` vertices. Then
`limsup ℓ(N)/√N ≤ 1/√2`. In such a `W` each vertex has, for each clique `Q ∋ v` in `W`, more than
`(a_K - 1) / (b (2 - b))` neighbours in `W \ Q`. The hypothesis is open. -/
theorem limsup_le_of_deletion_cliqueDense {ε : ℕ → ℝ} {a : ℕ → ℚ} (hε : ∀ K, 0 ≤ ε K)
    (ha : ∀ K, 0 < a K) (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ W ⊆ P.live, ε K * m M < W.card →
        CliqueDense ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph W →
        ∃ X ⊆ W, (X.card : ℝ) ≤ ε K * m M ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((W \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_approx hε ha hlim halim
    ((h.and_eventually (eventually_ge_atTop 1)).mono fun K ⟨hK, hK1⟩ A hA => ?_)
  have hb : (0 : ℚ) ≤ (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) := by
    have : 1 / (K : ℚ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hK1)]
      exact_mod_cast hK1
    exact mul_nonneg (by positivity) (by linarith)
  filter_upwards [hK A hA] with M hM C hC hcard P hP
  exact exists_deletion_of_cliqueDense hb (ha K) P.live fun W hW hB hD =>
    hM C hC hcard P hP W hW hB hD

end ErdosSwarm.Erdos530Marginal
