import ErdosSwarm.Erdos530Marginal.LargeLeaf

/-!
# Erdős #530 P9fb: only the dense core of a final leaf matters

Section 4(a) of `experiments/erdos530/upper-marginal-sharp/terminal/CLIQUE_COVER.md` uses a
colouring when every nonempty subgraph has a vertex of small degree. Here we remove such
vertices one at a time, even when the remaining subgraph has high minimum degree.

The general steps `ApproxCliqueTight.of_erase_of_sum_le`, `ApproxCliqueTight.of_core` and
`exists_deletion_of_core` also apply to the clique criterion in `CliqueCore.lean`.

* `mem_stab_of_update_zero` restores a nonnegative coordinate to a point of the stable-set
  polytope when that coordinate and its neighbours have total weight at most `1`.
* `ApproxCliqueTight.of_erase` uses this to restore a vertex with `(deg + 1) δ ≤ a`.
  Iterating this step in `ApproxCliqueTight.of_dense` reduces the problem to induced
  subgraphs where every vertex satisfies `(deg + 1) δ > a`.
* `exists_deletion_of_dense` applies the deletion budget once, to the union of all such
  subgraphs. Every dense subset surviving the deletion lies inside that union.
* `limsup_le_of_deletion_dense` reduces the conditional `1/√2` bound to sets `W` of more than
  `δ √K m` live sites in a final leaf with a heavily loaded edge. Each vertex of `W` must have
  more than `K/2 - 1` neighbours in `W`.

The deletion hypothesis for these sets remains open. The unconditional upper bound on the
limsup stays `√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical
variable {V W : Type*} [DecidableEq V]

/-- A vertex can be put back into the stable-set polytope if its own weight and the weights of its
neighbours add up to at most `1`. -/
theorem mem_stab_of_update_zero [Fintype V] {G : SimpleGraph V} {x : V → ℚ} {v : V}
    (h0 : ∀ u, 0 ≤ x u) (hx : Function.update x v 0 ∈ stab G)
    (hv : x v + ∑ u ∈ G.neighborFinset v, x u ≤ 1) : x ∈ stab G := by
  -- For an independent set, insert v unless a neighbour is present. Convexity extends
  -- the resulting lower bound on the admissible weight at v to the whole polytope.
  let A : Set (V → ℚ) :=
    {y | ∃ t : ℚ, 1 - ∑ u ∈ G.neighborFinset v, y u ≤ t ∧ Function.update y v t ∈ stab G}
  have hA : Convex ℚ A := by
    rintro y ⟨s, hs, hys⟩ z ⟨t, ht, hzt⟩ a b ha hb hab
    refine ⟨a * s + b * t, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left hs ha, mul_le_mul_of_nonneg_left ht hb]
    · refine (congrArg (· ∈ stab G) (funext fun u => ?_)).mpr
        ((convex_convexHull ℚ _) hys hzt ha hb hab)
      by_cases h : u = v
      · subst h; simp
      · simp [h]
  have key : stab G ⊆ A := by
    refine convexHull_min ?_ hA
    rintro _ ⟨S, hS, rfl⟩
    by_cases h : ∃ u ∈ S, G.Adj v u
    · obtain ⟨u, hu, hvu⟩ := h
      refine ⟨0, ?_, update_zero_mem_stab (subset_convexHull ℚ _ ⟨S, hS, rfl⟩) v⟩
      have := single_le_sum (f := S.indicator (1 : V → ℚ)) (s := G.neighborFinset v)
        (fun w _ => Set.indicator_nonneg (fun _ _ => zero_le_one) w)
        ((G.mem_neighborFinset v u).2 hvu)
      rw [Set.indicator_of_mem hu, Pi.one_apply] at this
      linarith
    · push Not at h
      refine ⟨1, ?_, subset_convexHull ℚ _ ⟨insert v S, ?_, ?_⟩⟩
      · have : 0 ≤ ∑ u ∈ G.neighborFinset v, S.indicator (1 : V → ℚ) u :=
          sum_nonneg fun w _ => Set.indicator_nonneg (fun _ _ => zero_le_one) w
        linarith
      · rintro a (rfl | ha) b (rfl | hb) hab
        · exact absurd rfl hab
        · exact h b hb
        · exact fun e => h a ha e.symm
        · exact hS ha hb hab
      · ext u
        by_cases hu : u = v
        · subst hu; simp
        · simp [hu, Set.indicator_apply]
  obtain ⟨t, ht, hy⟩ := key hx
  have e : ∑ u ∈ G.neighborFinset v, Function.update x v 0 u = ∑ u ∈ G.neighborFinset v, x u :=
    sum_congr rfl fun u hu => Function.update_of_ne (((G.mem_neighborFinset v u).1 hu).ne') _ _
  rw [e] at ht
  refine mem_stab_of_le hy h0 fun u => ?_
  by_cases hu : u = v
  · subst hu
    rw [Function.update_self]
    linarith
  · simp [hu]

omit [DecidableEq V] in
/-- Extending by `0` along an embedding keeps a point in the stable-set polytope. -/
lemma extend_mem_stab {G : SimpleGraph V} {H : SimpleGraph W} (f : H ↪g G) {x : W → ℚ}
    (hx : x ∈ stab H) : Function.extend f x (0 : V → ℚ) ∈ stab G := by
  have key : stab H ⊆ Function.ExtendByZero.linearMap ℚ f ⁻¹' stab G := by
    refine convexHull_min ?_ ((convex_convexHull ℚ _).linear_preimage _)
    rintro _ ⟨S, hS, rfl⟩
    refine subset_convexHull ℚ _ ⟨f '' S, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab h
      exact hS ha hb (fun e => hab (by rw [e])) (f.map_adj_iff.1 h)
    · ext u
      change Function.extend f (S.indicator 1) (0 : V → ℚ) u = _
      by_cases hu : ∃ a, f a = u
      · obtain ⟨a, rfl⟩ := hu
        rw [f.injective.extend_apply]
        simp [Set.indicator_apply, f.injective.eq_iff]
      · rw [Function.extend_apply' _ _ _ hu, Set.indicator_of_notMem, Pi.zero_apply]
        rintro ⟨a, _, ha⟩
        exact hu ⟨a, ha⟩
  exact key hx

omit [DecidableEq V] in
/-- Restricting along an embedding keeps a point in the stable-set polytope. -/
lemma comp_mem_stab {G : SimpleGraph V} {H : SimpleGraph W} (f : H ↪g G) {x : V → ℚ}
    (hx : x ∈ stab G) : x ∘ f ∈ stab H := by
  have key : stab G ⊆ LinearMap.funLeft ℚ ℚ f ⁻¹' stab H := by
    refine convexHull_min ?_ ((convex_convexHull ℚ _).linear_preimage _)
    rintro _ ⟨S, hS, rfl⟩
    refine subset_convexHull ℚ _ ⟨f ⁻¹' S, ?_, ?_⟩
    · exact fun a ha b hb hab h => hS ha hb (f.injective.ne hab) (f.map_adj_iff.2 h)
    · ext u
      simp [LinearMap.funLeft_apply, Set.indicator_apply]
  exact key hx

omit [DecidableEq V] in
/-- Induced subgraphs of approximately clique-tight graphs are approximately clique-tight. -/
theorem ApproxCliqueTight.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} (f : H ↪g G)
    {δ a : ℚ} (hδ : 0 ≤ δ) (h : ApproxCliqueTight δ a G) : ApproxCliqueTight δ a H := by
  intro x h0 h1 h2
  have hc : ∀ w, Function.extend f x (0 : V → ℚ) (f w) = x w := fun w =>
    f.injective.extend_apply _ _ _
  have hv : ∀ v, (∃ w, f w = v) ∨ Function.extend f x (0 : V → ℚ) v = 0 := fun v => by
    by_cases hv : ∃ w, f w = v
    · exact Or.inl hv
    · exact Or.inr (by rw [Function.extend_apply' _ _ _ hv, Pi.zero_apply])
  have := comp_mem_stab f (h (Function.extend f x (0 : V → ℚ)) (fun v => ?_)
    (fun v => ?_) fun K hK => ?_)
  · refine (congrArg (· ∈ stab H) (funext fun w => ?_)).mpr this
    simp [hc]
  · rcases hv v with ⟨w, rfl⟩ | hv
    · rw [hc]; exact h0 w
    · rw [hv]
  · rcases hv v with ⟨w, rfl⟩ | hv
    · rw [hc]; exact h1 w
    · rwa [hv]
  · have e : ∑ v ∈ K, Function.extend f x (0 : V → ℚ) v =
        ∑ w ∈ K.preimage f f.injective.injOn, x w := by
      rw [← sum_preimage f K f.injective.injOn (Function.extend f x (0 : V → ℚ)) fun v _ hv' =>
        (hv v).resolve_left fun ⟨w, hw⟩ => hv' ⟨w, hw⟩]
      exact sum_congr rfl fun w _ => hc w
    rw [e]
    refine h2 _ fun a ha b hb hab => f.map_adj_iff.1 (hK ?_ ?_ (f.injective.ne hab))
    · simpa using ha
    · simpa using hb

/-- If `G[Y]` without `v` is `(δ, a)`-clique-tight, then `x / a` with the coordinate at `v` set to
`0` lies in the stable-set polytope of `G[Y]` for every `x` in the box that satisfies the clique
rows. -/
theorem ApproxCliqueTight.update_zero_mem_stab {G : SimpleGraph V} {δ a : ℚ} {Y : Finset V} {v : V}
    (hv : v ∈ Y) (h : ApproxCliqueTight δ a (G.induce ((Y.erase v : Finset V) : Set V)))
    {x : ↥(Y : Set V) → ℚ} (h0 : ∀ u, 0 ≤ x u) (h1 : ∀ u, x u ≤ δ)
    (h2 : ∀ K : Finset (Y : Set V), (G.induce (Y : Set V)).IsClique (K : Set (Y : Set V)) →
      ∑ u ∈ K, x u ≤ 1) :
    Function.update (fun u => x u / a) ⟨v, hv⟩ 0 ∈ stab (G.induce (Y : Set V)) := by
  let f : G.induce ((Y.erase v : Finset V) : Set V) ↪g G.induce (Y : Set V) :=
    induceHomOfLE G (by exact_mod_cast erase_subset v Y)
  have hx := extend_mem_stab f (h (x ∘ f) (fun _ => h0 _) (fun _ => h1 _) fun K hK => by
    have := h2 (K.map f.toEmbedding) (by
      intro p hp q hq hpq
      obtain ⟨p, hp', rfl⟩ := mem_map.1 (mem_coe.1 hp)
      obtain ⟨q, hq', rfl⟩ := mem_map.1 (mem_coe.1 hq)
      exact f.map_adj_iff.2 (hK hp' hq' fun e => hpq (by rw [e])))
    rwa [sum_map] at this)
  refine (congrArg (· ∈ stab _) (funext fun u => ?_)).mpr hx
  by_cases hu : u = ⟨v, hv⟩
  · subst hu
    rw [Function.update_self, Function.extend_apply', Pi.zero_apply]
    rintro ⟨w, hw⟩
    exact (mem_erase.1 (mem_coe.1 w.2)).1 (congrArg Subtype.val hw)
  · have hu' : u = f ⟨u.1, by
        exact mem_coe.2 (mem_erase.2 ⟨fun e => hu (Subtype.ext e), u.2⟩)⟩ := rfl
    rw [Function.update_of_ne hu]
    conv_rhs => rw [hu']
    rw [f.injective.extend_apply]
    rfl

/-- **Restoring a vertex.** If `G` without `v` is `(δ, a)`-clique-tight, then so is `G`, provided
that `v` and its neighbours have total weight at most `a` for every weighting in the box `[0, δ]`
that satisfies the clique rows. -/
theorem ApproxCliqueTight.of_erase_of_sum_le {G : SimpleGraph V} {δ a : ℚ} (ha : 0 < a)
    {Y : Finset V} {v : V} (hv : v ∈ Y)
    (hd : ∀ x : ↥(Y : Set V) → ℚ, (∀ u, 0 ≤ x u) → (∀ u, x u ≤ δ) →
      (∀ K : Finset (Y : Set V), (G.induce (Y : Set V)).IsClique (K : Set (Y : Set V)) →
        ∑ u ∈ K, x u ≤ 1) →
      x ⟨v, hv⟩ + ∑ u ∈ (G.induce (Y : Set V)).neighborFinset ⟨v, hv⟩, x u ≤ a)
    (h : ApproxCliqueTight δ a (G.induce ((Y.erase v : Finset V) : Set V))) :
    ApproxCliqueTight δ a (G.induce (Y : Set V)) := by
  intro x h0 h1 h2
  refine mem_stab_of_update_zero (v := ⟨v, hv⟩) (fun u => div_nonneg (h0 u) ha.le)
    (h.update_zero_mem_stab hv h0 h1 h2) ?_
  rw [← sum_div, ← add_div, div_le_one ha]
  exact hd x h0 h1 h2

/-- **A vertex of small degree costs nothing.** If `(deg v + 1) δ ≤ a` and `G` without `v` is
`(δ, a)`-clique-tight, then so is `G`. -/
theorem ApproxCliqueTight.of_erase {G : SimpleGraph V} {δ a : ℚ} (ha : 0 < a) {Y : Finset V}
    {v : V} (hv : v ∈ Y) (hd : (((Y.filter (G.Adj v)).card : ℚ) + 1) * δ ≤ a)
    (h : ApproxCliqueTight δ a (G.induce ((Y.erase v : Finset V) : Set V))) :
    ApproxCliqueTight δ a (G.induce (Y : Set V)) := by
  refine .of_erase_of_sum_le ha hv (fun x _ h1 _ => ?_) h
  refine le_trans ?_ hd
  have hc : ((G.induce (Y : Set V)).neighborFinset ⟨v, hv⟩).card =
      (Y.filter (G.Adj v)).card := by
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext u
    simp only [mem_map, mem_neighborFinset, mem_filter, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hw⟩
    · rintro ⟨hu, hw⟩
      exact ⟨⟨u, hu⟩, hw, rfl⟩
  have := sum_le_card_nsmul ((G.induce (Y : Set V)).neighborFinset ⟨v, hv⟩) x δ fun u _ => h1 u
  rw [hc, nsmul_eq_mul] at this
  have hv' := h1 ⟨v, hv⟩
  rw [add_mul, one_mul, add_comm]
  exact add_le_add this hv'

/-- **Only the core matters.** Let `R Z v` say that `v` can be restored in `G[Z]`. If `G[Z]` is
`(δ, a)`-clique-tight for every `Z ⊆ Y` in which no vertex can be restored, then so is `G[Y]`. -/
theorem ApproxCliqueTight.of_core {G : SimpleGraph V} {δ a : ℚ} {R : Finset V → V → Prop}
    (hR : ∀ Z : Finset V, ∀ v ∈ Z, R Z v →
      ApproxCliqueTight δ a (G.induce ((Z.erase v : Finset V) : Set V)) →
      ApproxCliqueTight δ a (G.induce (Z : Set V))) (Y : Finset V)
    (h : ∀ Z ⊆ Y, (∀ v ∈ Z, ¬ R Z v) → ApproxCliqueTight δ a (G.induce (Z : Set V))) :
    ApproxCliqueTight δ a (G.induce (Y : Set V)) := by
  induction Y using Finset.strongInduction with
  | H Y ih =>
    by_cases hY : ∀ v ∈ Y, ¬ R Y v
    · exact h Y subset_rfl hY
    · push Not at hY
      obtain ⟨v, hv, hd⟩ := hY
      exact hR Y v hv hd (ih _ (erase_ssubset hv) fun Z hZ => h Z (hZ.trans (erase_subset v Y)))

omit [DecidableEq V] in
/-- The empty induced graph is clique-tight for every box and factor. -/
lemma ApproxCliqueTight.induce_empty {G : SimpleGraph V} {δ a : ℚ} :
    ApproxCliqueTight δ a (G.induce ((∅ : Finset V) : Set V)) := by
  intro x _ _ _
  refine subset_convexHull ℚ _ ⟨∅, by simp, funext fun v => ?_⟩
  exact absurd v.2 (by simp)

/-- **Deletions are needed only in the core.** Let `R Z v` say that `v` can be restored in `G[Z]`,
and suppose this passes to subsets of `Z` that contain `v`. If every `W ⊆ U` with more than `B`
vertices, none of which can be restored in `G[W]`, becomes `(δ, a)`-clique-tight after deleting at
most `B` vertices, then so does `U`. -/
theorem exists_deletion_of_core {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) {B : ℝ}
    {R : Finset V → V → Prop}
    (hmono : ∀ Z W : Finset V, Z ⊆ W → ∀ v ∈ Z, R W v → R Z v)
    (hR : ∀ Z : Finset V, ∀ v ∈ Z, R Z v →
      ApproxCliqueTight δ a (G.induce ((Z.erase v : Finset V) : Set V)) →
      ApproxCliqueTight δ a (G.induce (Z : Set V))) (U : Finset V)
    (h : ∀ W ⊆ U, B < W.card → (∀ v ∈ W, ¬ R W v) →
      ∃ X ⊆ W, (X.card : ℝ) ≤ B ∧ ApproxCliqueTight δ a (G.induce ((W \ X : Finset V) : Set V))) :
    ∃ X ⊆ U, (X.card : ℝ) ≤ B ∧ ApproxCliqueTight δ a (G.induce ((U \ X : Finset V) : Set V)) := by
  -- The union of all cores is a core, by `hmono`.
  let D : Finset V → Prop := fun Z => ∀ v ∈ Z, ¬ R Z v
  let W : Finset V := (U.powerset.filter D).biUnion id
  have hWU : W ⊆ U := biUnion_subset.2 fun Z hZ => mem_powerset.1 (mem_filter.1 hZ).1
  have hsub : ∀ Z ⊆ U, D Z → Z ⊆ W := fun Z hZ hD =>
    subset_biUnion_of_mem id (mem_filter.2 ⟨mem_powerset.2 hZ, hD⟩)
  have hW : D W := fun v hv => by
    obtain ⟨Z, hZ, hvZ⟩ := mem_biUnion.1 hv
    obtain ⟨hZU, hD⟩ := mem_filter.1 hZ
    exact fun hr => hD v hvZ (hmono Z W (hsub Z (mem_powerset.1 hZU) hD) v hvZ hr)
  obtain ⟨X, hX, hXc, ht⟩ : ∃ X ⊆ W, (X.card : ℝ) ≤ B ∧
      ApproxCliqueTight δ a (G.induce ((W \ X : Finset V) : Set V)) := by
    rcases lt_or_ge B (W.card : ℝ) with hB | hB
    · exact h W hWU hB hW
    · refine ⟨W, subset_rfl, hB, ?_⟩
      rw [sdiff_self, bot_eq_empty]
      exact .induce_empty
  refine ⟨X, hX.trans hWU, hXc, .of_core hR _ fun Z hZ hD => ?_⟩
  refine ht.of_embedding (induceHomOfLE G ?_) hδ
  intro v hv
  have hv' := hZ (mem_coe.1 hv)
  exact mem_coe.2 (mem_sdiff.2 ⟨hsub Z (hZ.trans sdiff_subset) hD (mem_coe.1 hv),
    (mem_sdiff.1 hv').2⟩)

/-- **Only dense induced subgraphs matter.** If `G[Z]` is `(δ, a)`-clique-tight for every `Z ⊆ Y`
all of whose vertices have `(deg + 1) δ > a` in `G[Z]`, then so is `G[Y]`. -/
theorem ApproxCliqueTight.of_dense {G : SimpleGraph V} {δ a : ℚ} (ha : 0 < a) (Y : Finset V)
    (h : ∀ Z ⊆ Y, (∀ v ∈ Z, a < (((Z.filter (G.Adj v)).card : ℚ) + 1) * δ) →
      ApproxCliqueTight δ a (G.induce (Z : Set V))) :
    ApproxCliqueTight δ a (G.induce (Y : Set V)) :=
  .of_core (R := fun Z v => (((Z.filter (G.Adj v)).card : ℚ) + 1) * δ ≤ a)
    (fun _ _ hv => .of_erase ha hv) Y fun Z hZ hD => h Z hZ fun v hv => not_le.1 (hD v hv)

/-- **Deletions are needed only in the dense core.** Suppose every `W ⊆ U` with more than `B`
vertices, all with `(deg + 1) δ > a` in `G[W]`, becomes `(δ, a)`-clique-tight after deleting at most
`B` vertices. Then so does `U`. -/
theorem exists_deletion_of_dense {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 0 < a) {B : ℝ}
    (U : Finset V)
    (h : ∀ W ⊆ U, B < W.card → (∀ v ∈ W, a < (((W.filter (G.Adj v)).card : ℚ) + 1) * δ) →
      ∃ X ⊆ W, (X.card : ℝ) ≤ B ∧ ApproxCliqueTight δ a (G.induce ((W \ X : Finset V) : Set V))) :
    ∃ X ⊆ U, (X.card : ℝ) ≤ B ∧ ApproxCliqueTight δ a (G.induce ((U \ X : Finset V) : Set V)) :=
  exists_deletion_of_core hδ (R := fun Z v => (((Z.filter (G.Adj v)).card : ℚ) + 1) * δ ≤ a)
    (fun Z W hZW v _ hr => (mul_le_mul_of_nonneg_right (by
      have := card_le_card (filter_subset_filter (G.Adj v) hZW)
      exact_mod_cast Nat.succ_le_succ this) hδ).trans hr)
    (fun _ _ hv => .of_erase ha hv) U
    fun W hW hB hD => h W hW hB fun v hv => not_le.1 (hD v hv)

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap Refinement.Accounting
  ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only the dense core of a leaf matters.** Fix `κ`. Suppose that for every `δ > 0` there are
infinitely many `K` such that the following holds for every final leaf with an edge in more than
`κ m / L` additive four-sets of its live set. Every set `W` of more than `δ √K m` live sites, each
with more than `K/2 - 1` neighbours in `W` (precisely, `(deg + 1) b (2 - b) > 1` with `b = 1/K`),
becomes clique-tight in the box of side `b (2 - b)` after deleting at most `δ √K m` vertices. Then
`limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is open. -/
theorem limsup_le_of_deletion_dense {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        (∃ v ∈ P.live, ∃ w ∈ P.live, P.graph.Adj v w ∧
          κ * m M < (⌈m M ^ (1 / 8 : ℝ)⌉₊ : ℝ) * (incident (quads P.live) {v, w}).card) →
        ∀ W ⊆ P.live, δ * Real.sqrt K * m M < W.card →
        (∀ v ∈ W, 1 < (((W.filter (P.graph.Adj v)).card : ℚ) + 1) *
          ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ)))) →
        ∃ X ⊆ W, (X.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          CliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ)))
            (P.graph.induce ((W \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_heavy hκ fun δ hδ =>
    ((h δ hδ).and_eventually (eventually_ge_atTop 1)).mono fun K ⟨hK, hK1⟩ A hA => ?_
  have hb : (0 : ℚ) ≤ (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) := by
    have : 1 / (K : ℚ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hK1)]
      exact_mod_cast hK1
    exact mul_nonneg (by positivity) (by linarith)
  filter_upwards [hK A hA] with M hM C hC hcard P hP _ hheavy
  obtain ⟨X, hX, hXc, ht⟩ := exists_deletion_of_dense (G := P.graph) hb one_pos P.live
    fun W hW hWc hD => by
      obtain ⟨X, hX, hXc, ht⟩ := hM C hC hcard P hP hheavy W hW hWc hD
      exact ⟨X, hX, hXc, approxCliqueTight_one.2 ht⟩
  exact ⟨X, hX, hXc, approxCliqueTight_one.1 ht⟩

end ErdosSwarm.Erdos530Marginal
