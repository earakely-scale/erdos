import ErdosSwarm.Erdos530Marginal.CliqueCore

/-!
# Erdős #530 P9fg: only leaves with many induced cherries matter

An induced cherry at `v` is a pair of neighbours `u, w` of `v` that are not adjacent to each other.
`CliqueCore.lean` reduces the deletion hypothesis to clique-dense sets `W`, where each vertex has
many neighbours outside every clique containing it. Here this becomes a local count.

* `CliqueDense.exists_disjoint_cherries`: each vertex of a clique-dense set is the centre of `n`
  induced cherries that share only the centre, where `1 + 2 n δ > a`.
* `CliqueDense.lt_card_cherriesAt`: it is the centre of more than `(a - 1) / δ` induced cherries.
  They are counted as ordered pairs `(u, w)`, so there are more than `2 (a - 1) / δ` of those.
* `limsup_le_of_deletion_cherries`: in the conditional `1/√2` bound, deletions are needed only for
  final leaves with more than about `(a_K - 1) ε_K K m / 2` induced cherries.

The deletion hypothesis for the remaining leaves is open. The unconditional upper bound on the
limsup stays `√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [DecidableEq V]

/-- The induced cherries of `G[Z]` with centre `v`: ordered pairs of distinct neighbours of `v` in
`Z` that are not adjacent. Each cherry is counted twice. -/
noncomputable def cherriesAt (G : SimpleGraph V) (Z : Finset V) (v : V) : Finset (V × V) :=
  (Z.filter (G.Adj v) ×ˢ Z.filter (G.Adj v)).filter fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2

lemma mem_cherriesAt {G : SimpleGraph V} {Z : Finset V} {v : V} {p : V × V} :
    p ∈ cherriesAt G Z v ↔ ((p.1 ∈ Z ∧ G.Adj v p.1) ∧ p.2 ∈ Z ∧ G.Adj v p.2) ∧
      p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 := by
  simp only [cherriesAt, mem_filter, mem_product]

lemma cherriesAt_mono {G : SimpleGraph V} {Z W : Finset V} (h : Z ⊆ W) (v : V) :
    cherriesAt G Z v ⊆ cherriesAt G W v := fun p hp => by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cherriesAt.1 hp
  exact mem_cherriesAt.2 ⟨⟨⟨h h1.1, h1.2⟩, h h2.1, h2.2⟩, h3⟩

/-- In a clique-dense set, the neighbours outside any clique containing `v` have weight bound more
than `a - 1`. -/
lemma CliqueDense.lt_of_isClique {G : SimpleGraph V} {δ a : ℚ} {Z Q : Finset V} {v : V}
    (h : CliqueDense δ a G Z) (hQZ : Q ⊆ Z) (hQ : G.IsClique (Q : Set V)) (hv : v ∈ Q) :
    a < 1 + ((Z.filter (G.Adj v)) \ Q).card * δ := by
  by_contra hc
  exact h v (hQZ hv) ⟨Q, hQZ, hQ, hv,
    (add_le_add_left (min_le_left _ _) _).trans (not_lt.1 hc)⟩

/-- **Disjoint cherries.** Each vertex `v` of a clique-dense set is the centre of a family of
induced cherries that pairwise share only `v`, with `1 + 2 #P δ > a`. The family is a maximal
matching of non-adjacent pairs of neighbours: the unmatched neighbours form a clique. -/
theorem CliqueDense.exists_disjoint_cherries {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ)
    {Z : Finset V} (h : CliqueDense δ a G Z) {v : V} (hv : v ∈ Z) :
    ∃ P ⊆ cherriesAt G Z v,
      (P : Set (V × V)).PairwiseDisjoint (fun p => ({p.1, p.2} : Finset V)) ∧
      a < 1 + 2 * P.card * δ := by
  obtain ⟨P, hP, hmax⟩ := exists_max_image
    ((cherriesAt G Z v).powerset.filter fun P : Finset (V × V) =>
      (P : Set (V × V)).PairwiseDisjoint (fun p => ({p.1, p.2} : Finset V))) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp⟩⟩
  obtain ⟨hPc, hPd⟩ := mem_filter.1 hP
  rw [mem_powerset] at hPc
  refine ⟨P, hPc, hPd, ?_⟩
  let T : Finset V := P.biUnion fun p => {p.1, p.2}
  let Q : Finset V := insert v (Z.filter (G.Adj v) \ T)
  have hQZ : Q ⊆ Z := insert_subset hv (sdiff_subset.trans (filter_subset _ _))
  have hN : ∀ x ∈ Z.filter (G.Adj v) \ T, ∀ y ∈ Z.filter (G.Adj v) \ T, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    by_contra hadj
    obtain ⟨hx, hxT⟩ := mem_sdiff.1 hx
    obtain ⟨hy, hyT⟩ := mem_sdiff.1 hy
    have hT : ∀ p ∈ P, Disjoint ({x, y} : Finset V) {p.1, p.2} := fun p hp => by
      have hs : ({p.1, p.2} : Finset V) ⊆ T := subset_biUnion_of_mem (fun p => {p.1, p.2}) hp
      exact disjoint_insert_left.2 ⟨fun e => hxT (hs e),
        disjoint_singleton_left.2 fun e => hyT (hs e)⟩
    have hnot : (x, y) ∉ P := fun hp =>
      hxT (mem_biUnion.2 ⟨(x, y), hp, mem_insert_self _ _⟩)
    have hle := hmax (insert (x, y) P) (mem_filter.2 ⟨mem_powerset.2 (insert_subset
      (mem_cherriesAt.2 ⟨⟨mem_filter.1 hx, mem_filter.1 hy⟩, hxy, hadj⟩) hPc), by
        rw [coe_insert]
        exact hPd.insert fun p hp _ => hT p hp⟩)
    rw [card_insert_of_notMem hnot] at hle
    omega
  have hQ : G.IsClique (Q : Set V) := by
    intro x hx y hy hxy
    rcases mem_insert.1 (mem_coe.1 hx) with rfl | hx
    · rcases mem_insert.1 (mem_coe.1 hy) with rfl | hy
      · exact absurd rfl hxy
      · exact (mem_filter.1 (mem_sdiff.1 hy).1).2
    · rcases mem_insert.1 (mem_coe.1 hy) with rfl | hy
      · exact (mem_filter.1 (mem_sdiff.1 hx).1).2.symm
      · exact hN x hx y hy hxy
  refine (h.lt_of_isClique hQZ hQ (mem_insert_self _ _)).trans_le ?_
  have hc : ((Z.filter (G.Adj v)) \ Q).card ≤ P.card * 2 := by
    refine (card_le_card fun u hu => ?_).trans
      (card_biUnion_le_card_mul P (fun p => ({p.1, p.2} : Finset V)) 2 fun p _ => card_le_two)
    obtain ⟨hu, huQ⟩ := mem_sdiff.1 hu
    by_contra huT
    exact huQ (mem_insert_of_mem (mem_sdiff.2 ⟨hu, huT⟩))
  have hc' : (((Z.filter (G.Adj v)) \ Q).card : ℚ) ≤ 2 * P.card := by
    rw [mul_comm]
    exact_mod_cast hc
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc' hδ)

/-- **Many cherries.** Each vertex of a clique-dense set is the centre of more than `(a - 1) / δ`
induced cherries, each counted twice in `cherriesAt`. -/
theorem CliqueDense.lt_card_cherriesAt {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ)
    {Z : Finset V} (h : CliqueDense δ a G Z) {v : V} (hv : v ∈ Z) :
    2 * (a - 1) < (cherriesAt G Z v).card * δ := by
  -- a largest clique `Q ∋ v`; every other neighbour of `v` has a non-neighbour in `Q`
  obtain ⟨Q, hQ, hmax⟩ := exists_max_image
    (Z.powerset.filter fun Q : Finset V => G.IsClique (Q : Set V) ∧ v ∈ Q) card
    ⟨{v}, mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 hv), by simp, by simp⟩⟩
  obtain ⟨hQZ, hQc, hvQ⟩ := mem_filter.1 hQ
  rw [mem_powerset] at hQZ
  have hex : ∀ u ∈ (Z.filter (G.Adj v)) \ Q, ∃ w ∈ Q, u ≠ w ∧ ¬ G.Adj u w := by
    intro u hu
    obtain ⟨hu, huQ⟩ := mem_sdiff.1 hu
    by_contra hc
    push Not at hc
    have hle := hmax (insert u Q) (mem_filter.2 ⟨mem_powerset.2
      (insert_subset (mem_filter.1 hu).1 hQZ), by
        rw [coe_insert]
        exact hQc.insert fun w hw hne => hc w hw hne, mem_insert_of_mem hvQ⟩)
    rw [card_insert_of_notMem huQ] at hle
    omega
  choose! g hgQ hg using hex
  have hmem : ∀ u ∈ (Z.filter (G.Adj v)) \ Q, (u, g u) ∈ cherriesAt G Z v := fun u hu => by
    have hu' := mem_filter.1 (mem_sdiff.1 hu).1
    refine mem_cherriesAt.2 ⟨⟨hu', hQZ (hgQ u hu), hQc hvQ (hgQ u hu) fun e => ?_⟩, hg u hu⟩
    exact (hg u hu).2 ((show v = g u from e) ▸ hu'.2.symm)
  have hsub : ((Z.filter (G.Adj v)) \ Q).image (fun u => (u, g u)) ∪
      ((Z.filter (G.Adj v)) \ Q).image (fun u => (g u, u)) ⊆ cherriesAt G Z v := by
    refine union_subset (image_subset_iff.2 hmem) (image_subset_iff.2 fun u hu => ?_)
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_cherriesAt.1 (hmem u hu)
    exact mem_cherriesAt.2 ⟨⟨h2, h1⟩, h3.symm, fun e => h4 e.symm⟩
  have hdis : Disjoint (((Z.filter (G.Adj v)) \ Q).image (fun u => (u, g u)))
      (((Z.filter (G.Adj v)) \ Q).image (fun u => (g u, u))) := by
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hp
    obtain ⟨w, hw, e⟩ := mem_image.1 hp'
    exact (mem_sdiff.1 hu).2 ((Prod.mk.inj e).1 ▸ hgQ w hw)
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdis, card_image_of_injective _ fun _ _ e => (Prod.mk.inj e).1,
    card_image_of_injective _ fun _ _ e => (Prod.mk.inj e).2] at hc
  have hc' : 2 * (((Z.filter (G.Adj v)) \ Q).card : ℚ) ≤ (cherriesAt G Z v).card := by
    rw [two_mul]
    exact_mod_cast hc
  have h1 := h.lt_of_isClique hQZ hQc hvQ
  have h2 := mul_le_mul_of_nonneg_right hc' hδ
  linarith

/-- **Graphs with few cherries.** Suppose the numbers of induced cherries, summed over all centres
in `U` and counted twice, satisfy `δ #cherries ≤ 2 (a - 1) B`. Then `U` becomes
`(δ, a)`-clique-tight after deleting at most `B` vertices. -/
theorem exists_deletion_of_few_cherries {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 1 ≤ a)
    {B : ℝ} (hB : 0 ≤ B) (U : Finset V)
    (h : (δ : ℝ) * ∑ v ∈ U, ((cherriesAt G U v).card : ℝ) ≤ 2 * (a - 1) * B) :
    ∃ X ⊆ U, (X.card : ℝ) ≤ B ∧ ApproxCliqueTight δ a (G.induce ((U \ X : Finset V) : Set V)) := by
  refine exists_deletion_of_cliqueDense hδ (by linarith) U fun W hW hWB hD => absurd h (not_le.2 ?_)
  have ha' : (0 : ℝ) ≤ 2 * (a - 1) := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hδ' : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hne : W.Nonempty := card_pos.1 (by exact_mod_cast hB.trans_lt hWB)
  calc 2 * ((a : ℝ) - 1) * B ≤ 2 * (a - 1) * W.card := mul_le_mul_of_nonneg_left hWB.le ha'
    _ = ∑ _v ∈ W, 2 * ((a : ℝ) - 1) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ < ∑ v ∈ W, (δ : ℝ) * (cherriesAt G W v).card := sum_lt_sum_of_nonempty hne fun v hv => by
        have := (Rat.cast_lt (K := ℝ)).2 (hD.lt_card_cherriesAt hδ hv)
        push_cast at this
        rwa [mul_comm (δ : ℝ)]
    _ ≤ ∑ v ∈ W, (δ : ℝ) * (cherriesAt G U v).card := sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card (cherriesAt_mono hW v)) hδ'
    _ ≤ ∑ v ∈ U, (δ : ℝ) * (cherriesAt G U v).card :=
        sum_le_sum_of_subset_of_nonneg hW fun _ _ _ => by positivity
    _ = _ := by rw [mul_sum]

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only leaves with many induced cherries matter.** Let `ε_K / √K → 0`, `a_K ≥ 1` and `a_K → 1`.
Suppose that, for infinitely many `K`, every final leaf with
`b (2 - b) #cherries > 2 (a_K - 1) ε_K m`, `b = 1/K`, becomes `(b (2 - b), a_K)`-clique-tight after
deleting at most `ε_K m` live sites. Then `limsup ℓ(N)/√N ≤ 1/√2`. Cherries are summed over all
centres and counted twice. The hypothesis is open. -/
theorem limsup_le_of_deletion_cherries {ε : ℕ → ℝ} {a : ℕ → ℚ} (hε : ∀ K, 0 ≤ ε K)
    (ha : ∀ K, 1 ≤ a K) (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        2 * ((a K : ℝ) - 1) * (ε K * m M) < (1 / (K : ℝ)) * (2 - 1 / (K : ℝ)) *
          ∑ v ∈ P.live, ((cherriesAt P.graph P.live v).card : ℝ) →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ ε K * m M ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_approx hε (fun K => zero_lt_one.trans_le (ha K)) hlim halim
    ((h.and_eventually (eventually_ge_atTop 1)).mono fun K ⟨hK, hK1⟩ A hA => ?_)
  have hb : (0 : ℚ) ≤ (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) := by
    have : 1 / (K : ℚ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hK1)]
      exact_mod_cast hK1
    exact mul_nonneg (by positivity) (by linarith)
  filter_upwards [hK A hA] with M hM C hC hcard P hP
  rcases lt_or_ge (2 * ((a K : ℝ) - 1) * (ε K * m M)) ((1 / (K : ℝ)) * (2 - 1 / (K : ℝ)) *
    ∑ v ∈ P.live, ((cherriesAt P.graph P.live v).card : ℝ)) with hc | hc
  · exact hM C hC hcard P hP hc
  · refine exists_deletion_of_few_cherries hb (ha K)
      (mul_nonneg (hε K) (Real.sqrt_nonneg _)) P.live ?_
    push_cast
    exact hc

end ErdosSwarm.Erdos530Marginal
