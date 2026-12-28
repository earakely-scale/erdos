import ErdosSwarm.Erdos530HeavyLabel
import ErdosSwarm.Erdos530HeavyPaths
import Mathlib.Analysis.Real.Sqrt

/-!
# Erdős #530 in Lean P9ew: a large final leaf contains a large clique

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, §§4-5. An edge is heavy
at threshold `θ` if at least `θ` edges share its sum, or at least `θ` share its difference.

**Lean-checked here**, for a graph in the state `IsStopped` and for the refiner's final leaves:
* `exists_clique_of_isStopped`: explicit conditions that give a clique with more than `k + 1`
  vertices.
* `exists_clique_of_mem_leavesT`: the same for a final leaf, in terms of `L`, `M` and its size `n`.
* `exists_large_clique_of_mem_leavesT`: fix `C` and `ε > 0`. If `L` is large, `L¹⁵ ≤ M` and
  `0 < n² ≤ C M`, a final leaf with `n` live sites in `[1, M]` has a clique with at least
  `(n² / M + 2) / 6 - ε` vertices.

**Proof.** The leaf has about `n⁴ / (16 M)` additive four-sets, nearly all of which contain an edge.
Light labels account for few of them, so the average heavy degree is at least about
`(n² / M - 4) / 6`. After few deletions, two heavy neighbours of one vertex are adjacent by
`exists_deletion_heavy_paths_close`. So a vertex and its remaining heavy neighbours form a clique.

**Not Lean-checked here:** whether few deletions make the graph clique-tight, which is open. No
bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)

variable {G : SimpleGraph ℤ} {U : Finset ℤ} {R : Finset (Finset ℤ)} {M Δ t₃ t₄ Q θ k x : ℕ}

private lemma edgeLoad_true (c : ℤ) :
    edgeLoad G U true c = {p ∈ edgePairs G U | p.1 + p.2 = c}.ncard := by
  unfold edgeLoad edgePairs pairLabel
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, if_true]
  tauto

private lemma edgeLoad_false (c : ℤ) :
    edgeLoad G U false c = {p ∈ edgePairs G U | p.2 - p.1 = c}.ncard := by
  unfold edgeLoad edgePairs pairLabel
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Bool.false_eq_true, if_false]
  tauto

private lemma nonedgeLoad_le (h : IsStopped G U R Δ t₃ t₄) (b : Bool) (c : ℤ) :
    nonedgeLoad G U b c ≤ 2 * (1 + t₄ + 2 * Δ + 2 * t₃) := by
  cases b
  · refine le_trans (le_of_eq ?_) (ncard_nonedge_diff_le h c)
    unfold nonedgeLoad nonedgePairs pairLabel
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Bool.false_eq_true, if_false]
    tauto
  · refine le_trans (le_of_eq ?_) ((ncard_nonedge_sum_le h c).trans (by omega))
    unfold nonedgeLoad nonedgePairs pairLabel
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, if_true]
    tauto

private lemma isHeavyEdge_symm {a b : ℤ} (h : IsHeavyEdge G U θ a b) : IsHeavyEdge G U θ b a :=
  ⟨h.1.symm, by rw [add_comm b a, abs_sub_comm a b]; exact h.2⟩

/-- Pairs with one label, when only the labels of `W` are shared by more than `θ` pairs. -/
private lemma two_mul_card_same_le {E W : Finset (ℤ × ℤ)} (hW : W ⊆ E) (f : ℤ × ℤ → ℤ) {a : ℕ}
    (h1 : ∀ p ∈ E, p ∉ W → #{q ∈ E | f q = f p} ≤ θ) (h2 : ∀ c, 2 * #{q ∈ E | f q = c} ≤ a) :
    2 * #{k ∈ E ×ˢ E | f k.1 = f k.2} ≤ 2 * θ * #E + a * #W := by
  classical
  have e1 : #{k ∈ E ×ˢ E | f k.1 = f k.2} = ∑ p ∈ E, #{q ∈ E | f q = f p} := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun p _ => ?_
    rw [card_filter]
    exact sum_congr rfl fun q _ => by simp only [eq_comm]
  have e2 : ∑ p ∈ E, (if p ∈ W then a else 0) = a * #W := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hW, sum_const, smul_eq_mul, mul_comm]
  rw [e1, mul_sum, ← e2, mul_comm (2 * θ), ← smul_eq_mul (#E), ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  split_ifs with h
  · exact (h2 _).trans (Nat.le_add_left _ _)
  · have := h1 p hp h
    omega

open private two_mul_ncard_edgePairs_le from ErdosSwarm.Erdos530LabelLoads in
/-- **A large stopped graph contains a large clique.** Here `x` bounds the number of deletions. -/
theorem exists_clique_of_isStopped (h : IsStopped G U R Δ t₃ t₄)
    (hU : U ⊆ Finset.Icc 1 (M : ℤ))
    (hQ : {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U ∧
      ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b}.ncard ≤ Q) (hθ : 0 < θ)
    (hx : 9 * (#U * Δ) ^ 2 * (2 * (1 + t₄ + 2 * Δ + 2 * t₃)) < 4 * θ ^ 2 * (x + 1))
    (hn : 2 * M * (8 * Q + (4 * θ + 12 * (1 + t₄ + 2 * Δ + 2 * t₃)) * (#U * Δ)
      + 3 * #U * (#U * k + x * Δ)) + 4 * M * (#U * (#U - 1)) < (#U * (#U - 1)) ^ 2) :
    ∃ s ⊆ U, G.IsClique (s : Set ℤ) ∧ k + 1 < #s := by
  classical
  obtain ⟨X, hXU, hX, hclose⟩ := exists_deletion_heavy_paths_close hθ h.degree (nonedgeLoad_le h)
  have hXx : #X ≤ x := by
    have := lt_of_mul_lt_mul_left (hX.trans_lt hx) (Nat.zero_le _)
    omega
  by_contra hno
  push Not at hno
  let E : Finset (ℤ × ℤ) := {p ∈ U ×ˢ U | p.1 < p.2 ∧ G.Adj p.1 p.2}
  have hE : edgePairs G U = (E : Set (ℤ × ℤ)) := by
    ext p
    simp [E, edgePairs]
  let W : Finset (ℤ × ℤ) := {p ∈ E | IsHeavyEdge G U θ p.1 p.2}
  have hmem : ∀ p ∈ E, (p.1 ∈ U ∧ p.2 ∈ U) ∧ p.1 < p.2 ∧ G.Adj p.1 p.2 := fun p hp => by
    simpa [E] using hp
  have hsum : ∀ c, {p ∈ edgePairs G U | p.1 + p.2 = c}.ncard = #{p ∈ E | p.1 + p.2 = c} := by
    intro c
    rw [hE, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  have hdiff : ∀ c, {p ∈ edgePairs G U | p.2 - p.1 = c}.ncard = #{p ∈ E | p.2 - p.1 = c} := by
    intro c
    rw [hE, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  -- pairs of edges with one sum
  have s1 : 2 * #{k ∈ E ×ˢ E | k.1.1 + k.1.2 = k.2.1 + k.2.2} ≤ 2 * θ * #E + #U * #W := by
    refine two_mul_card_same_le (filter_subset _ _) (fun p => p.1 + p.2) (fun p hp hW => ?_)
      fun c => ?_
    · by_contra hc
      refine hW (mem_filter.2 ⟨hp, (hmem p hp).2.2, .inl ?_⟩)
      rw [edgeLoad_true, hsum]
      exact (not_le.1 hc).le
    · have i1 : #({p ∈ E | p.1 + p.2 = c}.image Prod.fst) = #{p ∈ E | p.1 + p.2 = c} := by
        refine card_image_of_injOn fun p hp q hq e => ?_
        have hp := (mem_filter.1 (mem_coe.1 hp)).2
        have hq := (mem_filter.1 (mem_coe.1 hq)).2
        exact Prod.ext e (by omega)
      have i2 : #({p ∈ E | p.1 + p.2 = c}.image Prod.snd) = #{p ∈ E | p.1 + p.2 = c} := by
        refine card_image_of_injOn fun p hp q hq e => ?_
        have hp := (mem_filter.1 (mem_coe.1 hp)).2
        have hq := (mem_filter.1 (mem_coe.1 hq)).2
        exact Prod.ext (by omega) e
      have i3 : Disjoint ({p ∈ E | p.1 + p.2 = c}.image Prod.fst)
          ({p ∈ E | p.1 + p.2 = c}.image Prod.snd) := by
        rw [disjoint_left]
        intro a ha hb
        obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
        obtain ⟨q, hq, e⟩ := mem_image.1 hb
        obtain ⟨hp, hp'⟩ := mem_filter.1 hp
        obtain ⟨hq, hq'⟩ := mem_filter.1 hq
        have := (hmem p hp).2.1
        have := (hmem q hq).2.1
        omega
      have i4 : ({p ∈ E | p.1 + p.2 = c}.image Prod.fst) ∪
          ({p ∈ E | p.1 + p.2 = c}.image Prod.snd) ⊆ U := by
        refine union_subset (fun a ha => ?_) fun a ha => ?_
        · obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
          exact (hmem p (mem_filter.1 hp).1).1.1
        · obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
          exact (hmem p (mem_filter.1 hp).1).1.2
      have i5 := card_le_card i4
      rw [card_union_of_disjoint i3, i1, i2] at i5
      omega
  -- pairs of edges with one difference
  have s2 : 2 * #{k ∈ E ×ˢ E | k.1.2 - k.1.1 = k.2.2 - k.2.1} ≤
      2 * θ * #E + 2 * #U * #W := by
    refine two_mul_card_same_le (filter_subset _ _) (fun p => p.2 - p.1) (fun p hp hW => ?_)
      fun c => ?_
    · by_contra hc
      refine hW (mem_filter.2 ⟨hp, (hmem p hp).2.2, .inr ?_⟩)
      rw [edgeLoad_false, hdiff, abs_of_pos (sub_pos.2 (hmem p hp).2.1)]
      exact (not_le.1 hc).le
    · refine Nat.mul_le_mul_left 2 (card_le_card_of_injOn Prod.fst (fun p hp => ?_)
        fun p hp q hq e => ?_)
      · exact (hmem p (mem_filter.1 hp).1).1.1
      · have hp := (mem_filter.1 (mem_coe.1 hp)).2
        have hq := (mem_filter.1 (mem_coe.1 hq)).2
        exact Prod.ext e (by omega)
  -- the ordered heavy pairs
  let O : Finset (ℤ × ℤ) := {p ∈ U ×ˢ U | IsHeavyEdge G U θ p.1 p.2}
  have o1 : 2 * #W ≤ #O := by
    have j1 : #(W.image Prod.swap) = #W := card_image_of_injective _ Prod.swap_injective
    have j2 : Disjoint W (W.image Prod.swap) := by
      rw [disjoint_left]
      intro p hp hp'
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp'
      exact lt_asymm (hmem _ (mem_filter.1 hp).1).2.1 (hmem _ (mem_filter.1 hq).1).2.1
    have j3 : W ∪ W.image Prod.swap ⊆ O := by
      refine union_subset (fun p hp => ?_) fun p hp => ?_
      · obtain ⟨hp, hh⟩ := mem_filter.1 hp
        exact mem_filter.2 ⟨mem_product.2 (hmem p hp).1, hh⟩
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
        obtain ⟨hq, hh⟩ := mem_filter.1 hq
        exact mem_filter.2 ⟨mem_product.2 (hmem q hq).1.symm, isHeavyEdge_symm hh⟩
    have := card_le_card j3
    rw [card_union_of_disjoint j2, j1] at this
    omega
  have o2 : #{p ∈ O | p.2 ∈ X} ≤ Δ * #X := by
    refine card_le_mul_card_image_of_maps_to (f := Prod.snd) (fun p hp => (mem_filter.1 hp).2) Δ
      fun a ha => (le_trans ?_ (h.degree a (hXU ha)))
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq e => ?_)
      (U.finite_toSet.subset fun y hy => hy.1)
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨h3, h4⟩ := mem_filter.1 (mem_filter.1 h1).1
      exact ⟨(mem_product.1 h3).1, h2 ▸ h4.1.symm⟩
    · exact Prod.ext e ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm)
  have o3 : #{p ∈ O | p.2 ∉ X} ≤ k * #U := by
    refine card_le_mul_card_image_of_maps_to (f := Prod.fst)
      (fun p hp => (mem_product.1 (mem_filter.1 (mem_filter.1 hp).1).1).1) k fun y hy => ?_
    -- the remaining heavy neighbours of `y`
    let N : Finset ℤ := {z ∈ U \ X | IsHeavyEdge G U θ y z}
    have n1 : #{p ∈ {p ∈ O | p.2 ∉ X} | p.1 = y} ≤ #N := by
      refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) fun p hp q hq e => ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hp)
        obtain ⟨h1, h3⟩ := mem_filter.1 h1
        obtain ⟨h1, h4⟩ := mem_filter.1 h1
        exact mem_coe.2 (mem_filter.2 ⟨mem_sdiff.2 ⟨(mem_product.1 h1).2, h3⟩, h2 ▸ h4⟩)
      · exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) e
    have n2 : y ∉ N := fun hyN => (mem_filter.1 hyN).2.1.ne rfl
    have n3 := hno (insert y N) (insert_subset hy fun z hz =>
      (mem_sdiff.1 (mem_filter.1 hz).1).1) (by
        rw [coe_insert, SimpleGraph.isClique_insert]
        refine ⟨fun a ha b hb hab => ?_, fun z hz _ => (mem_filter.1 hz).2.1⟩
        obtain ⟨ha, ha'⟩ := mem_filter.1 (mem_coe.1 ha)
        obtain ⟨hb, hb'⟩ := mem_filter.1 (mem_coe.1 hb)
        exact hclose a ha b hb hab y (isHeavyEdge_symm ha') hb')
    rw [card_insert_of_notMem n2] at n3
    exact n1.trans (by omega)
  have o4 : #{p ∈ O | p.2 ∈ X} + #{p ∈ O | p.2 ∉ X} = #O := card_filter_add_card_filter_not _
  -- put the counts together
  have c1 := two_mul_four_sets_le h hQ
  have e1 : {k ∈ edgePairs G U ×ˢ edgePairs G U | k.1.1 + k.1.2 = k.2.1 + k.2.2}.ncard =
      #{k ∈ E ×ˢ E | k.1.1 + k.1.2 = k.2.1 + k.2.2} := by
    rw [hE, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  have e2 : {k ∈ edgePairs G U ×ˢ edgePairs G U | k.1.2 - k.1.1 = k.2.2 - k.2.1}.ncard =
      #{k ∈ E ×ˢ E | k.1.2 - k.1.1 = k.2.2 - k.2.1} := by
    rw [hE, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  have e3 := two_mul_ncard_edgePairs_le h
  rw [e1, e2] at c1
  rw [hE, Set.ncard_coe_finset] at c1 e3
  have c2 := four_set_count_sum hU
  generalize {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U}.ncard = N at c1 c2
  generalize 1 + t₄ + 2 * Δ + 2 * t₃ = B at *
  have c3 : 2 * #W ≤ #U * k + x * Δ := by
    have := Nat.mul_le_mul_left Δ hXx
    rw [mul_comm (#U), mul_comm x]
    omega
  have c4 : 8 * N ≤ 8 * Q + (4 * θ + 12 * B) * (#U * Δ) + 3 * #U * (#U * k + x * Δ) := by
    have d1 := Nat.mul_le_mul_left (4 * θ + 12 * B) e3
    have d2 := Nat.mul_le_mul_left (3 * #U) c3
    nlinarith
  have c5 := Nat.mul_le_mul_left (2 * M) c4
  rw [← mul_assoc, show 2 * M * 8 = 16 * M by ring] at c5
  omega

/-- **A large final leaf contains a large clique**, with explicit conditions. Here `n` is the number
of live sites, `θ` is the heaviness threshold and `x` bounds the number of deletions. -/
theorem exists_clique_of_mem_leavesT {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) (hM : P.live ⊆ Finset.Icc 1 M) (hθ : 0 < θ)
    (hx : 297 * #P.live ^ 2 * L ^ 4 < 2 * θ ^ 2 * (x + 1))
    (hn : 2 * M * L * (4 * θ + 8588 * L ^ 2) + 6 * M * (#P.live * k + x * L)
      + 4 * M * (#P.live - 1) < #P.live * (#P.live - 1) ^ 2) :
    ∃ s ⊆ P.live, P.graph.IsClique (s : Set ℕ) ∧ k + 1 < #s := by
  classical
  obtain ⟨R, hR⟩ := exists_isStopped_of_mem_leavesT (by omega) hP
  have hU : leafLive P ⊆ Finset.Icc 1 (M : ℤ) := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hy
    have := mem_Icc.1 (hM ha)
    rw [Nat.castEmbedding_apply, mem_Icc]
    omega
  have hc : #(leafLive P) = #P.live := card_map _
  have hB : 1 + 16 * L ^ 2 + 2 * L + 2 * (8 * L ^ 2) ≤ 33 * L ^ 2 := by nlinarith
  obtain ⟨s, hs, hcl, hk⟩ := exists_clique_of_isStopped (k := k) (x := x) hR hU
    (ncard_edgeFree_four_le hL hP) hθ (by
      rw [hc]
      calc _ ≤ 9 * (#P.live * L) ^ 2 * (2 * (33 * L ^ 2)) := by gcongr
        _ = 2 * (297 * #P.live ^ 2 * L ^ 4) := by ring
        _ < 2 * (2 * θ ^ 2 * (x + 1)) := by omega
        _ = _ := by ring) (by
      rw [hc]
      have h0 : 0 < #P.live := Nat.pos_of_ne_zero fun e => by simp [e] at hn
      generalize #P.live = n at *
      generalize n - 1 = j at *
      calc _ ≤ 2 * M * (8 * (1024 * n * L ^ 3) + (4 * θ + 12 * (33 * L ^ 2)) * (n * L)
            + 3 * n * (n * k + x * L)) + 4 * M * (n * j) := by gcongr
        _ = n * (2 * M * L * (4 * θ + 8588 * L ^ 2) + 6 * M * (n * k + x * L) + 4 * M * j) := by
          ring
        _ < n * (n * j ^ 2) := Nat.mul_lt_mul_of_pos_left hn h0
        _ = _ := by ring)
  obtain ⟨s', hs', rfl⟩ := subset_map_iff.1 hs
  refine ⟨s', hs', fun a ha b hb hab => ?_, by rwa [card_map] at hk⟩
  have := hcl (mem_coe.2 (mem_map_of_mem Nat.castEmbedding ha))
    (mem_coe.2 (mem_map_of_mem Nat.castEmbedding hb)) (by simpa using hab)
  exact (SimpleGraph.map_adj_apply (f := (Nat.castEmbedding : ℕ ↪ ℤ))).1 this

/-- **Asymptotic form.** A final leaf with `n` live sites in `[1, M]` has a clique with at least
`(n² / M + 2) / 6 - ε` vertices, once `L` is large in terms of `ε` and a bound `C` for `n² / M`. -/
theorem exists_large_clique_of_mem_leavesT (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ M : ℕ, L ^ 15 ≤ M → ∀ (A : Finset ℕ),
      ∀ P ∈ leavesT A (Thresholds.final L), P.live ⊆ Finset.Icc 1 M → P.live.Nonempty →
      (#P.live : ℝ) ^ 2 ≤ C * M →
      ∃ s ⊆ P.live, P.graph.IsClique (s : Set ℕ) ∧
        ((#P.live : ℝ) ^ 2 / M + 2) / 6 - ε ≤ #s := by
  set K : ℝ := 8592 + 446 * C / ε ^ 2 + 2 * (C + 1) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨max 1024 ⌈(K / (2 * ε)) ^ 2⌉₊, fun L hL M hLM A P hP hM hne hCn => ?_⟩
  have hL1 : 1024 ≤ L := (le_max_left _ _).trans hL
  have hL2 : (K / (2 * ε)) ^ 2 ≤ L :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  have hn1 : 1 ≤ #P.live := hne.card_pos
  set t : ℝ := ((#P.live : ℝ) ^ 2 / M + 2) / 6 - ε with ht
  -- a single vertex is enough when the bound is at most one
  rcases le_or_gt t 1 with ht1 | ht1
  · obtain ⟨a, ha⟩ := hne
    exact ⟨{a}, singleton_subset_iff.2 ha, by simp, by simpa using ht1⟩
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLM' : (L : ℝ) ^ 15 ≤ M := by exact_mod_cast hLM
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hLM'
  obtain ⟨m, hm0, hmM⟩ : ∃ m : ℝ, 0 < m ∧ m ^ 2 = M :=
    ⟨√M, Real.sqrt_pos.2 hM0, Real.sq_sqrt hM0.le⟩
  have hn1' : (1 : ℝ) ≤ #P.live := by exact_mod_cast hn1
  -- the choice of the parameters
  have hceil : 2 ≤ ⌈t⌉₊ := Nat.lt_ceil.2 (by simpa using ht1)
  obtain ⟨k, hk⟩ : ∃ k, ⌈t⌉₊ = k + 2 := ⟨⌈t⌉₊ - 2, by omega⟩
  have hk1 : (k : ℝ) < t - 1 := by
    have := Nat.ceil_lt_add_one (zero_lt_one.trans ht1).le
    rw [hk] at this
    push_cast at this
    linarith
  have hk2 : t ≤ k + 2 := by
    have := Nat.le_ceil t
    rw [hk] at this
    exact_mod_cast this
  set θ : ℕ := ⌈ε * m / L⌉₊ with hθdef
  have hθ1 : ε * m ≤ θ * L := (div_le_iff₀ (by linarith)).1 (Nat.le_ceil _)
  have hθ0 : 0 < θ := Nat.ceil_pos.2 (by positivity)
  have hθ2 : (θ : ℝ) * L ≤ ε * m + L := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ ε * m / L by positivity)).le
    calc (θ : ℝ) * L ≤ (ε * m / L + 1) * L := by gcongr
      _ = _ := by field_simp
  set x : ℕ := ⌊(297 * (#P.live : ℝ) ^ 2 * L ^ 4) / (2 * θ ^ 2)⌋₊ with hxdef
  have hθ0' : (0 : ℝ) < θ := by exact_mod_cast hθ0
  have hx1 : 297 * (#P.live : ℝ) ^ 2 * L ^ 4 < 2 * θ ^ 2 * (x + 1) := by
    have := (div_lt_iff₀ (by positivity)).1
      (Nat.lt_floor_add_one ((297 * (#P.live : ℝ) ^ 2 * L ^ 4) / (2 * θ ^ 2)))
    linarith
  have hx2 : (x : ℝ) * (2 * θ ^ 2) ≤ 297 * (#P.live : ℝ) ^ 2 * L ^ 4 :=
    (le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity))
  -- `r = L⁷ / √M` is small
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r * m = (L : ℝ) ^ 7 := ⟨L ^ 7 / m, by field_simp⟩
  have hr0 : 0 < r := pos_of_mul_pos_left (hr ▸ by positivity) hm0.le
  have hr1 : r ^ 2 * L ≤ 1 := by
    have e : r ^ 2 * L * m ^ 2 = L ^ 15 := by
      calc _ = (r * m) ^ 2 * L := by ring
        _ = _ := by rw [hr]; ring
    have : r ^ 2 * L * m ^ 2 ≤ 1 * m ^ 2 := by rw [e, hmM]; linarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hrK : r * K ≤ 2 * ε := by
    have h1 : (r * (K / (2 * ε))) ^ 2 ≤ 1 := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hL2 (by positivity)).trans hr1
    have h2 : r * (K / (2 * ε)) ≤ 1 :=
      (sq_le_one_iff₀ (by positivity)).1 h1
    rw [← mul_div_assoc, div_le_one (by positivity)] at h2
    exact h2
  set n : ℝ := (#P.live : ℝ) with hndef
  have hv : 6 * (m ^ 2 * (k : ℝ)) < n ^ 2 - 4 * m ^ 2 - 6 * ε * m ^ 2 := by
    have h1 : m ^ 2 * (n ^ 2 / M) = n ^ 2 := by rw [hmM]; field_simp
    have h2 := mul_lt_mul_of_pos_left hk1 (show 0 < m ^ 2 by positivity)
    rw [ht] at h2
    linarith
  have hnm : 2 * m ≤ n := by
    have : 0 ≤ m ^ 2 * (k : ℝ) := by positivity
    have h3 : 0 < ε * m ^ 2 := by positivity
    exact le_of_sq_le_sq (by nlinarith) (by linarith)
  have hnC : n ≤ (C + 1) * m := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc n ^ 2 ≤ C * m ^ 2 := by rw [hmM]; exact hCn
      _ ≤ (C + 1) ^ 2 * m ^ 2 := by gcongr; nlinarith
      _ = _ := by ring
  have p1 : (L : ℝ) ≤ r * m := by rw [hr]; exact le_self_pow₀ hL0 (by norm_num)
  have p3 : (L : ℝ) ^ 3 ≤ r * m := by rw [hr]; exact pow_le_pow_right₀ hL0 (by norm_num)
  -- the light labels
  have q1 : 2 * L * (4 * θ + 8588 * (L : ℝ) ^ 2) ≤ n * (4 * ε + 8592 * r) := by
    have h1 : 0 ≤ 4 * ε + 8592 * r := by positivity
    have h2 := mul_le_mul_of_nonneg_right hnm h1
    nlinarith
  -- the deletions
  have q2 : 6 * ((x : ℝ) * L) ≤ n * (446 * C / ε ^ 2 * r) := by
    have h1 : (x : ℝ) * (2 * (ε * m) ^ 2) ≤ 297 * (C * m ^ 2) * L ^ 6 := by
      calc (x : ℝ) * (2 * (ε * m) ^ 2) ≤ (x : ℝ) * (2 * (θ * L) ^ 2) := by gcongr
        _ = (x : ℝ) * (2 * θ ^ 2) * L ^ 2 := by ring
        _ ≤ 297 * n ^ 2 * L ^ 4 * L ^ 2 := by gcongr
        _ ≤ 297 * (C * m ^ 2) * L ^ 4 * L ^ 2 := by rw [hmM]; gcongr
        _ = _ := by ring
    have h2 : (x : ℝ) * (2 * ε ^ 2) ≤ 297 * C * L ^ 6 := by
      refine le_of_mul_le_mul_right ?_ (show 0 < m ^ 2 by positivity)
      linarith
    have h3 : 6 * ((x : ℝ) * L) * ε ^ 2 ≤ 891 * C * (r * m) := by
      rw [hr]
      have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 3 * (L : ℝ) by positivity)
      linarith
    have h4 : 891 * C * (r * m) ≤ 446 * C * r * n := by
      have := mul_le_mul_of_nonneg_left hnm (show 0 ≤ C * r by positivity)
      have : 0 ≤ C * r * n := by positivity
      linarith
    rw [show n * (446 * C / ε ^ 2 * r) = 446 * C * r * n / ε ^ 2 by ring,
      le_div_iff₀ (by positivity)]
    exact h3.trans h4
  have q3 : 2 * n ≤ m ^ 2 * (2 * (C + 1) * r) := by
    have h1 : 1 ≤ r * m := hL0.trans p1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (C + 1) * m by positivity)
    linarith
  have key : 2 * m ^ 2 * L * (4 * θ + 8588 * (L : ℝ) ^ 2) + 6 * m ^ 2 * (n * k + x * L)
      + 4 * m ^ 2 * (n - 1) < n * (n - 1) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add q1 q2) (show 0 ≤ m ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hrK (show 0 ≤ m ^ 2 * n by positivity)
    have h3 := mul_lt_mul_of_pos_left hv (show 0 < n by linarith)
    have h4 := mul_le_mul_of_nonneg_left q3 (show 0 ≤ n by linarith)
    rw [hK] at h2
    have h5 : 0 < m ^ 2 := by positivity
    linarith
  obtain ⟨s, hs, hcl, hsk⟩ := exists_clique_of_mem_leavesT (k := k) (x := x) (θ := θ) hL1 hP hM hθ0
    (by rw [← Nat.cast_lt (α := ℝ)]; push_cast; exact hx1) (by
      rw [hmM, hndef] at key
      rw [← Nat.cast_lt (α := ℝ)]
      push_cast [Nat.cast_sub hn1]
      exact key)
  refine ⟨s, hs, hcl, hk2.trans ?_⟩
  exact_mod_cast hsk

end ErdosSwarm.Erdos530HPerfect
