import ErdosSwarm.Erdos530Gap93.FirstLeafSize
import ErdosSwarm.Erdos530Gap93.Termination

/-!
# Quadruples and progressions on subsets of a final leaf for Erdős #530

Lemma 5 of `experiments/erdos530/upper-slope-threshold/NOTES.md` counts active
quadruples and stored triples inside the given subset. An edge and a third
vertex have at most three additive completions. Counting the edges once gives
the energy estimate for ordered three-term progressions, including the constant
progression at zero when the subset contains zero.

The starting Sidon container construction is due to
[Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset ErdosSwarm.Erdos530Gap Refinement Refinement.Accounting
open ErdosSwarm.Erdos530Gap103 (adjacentPairs edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap78 (risingPairs two_mul_card_risingPairs)
open ErdosSwarm.Erdos530Gap96 (progCount progCount_sq_le_of_mem_le)
open scoped Classical

/-- The terminal vertex bounds for active quadruples and stored triples count
edge-free quadruples inside any subset of the leaf. -/
theorem four_mul_final_quadruples_le {C : Finset ℕ} {L : ℕ} (hL : 0 < L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) {X : Finset ℕ} (hX : X ⊆ P.live) :
    4 * (edgeFreeQuadruples P.graph X).card ≤ X.card * (1024 * L ^ 3 + 32 * L ^ 2) := by
  obtain ⟨I, _, rfl⟩ := mem_image.mp hP
  let th := Thresholds.final L
  let answer := fun (_ : ℕ) (f : Finset ℕ) => decide (f ⊆ I)
  have ht : 0 < th.pairTriples := by dsimp [th, Thresholds.final]; positivity
  have ha : 0 < th.pairActive := by dsimp [th, Thresholds.final]; positivity
  have hs := runT_storedFaces C th answer ht ha (steps C)
  obtain ⟨_, _, htriples, _, hactive⟩ := runT_terminal_bounds C th answer ht ha
  rw [card_edgeFreeQuadruples_eq_filter_quads, show 32 * L ^ 2 = 4 * (8 * L ^ 2) by ring]
  exact subset_quadruple_bound_of_degrees hs.edges hs.triples hactive htriples hX
    (filter_subset _ _) fun _ h => (mem_filter.mp h).2

/-- The quadruple field of `FinalRules`. -/
theorem final_quadruples {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) {X : Finset ℕ} (hX : X ⊆ P.live) :
    ((edgeFreeQuadruples P.graph X).card : ℝ) ≤ 1024 * X.card * (L : ℝ) ^ 3 := by
  have coeff : 1024 * L ^ 3 + 32 * L ^ 2 ≤ 4 * (1024 * L ^ 3) := by
    nlinarith only [Nat.mul_le_mul_right (L ^ 2) (show 1 ≤ L by omega)]
  have h := (four_mul_final_quadruples_le (by omega : 0 < L) hP hX).trans
    (Nat.mul_le_mul_left X.card coeff)
  exact_mod_cast (show (edgeFreeQuadruples P.graph X).card ≤ 1024 * X.card * L ^ 3 by
    nlinarith only [h])

/-- A quadruple containing a prescribed pair extends a triple obtained by
choosing a third vertex of `X` outside the pair. -/
private theorem pair_completions_le (X : Finset ℕ) {e : Finset ℕ} (he : e.card = 2) :
    (incident (quads X) e).card ≤ 3 * X.card := by
  have cover : incident (quads X) e ⊆
      (X \ e).biUnion (fun v => incident (quads X) (insert v e)) := by
    intro t ht
    obtain ⟨hq, het⟩ := mem_filter.mp ht
    obtain ⟨htX, hfour⟩ := quads_uniform X t hq
    obtain ⟨v, hv⟩ := sdiff_nonempty_of_card_lt_card (show e.card < t.card by omega)
    obtain ⟨hvt, hve⟩ := mem_sdiff.mp hv
    exact mem_biUnion.mpr ⟨v, mem_sdiff.mpr ⟨htX hvt, hve⟩,
      mem_filter.mpr ⟨hq, insert_subset hvt het⟩⟩
  calc
    _ ≤ (X \ e).card * 3 := (card_le_card cover).trans <|
      card_biUnion_le_card_mul _ _ _ fun v hv => quads_triple_degree X (insert v e)
        (by rw [card_insert_of_notMem (mem_sdiff.mp hv).2, he])
    _ ≤ X.card * 3 := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
    _ = _ := Nat.mul_comm _ _

/-- Count the edge-containing quadruples using each edge in increasing order. -/
theorem additiveQuadruples_le_edgeFree_add_risingPairs (G : SimpleGraph ℕ) (X : Finset ℕ) :
    (additiveQuadruples X).card ≤ (edgeFreeQuadruples G X).card +
      (risingPairs G X).card * (3 * X.card) := by
  let bad := (quads X).filter fun q : Finset ℕ => ¬ G.IsIndepSet (q : Set ℕ)
  let completions := fun p : ℕ × ℕ => incident (quads X) {p.1, p.2}
  have cover : bad ⊆ (risingPairs G X).biUnion completions := by
    intro t ht
    obtain ⟨hq, hbad⟩ := mem_filter.mp ht
    have hsub := (quads_uniform X t hq).1
    have mem_of_edge {a b : ℕ} (ha : a ∈ t) (hb : b ∈ t) (hab : a < b) (hedge : G.Adj a b) :
        t ∈ (risingPairs G X).biUnion completions :=
      mem_biUnion.mpr ⟨(a, b), mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hsub ha, hsub hb⟩, hedge⟩, hab⟩,
        mem_filter.mpr ⟨hq, insert_subset ha (singleton_subset_iff.mpr hb)⟩⟩
    simp only [SimpleGraph.IsIndepSet, Set.Pairwise, not_forall, not_not] at hbad
    obtain ⟨a, ha, b, hb, hne, hab⟩ := hbad
    rcases lt_or_gt_of_ne hne with h | h
    · exact mem_of_edge ha hb h hab
    · exact mem_of_edge hb ha h (G.adj_symm hab)
  calc
    _ = (edgeFreeQuadruples G X).card + bad.card := by
      rw [← card_quads, card_edgeFreeQuadruples_eq_filter_quads]
      exact (card_filter_add_card_filter_not (s := quads X) _).symm
    _ ≤ _ := Nat.add_le_add_left ((card_le_card cover).trans
      (card_biUnion_le_card_mul _ _ _ fun p hp =>
        pair_completions_le X (card_pair (mem_filter.mp hp).2.ne))) _

/-- The ordered progression field of `FinalRules`, by Cauchy–Schwarz over the
midpoints and the two parts of the additive quadruple count. -/
theorem final_progressions {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) {X : Finset ℕ} (hX : X ⊆ P.live)
    {n₀ : ℝ} (hn : (X.card : ℝ) ≤ n₀) (h0 : 1024 * (L : ℝ) ^ 2 ≤ n₀) :
    (progCount X : ℝ) ^ 2 ≤ 39 * n₀ ^ 3 * L := by
  have hn0 : 0 ≤ n₀ := (Nat.cast_nonneg _).trans hn
  have hL1 : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hn1 : 1 ≤ n₀ := by nlinarith only [h0, one_le_pow₀ hL1 (n := 2)]
  have hedges : 2 * (risingPairs P.graph X).card ≤ X.card * L := calc
    _ = (adjacentPairs P.graph X).card := two_mul_card_risingPairs _ _
    _ = ∑ v ∈ X, (X.filter (P.graph.Adj v)).card := by
      simp only [adjacentPairs, card_eq_sum_ones, sum_filter, sum_product]
    _ ≤ ∑ _ ∈ X, L := sum_le_sum fun v hv =>
      (card_le_card (filter_subset_filter _ hX)).trans (final_degree hL hP v (hX hv))
    _ = _ := by simp
  have hedge : ((risingPairs P.graph X).card : ℝ) ≤ n₀ * L / 2 := by
    have h : 2 * ((risingPairs P.graph X).card : ℝ) ≤ X.card * (L : ℝ) := by exact_mod_cast hedges
    linarith only [h.trans (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg L))]
  have hfree : ((edgeFreeQuadruples P.graph X).card : ℝ) ≤ n₀ ^ 2 * L := calc
    _ ≤ 1024 * X.card * (L : ℝ) ^ 3 := final_quadruples hL hP hX
    _ ≤ 1024 * n₀ * (L : ℝ) ^ 3 := by gcongr
    _ = n₀ * (1024 * (L : ℝ) ^ 2) * L := by ring
    _ ≤ n₀ * n₀ * L := by gcongr
    _ = _ := by ring
  have hquads : ((additiveQuadruples X).card : ℝ) ≤ (5 / 2) * n₀ ^ 2 * L := calc
    _ ≤ (edgeFreeQuadruples P.graph X).card +
        ((risingPairs P.graph X).card : ℝ) * (3 * X.card) := by
      exact_mod_cast additiveQuadruples_le_edgeFree_add_risingPairs P.graph X
    _ ≤ n₀ ^ 2 * L + (n₀ * L / 2) * (3 * n₀) := by gcongr
    _ = _ := by ring
  have hsquare : n₀ ^ 2 ≤ n₀ ^ 2 * L := le_mul_of_one_le_right (sq_nonneg n₀) hL1
  have hlinear : n₀ ≤ n₀ ^ 2 * L :=
    (show n₀ ≤ n₀ ^ 2 by nlinarith only [mul_nonneg hn0 (sub_nonneg.mpr hn1)]).trans hsquare
  have henergy : 2 * (X.card : ℝ) ^ 2 + 4 * X.card + 12 * (additiveQuadruples X).card ≤
      39 * n₀ ^ 2 * L := calc
    _ ≤ 2 * n₀ ^ 2 + 4 * n₀ + 12 * ((5 / 2) * n₀ ^ 2 * L) := by gcongr
    _ ≤ _ := by nlinarith only [hsquare, hlinear, mul_nonneg (sq_nonneg n₀) (Nat.cast_nonneg L)]
  calc
    (progCount X : ℝ) ^ 2 ≤ (X.card : ℝ) *
        (2 * (X.card : ℝ) ^ 2 + 4 * X.card + 12 * (additiveQuadruples X).card) := by
      exact_mod_cast progCount_sq_le_of_mem_le (U := X) (M := X.sup id) fun _ h => le_sup (f := id) h
    _ ≤ n₀ * (39 * n₀ ^ 2 * L) := mul_le_mul hn henergy (by positivity) hn0
    _ = _ := by ring

end ErdosSwarm.Erdos530Gap93
