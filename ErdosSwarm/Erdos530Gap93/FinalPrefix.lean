import ErdosSwarm.Erdos530Gap93.Termination
import ErdosSwarm.Erdos530Gap.RefinementCounts

/-!
# Insertion counts for each prefix of the final refinement

Threshold Lemma 5 in `experiments/erdos530/upper-slope-threshold/NOTES.md` charges
newly recorded vertices to removed vertices, inserted edges or inserted triples. A
positive pair query pays for both vertices in the pair. We carry the cumulative counts
through pruning, where each discarded triple meets a removed vertex or a fresh edge.
The missed pair test before a triple insertion caps its old pair degree at `2 * L - 1`.
A triple has at most three additive completions, giving the pre-pruning cap `2 * L + 2`.

The initial containers come from [Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset ErdosSwarm.Erdos530Gap Refinement Refinement.Accounting
open scoped Classical

private structure DegreeBounds (edges triples : Faces) (L : ℕ) : Prop where
  edge : Bounded edges 1 (3 * L)
  triple : Bounded triples 1 (24 * L ^ 2)
  pair : Bounded triples 2 (2 * L + 2)

private def Counts (n L : ℕ) (s : State) : Prop :=
  ∃ g t : ℕ,
    g + 3 * L * s.live.card ≤ 3 * L * n + s.edges.card ∧
    t + 24 * L ^ 2 * s.live.card ≤ 24 * L ^ 2 * n + (2 * L + 2) * g + s.triples.card ∧
    1024 * L ^ 3 * s.fixed.card + 1024 * L ^ 2 * s.live.card ≤
      1024 * L ^ 2 * n + 128 * L * g + t

private def PrefixBound (n L : ℕ) (s : State) : Prop :=
  DegreeBounds s.edges s.triples L ∧ Counts n L s

/-- Add the fresh batches to the running totals. The degree bounds here concern
the two unions, before either deleted vertices or redundant triples are filtered out. -/
private theorem after_prune {s : State} {n L : ℕ} {record D : Finset ℕ} {E T : Faces}
    (hs : StoredFaces s) (before : Counts n L s) (hD : D ⊆ s.live)
    (huE : Uniform E s.live 2) (huT : Uniform T s.live 3) (ha : Avoids T s.edges)
    (hfE : Disjoint s.edges E) (hfT : Disjoint s.triples T)
    (caps : DegreeBounds (s.edges ∪ E) (s.triples ∪ T) L)
    (cost : 1024 * L ^ 3 * record.card ≤ 1024 * L ^ 2 * D.card + 128 * L * E.card + T.card) :
    PrefixBound n L (prune s (s.fixed ∪ record) D E T) := by
  let s' := prune s (s.fixed ∪ record) D E T
  have avoids : Avoids (s.triples ∪ T) s.edges := fun t ht =>
    (mem_union.mp ht).elim (hs.avoids t) (ha t)
  obtain ⟨he, ht⟩ := prune_insertion_bounds (fixed := s.fixed ∪ record) (D := D)
    (hs.edges.union huE) (hs.triples.union huT) avoids hfE hfT caps.edge caps.triple caps.pair
  have live : s'.live.card + D.card = s.live.card := card_sdiff_add_card_eq_card hD
  have fixed : s'.fixed.card ≤ s.fixed.card + record.card := card_union_le _ _
  change s.edges.card + E.card ≤ s'.edges.card + D.card * (3 * L) at he
  change s.triples.card + T.card ≤ s'.triples.card + D.card * (24 * L ^ 2) + E.card * (2 * L + 2) at ht
  obtain ⟨g, t, hg, htr, hrec⟩ := before
  refine ⟨⟨caps.edge.subfamily (filter_subset _ _), caps.triple.subfamily (filter_subset _ _),
    caps.pair.subfamily (filter_subset _ _)⟩, g + E.card, t + T.card, ?_, ?_, ?_⟩
  · change _ + 3 * L * s'.live.card ≤ _ + s'.edges.card
    linarith only [hg, he, congrArg (fun a => 3 * L * a) live]
  · change _ + 24 * L ^ 2 * s'.live.card ≤ _ + s'.triples.card
    linarith only [htr, ht, congrArg (fun a => 24 * L ^ 2 * a) live]
  · change 1024 * L ^ 3 * s'.fixed.card + 1024 * L ^ 2 * s'.live.card ≤ _
    linarith only [hrec, cost, Nat.mul_le_mul_left (1024 * L ^ 3) fixed,
      congrArg (fun a => 1024 * L ^ 2 * a) live]

private theorem remove_step {s : State} {n L : ℕ} (hs : StoredFaces s) (hb : PrefixBound n L s)
    {record D : Finset ℕ} (hD : D ⊆ s.live) (cost : L * record.card ≤ D.card) :
    PrefixBound n L (prune s (s.fixed ∪ record) D ∅ ∅) := by
  apply after_prune hs hb.2 hD (by simp [Uniform]) (by simp [Uniform]) (by simp [Avoids])
    (disjoint_empty_right _) (disjoint_empty_right _) (by simpa using hb.1)
  simp only [card_empty, Nat.mul_zero, Nat.add_zero]
  calc
    1024 * L ^ 3 * record.card = 1024 * L ^ 2 * (L * record.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ cost

private theorem edge_step {s : State} {n L : ℕ} (hs : StoredFaces s) (hb : PrefixBound n L s)
    {record D : Finset ℕ} {E : Faces} (hD : D ⊆ s.live)
    (hu : Uniform E s.live 2) (hf : Disjoint E s.edges)
    (old : Bounded s.edges 1 L) (added : Bounded E 1 (2 * L))
    (cost : 8 * L ^ 2 * record.card ≤ E.card) :
    PrefixBound n L (prune s (s.fixed ∪ record) D E ∅) := by
  have hedge := (old.union added).weaken (show L + 2 * L ≤ 3 * L by omega)
  apply after_prune hs hb.2 hD hu (by simp [Uniform]) (by simp [Avoids]) hf.symm
    (disjoint_empty_right _) ⟨hedge, by simpa using hb.1.triple, by simpa using hb.1.pair⟩
  simp only [card_empty, Nat.add_zero]
  calc
    1024 * L ^ 3 * record.card = 128 * L * (8 * L ^ 2 * record.card) := by ring
    _ ≤ 128 * L * E.card := Nat.mul_le_mul_left _ cost
    _ ≤ _ := Nat.le_add_left _ _

private theorem negative_vertex {s : State} {n L : ℕ} (hs : StoredFaces s) (hb : PrefixBound n L s)
    {p : Finset ℕ} (K : Faces) (a : LinkAction) (live : p ⊆ s.live) (one : p.card = 1) :
    PrefixBound n L (advance s ⟨p, K, a⟩ false) := by
  simpa [advance, prune, one] using
    remove_step hs hb (record := ∅) live (by simp)

private theorem negative_pair {s : State} {n L d : ℕ} {F : Faces} (hs : StoredFaces s)
    (hb : PrefixBound n L s) (hL : 0 < L) {p : Finset ℕ} (a : LinkAction)
    (h : Pick s F 2 d p) (hd : 0 < d) (avoid : Avoids F s.edges) (old : Bounded s.edges 1 L) :
    PrefixBound n L (advance s ⟨p, links F p, a⟩ false) := by
  obtain ⟨t, ht⟩ := card_pos.mp (hd.trans_le h.degree)
  obtain ⟨ht, hp⟩ := mem_filter.mp ht
  have fresh : p ∉ s.edges := fun he => avoid t ht p he hp
  have hu : Uniform {p} s.live 2 := by simpa [Uniform] using And.intro h.live h.size
  have added : Bounded {p} 1 (2 * L) := fun u _ =>
    (card_filter_le _ _).trans (by simp; omega)
  simpa [advance, prune, h.size] using edge_step hs hb (record := ∅) (empty_subset _)
    hu (by simpa using fresh) old added (by simp)

private theorem take_neighbors {s : State} {n L k d : ℕ} {F : Faces} (hs : StoredFaces s)
    (hb : PrefixBound n L s) {p : Finset ℕ} (h : Pick s F k d p)
    (hu : Uniform (links F p) s.live 1) (cost : L * p.card ≤ d) :
    PrefixBound n L (advance s ⟨p, links F p, .removeVertices⟩ true) := by
  let D := p ∪ (links F p).biUnion id
  have hD : D ⊆ s.live := union_subset h.live (biUnion_subset.mpr fun t ht => (hu t ht).1)
  have cover : links F p ⊆ D.powersetCard 1 := fun t ht => mem_powersetCard.mpr
    ⟨(subset_biUnion_of_mem id ht).trans subset_union_right, (hu t ht).2⟩
  apply remove_step hs hb hD
  calc
    L * p.card ≤ d := cost
    _ ≤ (links F p).card := (card_links F p).symm ▸ h.degree
    _ ≤ D.card := (card_le_card cover).trans (by simp)

private theorem after_query {s : State} {n L : ℕ} (hL : 1024 ≤ L) (hs : StoredFaces s)
    (hb : PrefixBound n L s) {q : Query} (hq : queryT s (Thresholds.final L) = some q)
    (yes : Bool) : PrefixBound n L (advance s q yes) := by
  have hpos : 0 < L := by omega
  let good : Option Query → Prop
    | none => True
    | some q => PrefixBound n L (advance s q yes)
  have hu := (quads_uniform s.live).subfamily (active_sub s)
  have h3 := (quads_triple_degree s.live).subfamily (active_sub s)
  have avoidE : Avoids (active s) s.edges := fun t ht e he => active_avoids s t ht e (mem_union_left _ he)
  have avoidT : Avoids (active s) s.triples := fun t ht e he => active_avoids s t ht e (mem_union_right _ he)
  have selected : good (queryT s (Thresholds.final L)) := by
    unfold queryT
    dsimp only [Thresholds.final]
    apply firstRule_cases hs.edges
    · intro p h
      cases yes with
      | false => exact negative_vertex hs hb _ _ h.live h.size
      | true =>
        exact take_neighbors hs hb h (by simpa [h.size] using hs.edges.links (p := p))
          (by simp [h.size])
    intro edges
    have old := edges.weaken (Nat.sub_le ..)
    apply firstRule_cases hs.triples
    · intro p h
      cases yes with
      | false => exact negative_pair hs hb hpos _ h (by omega) hs.avoids old
      | true =>
        exact take_neighbors hs hb h (by simpa [h.size] using hs.triples.links (p := p))
          (by simp [h.size, Nat.mul_comm])
    intro pairs
    apply firstRule_cases hs.triples
    · intro p h
      cases yes with
      | false => exact negative_vertex hs hb _ _ h.live h.size
      | true =>
        apply edge_step hs hb h.live (by simpa [h.size] using hs.triples.links (p := p))
          hs.avoids.links.disjoint old
        · apply bounded_links
          simpa [h.size] using pairs.weaken (Nat.sub_le ..)
        · simpa [h.size, card_links] using h.degree
    intro vertices
    apply firstRule_cases hu
    · intro p h
      cases yes with
      | false => exact negative_pair hs hb hpos _ h (by positivity) avoidE old
      | true =>
        apply edge_step hs hb h.live (by simpa [h.size] using hu.links (p := p))
          avoidE.links.disjoint old
        · apply bounded_links
          simpa [h.size] using h3.weaken (show 3 ≤ 2 * L by omega)
        · rw [h.size, card_links]
          calc
            8 * L ^ 2 * 2 = 16 * L ^ 2 := by ring
            _ ≤ _ := h.degree
    intro activePairs
    apply firstRule_cases hu
    · intro p h
      cases yes with
      | false => exact negative_vertex hs hb _ _ h.live h.size
      | true =>
        have newVertices : Bounded (links (active s) p) 1 (16 * L ^ 2) :=
          bounded_links (by simpa [h.size] using activePairs.weaken (Nat.sub_le ..))
        have newPairs : Bounded (links (active s) p) 2 3 := bounded_links (by simpa [h.size] using h3)
        have capVertex := (vertices.union newVertices).weaken
          (show (8 * L ^ 2 - 1) + 16 * L ^ 2 ≤ 24 * L ^ 2 by omega)
        have capPair := (pairs.union newPairs).weaken (show (2 * L - 1) + 3 ≤ 2 * L + 2 by omega)
        apply after_prune hs hb.2 h.live (by simp [Uniform])
          (by simpa [h.size] using hu.links (p := p)) avoidE.links (disjoint_empty_right _)
          avoidT.links.disjoint.symm ⟨by simpa using hb.1.edge, capVertex, capPair⟩
        simp only [h.size, Nat.mul_one, card_empty, Nat.mul_zero, Nat.add_zero, card_links]
        exact h.degree.trans (Nat.le_add_left _ _)
    exact fun _ => True.intro
  simpa only [hq, good] using selected

/-- Cumulative insertions bound the recorded vertices at every prefix of the
final refinement, for any answers. The witnesses count edge and triple insertions. -/
theorem final_prefix_counts (C : Finset ℕ) (answer : ℕ → Finset ℕ → Bool)
    (L i : ℕ) (hL : 1024 ≤ L) :
    let s := (runT C (Thresholds.final L) answer i).1
    ∃ g t : ℕ,
      g + 3 * L * s.live.card ≤ 3 * L * C.card + s.edges.card ∧
      t + 24 * L ^ 2 * s.live.card ≤ 24 * L ^ 2 * C.card + (2 * L + 2) * g + s.triples.card ∧
      1024 * L ^ 3 * s.fixed.card + 1024 * L ^ 2 * s.live.card ≤
        1024 * L ^ 2 * C.card + 128 * L * g + t := by
  have allPrefixes (j : ℕ) : PrefixBound C.card L (runT C (Thresholds.final L) answer j).1 := by
    induction j with
    | zero =>
      refine ⟨⟨?_, ?_, ?_⟩, 0, 0, ?_⟩ <;> simp [runT, Bounded, incident]
    | succ j ih =>
      have hs := runT_storedFaces C (Thresholds.final L) answer
        (by dsimp [Thresholds.final]; omega) (by dsimp [Thresholds.final]; positivity) j
      rcases hr : runT C (Thresholds.final L) answer j with ⟨s, Y⟩
      rw [hr] at ih hs
      cases hq : queryT s (Thresholds.final L) with
      | none => simpa only [runT, hr, hq] using ih
      | some q => simpa only [runT, hr, hq] using after_query hL hs ih hq (answer j q.face)
  exact (allPrefixes i).2

end ErdosSwarm.Erdos530Gap93
