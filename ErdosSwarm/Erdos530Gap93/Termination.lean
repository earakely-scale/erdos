import ErdosSwarm.Erdos530Gap93.Data
import ErdosSwarm.Erdos530Gap96.LeafDegree

/-!
# Termination and terminal degrees for the five-threshold refinement

In Lemma 5 of `experiments/erdos530/upper-slope-threshold/NOTES.md`, each effective
query removes a live vertex or adds a previously absent live pair to the graph. The
number of live vertices plus the number of available pairs therefore drops. A pair
queried in a stored triple or active quadruple is fresh because its positive incidence
count supplies a face that contains it and avoids the stored edges.

This gives termination for any answers, with only the two pair thresholds positive.
At termination all five incidence tests have failed. Specializing the first test to
the final thresholds gives the degree field of `FinalRules`. For the initial Sidon
containers, see [Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset ErdosSwarm.Erdos530Gap Refinement Refinement.Accounting
open scoped Classical

/-- The stored edges and triples are live pairs and triples, and each stored triple
avoids every stored edge. -/
structure StoredFaces (s : State) : Prop where
  edges : Uniform s.edges s.live 2
  triples : Uniform s.triples s.live 3
  avoids : Avoids s.triples s.edges

private def linkWidth : LinkAction → ℕ
  | .removeVertices => 1
  | .insertEdges => 2
  | .insertTriples => 3

private structure SelectedFace (s : State) (q : Query) : Prop where
  live : q.face ⊆ s.live
  width : q.face.card = 1 ∨ q.face.card = 2 ∧ q.face ∉ s.edges
  link : Uniform q.link s.live (linkWidth q.action)

private theorem selected_of_choose {s : State} {F : Faces} {k d : ℕ} {a : LinkAction}
    {q : Query} (hu : Uniform F s.live (k + linkWidth a))
    (hk : k = 1 ∨ k = 2 ∧ 0 < d ∧ Avoids F s.edges)
    (h : chooseQuery s F k d a = some q) : SelectedFace s q := by
  unfold chooseQuery at h
  dsimp only at h
  split at h
  next hex =>
    cases Option.some.inj h
    obtain ⟨hm, hdeg⟩ := mem_filter.mp (Classical.choose_spec hex)
    obtain ⟨hlive, hsize⟩ := mem_powersetCard.mp hm
    refine ⟨hlive, ?_, ?_⟩
    · rcases hk with hk | ⟨hk, hd, ha⟩
      · exact Or.inl (hsize.trans hk)
      · obtain ⟨t, ht⟩ := card_pos.mp (hd.trans_le hdeg)
        obtain ⟨ht, hpt⟩ := mem_filter.mp ht
        exact Or.inr ⟨hsize.trans hk, fun he => ha t ht _ he hpt⟩
    · simpa only [links, incident, hsize, Nat.add_sub_cancel_left] using
        hu.links (p := Classical.choose hex)
  next => contradiction

private theorem selected_of_queryT {th : Thresholds} {s : State} {q : Query}
    (ht : 0 < th.pairTriples) (ha : 0 < th.pairActive) (hs : StoredFaces s)
    (hq : queryT s th = some q) : SelectedFace s q := by
  have hu := (quads_uniform s.live).subfamily (active_sub s)
  have hav : Avoids (active s) s.edges :=
    fun t h e he => active_avoids s t h e (mem_union_left _ he)
  obtain ⟨o, ho, he⟩ := List.exists_of_findSome?_eq_some hq
  change o = some q at he
  subst o
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with h | h | h | h | h
  · exact selected_of_choose hs.edges (Or.inl rfl) h.symm
  · exact selected_of_choose hs.triples (Or.inr ⟨rfl, ht, hs.avoids⟩) h.symm
  · exact selected_of_choose hs.triples (Or.inl rfl) h.symm
  · exact selected_of_choose hu (Or.inr ⟨rfl, ha, hav⟩) h.symm
  · exact selected_of_choose hu (Or.inl rfl) h.symm

private theorem stored_prune {s : State} (hs : StoredFaces s) (fixed D : Finset ℕ)
    {E T : Faces} (he : Uniform E s.live 2) (ht : Uniform T s.live 3) :
    StoredFaces (prune s fixed D E T) := by
  refine ⟨?_, ?_, fun t h => (mem_filter.mp h).2.2⟩
  · intro e h
    obtain ⟨hm, hlive⟩ := mem_filter.mp h
    exact ⟨hlive, ((hs.edges.union he) e hm).2⟩
  · intro t h
    obtain ⟨hm, hlive, _⟩ := mem_filter.mp h
    exact ⟨hlive, ((hs.triples.union ht) t hm).2⟩

private def availablePairs (s : State) := s.live.powersetCard 2 \ s.edges

private def fuel (s : State) := s.live.card + (availablePairs s).card

private theorem fuel_prune_lt (s : State) (fixed D : Finset ℕ) (E T : Faces)
    (h : (∃ x ∈ s.live, x ∈ D) ∨ ∃ p ∈ availablePairs s, p ∈ E) :
    fuel (prune s fixed D E T) < fuel s := by
  let s' := prune s fixed D E T
  have hlive : s'.live ⊆ s.live := sdiff_subset
  have hpairs : availablePairs s' ⊆ availablePairs s := by
    intro p hp
    obtain ⟨hpl, hnew⟩ := mem_sdiff.mp hp
    obtain ⟨hpl, htwo⟩ := mem_powersetCard.mp hpl
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hpl.trans hlive, htwo⟩,
      fun he => hnew (mem_filter.mpr ⟨mem_union_left _ he, hpl⟩)⟩
  change s'.live.card + (availablePairs s').card < s.live.card + (availablePairs s).card
  rcases h with ⟨x, hx, hD⟩ | ⟨p, hp, hE⟩
  · have hx' : x ∉ s'.live := fun hh => (mem_sdiff.mp hh).2 hD
    have hlt := ssubset_of_subset_of_ne hlive (fun heq => hx' (heq ▸ hx))
    exact Nat.add_lt_add_of_lt_of_le (card_lt_card hlt) (card_le_card hpairs)
  · have hp' : p ∉ availablePairs s' := by
      intro h'
      obtain ⟨hl, hn⟩ := mem_sdiff.mp h'
      exact hn (mem_filter.mpr ⟨mem_union_right _ hE, (mem_powersetCard.mp hl).1⟩)
    have hlt := ssubset_of_subset_of_ne hpairs (fun heq => hp' (heq ▸ hp))
    exact Nat.add_lt_add_of_le_of_lt (card_le_card hlive) (card_lt_card hlt)

private theorem advance_progress {s : State} {q : Query} (hs : StoredFaces s)
    (hq : SelectedFace s q) (yes : Bool) :
    StoredFaces (advance s q yes) ∧ fuel (advance s q yes) < fuel s := by
  obtain ⟨p, K, a⟩ := q
  obtain ⟨hlive, hwidth, hlink⟩ := hq
  change p ⊆ s.live at hlive
  change p.card = 1 ∨ p.card = 2 ∧ p ∉ s.edges at hwidth
  have hpos : p.Nonempty := card_pos.mp (by rcases hwidth with h | ⟨h, _⟩ <;> omega)
  obtain ⟨x, hx⟩ := hpos
  have remove (fixed D : Finset ℕ) (hD : p ⊆ D) {E T : Faces}
      (he : Uniform E s.live 2) (ht : Uniform T s.live 3) :
      StoredFaces (prune s fixed D E T) ∧ fuel (prune s fixed D E T) < fuel s :=
    ⟨stored_prune hs fixed D he ht, fuel_prune_lt s fixed D E T (Or.inl ⟨x, hlive hx, hD hx⟩)⟩
  have emp (k : ℕ) : Uniform ∅ s.live k := by simp [Uniform]
  cases yes with
  | false =>
    by_cases h1 : p.card = 1
    · simpa only [advance, prune, Bool.false_eq_true, ↓reduceIte, h1] using
        remove s.fixed p Subset.rfl (emp 2) (emp 3)
    · obtain ⟨h2, hfresh⟩ := hwidth.resolve_left h1
      have he : Uniform {p} s.live 2 := by simpa [Uniform] using And.intro hlive h2
      have hp : p ∈ availablePairs s := mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hlive, h2⟩, hfresh⟩
      simpa only [advance, prune, Bool.false_eq_true, ↓reduceIte, h1] using
        And.intro (stored_prune hs s.fixed ∅ he (emp 3))
          (fuel_prune_lt s s.fixed ∅ {p} ∅ (Or.inr ⟨p, hp, mem_singleton_self p⟩))
  | true =>
    cases a with
    | removeVertices => exact remove _ _ subset_union_left (emp 2) (emp 3)
    | insertEdges => exact remove _ _ Subset.rfl hlink (emp 3)
    | insertTriples => exact remove _ _ Subset.rfl (emp 2) hlink

private theorem runT_progress (C : Finset ℕ) (th : Thresholds) (answer : ℕ → Finset ℕ → Bool)
    (ht : 0 < th.pairTriples) (ha : 0 < th.pairActive) (i : ℕ) :
    let s := (runT C th answer i).1
    StoredFaces s ∧ (queryT s th = none ∨ i + fuel s ≤ steps C) := by
  induction i with
  | zero =>
    refine ⟨⟨?_, ?_, ?_⟩, Or.inr ?_⟩
    · simp [runT, Uniform]
    · simp [runT, Uniform]
    · simp [runT, Avoids]
    · simp [runT, fuel, availablePairs, steps]
  | succ i ih =>
    dsimp only at ih ⊢
    rcases hr : runT C th answer i with ⟨s, Y⟩
    rw [hr] at ih
    dsimp only at ih
    obtain ⟨hs, hi⟩ := ih
    cases hq : queryT s th with
    | none =>
      simpa only [runT, hr, hq] using
        And.intro hs (Or.inl hq : queryT s th = none ∨ i + 1 + fuel s ≤ steps C)
    | some q =>
      obtain ⟨hs', hlt⟩ := advance_progress hs (selected_of_queryT ht ha hs hq) (answer i q.face)
      have hle := hi.resolve_left (by simp [hq])
      simp only [runT, hr, hq]
      exact ⟨hs', Or.inr (by omega)⟩

/-- At every prefix, the stored families consist of live edges and triples, and the
stored triples avoid the stored edges. -/
theorem runT_storedFaces (C : Finset ℕ) (th : Thresholds) (answer : ℕ → Finset ℕ → Bool)
    (ht : 0 < th.pairTriples) (ha : 0 < th.pairActive) (i : ℕ) :
    StoredFaces (runT C th answer i).1 :=
  (runT_progress C th answer ht ha i).1

/-- The generalized refinement stops within one step per initial vertex and pair. -/
theorem runT_terminates (C : Finset ℕ) (th : Thresholds) (answer : ℕ → Finset ℕ → Bool)
    (ht : 0 < th.pairTriples) (ha : 0 < th.pairActive) :
    queryT (runT C th answer (steps C)).1 th = none := by
  let s := (runT C th answer (steps C)).1
  obtain ⟨hs, h⟩ := runT_progress C th answer ht ha (steps C)
  change queryT s th = none ∨ steps C + fuel s ≤ steps C at h
  cases hq : queryT s th with
  | none => rfl
  | some q =>
    have hz := h.resolve_left (by simp [hq])
    have hlt := (advance_progress hs (selected_of_queryT ht ha hs hq) false).2
    change fuel (advance s q false) < fuel s at hlt
    omega

private theorem bounded_of_missed {s : State} {F : Faces} {k d u : ℕ} {a : LinkAction}
    (hu : Uniform F s.live u) (h : chooseQuery s F k d a = none) : Bounded F k d := by
  intro p hp
  by_contra! hlarge
  obtain ⟨t, ht⟩ := card_pos.mp (Nat.zero_lt_of_lt hlarge)
  obtain ⟨ht, hpt⟩ := mem_filter.mp ht
  have hex : ((s.live.powersetCard k).filter fun v => d ≤ (incident F v).card).Nonempty :=
    ⟨p, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hpt.trans (hu t ht).1, hp⟩, hlarge.le⟩⟩
  unfold chooseQuery at h
  dsimp only at h
  split at h
  · contradiction
  · contradiction

/-- Each of the five incidence degrees is bounded by the threshold of its own rule. -/
theorem runT_terminal_bounds (C : Finset ℕ) (th : Thresholds) (answer : ℕ → Finset ℕ → Bool)
    (ht : 0 < th.pairTriples) (ha : 0 < th.pairActive) :
    let s := (runT C th answer (steps C)).1
    Bounded s.edges 1 th.vertexEdges ∧ Bounded s.triples 2 th.pairTriples ∧
      Bounded s.triples 1 th.vertexTriples ∧ Bounded (active s) 2 th.pairActive ∧
      Bounded (active s) 1 th.vertexActive := by
  let s := (runT C th answer (steps C)).1
  have hs := runT_storedFaces C th answer ht ha (steps C)
  have hu := (quads_uniform s.live).subfamily (active_sub s)
  have stop : queryT s th = none := runT_terminates C th answer ht ha
  rw [queryT, List.findSome?_eq_none_iff] at stop
  simp only [List.forall_mem_cons, id_eq] at stop
  obtain ⟨h₁, h₂, h₃, h₄, h₅, _⟩ := stop
  exact ⟨bounded_of_missed hs.edges h₁, bounded_of_missed hs.triples h₂,
    bounded_of_missed hs.triples h₃, bounded_of_missed hu h₄, bounded_of_missed hu h₅⟩

/-- The maximum degree of the live graph at the final thresholds, as used in Lemma 5. -/
theorem final_degree {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) :
    ∀ v ∈ P.live, (P.live.filter (P.graph.Adj v)).card ≤ L := by
  obtain ⟨I, _, rfl⟩ := mem_image.mp hP
  have hpos : 0 < L := by omega
  have h := runT_terminal_bounds C (Thresholds.final L) (fun _ f => decide (f ⊆ I))
    (by dsimp [Thresholds.final]; positivity) (by dsimp [Thresholds.final]; positivity)
  exact fun v _ => Erdos530Gap96.live_degree_le_of_bounded _ h.1 v

end ErdosSwarm.Erdos530Gap93
