import ErdosSwarm.Erdos530Gap.RefinementFaces

/-!
# Degree bounds through a graph refinement step

The order of the queries bounds the degrees before each insertion. Taking a
link then adds at most the relevant pre-query codegree at each vertex or pair.
-/

namespace ErdosSwarm.Erdos530Gap.Refinement.Accounting

open Finset

structure Invariant (s : State) (l : ℕ) : Prop where
  edges : Uniform s.edges s.live 2
  triples : Uniform s.triples s.live 3
  avoids : Avoids s.triples s.edges
  edgeDeg : Bounded s.edges 1 (2 * l)
  tripleDeg : Bounded s.triples 1 (2 * l ^ 2)
  pairDeg : Bounded s.triples 2 (2 * l)

structure Pick (s : State) (F : Faces) (k d : ℕ) (p : Finset ℕ) : Prop where
  live : p ⊆ s.live
  size : p.card = k
  degree : d ≤ (incident F p).card

/-- Inspect the first rule. If it misses, each incident count is at most `d - 1`,
including at faces outside the live set, whose incident count is zero. -/
lemma firstRule_cases {s : State} {F : Faces} {k d u : ℕ} {act : LinkAction}
    {tail : List (Option Query)} {R : Option Query → Prop} (hu : Uniform F s.live u)
    (picked : ∀ p, Pick s F k d p → R (some ⟨p, links F p, act⟩))
    (missed : Bounded F k (d - 1) → R (tail.findSome? id)) :
    R ((chooseQuery s F k d act :: tail).findSome? id) := by
  classical
  unfold chooseQuery
  dsimp only
  split
  next h =>
    obtain ⟨hm, hd⟩ := mem_filter.mp (Classical.choose_spec h)
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hm
    exact picked _ ⟨hsub, hcard, hd⟩
  next h =>
    apply missed
    intro p hp
    by_contra! hlarge
    obtain ⟨t, ht⟩ := card_pos.mp (Nat.zero_lt_of_lt hlarge)
    obtain ⟨ht, hpt⟩ := mem_filter.mp ht
    have hd : d ≤ (incident F p).card := by omega
    exact h ⟨p, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hpt.trans (hu t ht).1, hp⟩, hd⟩⟩

private lemma firstRule {s : State} {F : Faces} {k d u : ℕ} {act : LinkAction}
    {tail : List (Option Query)} {R : Option Query → Prop} (hu : Uniform F s.live u)
    (picked : ∀ p, Pick s F k d p → R (some ⟨p, links F p, act⟩))
    (missed : Bounded F k d → R (tail.findSome? id)) :
    R ((chooseQuery s F k d act :: tail).findSome? id) :=
  firstRule_cases hu picked fun hb => missed (hb.weaken (Nat.sub_le ..))

/-- Evidence for the first applicable rule, including the degree tests already passed. -/
inductive Selection (s : State) (l : ℕ) : Option Query → Prop
  | edge {p} (pick : Pick s s.edges 1 l p) :
      Selection s l (some ⟨p, links s.edges p, .removeVertices⟩)
  | triplePair {p} (pick : Pick s s.triples 2 l p) (e : Bounded s.edges 1 l) :
      Selection s l (some ⟨p, links s.triples p, .removeVertices⟩)
  | tripleVertex {p} (pick : Pick s s.triples 1 (l ^ 2) p)
      (e : Bounded s.edges 1 l) (t : Bounded s.triples 2 l) :
      Selection s l (some ⟨p, links s.triples p, .insertEdges⟩)
  | quadPair {p} (pick : Pick s (active s) 2 (l ^ 2) p) (e : Bounded s.edges 1 l) :
      Selection s l (some ⟨p, links (active s) p, .insertEdges⟩)
  | quadVertex {p} (pick : Pick s (active s) 1 (l ^ 3) p)
      (t₁ : Bounded s.triples 1 (l ^ 2)) (t₂ : Bounded s.triples 2 l)
      (a : Bounded (active s) 2 (l ^ 2)) :
      Selection s l (some ⟨p, links (active s) p, .insertTriples⟩)
  | stop (a : Bounded (active s) 1 (l ^ 3)) : Selection s l none

lemma selection {s : State} {l : ℕ} (hs : Invariant s l) : Selection s l (query s l) := by
  have hu := (quads_uniform s.live).subfamily (active_sub s)
  unfold query
  apply firstRule hs.edges (fun _ h => .edge h)
  intro e
  apply firstRule hs.triples (fun _ h => .triplePair h e)
  intro t₂
  apply firstRule hs.triples (fun _ h => .tripleVertex h e t₂)
  intro t₁
  apply firstRule hu (fun _ h => .quadPair h e)
  intro a
  apply firstRule hu (fun _ h => .quadVertex h t₁ t₂ a)
  exact fun h => .stop h

/-- The first query tests the degree of a vertex in the stored graph. -/
lemma edge_degree_of_query_eq_none {s : State} {l : ℕ} (hs : Invariant s l)
    (stop : query s l = none) : Bounded s.edges 1 l :=
  firstRule (R := fun q => q = none → Bounded s.edges 1 l) hs.edges
    (fun _ _ h => by cases h) (fun bound _ => bound) stop

/-- Vertex removal and insertion, followed by discarding invalid constraints.
The arguments record the actual batches before pruning. -/
def prune (s : State) (fixed D : Finset ℕ) (E T : Faces) : State :=
  let U := s.live \ D
  let edges := (s.edges ∪ E).filter (· ⊆ U)
  ⟨fixed, U, edges, (s.triples ∪ T).filter (fun t => t ⊆ U ∧ ∀ e ∈ edges, ¬ e ⊆ t)⟩

structure Batch (s : State) (l : ℕ) (D : Finset ℕ) (E T : Faces) : Prop where
  removed : D ⊆ s.live
  edges : Uniform E s.live 2
  triples : Uniform T s.live 3
  freshEdges : Disjoint s.edges E
  freshTriples : Disjoint s.triples T
  avoids : Avoids T s.edges
  edgeDeg : Bounded (s.edges ∪ E) 1 (2 * l)
  tripleDeg : Bounded (s.triples ∪ T) 1 (2 * l ^ 2)
  pairDeg : Bounded (s.triples ∪ T) 2 (2 * l)

private lemma uniform_empty (U : Finset ℕ) (k : ℕ) : Uniform ∅ U k := by simp [Uniform]

private lemma avoids_empty (E : Faces) : Avoids ∅ E := by simp [Avoids]

private lemma removeBatch {s : State} {l : ℕ} (hs : Invariant s l) {D : Finset ℕ}
    (hD : D ⊆ s.live) : Batch s l D ∅ ∅ :=
  ⟨hD, uniform_empty _ _, uniform_empty _ _, disjoint_empty_right _, disjoint_empty_right _,
    avoids_empty _, by simpa using hs.edgeDeg, by simpa using hs.tripleDeg,
    by simpa using hs.pairDeg⟩

private lemma edgeBatch {s : State} {l : ℕ} (hs : Invariant s l) {D : Finset ℕ} {E : Faces}
    (hD : D ⊆ s.live) (he : Uniform E s.live 2) (hf : Disjoint E s.edges)
    (h₁ : Bounded s.edges 1 l) (h₂ : Bounded E 1 l) : Batch s l D E ∅ :=
  ⟨hD, he, uniform_empty _ _, hf.symm, disjoint_empty_right _, avoids_empty _,
    by simpa [two_mul] using h₁.union h₂, by simpa using hs.tripleDeg, by simpa using hs.pairDeg⟩

private lemma tripleBatch {s : State} {l : ℕ} (hs : Invariant s l) {D : Finset ℕ} {T : Faces}
    (hD : D ⊆ s.live) (ht : Uniform T s.live 3) (hf : Disjoint T s.triples) (ha : Avoids T s.edges)
    (hs₁ : Bounded s.triples 1 (l ^ 2)) (ht₁ : Bounded T 1 (l ^ 2))
    (hs₂ : Bounded s.triples 2 l) (ht₂ : Bounded T 2 l) : Batch s l D ∅ T :=
  ⟨hD, uniform_empty _ _, ht, disjoint_empty_right _, hf.symm, ha, by simpa using hs.edgeDeg,
    by simpa [two_mul] using hs₁.union ht₁, by simpa [two_mul] using hs₂.union ht₂⟩

lemma Batch.invariant {s : State} {l : ℕ} {D fixed : Finset ℕ} {E T : Faces}
    (b : Batch s l D E T) (hs : Invariant s l) : Invariant (prune s fixed D E T) l := by
  refine ⟨?_, ?_, ?_, b.edgeDeg.subfamily (filter_subset _ _),
    b.tripleDeg.subfamily (filter_subset _ _), b.pairDeg.subfamily (filter_subset _ _)⟩
  · intro e he
    obtain ⟨he, hU⟩ := mem_filter.mp he
    exact ⟨hU, ((hs.edges.union b.edges) e he).2⟩
  · intro t ht
    obtain ⟨ht, hU, _⟩ := mem_filter.mp ht
    exact ⟨hU, ((hs.triples.union b.triples) t ht).2⟩
  · intro t ht
    exact (mem_filter.mp ht).2.2

/-- Each effective step consumes a vertex or a previously unused pair. On a yes
answer, its removals and insertions also cover the threshold of its chosen rule. -/
structure Effect (s s' : State) (l : ℕ) (yes : Bool) where
  fixed : Finset ℕ
  D : Finset ℕ
  E : Faces
  T : Faces
  state : s' = prune s fixed D E T
  batch : Batch s l D E T
  progress : D.Nonempty ∨ E.Nonempty
  cost : yes = true → l ^ 3 ≤ l ^ 2 * D.card + l * E.card + T.card

private lemma pick_nonempty {s : State} {F : Faces} {p : Finset ℕ} {k d : ℕ}
    (hp : Pick s F k d p) (hk : 0 < k) : p.Nonempty := card_pos.mp (hp.size ▸ hk)

private lemma rejectVertex {s : State} {l d : ℕ} {p : Finset ℕ} {F : Faces}
    (hs : Invariant s l) (h : Pick s F 1 d p) (act : LinkAction) :
    Nonempty (Effect s (advance s ⟨p, links F p, act⟩ false) l false) := by
  refine ⟨⟨s.fixed, p, ∅, ∅, ?_, removeBatch hs h.live, Or.inl (pick_nonempty h (by decide)), by simp⟩⟩
  simp [advance, prune, h.size]

private lemma rejectPair {s : State} {l d : ℕ} {p : Finset ℕ} {F : Faces}
    (hl : 3 ≤ l) (hd : 0 < d) (hs : Invariant s l) (h : Pick s F 2 d p)
    (ha : Avoids F s.edges) (he : Bounded s.edges 1 l) (act : LinkAction) :
    Nonempty (Effect s (advance s ⟨p, links F p, act⟩ false) l false) := by
  have fresh : p ∉ s.edges := by
    obtain ⟨t, ht⟩ := card_pos.mp (hd.trans_le h.degree)
    obtain ⟨ht, hpt⟩ := mem_filter.mp ht
    exact fun hp => ha t ht p hp hpt
  have hu : Uniform {p} s.live 2 := by simpa [Uniform] using And.intro h.live h.size
  have hb : Bounded {p} 1 l := by
    intro q _
    exact (card_filter_le _ _).trans (by simp; omega)
  refine ⟨⟨s.fixed, ∅, {p}, ∅, ?_, edgeBatch hs (empty_subset _) hu (by simpa using fresh) he hb,
    Or.inr (singleton_nonempty _), by simp⟩⟩
  simp [advance, prune, h.size]

private lemma takeNeighbors {s : State} {l k : ℕ} {p : Finset ℕ} {F : Faces}
    (hs : Invariant s l) (h : Pick s F k l p) (hu : Uniform (links F p) s.live 1) (hk : 0 < k) :
    Nonempty (Effect s (advance s ⟨p, links F p, .removeVertices⟩ true) l true) := by
  let D := p ∪ (links F p).biUnion id
  have hD : D ⊆ s.live := union_subset h.live (biUnion_subset.mpr fun t ht => (hu t ht).1)
  have cover : links F p ⊆ D.powersetCard 1 := by
    intro t ht
    exact mem_powersetCard.mpr ⟨(subset_biUnion_of_mem id ht).trans subset_union_right, (hu t ht).2⟩
  have hn : l ≤ D.card := calc
    l ≤ (links F p).card := (card_links F p).symm ▸ h.degree
    _ ≤ _ := (card_le_card cover).trans (by simp)
  refine ⟨⟨_, D, ∅, ∅, rfl, removeBatch hs hD,
    Or.inl ((pick_nonempty h hk).mono subset_union_left), ?_⟩⟩
  intro _
  simp only [card_empty, Nat.mul_zero, Nat.add_zero, pow_succ l 2]
  exact Nat.mul_le_mul_left _ hn

lemma selection_effect {s : State} {l : ℕ} {q : Query} (hl : 3 ≤ l) (hs : Invariant s l)
    (hsel : Selection s l (some q)) (yes : Bool) : Nonempty (Effect s (advance s q yes) l yes) := by
  have haE : Avoids (active s) s.edges := fun t ht e he => active_avoids s t ht e (mem_union_left _ he)
  have haT : Avoids (active s) s.triples := fun t ht e he => active_avoids s t ht e (mem_union_right _ he)
  have hu := (quads_uniform s.live).subfamily (active_sub s)
  have h₃ := (quads_triple_degree s.live).subfamily (active_sub s)
  cases hsel with
  | @edge p h =>
    cases yes
    · exact rejectVertex hs h _
    · exact takeNeighbors hs h (by simpa [h.size] using hs.edges.links (p := p)) (by decide)
  | @triplePair p h e =>
    cases yes
    · exact rejectPair hl (by omega) hs h hs.avoids e _
    · exact takeNeighbors hs h (by simpa [h.size] using hs.triples.links (p := p)) (by decide)
  | @tripleVertex p h e t =>
    cases yes
    · exact rejectVertex hs h _
    · have b := edgeBatch hs h.live (by simpa [h.size] using hs.triples.links (p := p))
          (hs.avoids.links.disjoint) e (bounded_links (p := p) (by simpa [h.size] using t))
      refine ⟨⟨_, _, _, _, rfl, b, Or.inl (pick_nonempty h (by decide)), ?_⟩⟩
      intro _
      have hc := Nat.mul_le_mul_left l h.degree
      rw [card_links]
      nlinarith
  | @quadPair p h e =>
    cases yes
    · exact rejectPair hl (by positivity) hs h haE e _
    · have b := edgeBatch hs h.live (by simpa [h.size] using hu.links (p := p))
          haE.links.disjoint e (bounded_links (p := p) (by simpa [h.size] using h₃.weaken hl))
      refine ⟨⟨_, _, _, _, rfl, b, Or.inl (pick_nonempty h (by decide)), ?_⟩⟩
      intro _
      have hc := Nat.mul_le_mul_left l h.degree
      rw [card_links]
      nlinarith
  | @quadVertex p h t₁ t₂ a =>
    cases yes
    · exact rejectVertex hs h _
    · have b := tripleBatch hs h.live (by simpa [h.size] using hu.links (p := p))
          haT.links.disjoint haE.links t₁ (bounded_links (p := p) (by simpa [h.size] using a))
          t₂ (bounded_links (p := p) (by simpa [h.size] using h₃.weaken hl))
      refine ⟨⟨_, _, _, _, rfl, b, Or.inl (pick_nonempty h (by decide)), ?_⟩⟩
      intro _
      rw [card_links]
      exact h.degree.trans (Nat.le_add_left _ _)

end ErdosSwarm.Erdos530Gap.Refinement.Accounting
