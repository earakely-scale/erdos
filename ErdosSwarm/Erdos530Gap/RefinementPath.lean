import ErdosSwarm.Erdos530Gap.Queries

/-!
# Following a Sidon set through the five refinement rules

A Sidon set following the run contains no stored edge, stored triple or active
quadruple. When it contains a query face, it therefore avoids every face in
that query's link. This is the path invariant in §1 of
`experiments/erdos530/upper-canonical-deletion/NOTES.md`.
-/

namespace ErdosSwarm.Erdos530Gap

open Finset Refinement

private def Forbidden (I : Finset ℕ) (size : ℕ) (family : Faces) : Prop :=
  ∀ t ∈ family, t.card = size ∧ ¬ t ⊆ I

private structure PathInvariant (C I : Finset ℕ) (s : State) : Prop where
  covers : I ⊆ s.fixed ∪ s.live
  inside : s.fixed ∪ s.live ⊆ C
  disjoint : Disjoint s.fixed s.live
  edges : Forbidden I 2 s.edges
  triples : Forbidden I 3 s.triples

private lemma active_forbidden {s : State} {I : Finset ℕ} (hsid : IsSidon (I : Set ℕ)) :
    Forbidden I 4 (active s) := by
  intro t ht
  obtain ⟨⟨a, b, c, d⟩, hq, rfl⟩ := mem_image.mp (mem_filter.mp ht).1
  obtain ⟨_, _, _, _, hab, hbc, hcd, hsum⟩ := mem_additiveQuadruples.mp hq
  constructor
  · simp [card_insert_of_notMem, hab.ne, hbc.ne, hcd.ne, (hab.trans hbc).ne,
      (hbc.trans hcd).ne, ((hab.trans hbc).trans hcd).ne]
  · intro h
    obtain ⟨ha, hb, hc, hd⟩ := (show a ∈ I ∧ b ∈ I ∧ c ∈ I ∧ d ∈ I by
      simpa only [insert_subset_iff, singleton_subset_iff] using h)
    rcases hsid a ha b hb d hd c hc hsum with h | h
    · exact hab.ne h.1
    · exact (hab.trans hbc).ne h.1

private def linkSize : LinkAction → ℕ
  | .removeVertices => 1
  | .insertEdges => 2
  | .insertTriples => 3

private structure QuerySpec (s : State) (I : Finset ℕ) (q : Query) : Prop where
  live : q.face ⊆ s.live
  width : q.face.card = 1 ∨ q.face.card = 2
  link : q.face ⊆ I → Forbidden I (linkSize q.action) q.link

private lemma chooseQuery_spec {s : State} {I : Finset ℕ} {family : Faces}
    {width degree : ℕ} {action : LinkAction} {q : Query}
    (hq : chooseQuery s family width degree action = some q) (hw : width = 1 ∨ width = 2)
    (hf : Forbidden I (width + linkSize action) family) : QuerySpec s I q := by
  classical
  unfold chooseQuery at hq
  dsimp only at hq
  split at hq
  next h =>
    cases Option.some.inj hq
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp (mem_filter.mp (Classical.choose_spec h)).1
    refine ⟨hsub, hw.imp (hcard.trans ·) (hcard.trans ·), ?_⟩
    intro hI t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    obtain ⟨hu, hqu⟩ := mem_filter.mp hu
    obtain ⟨hsize, hforbid⟩ := hf u hu
    refine ⟨by simp [card_sdiff_of_subset hqu, hsize, hcard], ?_⟩
    intro hdiff
    exact hforbid (sdiff_union_of_subset hqu ▸ union_subset hdiff hI)
  next => contradiction

private lemma query_spec {C I : Finset ℕ} {s : State} {l : ℕ} {q : Query}
    (hs : PathInvariant C I s) (hsid : IsSidon (I : Set ℕ))
    (hq : query s l = some q) : QuerySpec s I q := by
  unfold query at hq
  obtain ⟨o, ho, heq⟩ := List.exists_of_findSome?_eq_some hq
  change o = some q at heq
  subst o
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with h | h | h | h | h
  · exact chooseQuery_spec h.symm (Or.inl rfl) hs.edges
  · exact chooseQuery_spec h.symm (Or.inr rfl) hs.triples
  · exact chooseQuery_spec h.symm (Or.inl rfl) hs.triples
  · exact chooseQuery_spec h.symm (Or.inr rfl) (active_forbidden hsid)
  · exact chooseQuery_spec h.symm (Or.inl rfl) (active_forbidden hsid)

private lemma forbidden_empty (I : Finset ℕ) (n : ℕ) : Forbidden I n ∅ := by
  simp [Forbidden]

private lemma forbidden_of_subset_union {I : Finset ℕ} {n : ℕ} {F A B : Faces}
    (hA : Forbidden I n A) (hB : Forbidden I n B) (hF : F ⊆ A ∪ B) : Forbidden I n F :=
  fun t ht => (mem_union.mp (hF ht)).elim (hA t) (hB t)

/-- A transition may discard any constraints. Its removals from `I` must be recorded,
and the newly inserted constraints must have the same meaning as the old ones. -/
private lemma invariant_after {C I : Finset ℕ} {s s' : State} (hs : PathInvariant C I s)
    (record remove : Finset ℕ) (edges triples : Faces)
    (hr : record ⊆ s.live) (hd : record ⊆ remove) (hi : I ∩ remove ⊆ record)
    (he : Forbidden I 2 edges) (ht : Forbidden I 3 triples)
    (hfixed : s'.fixed = s.fixed ∪ record) (hlive : s'.live = s.live \ remove)
    (hedges : s'.edges ⊆ s.edges ∪ edges) (htriples : s'.triples ⊆ s.triples ∪ triples) :
    PathInvariant C I s' := by
  refine ⟨?_, ?_, ?_, forbidden_of_subset_union hs.edges he hedges,
    forbidden_of_subset_union hs.triples ht htriples⟩
  · rw [hfixed, hlive]
    intro x hx
    by_cases hx' : x ∈ remove
    · exact mem_union_left _ (mem_union_right _ (hi (mem_inter.mpr ⟨hx, hx'⟩)))
    · rcases mem_union.mp (hs.covers hx) with hf | hl
      · exact mem_union_left _ (mem_union_left _ hf)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hl, hx'⟩)
  · rw [hfixed, hlive]
    have hL : s.live ⊆ C := subset_union_right.trans hs.inside
    exact union_subset (union_subset (subset_union_left.trans hs.inside) (hr.trans hL))
      (sdiff_subset.trans hL)
  · rw [hfixed, hlive, disjoint_left]
    intro x hx hx'
    obtain ⟨hL, hD⟩ := mem_sdiff.mp hx'
    exact (mem_union.mp hx).elim (fun hf => disjoint_left.mp hs.disjoint hf hL)
      (fun h => hD (hd h))

private lemma disjoint_of_forbidden_singleton {I t : Finset ℕ}
    (hc : t.card = 1) (hn : ¬ t ⊆ I) : Disjoint I t := by
  obtain ⟨v, rfl⟩ := card_eq_one.mp hc
  simpa using hn

/-- In rules 1 and 2 every linked face is a singleton outside `I`. -/
private lemma remove_link_safe {I face : Finset ℕ} {link : Faces} (h : Forbidden I 1 link) :
    I ∩ (face ∪ link.biUnion id) ⊆ face := by
  intro x hx
  obtain ⟨hxI, hxR⟩ := mem_inter.mp hx
  rcases mem_union.mp hxR with hface | hlink
  · exact hface
  · obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hlink
    obtain ⟨hc, hn⟩ := h t ht
    exact (disjoint_left.mp (disjoint_of_forbidden_singleton hc hn) hxI hxt).elim

private lemma advance_invariant {C I : Finset ℕ} {s : State} {q : Query}
    (hs : PathInvariant C I s) (hq : QuerySpec s I q) :
    PathInvariant C I (advance s q (decide (q.face ⊆ I))) := by
  obtain ⟨face, link, act⟩ := q
  change PathInvariant C I (advance s ⟨face, link, act⟩ (decide (face ⊆ I)))
  by_cases hy : face ⊆ I
  · rw [decide_eq_true hy]
    have hlink := hq.link hy
    cases act with
    | removeVertices =>
      exact invariant_after hs face (face ∪ link.biUnion id) ∅ ∅ hq.live subset_union_left
        (remove_link_safe hlink) (forbidden_empty _ _) (forbidden_empty _ _) rfl rfl
        (filter_subset _ _) (filter_subset _ _)
    | insertEdges =>
      exact invariant_after hs face face link ∅ hq.live Subset.rfl inter_subset_right
        hlink (forbidden_empty _ _) rfl rfl (filter_subset _ _) (filter_subset _ _)
    | insertTriples =>
      exact invariant_after hs face face ∅ link hq.live Subset.rfl inter_subset_right
        (forbidden_empty _ _) hlink rfl rfl (filter_subset _ _) (filter_subset _ _)
  · rw [decide_eq_false hy]
    by_cases h1 : face.card = 1
    · have hrem := disjoint_of_forbidden_singleton h1 hy
      apply invariant_after hs ∅ face ∅ ∅ (empty_subset _) (empty_subset _)
        (disjoint_iff_inter_eq_empty.mp hrem).le (forbidden_empty _ _) (forbidden_empty _ _)
      all_goals simp only [advance, Bool.false_eq_true, ↓reduceIte, h1, union_empty]
      all_goals apply filter_subset
    · have he : Forbidden I 2 {face} := by
        intro t ht
        obtain rfl := mem_singleton.mp ht
        exact ⟨hq.width.resolve_left h1, hy⟩
      apply invariant_after hs ∅ ∅ {face} ∅ (empty_subset _) Subset.rfl inter_subset_right
        he (forbidden_empty _ _)
      all_goals simp only [advance, Bool.false_eq_true, ↓reduceIte, h1, union_empty]
      all_goals apply filter_subset

/-- Only the current step can add an index, and it does so exactly when an actual
query receives a yes answer. -/
private lemma mem_indices_succ {C : Finset ℕ} {l i j : ℕ} {answer : ℕ → Finset ℕ → Bool} :
    j ∈ (run C l answer (i + 1)).2 ↔ j ∈ (run C l answer i).2 ∨
      j = i ∧ ∃ q, query (run C l answer i).1 l = some q ∧ answer i q.face = true := by
  rcases hr : run C l answer i with ⟨s, Y⟩
  cases hq : query s l with
  | none => simp [run, hr, hq]
  | some q => cases ha : answer i q.face <;> simp [run, hr, hq, ha, or_comm]

private lemma indices_subset_range (C : Finset ℕ) (l : ℕ) (answer : ℕ → Finset ℕ → Bool)
    (i : ℕ) : (run C l answer i).2 ⊆ range i := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    intro j hj
    rcases mem_indices_succ.mp hj with h | ⟨rfl, _⟩
    · exact mem_range.mpr ((mem_range.mp (ih h)).trans (Nat.lt_succ_self i))
    · exact mem_range.mpr (Nat.lt_succ_self _)

/-- Any set of indices agreeing with the recorded prefix reconstructs that whole run. -/
private lemma replay (C : Finset ℕ) (l : ℕ) (answer : ℕ → Finset ℕ → Bool)
    (Y : Finset ℕ) (i : ℕ) (hY : ∀ j < i, j ∈ Y ↔ j ∈ (run C l answer i).2) :
    run C l (fun j _ => decide (j ∈ Y)) i = run C l answer i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hprev := ih fun j hj => (hY j (Nat.lt_succ_of_lt hj)).trans (by
      simp only [mem_indices_succ, hj.ne, false_and, or_false])
    have hfresh : i ∉ (run C l answer i).2 :=
      fun hi => (Nat.lt_irrefl i) (mem_range.mp (indices_subset_range C l answer i hi))
    have hnow := hY i (Nat.lt_succ_self i)
    rw [mem_indices_succ] at hnow
    rcases hr : run C l answer i with ⟨s, S⟩
    rw [hr] at hprev hnow hfresh
    cases hq : query s l with
    | none => simp only [run, hprev, hr, hq]
    | some q =>
      have hyes : i ∈ Y ↔ answer i q.face = true := by
        simpa [hq, hfresh] using hnow
      have heq : decide (i ∈ Y) = answer i q.face := by
        cases ha : answer i q.face <;> simp_all
      simp only [run, hprev, hr, hq, heq]

private lemma advance_fixed (s : State) (q : Query) (yes : Bool) :
    (advance s q yes).fixed = if yes then s.fixed ∪ q.face else s.fixed := by
  rfl

private lemma run_invariant (C I : Finset ℕ) (l i : ℕ) (hI : I ⊆ C)
    (hsid : IsSidon (I : Set ℕ)) :
    let r := run C l (fun _ q => decide (q ⊆ I)) i
    PathInvariant C I r.1 ∧ r.1.fixed.card ≤ 2 * r.2.card := by
  let answer := fun (_ : ℕ) (q : Finset ℕ) => decide (q ⊆ I)
  change PathInvariant C I (run C l answer i).1 ∧
    (run C l answer i).1.fixed.card ≤ 2 * (run C l answer i).2.card
  induction i with
  | zero =>
    exact ⟨⟨by simpa [run] using hI, by simp [run], by simp [run],
      forbidden_empty _ _, forbidden_empty _ _⟩, by simp [run]⟩
  | succ i ih =>
    rcases hr : run C l answer i with ⟨s, Y⟩
    obtain ⟨hs, hcard⟩ : PathInvariant C I s ∧ s.fixed.card ≤ 2 * Y.card := by
      simpa only [hr] using ih
    cases hq : query s l with
    | none => simpa only [run, hr, hq] using And.intro hs hcard
    | some q =>
      have spec := query_spec hs hsid hq
      simp only [run, hr, hq]
      refine ⟨advance_invariant hs spec, ?_⟩
      rw [advance_fixed]
      by_cases hy : q.face ⊆ I
      · have fresh : i ∉ Y := by
          have hY := indices_subset_range C l answer i
          rw [hr] at hY
          exact fun hi => (Nat.lt_irrefl i) (mem_range.mp (hY hi))
        simp only [answer, decide_eq_true hy, ↓reduceIte, card_insert_of_notMem fresh]
        have hw : q.face.card ≤ 2 := by rcases spec.width with h | h <;> omega
        exact (card_union_le s.fixed q.face).trans (by omega)
      · simpa only [answer, decide_eq_false hy, Bool.false_eq_true, ↓reduceIte] using hcard

private lemma PathInvariant.leaf_follows {C I : Finset ℕ} {s : State}
    (hs : PathInvariant C I s) : s.leaf.follows I := by
  refine ⟨hs.covers, ?_⟩
  intro x hx y hy _ hadj
  have hxI := (mem_inter.mp (show x ∈ I ∩ s.live from hx)).1
  have hyI := (mem_inter.mp (show y ∈ I ∩ s.live from hy)).1
  exact (hs.edges {x, y} hadj.2).2 (insert_subset_iff.mpr ⟨hxI, singleton_subset_iff.mpr hyI⟩)

/-- A Sidon set follows the leaf reconstructed from its effective yes indices.
Each yes step records at most two points, and the fixed and live sets stay disjoint. -/
theorem refinement_path (C I : Finset ℕ) (l : ℕ) :
    (hl : 3 ≤ l) → (hI : I ⊆ C) → (hsid : IsSidon (I : Set ℕ)) →
    let r := follow C l I
    r.2 ⊆ range (steps C) ∧ decode C l r.2 = r.1.leaf ∧ r.1.leaf.follows I ∧
      r.1.fixed ∪ r.1.live ⊆ C ∧ Disjoint r.1.fixed r.1.live ∧
      r.1.fixed.card ≤ 2 * r.2.card := by
  intro _ hI hsid
  let answer := fun (_ : ℕ) (q : Finset ℕ) => decide (q ⊆ I)
  obtain ⟨hs, hcard⟩ := run_invariant C I l (steps C) hI hsid
  refine ⟨indices_subset_range C l answer _, ?_, hs.leaf_follows, hs.inside, hs.disjoint, hcard⟩
  exact congrArg (fun r : State × Finset ℕ => r.1.leaf)
    (replay C l answer (follow C l I).2 (steps C) (fun _ _ => Iff.rfl))

end ErdosSwarm.Erdos530Gap
