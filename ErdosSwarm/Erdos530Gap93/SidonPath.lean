import ErdosSwarm.Erdos530Gap93.Replay
import ErdosSwarm.Erdos530Gap93.Rules

/-!
# Erdős #530, 93/100 plan R1: a Sidon set follows the generalized refinement

The generalized run `runT C th answer` of `Data.lean` uses five separate minimum degrees. A
Sidon set `I ⊆ C` that answers every query by containment never contains a stored edge, a
stored triple or an active quadruple, so when it contains a query face it avoids every face of
that query's link. This is the path invariant of `Erdos530Gap/RefinementPath.lean`. Its
transition step uses only the five eligible families and the widths `1, 2, 1, 2, 1`, never the
degree thresholds, so the same proof covers every threshold tuple, including zero thresholds.
The invariant lemmas of `RefinementPath.lean` are private; the ones needed are restated here
with the queries of `queryT`.

* `runT_path_prefix`: after every number `i` of steps, the recorded set lies in `I`, `I` lies
  in the recorded and live sets, both lie in `C`, they are disjoint, and `I` minus the recorded
  set is independent in the leaf graph.
* `followT_path`: the same for the terminal state, for every threshold tuple.
* `final_path`: the `path` field of `FinalRules`, at `Thresholds.final L`.
* `follow_path`: at `Thresholds.ordinary l` this is the containment and independence part of
  `refinement_path` for Gap103's run, without its hypothesis `3 ≤ l`.
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement
  (State Query Faces LinkAction advance chooseQuery active steps follow)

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

/-- The degree threshold plays no role: any eligible face of a forbidden family gives a
query whose link is forbidden once the face lies in `I`. -/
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

/-- Every query of `queryT`, for every threshold tuple. -/
private lemma queryT_spec {C I : Finset ℕ} {s : State} {th : Thresholds} {q : Query}
    (hs : PathInvariant C I s) (hsid : IsSidon (I : Set ℕ))
    (hq : queryT s th = some q) : QuerySpec s I q := by
  unfold queryT at hq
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

private lemma runT_invariant (C I : Finset ℕ) (th : Thresholds) (i : ℕ) (hI : I ⊆ C)
    (hsid : IsSidon (I : Set ℕ)) :
    PathInvariant C I (runT C th (fun _ f => decide (f ⊆ I)) i).1 := by
  induction i with
  | zero =>
    exact ⟨by simpa [runT] using hI, by simp [runT], by simp [runT],
      forbidden_empty _ _, forbidden_empty _ _⟩
  | succ i ih =>
    rcases hr : runT C th (fun _ f => decide (f ⊆ I)) i with ⟨s, Y⟩
    rw [hr] at ih
    cases hq : queryT s th with
    | none => simpa only [runT, hr, hq] using ih
    | some q =>
      simp only [runT, hr, hq]
      exact advance_invariant ih (queryT_spec ih hsid hq)

/-- No two points of `I` are adjacent in the leaf graph of a state whose stored edges all
leave `I`. -/
private lemma PathInvariant.indep {C I : Finset ℕ} {s : State} (hs : PathInvariant C I s)
    (J : Finset ℕ) (hJ : J ⊆ I) : s.leaf.graph.IsIndepSet (J : Set ℕ) := by
  intro x hx y hy _ hadj
  exact (hs.edges {x, y} hadj.2).2
    (insert_subset_iff.mpr ⟨hJ hx, singleton_subset_iff.mpr (hJ hy)⟩)

/-- R1, prefix form. For every threshold tuple and every number `i` of steps, the state of the
run answered by containment in a Sidon set `I ⊆ C` records only points of `I`, keeps every point
of `I` recorded or live, keeps both sets inside `C` and disjoint, and has no edge inside
`I` minus the recorded set. -/
theorem runT_path_prefix {C I : Finset ℕ} (th : Thresholds) (i : ℕ) (hI : I ⊆ C)
    (hsid : IsSidon (I : Set ℕ)) :
    let s := (runT C th (fun _ f => decide (f ⊆ I)) i).1
    s.fixed ⊆ I ∧ I ⊆ s.fixed ∪ s.live ∧ s.fixed ∪ s.live ⊆ C ∧ Disjoint s.fixed s.live ∧
      s.leaf.graph.IsIndepSet ((I \ s.fixed : Finset ℕ) : Set ℕ) := by
  have hs := runT_invariant C I th i hI hsid
  exact ⟨(runT_replay_prefix C th I i).1, hs.covers, hs.inside, hs.disjoint,
    hs.indep _ sdiff_subset⟩

/-- R1 for the terminal state of the generalized run, for every threshold tuple. -/
theorem followT_path {C I : Finset ℕ} (th : Thresholds) (hI : I ⊆ C)
    (hsid : IsSidon (I : Set ℕ)) :
    let P := (followT C th I).1.leaf
    P.fixed ⊆ I ∧ I ⊆ P.fixed ∪ P.live ∧ P.fixed ∪ P.live ⊆ C ∧ Disjoint P.fixed P.live ∧
      P.graph.IsIndepSet ((I \ P.fixed : Finset ℕ) : Set ℕ) :=
  runT_path_prefix th (steps C) hI hsid

/-- The `path` field of `FinalRules`, at the final thresholds `(L, 2L, 8L², 16L², 1024L³)`. -/
theorem final_path {C I : Finset ℕ} {L : ℕ} (hI : I ⊆ C) (hs : IsSidon (I : Set ℕ)) :
    let P := (followT C (Thresholds.final L) I).1.leaf
    P.fixed ⊆ I ∧ I ⊆ P.fixed ∪ P.live ∧ P.graph.IsIndepSet ((I \ P.fixed : Finset ℕ) : Set ℕ) :=
  let h := followT_path (Thresholds.final L) hI hs
  ⟨h.1, h.2.1, h.2.2.2.2⟩

/-- At the ordinary thresholds R0 turns R1 into the containment and independence part of
`refinement_path` for the accepted run, for every level `l`. -/
theorem follow_path {C I : Finset ℕ} (l : ℕ) (hI : I ⊆ C) (hsid : IsSidon (I : Set ℕ)) :
    let P := (follow C l I).1.leaf
    P.fixed ⊆ I ∧ I ⊆ P.fixed ∪ P.live ∧ P.fixed ∪ P.live ⊆ C ∧ Disjoint P.fixed P.live ∧
      P.graph.IsIndepSet ((I \ P.fixed : Finset ℕ) : Set ℕ) := by
  rw [← followT_ordinary]
  exact followT_path (Thresholds.ordinary l) hI hsid

end ErdosSwarm.Erdos530Gap93
