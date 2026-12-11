import ErdosSwarm.Erdos530Gap.RefinementRules

/-!
# Counting yes answers and quadruples in the graph refinement for Erdős #530

This is the accounting in §1 of
`experiments/erdos530/upper-canonical-deletion/NOTES.md`. Edges lost on a
step have a removed endpoint. A discarded triple meets a removed vertex or
contains a newly inserted edge. These two charges bound the total insertions,
including constraints that do not survive to the leaf. The initial containers
come from the one-step construction of [Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap

open Finset Refinement Refinement.Accounting

private lemma card_biUnion_bound {α : Type*} [DecidableEq α] {S : Finset α}
    {f : α → Faces} {d : ℕ} (h : ∀ p ∈ S, (f p).card ≤ d) :
    (S.biUnion f).card ≤ S.card * d := calc
  _ ≤ ∑ p ∈ S, (f p).card := card_biUnion_le
  _ ≤ ∑ _ ∈ S, d := sum_le_sum h
  _ = _ := by simp

/-- Charge a discarded edge to a removed vertex, and a discarded triple to a
removed vertex or a newly inserted edge. The three degree caps apply before pruning. -/
theorem prune_insertion_bounds {s : State} {fixed D : Finset ℕ} {E T : Faces}
    {de dt dp : ℕ} (huE : Uniform (s.edges ∪ E) s.live 2)
    (huT : Uniform (s.triples ∪ T) s.live 3) (ha : Avoids (s.triples ∪ T) s.edges)
    (hfE : Disjoint s.edges E) (hfT : Disjoint s.triples T)
    (he : Bounded (s.edges ∪ E) 1 de) (ht : Bounded (s.triples ∪ T) 1 dt)
    (hp : Bounded (s.triples ∪ T) 2 dp) :
    let s' := prune s fixed D E T
    s.edges.card + E.card ≤ s'.edges.card + D.card * de ∧
    s.triples.card + T.card ≤ s'.triples.card + D.card * dt + E.card * dp := by
  let s' := prune s fixed D E T
  let edges := s.edges ∪ E
  let triples := s.triples ∪ T
  let atVertex (F : Faces) (x : ℕ) := incident F {x}
  have outside (t : Finset ℕ) (ht : t ⊆ s.live) (hn : ¬t ⊆ s'.live) :
      ∃ x ∈ D, x ∈ t := by
    by_contra! h
    exact hn (fun x hx => mem_sdiff.mpr ⟨ht hx, fun hd => h x hd hx⟩)
  have edgeCover : edges ⊆ s'.edges ∪ D.biUnion (atVertex edges) := by
    intro e he
    by_cases h : e ⊆ s'.live
    · exact mem_union_left _ (mem_filter.mpr ⟨he, h⟩)
    · obtain ⟨x, hx, hxe⟩ := outside e (huE e he).1 h
      exact mem_union_right _ (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨he, singleton_subset_iff.mpr hxe⟩⟩)
  have tripleCover : triples ⊆ (s'.triples ∪ D.biUnion (atVertex triples)) ∪
      E.biUnion (incident triples) := by
    intro t ht
    by_cases hlive : t ⊆ s'.live
    · by_cases hclean : ∀ e ∈ s'.edges, ¬ e ⊆ t
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht, hlive, hclean⟩))
      · push Not at hclean
        obtain ⟨e, he, het⟩ := hclean
        have hnew : e ∈ E := (mem_union.mp (mem_filter.mp he).1).resolve_left
          (fun heOld => ha t ht e heOld het)
        exact mem_union_right _ (mem_biUnion.mpr ⟨e, hnew, mem_filter.mpr ⟨ht, het⟩⟩)
    · obtain ⟨x, hx, hxt⟩ := outside t (huT t ht).1 hlive
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨x, hx, mem_filter.mpr ⟨ht, singleton_subset_iff.mpr hxt⟩⟩))
  have hve : (D.biUnion (atVertex edges)).card ≤ D.card * de :=
    card_biUnion_bound fun x _ => he {x} (card_singleton x)
  have hvt : (D.biUnion (atVertex triples)).card ≤ D.card * dt :=
    card_biUnion_bound fun x _ => ht {x} (card_singleton x)
  have het : (E.biUnion (incident triples)).card ≤ E.card * dp :=
    card_biUnion_bound fun e he' => hp e (huE e (mem_union_right _ he')).2
  constructor
  · calc
      _ = edges.card := (card_union_of_disjoint hfE).symm
      _ ≤ _ := (card_le_card edgeCover).trans (card_union_le _ _)
      _ ≤ _ := Nat.add_le_add_left hve _
  · calc
      _ = triples.card := (card_union_of_disjoint hfT).symm
      _ ≤ _ := (card_le_card tripleCover).trans (card_union_le _ _)
      _ ≤ _ := Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left hvt _)) het

/-- Each effective step spends a vertex or a pair still available as a new edge. -/
private def available (s : State) : Faces := s.live.powersetCard 2 \ s.edges

private def fuel (s : State) := s.live.card + (available s).card

private lemma fuel_decreases {s : State} {l : ℕ} {fixed D : Finset ℕ} {E T : Faces}
    (b : Batch s l D E T) (h : D.Nonempty ∨ E.Nonempty) : fuel (prune s fixed D E T) < fuel s := by
  let s' := prune s fixed D E T
  have hU : s'.live ⊆ s.live := sdiff_subset
  have subset : available s' ⊆ available s := by
    intro e he
    obtain ⟨heU, heG⟩ := mem_sdiff.mp he
    obtain ⟨heU, hcard⟩ := mem_powersetCard.mp heU
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨heU.trans hU, hcard⟩,
      fun hg => heG (mem_filter.mpr ⟨mem_union_left _ hg, heU⟩)⟩
  change s'.live.card + (available s').card < s.live.card + (available s).card
  rcases h with hr | he
  · have hsum : s'.live.card + D.card = s.live.card := card_sdiff_add_card_eq_card b.removed
    have hpos := card_pos.mpr hr
    exact Nat.add_lt_add_of_lt_of_le (by omega) (card_le_card subset)
  · obtain ⟨e, he⟩ := he
    have old : e ∈ available s :=
      mem_sdiff.mpr ⟨mem_powersetCard.mpr (b.edges e he), fun hg => disjoint_left.mp b.freshEdges hg he⟩
    have new : e ∉ available s' := by
      intro h'
      obtain ⟨hm, hn⟩ := mem_sdiff.mp h'
      exact hn (mem_filter.mpr ⟨mem_union_right _ he, (mem_powersetCard.mp hm).1⟩)
    have strict : available s' ⊂ available s := ssubset_of_subset_of_ne subset (fun eq => new (eq ▸ old))
    exact Nat.add_lt_add_of_le_of_lt (card_le_card hU) (card_lt_card strict)

/-- The witnesses are the cumulative numbers of edge and triple insertions.
The live constraints are carried forward to charge them if they disappear later. -/
private def AccountingBound (n l : ℕ) (s : State) (Y : Finset ℕ) : Prop :=
  ∃ g t : ℕ,
    g + 2 * l * s.live.card ≤ 2 * l * n + s.edges.card ∧
    t + 2 * l ^ 2 * s.live.card ≤ 2 * l ^ 2 * n + 2 * l * g + s.triples.card ∧
    l ^ 3 * Y.card + l ^ 2 * s.live.card ≤ l ^ 2 * n + l * g + t

private lemma accounting_after {n l i : ℕ} {s s' : State} {Y : Finset ℕ} {yes : Bool}
    (hs : Invariant s l) (h : AccountingBound n l s Y) (step : Effect s s' l yes) :
    AccountingBound n l s' (if yes then insert i Y else Y) := by
  obtain ⟨fixed, D, E, T, rfl, b, _, cost⟩ := step
  let s' := prune s fixed D E T
  obtain ⟨g, t, hg, ht, hy⟩ := h
  have ha : Avoids (s.triples ∪ T) s.edges := fun t ht =>
    (mem_union.mp ht).elim (hs.avoids t) (b.avoids t)
  obtain ⟨he, htr⟩ := prune_insertion_bounds (fixed := fixed) (D := D)
    (hs.edges.union b.edges) (hs.triples.union b.triples) ha b.freshEdges b.freshTriples
    b.edgeDeg b.tripleDeg b.pairDeg
  have hd : s'.live.card + D.card = s.live.card := card_sdiff_add_card_eq_card b.removed
  change s.edges.card + E.card ≤ s'.edges.card + D.card * (2 * l) at he
  change s.triples.card + T.card ≤ s'.triples.card + D.card * (2 * l ^ 2) + E.card * (2 * l) at htr
  refine ⟨g + E.card, t + T.card, ?_, ?_, ?_⟩
  · change g + E.card + 2 * l * s'.live.card ≤ _
    linarith only [hg, he, congrArg (fun k => 2 * l * k) hd]
  · change t + T.card + 2 * l ^ 2 * s'.live.card ≤ _
    linarith only [ht, htr, congrArg (fun k => 2 * l ^ 2 * k) hd]
  · change l ^ 3 * (if yes = true then insert i Y else Y).card + l ^ 2 * s'.live.card ≤ _
    cases yes
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linarith only [hy, congrArg (fun k => l ^ 2 * k) hd, Nat.zero_le (l ^ 2 * D.card),
        Nat.zero_le (l * E.card), Nat.zero_le T.card]
    · simp only [↓reduceIte]
      linarith only [hy, congrArg (fun k => l ^ 2 * k) hd, cost rfl,
        Nat.mul_le_mul_left (l ^ 3) (card_insert_le i Y)]

private lemma accounting_initial (C : Finset ℕ) (l : ℕ) :
    Invariant ⟨∅, C, ∅, ∅⟩ l := by
  constructor <;> simp [Uniform, Avoids, Bounded, incident]

private lemma run_bounds (C : Finset ℕ) (l : ℕ) (answer : ℕ → Finset ℕ → Bool) (hl : 3 ≤ l)
    (i : ℕ) :
    let r := run C l answer i
    Invariant r.1 l ∧ r.1.live ⊆ C ∧ AccountingBound C.card l r.1 r.2 ∧
      (query r.1 l = none ∨ i + fuel r.1 ≤ steps C) := by
  induction i with
  | zero =>
    refine ⟨accounting_initial C l, Subset.rfl, ⟨0, 0, ?_⟩, Or.inr ?_⟩
    · simp [run]
    · simp [run, fuel, steps, available]
  | succ i ih =>
    rcases hr : run C l answer i with ⟨s, Y⟩
    obtain ⟨hs, hC, hb, hi⟩ : Invariant s l ∧ s.live ⊆ C ∧ AccountingBound C.card l s Y ∧
        (query s l = none ∨ i + fuel s ≤ steps C) := by simpa only [hr] using ih
    cases hq : query s l with
    | none =>
      have hh : query s l = none ∨ i + 1 + fuel s ≤ steps C := Or.inl hq
      simpa only [run, hr, hq] using And.intro hs (And.intro hC (And.intro hb hh))
    | some q =>
      obtain ⟨step⟩ := selection_effect hl hs (hq ▸ selection hs) (answer i q.face)
      have hb' := accounting_after (i := i) hs hb step
      obtain ⟨fixed, D, E, T, heq, b, hp, _⟩ := step
      simp only [run, hr, hq, heq] at hb' ⊢
      refine ⟨b.invariant hs, sdiff_subset.trans hC, hb', Or.inr ?_⟩
      have hbefore := hi.resolve_left (by simp [hq])
      have hafter := fuel_decreases (fixed := fixed) b hp
      omega

/-- The first two rules share the removal budget, and the next two share the
edge-insertion budget. Charging each yes only once gives the coefficient nine. -/
private lemma yes_bound {n l : ℕ} {s : State} {Y : Finset ℕ} (hl : 3 ≤ l)
    (hs : Invariant s l) (h : AccountingBound n l s Y) : l * Y.card ≤ 9 * n := by
  obtain ⟨g, t, hg, ht, hy⟩ := h
  have he := card_mul_width_le hs.edges hs.edgeDeg
  have htr := card_mul_width_le hs.triples hs.tripleDeg
  have hG : g ≤ 2 * n * l := by linarith only [hg, he, Nat.zero_le s.edges.card]
  have hT : t ≤ 6 * n * l ^ 2 := by
    linarith only [ht, htr, Nat.zero_le s.triples.card, Nat.mul_le_mul_left (2 * l) hG]
  have hY : l ^ 2 * (l * Y.card) ≤ l ^ 2 * (9 * n) := by
    linarith only [hy, hT, Nat.mul_le_mul_left l hG, Nat.zero_le (l ^ 2 * s.live.card)]
  exact Nat.le_of_mul_le_mul_left hY (by positivity)

/-- Each edge-free quadruple is active or contains a stored triple. This counts
any family of quadruples whose individual supports are independent. -/
theorem terminal_quadruple_bound {s : State} {l : ℕ} (hs : Invariant s l)
    (stop : query s l = none) {F : Faces} (hF : F ⊆ quads s.live)
    (hind : ∀ q ∈ F, s.leaf.graph.IsIndepSet (q : Set ℕ)) :
    4 * F.card ≤ s.live.card * (l ^ 3 + 8 * l ^ 2) := by
  have sel : Selection s l none := stop ▸ selection hs
  have ha : Bounded (active s) 1 (l ^ 3) := by cases sel with | stop h => exact h
  have cover : F ⊆ active s ∪ s.triples.biUnion (incident (quads s.live)) := by
    intro q hq
    by_cases h : ∃ t ∈ s.triples, t ⊆ q
    · obtain ⟨t, ht, htq⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht, mem_filter.mpr ⟨hF hq, htq⟩⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨hF hq, ?_⟩)
      intro u hu huq
      rcases mem_union.mp hu with he | ht
      · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (hs.edges u he).2
        exact hind q hq (huq (mem_insert_self _ _)) (huq (mem_insert_of_mem (mem_singleton_self _)))
          hxy ⟨hxy, he⟩
      · exact h ⟨u, ht, huq⟩
  have hc := (card_le_card cover).trans (card_union_le _ _)
  have hd := card_biUnion_bound (S := s.triples) (f := incident (quads s.live))
    (fun t ht => quads_triple_degree s.live t (hs.triples t ht).2)
  have hA := card_mul_width_le ((quads_uniform s.live).subfamily (active_sub s)) ha
  have hT := card_mul_width_le hs.triples hs.tripleDeg
  linarith only [hc, hd, hA, hT]

/-- Sharing the insertion and removal budgets bounds the number of positive answers
by `9 |C| / l` at every refinement level `l ≥ 3`. -/
theorem follow_yes_bound (C I : Finset ℕ) (l : ℕ) (hl : 3 ≤ l) :
    l * (follow C l I).2.card ≤ 9 * C.card := by
  obtain ⟨hs, _, hb, _⟩ := run_bounds C l (fun _ q => decide (q ⊆ I)) hl (steps C)
  exact yes_bound hl hs hb

/-- At the end of the allotted steps the run has stopped, with its degree
invariants and yes-answer bound. -/
theorem follow_terminal_bounds (C I : Finset ℕ) (l : ℕ) (hl : 3 ≤ l) :
    let r := follow C l I
    Invariant r.1 l ∧ r.1.live ⊆ C ∧ query r.1 l = none ∧ l * r.2.card ≤ 16 * C.card := by
  let r := follow C l I
  obtain ⟨hs, hC, hb, hi⟩ := run_bounds C l (fun _ q => decide (q ⊆ I)) hl (steps C)
  change query r.1 l = none ∨ steps C + fuel r.1 ≤ steps C at hi
  have stop : query r.1 l = none := by
    cases hq : query r.1 l with
    | none => rfl
    | some q =>
      have hz := hi.resolve_left (by simp [hq])
      obtain ⟨step⟩ := selection_effect hl (s := r.1) hs (hq ▸ selection hs) false
      have hlt := fuel_decreases (fixed := step.fixed) step.batch step.progress
      omega
  exact ⟨hs, hC, stop, (yes_bound hl hs hb).trans (Nat.mul_le_mul_right _ (by decide : 9 ≤ 16))⟩

/-- The five-rule run uses at most `16 |C| / l` yes answers. In the resulting
leaf, double counting active quadruples and the triples on an independent
set bounds all of its additive quadruples. -/
theorem refinement_accounting (C I : Finset ℕ) (l : ℕ) (hl : 3 ≤ l) :
    (hI : I ⊆ C) → (hsid : IsSidon (I : Set ℕ)) →
    let r := follow C l I
    l * r.2.card ≤ 16 * C.card ∧
      ∀ J ⊆ r.1.live, r.1.leaf.graph.IsIndepSet (J : Set ℕ) →
        4 * (additiveQuadruples J).card ≤ C.card * (l ^ 3 + 8 * l ^ 2) := by
  intro _ _
  obtain ⟨hs, hC, stop, hy⟩ := follow_terminal_bounds C I l hl
  refine ⟨hy, fun J hJ hind => ?_⟩
  rw [← card_quads]
  exact (terminal_quadruple_bound hs stop (quads_mono hJ)
    (fun q hq => hind.mono ((quads_uniform J) q hq).1)).trans
    (Nat.mul_le_mul_right _ (card_le_card hC))

end ErdosSwarm.Erdos530Gap
