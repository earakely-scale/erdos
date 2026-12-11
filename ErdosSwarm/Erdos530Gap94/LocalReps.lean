import ErdosSwarm.Erdos530Gap.RefinementCounts
import ErdosSwarm.Erdos530Gap103.IncidenceDiscard
import ErdosSwarm.Erdos530Gap94.Data
import ErdosSwarm.Erdos530Gap96.RepBounds

/-!
# Representation counts in a terminal leaf for Erdős #530

Section 1 of `experiments/erdos530/upper-sharper-threshold/NOTES.md` bounds
the size of a matching of pairs with the same sum or difference. Two distinct
pairs form an edge-free additive quadruple. If a stored triple makes it
inactive, the triple contains one full pair and a point of the other pair.
The terminal pair queries bound both kinds of incidences.

The five-rule refinement is in `experiments/erdos530/upper-canonical-deletion/NOTES.md`
§1. The earlier Sidon container construction is due to
[Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset ErdosSwarm.Erdos530Gap Refinement Refinement.Accounting
open ErdosSwarm.Erdos530Gap103 (leaves)
open ErdosSwarm.Erdos530Gap96 (diffCount sumCount sumStarts)
open scoped Classical

/-- If a query misses, each live face of the queried size has degree strictly below
the threshold. -/
theorem incident_lt_of_chooseQuery_eq_none {s : State} {F : Faces} {k d : ℕ} {a : LinkAction}
    (h : chooseQuery s F k d a = none) {p : Finset ℕ} (hp : p ⊆ s.live) (hk : p.card = k) :
    (incident F p).card < d := by
  classical
  by_contra! hlarge
  have hex : ((s.live.powersetCard k).filter fun q => d ≤ (incident F q).card).Nonempty :=
    ⟨p, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hp, hk⟩, hlarge⟩⟩
  unfold chooseQuery at h
  dsimp only at h
  split at h
  · cases h
  · contradiction

/-- The second and fourth queries test the pair degrees of the two families. -/
private lemma terminal_pair_degrees {s : State} {L : ℕ} (stop : query s L = none)
    {p : Finset ℕ} (hp : p ⊆ s.live) (hk : p.card = 2) :
    (incident s.triples p).card < L ∧ (incident (active s) p).card < L ^ 2 := by
  rw [query, List.findSome?_eq_none_iff] at stop
  exact ⟨incident_lt_of_chooseQuery_eq_none
      (stop (chooseQuery s s.triples 2 L .removeVertices) (by simp)) hp hk,
    incident_lt_of_chooseQuery_eq_none
      (stop (chooseQuery s (active s) 2 (L ^ 2) .insertEdges) (by simp)) hp hk⟩

private lemma active_or_triple {s : State} (hedges : Uniform s.edges s.live 2)
    {S q : Finset ℕ} (hind : s.leaf.graph.IsIndepSet (S : Set ℕ))
    (hqS : q ⊆ S) (hq : q ∈ quads s.live) :
    q ∈ active s ∨ ∃ t ∈ s.triples, t ⊆ q := by
  classical
  by_cases ht : ∃ t ∈ s.triples, t ⊆ q
  · exact Or.inr ht
  refine Or.inl (mem_filter.mpr ⟨hq, ?_⟩)
  intro e he heq
  rcases mem_union.mp he with hedge | htriple
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hedges _ hedge).2
    exact hind (hqS (heq (mem_insert_self _ _)))
      (hqS (heq (mem_insert_of_mem (mem_singleton_self _)))) hab ⟨hab, hedge⟩
  · exact ht ⟨e, htriple, heq⟩

/-- A three-element subset of a union of two pairs contains one whole pair. -/
private lemma pair_subset_of_triple {p q t : Finset ℕ} (hp : p.card = 2) (hq : q.card = 2)
    (ht : t.card = 3) (hsub : t ⊆ p ∪ q) : p ⊆ t ∨ q ⊆ t := by
  classical
  by_contra! hn
  have small {u : Finset ℕ} (hu : u.card = 2) (h : ¬ u ⊆ t) : (u ∩ t).card < 2 := by
    by_contra! htwo
    have he := eq_of_subset_of_card_le (inter_subset_left (s₁ := u) (s₂ := t)) (hu ▸ htwo)
    exact h (he ▸ inter_subset_right)
  have cover : t ⊆ (p ∩ t) ∪ (q ∩ t) := by
    intro v hv
    rcases mem_union.mp (hsub hv) with hpv | hqv
    · exact mem_union_left _ (mem_inter.mpr ⟨hpv, hv⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hqv, hv⟩)
  have hc := (card_le_card cover).trans (card_union_le _ _)
  have := small hp hn.1
  have := small hq hn.2
  omega

/-- A face contains the first pair and lies in the union with the second pair. -/
private def joins (F : Faces) (p q : Finset ℕ) : Prop :=
  ∃ t ∈ incident F p, t ⊆ p ∪ q

/-- Every face larger than the first pair determines at most one partner in
a matching, since any of its points outside that pair identifies the partner. -/
private lemma card_partners_le {X : Finset ℕ} {p : ℕ → Finset ℕ}
    (hdis : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (p x) (p y))
    {F : Faces} {x : ℕ} (hsize : ∀ t ∈ F, (p x).card < t.card) :
    (X.filter fun y => joins F (p x) (p y)).card ≤
      (incident F (p x)).card := by
  classical
  apply card_le_card_of_forall_subsingleton (fun y t => t ⊆ p x ∪ p y)
  · intro y hy
    exact (mem_filter.mp hy).2
  · intro t ht y hy z hz
    obtain ⟨v, hv⟩ := sdiff_nonempty_of_card_lt_card (hsize t (mem_filter.mp ht).1)
    obtain ⟨hvt, hvx⟩ := mem_sdiff.mp hv
    by_contra hyz
    exact disjoint_left.mp (hdis y (mem_filter.mp hy.1).1 z (mem_filter.mp hz.1).1 hyz)
      ((mem_union.mp (hy.2 hvt)).resolve_left hvx) ((mem_union.mp (hz.2 hvt)).resolve_left hvx)

/-- A bound on the size of a matching in which every two pairs form an additive
quadruple of `S`. Both the sum and positive-difference counts use such matchings. -/
def AdditiveMatchingBound (S : Finset ℕ) (k : ℕ) : Prop :=
  ∀ ⦃X : Finset ℕ⦄ (p : ℕ → Finset ℕ),
    (∀ x ∈ X, p x ⊆ S ∧ (p x).card = 2) →
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (p x) (p y)) →
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → p x ∪ p y ∈ quads S) → X.card ≤ k

/-- With pair degrees strictly below `T` in the stored triples and `A` in the active
quadruples, each pair has at most `A - 1` active partners and `T - 1` outgoing triple
charges. In a nonempty matching some pair also receives at most `T - 1` charges. -/
theorem matching_bound_of_pair_degrees {s : State} {T A : ℕ}
    (hedges : Uniform s.edges s.live 2) (htriples : Uniform s.triples s.live 3)
    (hdeg : ∀ p ⊆ s.live, p.card = 2 →
      (incident s.triples p).card < T ∧ (incident (active s) p).card < A)
    {S : Finset ℕ} (hS : S ⊆ s.live) (hind : s.leaf.graph.IsIndepSet (S : Set ℕ)) :
    AdditiveMatchingBound S (A + 2 * T - 2) := by
  classical
  intro X p hp hdis hq
  obtain rfl | hX := X.eq_empty_or_nonempty
  · simp
  let charged (x y : ℕ) := joins s.triples (p x) (p y)
  let activeAt (x y : ℕ) := joins (active s) (p x) (p y)
  have degrees x (hx : x ∈ X) := hdeg (p x) ((hp x hx).1.trans hS) (hp x hx).2
  have hout x (hx : x ∈ X) : (X.filter (charged x)).card < T :=
    (card_partners_le hdis (fun t ht => by rw [(hp x hx).2, (htriples t ht).2]; decide)).trans_lt
      (degrees x hx).1
  have hactive x (hx : x ∈ X) : (X.filter (activeAt x)).card < A :=
    (card_partners_le hdis (fun t ht => by
      rw [(hp x hx).2, (quads_uniform s.live t (active_sub s ht)).2]; decide)).trans_lt (degrees x hx).2
  -- The total incoming charge equals the total outgoing charge.
  obtain ⟨x, hx, hin⟩ : ∃ x ∈ X, (X.filter fun y => charged y x).card < T := by
    by_contra! hall
    exact (lt_irrefl (X.card • T)) (card_nsmul_lt_card_nsmul_of_le_of_lt' charged hX hall hout)
  have cover : X ⊆ (({x} ∪ X.filter (activeAt x)) ∪ X.filter (charged x)) ∪
      X.filter (fun y => charged y x) := by
    intro y hy
    by_cases he : x = y
    · subst y
      simp
    obtain ha | ⟨t, ht, htu⟩ := active_or_triple hedges hind (union_subset (hp x hx).1 (hp y hy).1)
      (quads_mono hS (hq x hx y hy he))
    · have hxy : activeAt x y := ⟨_, mem_filter.mpr ⟨ha, subset_union_left⟩, Subset.rfl⟩
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy, hxy⟩)))
    · rcases pair_subset_of_triple (hp x hx).2 (hp y hy).2 (htriples t ht).2 htu with hxt | hyt
      · have hxy : charged x y := ⟨t, mem_filter.mpr ⟨ht, hxt⟩, htu⟩
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy, hxy⟩))
      · have hyx : charged y x := ⟨t, mem_filter.mpr ⟨ht, hyt⟩, union_comm (p x) (p y) ▸ htu⟩
        exact mem_union_right _ (mem_filter.mpr ⟨hy, hyx⟩)
  have hc := (card_le_card cover).trans (card_union_le _ _)
  have h₂ := card_union_le ({x} ∪ X.filter (activeAt x)) (X.filter (charged x))
  have h₁ := card_union_le ({x} : Finset ℕ) (X.filter (activeAt x))
  rw [card_singleton] at h₁
  have := hactive x hx
  have := hout x hx
  omega

/-- The ordinary terminal pair queries specialize the matching bound to `L² + 2L − 2`. -/
theorem terminal_matching_card_le {s : State} {L : ℕ} (hs : Invariant s L)
    (stop : query s L = none) {S X : Finset ℕ} (hS : S ⊆ s.live)
    (hind : s.leaf.graph.IsIndepSet (S : Set ℕ)) (p : ℕ → Finset ℕ)
    (hp : ∀ x ∈ X, p x ⊆ S ∧ (p x).card = 2)
    (hdis : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (p x) (p y))
    (hq : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → p x ∪ p y ∈ quads S) :
    X.card ≤ L ^ 2 + 2 * L - 2 :=
  matching_bound_of_pair_degrees hs.edges hs.triples (fun _ => terminal_pair_degrees stop)
    hS hind p hp hdis hq

/-- Pass from a four-point sum collision to its support in the refinement. -/
private lemma quad_of_eq_sum {S : Finset ℕ} {a b c d : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : a + b = c + d)
    (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) (hab : a ≠ b) :
    ({a, b, c, d} : Finset ℕ) ∈ quads S := by
  obtain ⟨⟨w, x, y, z⟩, ht, hw⟩ := Erdos530Gap103.Discard.exists_quad ha hb hc hd he hac had hcd hab
  refine mem_image.mpr ⟨(w, x, y, z), ht, ?_⟩
  ext v
  exact (hw v).trans (by simp only [mem_insert, mem_singleton])

/-- For two pairs with a common difference, exchanging the larger endpoints
gives the equal-sum partition of the same four vertices. -/
private lemma representation_matching_le {S X : Finset ℕ} {k : ℕ}
    (hmatch : AdditiveMatchingBound S k) (f : ℕ → ℕ)
    (hends : ∀ x ∈ X, x ∈ S ∧ f x ∈ S ∧ x < f x)
    (hdis : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint ({x, f x} : Finset ℕ) {y, f y})
    (hlabel : ∀ x ∈ X, ∀ y ∈ X, x + f x = y + f y ∨ x + f y = f x + y) :
    X.card ≤ k := by
  apply hmatch (fun x => {x, f x}) _ hdis
  · intro x hx y hy hxy
    obtain ⟨hxS, hfx, hxf⟩ := hends x hx
    obtain ⟨hyS, hfy, hyf⟩ := hends y hy
    have hsep := hdis x hx y hy hxy
    simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or] at hsep
    rcases hlabel x hx y hy with he | he
    · simpa only [insert_union, singleton_union] using
        quad_of_eq_sum hxS hfx hyS hfy he hxy hsep.1.2 hyf.ne hxf.ne
    · have hq := quad_of_eq_sum hxS hfy hfx hyS he hxf.ne hxy hsep.2.1 hsep.1.2
      convert hq using 1
      ext v
      simp only [mem_union, mem_insert, mem_singleton]
      tauto
  · intro x hx
    obtain ⟨hxS, hfx, hlt⟩ := hends x hx
    exact ⟨insert_subset hxS (singleton_subset_iff.mpr hfx), card_pair hlt.ne⟩

/-- The parity of the quotient of the lower endpoint by the gap alternates
along each path of difference pairs. -/
private lemma difference_class_le {S : Finset ℕ} {k : ℕ} (hmatch : AdditiveMatchingBound S k)
    {d : ℕ} (hd : 0 < d) (c : ℕ) :
    ((differenceStarts S d).filter fun x => x / d % 2 = c).card ≤ k := by
  let X := (differenceStarts S d).filter fun x => x / d % 2 = c
  have ends {x} (hx : x ∈ X) : (x ∈ S ∧ x + d ∈ S) ∧ x / d % 2 = c := by
    simpa only [X, differenceStarts, mem_filter] using hx
  apply representation_matching_le hmatch (fun x => x + d)
  · intro x hx
    exact ⟨(ends hx).1.1, (ends hx).1.2, by omega⟩
  · intro x hx y hy hxy
    have hcolor := (ends hx).2.trans (ends hy).2.symm
    have flip (a : ℕ) : (a + d) / d % 2 ≠ a / d % 2 := by rw [Nat.add_div_right a hd]; omega
    have h₁ : x + d ≠ y := fun he => flip x (he ▸ hcolor.symm)
    have h₂ : y + d ≠ x := fun he => flip y (he ▸ hcolor)
    simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or]
    omega
  · intro x _ y _
    right
    omega

private lemma sum_matching_le {S : Finset ℕ} {k : ℕ} (hmatch : AdditiveMatchingBound S k)
    (j : ℕ) : (sumStarts S j).card ≤ k := by
  have ends {x} (hx : x ∈ sumStarts S j) : x ∈ S ∧ x + x < j ∧ j - x ∈ S := mem_filter.mp hx
  apply representation_matching_le hmatch (fun x => j - x)
  · intro x hx
    obtain ⟨hxS, hlt, hfx⟩ := ends hx
    exact ⟨hxS, hfx, by omega⟩
  · intro x hx y hy hxy
    have := (ends hx).2.1
    have := (ends hy).2.1
    simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or]
    omega
  · intro x hx y hy
    have := (ends hx).2.1
    have := (ends hy).2.1
    left
    omega

/-- A positive difference splits into two matchings. Each ordered sum counts one
off-diagonal matching twice and can have one further diagonal representation. -/
theorem repBound_of_matching {S : Finset ℕ} {k J : ℕ}
    (hmatch : AdditiveMatchingBound S k) (hJ : 2 * k + 1 ≤ J) : RepBound S J := by
  classical
  constructor
  · intro d hd
    have h₀ := difference_class_le hmatch hd 0
    have h₁ := difference_class_le hmatch hd 1
    have count := card_filter_add_card_filter_not (s := differenceStarts S d) (fun x => x / d % 2 = 0)
    have other : ((differenceStarts S d).filter fun x => ¬ x / d % 2 = 0) =
        ((differenceStarts S d).filter fun x => x / d % 2 = 1) := filter_congr fun _ _ => by omega
    rw [other] at count
    have hn : diffCount S d ≤ J := by
      rw [Erdos530Gap96.diffCount_eq_card_differenceStarts]
      omega
    exact_mod_cast hn
  · intro j
    have hm := sum_matching_le hmatch j
    have hn := Erdos530Gap96.sumCount_le S j
    exact_mod_cast (show sumCount S j ≤ J by omega)

/-- Every positive difference and every ordered sum in an independent subset
of a terminal leaf has at most `3 L²` representations at levels `L ≥ 12`. -/
theorem local_reps : LocalReps := by
  classical
  intro C L hL P hP S hS hind
  simp only [leaves, mem_image, mem_filter, mem_powerset] at hP
  obtain ⟨I, _, rfl⟩ := hP
  obtain ⟨hs, _, stop, _⟩ := follow_terminal_bounds C I L (by omega)
  have hmatch : AdditiveMatchingBound S (L ^ 2 + 2 * L - 2) :=
    fun {_} p => terminal_matching_card_le hs stop hS hind p
  have budget : 2 * (L ^ 2 + 2 * L - 2) + 1 ≤ 3 * L ^ 2 := by
    have := Nat.mul_le_mul_right L (show 5 ≤ L by omega)
    rw [pow_two]
    omega
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using repBound_of_matching hmatch budget

end ErdosSwarm.Erdos530Gap94
