import FormalConjectures.ErdosProblems.«934»

/-!
# Erdős Problem 934: `h₁(d) = d + 1` for `d ≠ 2`

FC's `Erdos934.h t d` is the least `m` such that every graph with at least `m` edges and maximum
degree at most `d` has two edges at distance at least `t`. For `t = 1` that means two
vertex-disjoint edges (`one_le_edist_iff`).

* `hasFarEdges_one` (upper bound): let `G` have maximum degree `≤ d`, at least `d + 1` edges and
  no two disjoint edges. Take an edge `uv`. If every edge contains `u`, the edges are the pairs
  `s(u, w)` with `w` a neighbour of `u`, so there are at most `d` of them; likewise for `v`.
  Otherwise some edge `ux` misses `v` and some edge `vy` misses `u`. These two edges meet, so
  `x = y`. Every edge meets `uv`, `ux` and `vx`, so it is one of these three. Hence
  `d + 1 ≤ 3`, i.e. `d ≤ 1` (as `d ≠ 2`), but `u` has the two neighbours `v ≠ x`.
* `star_not_hasFarEdges` (lower bound): the star on `Fin (d + 1)` with centre `0` has `d`
  edges, maximum degree `d` and no two disjoint edges.

The case `d = 2` is excluded upstream: the triangle gives `h 1 2 = 4`.
-/

namespace ErdosSwarm.Erdos934

open _root_.Erdos934

/-- For `t = 1`, being at distance at least `t` just means being distinct. -/
theorem one_le_edist_iff {V : Type*} (G : SimpleGraph V) (a b : V) :
    (1 : ℕ∞) ≤ G.edist a b ↔ a ≠ b := by
  rw [Order.one_le_iff_ne_zero, Ne, SimpleGraph.edist_eq_zero_iff]

/-- `HasFarEdges G 1` says that `G` has two vertex-disjoint edges. -/
theorem hasFarEdges_one_iff {V : Type*} (G : SimpleGraph V) :
    HasFarEdges G 1 ↔ ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
      u ≠ w ∧ u ≠ x ∧ v ≠ w ∧ v ≠ x := by
  simp only [HasFarEdges, Nat.cast_one, one_le_edist_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨u, v, w, x, huv, hwx, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨u, v, w, x, huv, hwx, h1, h2, h3, h4⟩
  · rintro ⟨u, v, w, x, huv, hwx, h1, h2, h3, h4⟩
    exact ⟨u, v, w, x, huv, hwx, ⟨h1, h2⟩, h3, h4⟩

/-- If every edge of `G` contains `u`, then `G` has at most `deg u` edges. -/
theorem ncard_edgeSet_le_of_forall_mem {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (hu : ∀ a b, G.Adj a b → u = a ∨ u = b) :
    G.edgeSet.ncard ≤ (G.neighborSet u).ncard := by
  have hsub : G.edgeSet ⊆ (fun w => s(u, w)) '' G.neighborSet u := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases hu a b he with rfl | rfl
      · exact ⟨b, he, rfl⟩
      · exact ⟨a, he.symm, Sym2.eq_swap⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

/-- Upper bound: maximum degree `≤ d ≠ 2` and at least `d + 1` edges force two disjoint edges. -/
theorem hasFarEdges_one {d : ℕ} (hd : d ≠ 2) {n : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (hE : d + 1 ≤ G.edgeSet.ncard) :
    HasFarEdges G 1 := by
  rw [hasFarEdges_one_iff]
  by_contra! H
  -- `H : ∀ u v w x, G.Adj u v → G.Adj w x → u ≠ w → u ≠ x → v ≠ w → v = x`
  obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by omega : G.edgeSet.ncard ≠ 0)
  induction e using Sym2.ind with
  | h u v =>
  rw [SimpleGraph.mem_edgeSet] at he
  have huv : u ≠ v := he.ne
  by_cases hu : ∀ a b, G.Adj a b → u = a ∨ u = b
  · have := (ncard_edgeSet_le_of_forall_mem G u hu).trans (hdeg u)
    omega
  by_cases hv : ∀ a b, G.Adj a b → v = a ∨ v = b
  · have := (ncard_edgeSet_le_of_forall_mem G v hv).trans (hdeg v)
    omega
  simp only [not_forall, not_or] at hu hv
  obtain ⟨a, b, hab, hua, hub⟩ := hu
  obtain ⟨a', b', hab', hva', hvb'⟩ := hv
  -- the edge `ab` misses `u`, so it contains `v`; write it as `v x`
  have hx : ∃ x, G.Adj v x ∧ u ≠ x := by
    by_cases hva : v = a
    · subst hva; exact ⟨b, hab, hub⟩
    by_cases hvb : v = b
    · subst hvb; exact ⟨a, hab.symm, hua⟩
    exact absurd (H u v a b he hab hua hub hva) hvb
  have hy : ∃ y, G.Adj u y ∧ v ≠ y := by
    by_cases hua' : u = a'
    · subst hua'; exact ⟨b', hab', hvb'⟩
    by_cases hub' : u = b'
    · subst hub'; exact ⟨a', hab'.symm, hva'⟩
    exact absurd (H v u a' b' he.symm hab' hva' hvb' hua') hub'
  obtain ⟨x, hvx, hux⟩ := hx
  obtain ⟨y, huy, hvy⟩ := hy
  -- the edges `vx` and `uy` meet, so `x = y`
  have hxy : x = y := H v x u y hvx huy huv.symm hvy (Ne.symm hux)
  subst hxy
  -- every edge is one of `uv`, `ux`, `vx`
  have hsub : G.edgeSet ⊆ ({s(u, v), s(u, x), s(v, x)} : Finset (Sym2 (Fin n))) := by
    intro e he'
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet] at he'
      have hab := he'.ne
      have h1 := H u v a b he he'
      have h2 := H u x a b huy he'
      have h3 := H v x a b hvx he'
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sym2.eq_iff]
      grind
  have h3 : G.edgeSet.ncard ≤ 3 :=
    (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
      ((Set.ncard_coe_finset _).le.trans Finset.card_le_three)
  -- so `d ≤ 1`, but `u` has the two neighbours `v ≠ x`
  have hd1 : d ≤ 1 := by omega
  have h2 : 2 ≤ (G.neighborSet u).ncard := by
    have : ({v, x} : Set (Fin n)) ⊆ G.neighborSet u := by
      intro w hw
      rcases hw with rfl | rfl
      · exact he
      · exact huy
    calc 2 = ({v, x} : Set (Fin n)).ncard := (Set.ncard_pair hvy).symm
      _ ≤ _ := Set.ncard_le_ncard this (Set.toFinite _)
  have := hdeg u
  omega

/-- The star on `Fin (d + 1)` with centre `0`. -/
def star (d : ℕ) : SimpleGraph (Fin (d + 1)) :=
  SimpleGraph.fromRel fun a _ => a = 0

theorem star_adj {d : ℕ} (a b : Fin (d + 1)) : (star d).Adj a b ↔ a ≠ b ∧ (a = 0 ∨ b = 0) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The star has maximum degree at most `d`. -/
theorem star_ncard_neighborSet_le (d : ℕ) (v : Fin (d + 1)) :
    ((star d).neighborSet v).ncard ≤ d := by
  have hsub : (star d).neighborSet v ⊆ {v}ᶜ := fun w hw =>
    (Ne.symm ((star_adj _ _).mp hw).1 : w ≠ v)
  calc ((star d).neighborSet v).ncard ≤ ({v}ᶜ : Set (Fin (d + 1))).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = d := by
        rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin,
          Nat.add_sub_cancel]

/-- The star has exactly `d` edges. -/
theorem star_ncard_edgeSet (d : ℕ) : (star d).edgeSet.ncard = d := by
  have hset : (star d).edgeSet = (fun w => s(0, w)) '' ({0}ᶜ : Set (Fin (d + 1))) := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet, star_adj]
      constructor
      · rintro ⟨hab, rfl | rfl⟩
        · exact ⟨b, Ne.symm hab, rfl⟩
        · exact ⟨a, hab, Sym2.eq_swap⟩
      · rintro ⟨w, hw, he⟩
        rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Ne.symm hw, Or.inl rfl⟩
        · exact ⟨hw, Or.inr rfl⟩
  rw [hset, Set.ncard_image_of_injective _ (fun a b h => Sym2.congr_right.mp h),
    Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.add_sub_cancel]

/-- The star has no two vertex-disjoint edges. -/
theorem star_not_hasFarEdges (d : ℕ) : ¬ HasFarEdges (star d) 1 := by
  rw [hasFarEdges_one_iff]
  rintro ⟨u, v, w, x, huv', hwx', h1, h2, h3, h4⟩
  obtain ⟨huv, hu⟩ := (star_adj _ _).mp huv'
  obtain ⟨hwx, hw⟩ := (star_adj _ _).mp hwx'
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all

/-- `h₁(d) = d + 1` for every `d ≠ 2`. -/
theorem h_one {d : ℕ} (hd : d ≠ 2) : h 1 d = d + 1 := by
  have hmem : d + 1 ∈ {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G 1} :=
    fun n G hdeg hE => hasFarEdges_one hd G hdeg hE
  refine le_antisymm (h_le hmem) ?_
  by_contra! hlt
  have hin := Nat.sInf_mem ⟨_, hmem⟩
  change ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ d) → h 1 d ≤ G.edgeSet.ncard → HasFarEdges G 1 at hin
  exact star_not_hasFarEdges d (hin (d + 1) (star d) (star_ncard_neighborSet_le d)
    (by rw [star_ncard_edgeSet]; omega))

/-- FC `erdos_934.variants.h_one`. -/
theorem erdos_934_variants_h_one : type_of% @_root_.Erdos934.erdos_934.variants.h_one :=
  fun _ hd => h_one hd

end ErdosSwarm.Erdos934
