import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic

/-!
# A Tutte–Berge separator for a family of pairs

If a family of pairs has matching number at most `m`, some set of vertices `U` and blocks
covering every edge outside `U` satisfy `U.card + ∑ B ∈ P, B.card / 2 ≤ m`.

For a ground set of size `n ≥ 2m + 2`, adjoin `k = n - 2m - 2` universal vertices. A perfect
matching would need at least `m + 1` edges between original vertices. Mathlib's
`SimpleGraph.tutte` therefore gives a set `S` whose deletion leaves `q > |S|` odd components.
The doubled cost of `S` and the component blocks is `n + k + |S| - q`. All added vertices lie
in `S`, so discarding them reduces the cost by `k` and gives the bound.
-/

namespace ErdosSwarm.Erdos20

open Finset SimpleGraph
open scoped Classical

/-- Each component contributes twice its half-size, plus one when it has odd order. -/
private theorem component_card_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    2 * (∑ c : G.ConnectedComponent, c.supp.ncard / 2) + G.oddComponents.ncard =
      Fintype.card V := by
  classical
  have htotal : Fintype.card V = ∑ c : G.ConnectedComponent, c.supp.ncard := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := univ)
      (f := G.connectedComponentMk) (fun _ _ => mem_univ _)
    simpa only [← Set.ncard_coe_finset, coe_filter, coe_univ, Set.ncard_univ,
      Nat.card_eq_fintype_card, mem_univ, true_and, ConnectedComponent.supp] using h
  have hodd : G.oddComponents.ncard =
      ∑ c : G.ConnectedComponent, if Odd c.supp.ncard then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext c
    simp [oddComponents]
  rw [htotal, hodd, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  simp only [Nat.odd_iff]
  split <;> omega

/-- A Tutte violator gives a strict saving on half the order of an even graph. Every
universal vertex belongs to it since the remaining graph has at least two odd components. -/
private theorem tutte_cover {V : Type*} [Fintype V] (G : SimpleGraph V)
    (heven : Even (Fintype.card V)) (hbad : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) :
    ∃ (S : Finset V) (P : Finset (Finset V)),
      2 * (S.card + ∑ B ∈ P, B.card / 2) < Fintype.card V ∧
      (∀ x, (∀ y, x ≠ y → G.Adj x y) → x ∈ S) ∧
      ∀ x y, G.Adj x y → x ∉ S → y ∉ S → ∃ B ∈ P, x ∈ B ∧ y ∈ B := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, G.IsTutteViolator s := by simpa [tutte] using hbad
  let D := (⊤ : G.Subgraph).deleteVerts s
  let block (c : D.coe.ConnectedComponent) : Finset V :=
    c.supp.toFinset.map (Function.Embedding.subtype _)
  have hcard (c : D.coe.ConnectedComponent) : (block c).card = c.supp.ncard := by
    simp only [block, card_map, ← Set.ncard_eq_toFinset_card']
  have hrest : Fintype.card D.verts + s.ncard = Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
    simpa [D, Subgraph.deleteVerts_verts, Set.compl_eq_univ_sdiff] using s.ncard_compl_add_ncard
  have hcount : 2 * (∑ c : D.coe.ConnectedComponent, c.supp.ncard / 2) +
      D.coe.oddComponents.ncard = Fintype.card D.verts := component_card_sum D.coe
  change s.ncard < D.coe.oddComponents.ncard at hs
  have htwo : 2 ≤ D.coe.oddComponents.ncard := by
    obtain ⟨r, hr⟩ := heven
    omega
  refine ⟨s.toFinset, univ.image block, ?_, ?_, ?_⟩
  · have hsum : (∑ B ∈ univ.image block, B.card / 2) ≤
        ∑ c : D.coe.ConnectedComponent, c.supp.ncard / 2 := by
      simpa only [hcard] using
        (sum_image_le_of_nonneg (s := univ) (g := block) (f := fun B => B.card / 2)
          (fun _ _ => Nat.zero_le _))
    rw [← Set.ncard_eq_toFinset_card']
    omega
  · intro x hx
    by_contra h
    have hxs : x ∉ s := by simpa using h
    let x' : D.verts := ⟨x, Set.mem_sdiff_of_mem (Set.mem_univ _) hxs⟩
    have hreach (y : D.verts) : D.coe.Reachable x' y := by
      by_cases hxy : x = y.val
      · have heq : x' = y := Subtype.ext hxy
        rw [heq]
      · exact (show D.coe.Adj x' y from Subgraph.deleteVerts_adj.mpr
          ⟨Set.mem_univ _, hxs, y.property.1, y.property.2, hx y hxy⟩).reachable
    have hconn : D.coe.Preconnected := fun a b => (hreach a).symm.trans (hreach b)
    have hsub := hconn.subsingleton_connectedComponent
    have hle : D.coe.oddComponents.ncard ≤ 1 :=
      Set.ncard_le_one_iff_subsingleton.mpr (fun _ _ _ _ => hsub.elim _ _)
    omega
  · intro x y hxy hx hy
    have hxs : x ∉ s := by simpa using hx
    have hys : y ∉ s := by simpa using hy
    let x' : D.verts := ⟨x, Set.mem_sdiff_of_mem (Set.mem_univ _) hxs⟩
    let y' : D.verts := ⟨y, Set.mem_sdiff_of_mem (Set.mem_univ _) hys⟩
    let c := D.coe.connectedComponentMk x'
    have hadj : D.coe.Adj x' y' := Subgraph.deleteVerts_adj.mpr
      ⟨Set.mem_univ _, hxs, Set.mem_univ _, hys, hxy⟩
    refine ⟨block c, mem_image_of_mem _ (mem_univ _), ?_, ?_⟩
    · exact mem_map.mpr ⟨x', Set.mem_toFinset.mpr rfl, rfl⟩
    · exact mem_map.mpr ⟨y', Set.mem_toFinset.mpr
        ((ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm), rfl⟩

variable {α : Type*} [DecidableEq α]

/-- The graph on the ground set of the family with a clique of `k` universal vertices added. -/
private def augmentedGraph (V : Finset α) (T : Finset (Finset α)) (k : ℕ) :
    SimpleGraph (V ⊕ Fin k) where
  Adj
    | .inl a, .inl b => a ≠ b ∧ {a.val, b.val} ∈ T
    | .inr i, .inr j => i ≠ j
    | _, _ => True
  symm.symm
    | .inl a, .inl b, h => ⟨h.1.symm, (pair_comm a.val b.val).symm ▸ h.2⟩
    | .inr _, .inr _, h => h.symm
    | .inl _, .inr _, _ | .inr _, .inl _, _ => trivial
  loopless.irrefl
    | .inl _, h => h.1 rfl
    | .inr _, h => h rfl

/-- Each original vertex in a perfect matching is covered by an original matching edge or
is the partner of one of the added vertices. -/
private theorem card_le_of_augmented_matching (V : Finset α) (T : Finset (Finset α)) {k m : ℕ}
    (hT : ∀ e ∈ T, e.card = 2)
    (hm : ∀ I ⊆ T, (I : Set (Finset α)).PairwiseDisjoint id → I.card ≤ m)
    {M : (augmentedGraph V T k).Subgraph} (hM : M.IsPerfectMatching) : V.card ≤ 2 * m + k := by
  classical
  let I := T.filter fun e => ∃ a b : V, M.Adj (.inl a) (.inl b) ∧ e = {a.val, b.val}
  have hI : I ⊆ T := filter_subset _ _
  have orient {e : Finset α} (he : e ∈ I) {x : α} (hx : x ∈ e) :
      ∃ a b : V, a.val = x ∧ M.Adj (.inl a) (.inl b) ∧ e = {a.val, b.val} := by
    obtain ⟨a, b, hab, rfl⟩ := (mem_filter.mp he).2
    rcases mem_insert.mp hx with h | h
    · exact ⟨a, b, h.symm, hab, rfl⟩
    · exact ⟨b, a, (mem_singleton.mp h).symm, hab.symm, pair_comm _ _⟩
  have hdis : (I : Set (Finset α)).PairwiseDisjoint id := by
    intro e he f hf hef
    refine disjoint_left.mpr fun x hx hy => hef ?_
    obtain ⟨a, b, hax, hab, rfl⟩ := orient he hx
    obtain ⟨c, d, hcx, hcd, rfl⟩ := orient hf hy
    obtain rfl : a = c := Subtype.ext (hax.trans hcx.symm)
    obtain rfl : b = d := Sum.inl.inj (hM.1.eq_of_adj_left hab hcd)
    rfl
  let mate (v : V ⊕ Fin k) := ((Subgraph.isPerfectMatching_iff.mp hM) v).choose
  have hmate (v) : M.Adj v (mate v) := ((Subgraph.isPerfectMatching_iff.mp hM) v).choose_spec.1
  let neighbours := (univ : Finset (Fin k)).image fun j => mate (.inr j)
  let extra := neighbours.toLeft.map (Function.Embedding.subtype _)
  have hcov : V ⊆ I.biUnion id ∪ extra := by
    intro x hx
    let a : V := ⟨x, hx⟩
    cases h : mate (.inl a) with
    | inl b =>
      have hab : M.Adj (.inl a) (.inl b) := h ▸ hmate _
      have he : {a.val, b.val} ∈ I := mem_filter.mpr ⟨(M.adj_sub hab).2, a, b, hab, rfl⟩
      exact mem_union_left _ (mem_biUnion.mpr ⟨_, he, mem_insert_self ..⟩)
    | inr j =>
      have haj : M.Adj (.inl a) (.inr j) := h ▸ hmate _
      have hja := hM.1.eq_of_adj_left (hmate (.inr j)) haj.symm
      exact mem_union_right _ (mem_map.mpr ⟨a, mem_toLeft.mpr
        (mem_image.mpr ⟨j, mem_univ _, hja⟩), rfl⟩)
  have hcovered : (I.biUnion id).card ≤ I.card * 2 := by
    calc
      _ ≤ ∑ e ∈ I, e.card := card_biUnion_le
      _ = _ := sum_const_nat fun e he => hT e (hI he)
  have hextra : extra.card ≤ k := by
    rw [show extra.card = neighbours.toLeft.card from card_map _]
    exact card_toLeft_le.trans (card_image_le.trans_eq (by simp))
  have hsize := (card_le_card hcov).trans (card_union_le _ _)
  have hmatching := hm I hI hdis
  omega

/-- A family of pairs with matching number at most `m` has a Tutte–Berge separator.
Every pair avoiding `U` lies within a block, at total cost at most `m`. -/
theorem exists_pair_separator (T : Finset (Finset α)) (m : ℕ)
    (hT : ∀ e ∈ T, e.card = 2)
    (hm : ∀ I ⊆ T, (I : Set (Finset α)).PairwiseDisjoint id → I.card ≤ m) :
    ∃ (U : Finset α) (P : Finset (Finset α)),
      U.card + (∑ B ∈ P, B.card / 2) ≤ m ∧
      ∀ e ∈ T, Disjoint e U → ∃ B ∈ P, e ⊆ B := by
  classical
  let V := T.biUnion id
  have hV {e : Finset α} (he : e ∈ T) : e ⊆ V := fun _ hx => mem_biUnion.mpr ⟨e, he, hx⟩
  by_cases small : V.card < 2 * m + 2
  · refine ⟨∅, {V}, ?_, fun e he _ => ⟨V, mem_singleton_self _, hV he⟩⟩
    simp only [card_empty, sum_singleton, zero_add]
    omega
  let k := V.card - (2 * m + 2)
  have hk : V.card = 2 * m + 2 + k := by dsimp [k]; omega
  let G := augmentedGraph V T k
  have hn : Fintype.card (V ⊕ Fin k) = V.card + k := by simp
  have heven : Even (Fintype.card (V ⊕ Fin k)) := ⟨m + 1 + k, by omega⟩
  have hbad : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching := by
    rintro ⟨M, hM⟩
    have := card_le_of_augmented_matching V T hT hm hM
    omega
  obtain ⟨S, P, hcost, huni, hcover⟩ := tutte_cover G heven hbad
  let project (B : Finset (V ⊕ Fin k)) := B.toLeft.map (Function.Embedding.subtype _)
  have hcard (B) : (project B).card = B.toLeft.card := card_map _
  have hmem (a : V) (B) : a.val ∈ project B ↔ Sum.inl a ∈ B := by
    change Function.Embedding.subtype _ a ∈ B.toLeft.map _ ↔ _
    rw [mem_map', mem_toLeft]
  have hright : S.toRight = univ := eq_univ_of_forall fun j => mem_toRight.mpr <| huni (.inr j)
    (by rintro (a | l) h
        · trivial
        · exact fun hjl => h (congrArg Sum.inr hjl))
  have hS : (project S).card + k = S.card := by
    simpa only [hcard, hright, card_univ, Fintype.card_fin] using
      (card_toLeft_add_card_toRight (u := S))
  have hP : (∑ B ∈ P.image project, B.card / 2) ≤ ∑ B ∈ P, B.card / 2 :=
    calc
      _ ≤ ∑ B ∈ P, (project B).card / 2 := sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
      _ ≤ _ := sum_le_sum fun B _ => Nat.div_le_div_right ((hcard B).le.trans card_toLeft_le)
  refine ⟨project S, P.image project, by omega, ?_⟩
  intro e he hd
  obtain ⟨x, y, hne, rfl⟩ := card_eq_two.mp (hT e he)
  have hx : x ∈ ({x, y} : Finset α) := by simp
  have hy : y ∈ ({x, y} : Finset α) := by simp
  let a : V := ⟨x, hV he hx⟩
  let b : V := ⟨y, hV he hy⟩
  have hab : G.Adj (.inl a) (.inl b) := ⟨fun h => hne (congrArg Subtype.val h), he⟩
  obtain ⟨B, hB, ha, hb⟩ := hcover _ _ hab
    (fun h => disjoint_left.mp hd hx ((hmem a S).2 h))
    (fun h => disjoint_left.mp hd hy ((hmem b S).2 h))
  exact ⟨project B, mem_image_of_mem _ hB,
    insert_subset ((hmem a B).2 ha) (singleton_subset_iff.mpr ((hmem b B).2 hb))⟩

end ErdosSwarm.Erdos20
