import FormalConjectures.ErdosProblems.«611»

/-!
# Erdős Problem 611: the Bollobás–Erdős threshold `n + 3 - 2√n` is sharp

We prove `Erdos611.erdos_611.variants.bollobas_erdos_sharp`: for every `m ≥ 2` there is a graph
on `m²` vertices whose maximal cliques all have at least `m² + 2 - 2m` vertices and whose clique
transversal number is at least `2`.

The graph is the complement of a sparse graph `H` on `Fin m × Fin m`. The diagonal vertices
`(i, i)` are *hubs* and form a clique in `H`. Every other vertex `(i, j)` is a *leaf*, and its
only `H`-neighbour is the hub `(i, i)` of its row. Maximal cliques of `G = Hᶜ` are maximal
independent sets of `H`, so there are two kinds:

* all `m² - m` leaves;
* one hub `(i, i)` together with the `(m - 1)²` leaves outside row `i`, which has
  `m² - 2m + 2` vertices.

`card_le_of_maximal` proves the lower bound for an arbitrary maximal clique. A clique holds at
most one hub, and by maximality it contains every leaf it can. `exists_avoiding` builds both
kinds (maximality via `maximal_of`) and shows that each vertex is missed by one of them, so no
single vertex is a clique transversal (`two_le_cliqueTransversalNumber`). We transport
everything to `Fin (m ^ 2)` through any equivalence `V ≃ Fin m × Fin m`.
-/

namespace ErdosSwarm.Erdos611

open SimpleGraph Finset

/-- The graph `G` on `Fin m × Fin m`: distinct `p, q` are adjacent unless both are hubs
(diagonal vertices), or they share a row and one of them is that row's hub. -/
def Gr (m : ℕ) : SimpleGraph (Fin m × Fin m) where
  Adj p q := p ≠ q ∧ ¬ ((p.1 = p.2 ∧ q.1 = q.2) ∨ (p.1 = q.1 ∧ (p.1 = p.2 ∨ q.1 = q.2)))
  symm := ⟨fun p q ⟨h1, h2⟩ => ⟨Ne.symm h1, fun h => h2 (by
    rcases h with ⟨a, b⟩ | ⟨a, b | b⟩
    · exact Or.inl ⟨b, a⟩
    · exact Or.inr ⟨a.symm, Or.inr b⟩
    · exact Or.inr ⟨a.symm, Or.inl b⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- The graph `Gr m` moved to `V` along an equivalence `e : V ≃ Fin m × Fin m`. -/
def G (e : V ≃ Fin m × Fin m) : SimpleGraph V := (Gr m).comap e

omit [Fintype V] [DecidableEq V] in
theorem G_adj (e : V ≃ Fin m × Fin m) (u v : V) :
    (G e).Adj u v ↔ u ≠ v ∧ ¬ (((e u).1 = (e u).2 ∧ (e v).1 = (e v).2) ∨
      ((e u).1 = (e v).1 ∧ ((e u).1 = (e u).2 ∨ (e v).1 = (e v).2))) := by
  simp only [G, comap_adj, Gr, ne_eq, e.injective.eq_iff]

omit [Fintype V] in
/-- A vertex adjacent to every other member of a maximal clique belongs to it. -/
theorem mem_of_maximal {H : SimpleGraph V} {S : Finset V}
    (hS : Maximal (fun T : Finset V => H.IsClique (T : Set V)) S) {x : V}
    (hx : ∀ y ∈ S, y ≠ x → H.Adj x y) : x ∈ S := by
  have hc : H.IsClique ((insert x S : Finset V) : Set V) := by
    rw [Finset.coe_insert, isClique_insert]
    exact ⟨hS.1, fun y hy hxy => hx y hy (Ne.symm hxy)⟩
  exact hS.2 hc (Finset.subset_insert x S) (Finset.mem_insert_self x S)

omit [Fintype V] [DecidableEq V] in
/-- A clique is maximal when every vertex outside it has a non-neighbour inside it. -/
theorem maximal_of {H : SimpleGraph V} {S : Finset V} (hS : H.IsClique (S : Set V))
    (h : ∀ x ∉ S, ∃ y ∈ S, x ≠ y ∧ ¬ H.Adj x y) :
    Maximal (fun T : Finset V => H.IsClique (T : Set V)) S := by
  refine ⟨hS, fun T hT hST x hx => ?_⟩
  by_contra hxS
  obtain ⟨y, hy, hxy, hna⟩ := h x hxS
  exact hna (hT hx (hST hy) hxy)

omit [DecidableEq V] in
theorem card_univ_eq (e : V ≃ Fin m × Fin m) : (univ : Finset V).card = m * m := by
  rw [card_univ, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

omit [DecidableEq V] in
/-- There are at most `m` hubs. -/
theorem card_hubs_le (e : V ≃ Fin m × Fin m) :
    (univ.filter fun v : V => (e v).1 = (e v).2).card ≤ m := by
  calc (univ.filter fun v : V => (e v).1 = (e v).2).card ≤ (univ : Finset (Fin m)).card := by
        refine card_le_card_of_injOn (fun v => (e v).1) (fun v _ => mem_univ _) ?_
        intro u hu v hv huv
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
        exact e.injective (Prod.ext huv (by simp only at huv; rw [← hu, ← hv, huv]))
    _ = m := by simp

omit [DecidableEq V] in
/-- Each row has at most `m` vertices. -/
theorem card_row_le (e : V ≃ Fin m × Fin m) (i : Fin m) :
    (univ.filter fun v : V => (e v).1 = i).card ≤ m := by
  calc (univ.filter fun v : V => (e v).1 = i).card ≤ (univ : Finset (Fin m)).card := by
        refine card_le_card_of_injOn (fun v => (e v).2) (fun v _ => mem_univ _) ?_
        intro u hu v hv huv
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
        exact e.injective (Prod.ext (hu.trans hv.symm) huv)
    _ = m := by simp

/-- Every maximal clique of `G e` has at least `m² + 2 - 2m` vertices (for `m ≥ 2`). -/
theorem card_le_of_maximal (e : V ≃ Fin m × Fin m) (hm : 2 ≤ m) {S : Finset V}
    (hS : Maximal (fun T : Finset V => (G e).IsClique (T : Set V)) S) :
    m * m + 2 ≤ S.card + 2 * m := by
  have hsum : S.card + Sᶜ.card = m * m := by
    rw [card_add_card_compl, ← card_univ, card_univ_eq e]
  by_cases hhub : ∃ h ∈ S, (e h).1 = (e h).2
  · obtain ⟨h, hhS, hh⟩ := hhub
    -- every leaf outside the row of `h` lies in `S`
    have hsub : Sᶜ ⊆ ((univ.filter fun v : V => (e v).1 = (e v).2) ∪
        (univ.filter fun v : V => (e v).1 = (e h).1)).erase h := by
      intro x hx
      rw [mem_compl] at hx
      have hxh : x ≠ h := fun hxh => hx (hxh ▸ hhS)
      refine mem_erase.2 ⟨hxh, ?_⟩
      by_contra hxA
      simp only [mem_union, mem_filter, mem_univ, true_and, not_or] at hxA
      refine hx (mem_of_maximal hS fun y hy hyx => ?_)
      by_cases hyh : y = h
      · subst hyh
        rw [G_adj]
        exact ⟨Ne.symm hyx, by tauto⟩
      · have hyleaf : (e y).1 ≠ (e y).2 := by
          intro hy'
          have := hS.1 hy hhS hyh
          rw [G_adj] at this
          exact this.2 (Or.inl ⟨hy', hh⟩)
        rw [G_adj]
        exact ⟨Ne.symm hyx, by tauto⟩
    have hint : 0 < ((univ.filter fun v : V => (e v).1 = (e v).2) ∩
        (univ.filter fun v : V => (e v).1 = (e h).1)).card :=
      card_pos.2 ⟨h, by simp [hh]⟩
    have h1 := card_le_card hsub
    have h2 := card_union_add_card_inter (univ.filter fun v : V => (e v).1 = (e v).2)
      (univ.filter fun v : V => (e v).1 = (e h).1)
    have h3 : h ∈ (univ.filter fun v : V => (e v).1 = (e v).2) ∪
        (univ.filter fun v : V => (e v).1 = (e h).1) := by simp [hh]
    rw [card_erase_of_mem h3] at h1
    have h4 := card_hubs_le e
    have h5 := card_row_le e (e h).1
    omega
  · push Not at hhub
    have hsub : Sᶜ ⊆ univ.filter fun v : V => (e v).1 = (e v).2 := by
      intro x hx
      rw [mem_compl] at hx
      simp only [mem_filter, mem_univ, true_and]
      by_contra hxl
      refine hx (mem_of_maximal hS fun y hy hyx => ?_)
      have := hhub y hy
      rw [G_adj]
      exact ⟨Ne.symm hyx, by tauto⟩
    have h1 := card_le_card hsub
    have h4 := card_hubs_le e
    have : 2 * 2 ≤ m * m := Nat.mul_le_mul hm hm
    omega

/-- In `G e` (with `m ≥ 2`), every vertex is missed by a maximal clique with at least two
vertices. -/
theorem exists_avoiding (e : V ≃ Fin m × Fin m) (hm : 2 ≤ m) (v : V) :
    ∃ s, (G e).IsBigMaximalClique s ∧ v ∉ s := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  by_cases hv : (e v).1 = (e v).2
  · -- the clique of all leaves
    refine ⟨univ.filter fun x : V => (e x).1 ≠ (e x).2, ⟨maximal_of ?_ ?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      rw [G_adj]
      exact ⟨hxy, by tauto⟩
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, not_not] at hx
      obtain ⟨j, hj⟩ := exists_ne (e x).1
      refine ⟨e.symm ((e x).1, j), by simp [Ne.symm hj], fun hxy => ?_, fun hadj => ?_⟩
      · have := congrArg e hxy
        simp only [Equiv.apply_symm_apply] at this
        exact hj (hx.trans (congrArg Prod.snd this)).symm
      · rw [G_adj, Equiv.apply_symm_apply] at hadj
        exact hadj.2 (Or.inr ⟨rfl, Or.inl hx⟩)
    · obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin m)
      refine one_lt_card.2 ⟨e.symm (i, j), by simp [hij], e.symm (j, i), by simp [Ne.symm hij],
        fun h => hij ?_⟩
      have := congrArg (fun x => (e x).1) h
      simpa using this
    · simp [hv]
  · -- one hub together with the leaves outside its row
    set i := (e v).1
    set h := e.symm (i, i)
    have heh : e h = (i, i) := by simp [h]
    refine ⟨insert h (univ.filter fun x : V => (e x).1 ≠ (e x).2 ∧ (e x).1 ≠ i),
      ⟨maximal_of ?_ ?_, ?_⟩, ?_⟩
    · rw [coe_insert, isClique_insert]
      refine ⟨fun x hx y hy hxy => ?_, fun y hy hhy => ?_⟩
      · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
        rw [G_adj]
        exact ⟨hxy, by tauto⟩
      · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy
        rw [G_adj, heh]
        refine ⟨hhy, ?_⟩
        simp only
        tauto
    · intro x hx
      simp only [mem_insert, mem_filter, mem_univ, true_and, not_or, not_and_or, not_not] at hx
      refine ⟨h, mem_insert_self _ _, hx.1, fun hadj => ?_⟩
      rw [G_adj, heh] at hadj
      rcases hx.2 with hx2 | hx2
      · exact hadj.2 (Or.inl ⟨hx2, rfl⟩)
      · exact hadj.2 (Or.inr ⟨hx2, Or.inr rfl⟩)
    · obtain ⟨j, hj⟩ := exists_ne i
      refine one_lt_card.2 ⟨h, mem_insert_self _ _, e.symm (j, i),
        mem_insert_of_mem (by simp [hj]), fun hh => ?_⟩
      have := congrArg (fun x => (e x).2) hh
      simp only [heh, Equiv.apply_symm_apply] at this
      have := congrArg (fun x => (e x).1) hh
      simp only [heh, Equiv.apply_symm_apply] at this
      exact hj this.symm
    · simp only [mem_insert, mem_filter, mem_univ, true_and, not_or]
      refine ⟨fun hvh => hv ?_, fun hx => hx.2 rfl⟩
      rw [hvh, heh]

/-- For `m ≥ 2`, no set of at most one vertex meets every maximal clique of `G e` with at least
two vertices. -/
theorem two_le_cliqueTransversalNumber (e : V ≃ Fin m × Fin m) (hm : 2 ≤ m) :
    2 ≤ (G e).cliqueTransversalNumber := by
  have hne : Nonempty V := ⟨e.symm (⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  unfold cliqueTransversalNumber
  refine le_csInf ⟨_, univ, fun s hs => ?_, rfl⟩ ?_
  · obtain ⟨v, hv⟩ := card_pos.1 (by have := hs.2; omega : 0 < s.card)
    exact ⟨v, hv, mem_univ v⟩
  · rintro k ⟨T, hT, rfl⟩
    by_contra hlt
    obtain ⟨v, hv⟩ := card_le_one_iff_subset_singleton.1 (by omega : T.card ≤ 1)
    obtain ⟨s, hs, hvs⟩ := exists_avoiding e hm v
    obtain ⟨w, hws, hwT⟩ := hT s hs
    rw [mem_singleton.1 (hv hwT)] at hws
    exact hvs hws

/-- **Erdős #611, `variants.bollobas_erdos_sharp`** (Bollobás–Erdős): for every `m ≥ 2` some
graph on `m²` vertices has all maximal cliques of size at least `m² + 2 - 2m` and clique
transversal number at least `2`. -/
theorem bollobas_erdos_sharp :
    type_of% @Erdos611.erdos_611.variants.bollobas_erdos_sharp := by
  intro m hm
  let e : Fin (m ^ 2) ≃ Fin m × Fin m := (finCongr (sq m)).trans finProdFinEquiv.symm
  refine ⟨G e, ?_, two_le_cliqueTransversalNumber e hm⟩
  rintro s ⟨S, hS, rfl⟩
  have h := card_le_of_maximal e hm hS
  have h' : ((m * m + 2 : ℕ) : ℝ) ≤ ((S.card + 2 * m : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  nlinarith

end ErdosSwarm.Erdos611
