import ErdosSwarm.Erdos944Degree

/-!
# Separated neighbourhoods and a vertex-count bound for `IsErdos944 (m + 1) r` (Erdős #944)

Lean-checked (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`). Builds on the degree
and neighbour-colour theorems of `ErdosSwarm/Erdos944Degree.lean` (task t-0d946191a3):
`le_card_neighbor_color_of_isErdos944`, `mul_succ_le_degree_of_isErdos944` and
`colorable_induce_compl_of_isCritical`.

Let `G` be a finite graph with `G.IsErdos944 (m + 1) r`, on `n` vertices.

1. `succ_le_card_neighbor_not_adj_of_isErdos944`: for `v ≠ w`, at least `r + 1` vertices are
   neighbours of `v` and not of `w`. Take an `m`-colouring `c` of `G − v` and let `i = c w`. The
   neighbour-colour theorem gives `r + 1` neighbours `u` of `v` with `c u = i`. None of them is
   adjacent to `w`: if `u ≠ w` this is because `c` is proper, and `w` is not its own neighbour.
2. `card_add_mul_le_card_of_isIndepSet`: an independent set `I` with `|I| ≥ 2` has
   `|I| + (m + 1)(r + 1) ≤ n`. For distinct `v, w ∈ I`, the sets `I`, `N(w)` and `N(v) \ N(w)` are
   pairwise disjoint (`I` is independent and contains `v` and `w`). They have at least `|I|`,
   `m(r + 1)` (degree bound) and `r + 1` (part 1) elements.
3. `mul_mul_succ_le_of_isErdos944`: if `r ≥ 1` then `m(m + 1)(r + 1) ≤ (m − 1)n + 1`. Fix a vertex
   `v` (there is one, since `χ(G) = m + 1 > 0`) and an `m`-colouring of `G − v`. Its `m` colour
   classes are independent in `G` and partition the other `n − 1` vertices. By the neighbour-colour
   theorem each class has at least `r + 1 ≥ 2` elements, so part 2 applies to each:
   `|C_i| + (m + 1)(r + 1) ≤ n`. Summing over the `m` classes,
   `(n − 1) + m(m + 1)(r + 1) ≤ mn`, i.e. `m(m + 1)(r + 1) ≤ (m − 1)n + 1`. The task states this
   for `m ≥ 2`, but the proof does not need it (for `m = 1` it shows that no such graph exists).

Consequences (`Nat.card` forms for `[Finite V]`): `k = 4, r = 2` needs at least 18 vertices
(`36 ≤ 2n + 1`) and `k = 5, r = 2` needs at least 20 (`60 ≤ 3n + 1`). Root-import checks, including
instances on the accepted witnesses `K4.graph` (48 vertices), `G17` (17) and `squareGraph 3 2 2`
(37), are in `experiments/erdos944/separated/CheckSeparated.lean`.
-/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944

universe u

/-- **Separated neighbourhoods.** In an `IsErdos944 (m + 1) r` graph, for distinct vertices `v`
and `w`, at least `r + 1` neighbours of `v` are not neighbours of `w`. Lean-checked. -/
theorem succ_le_card_neighbor_not_adj_of_isErdos944 {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m r : ℕ} (h : G.IsErdos944 (m + 1) r)
    {v w : V} (hvw : v ≠ w) :
    r + 1 ≤ ((G.neighborFinset v).filter (fun u => ¬ G.Adj w u)).card := by
  classical
  obtain ⟨c⟩ := colorable_induce_compl_of_isCritical G h.1 v
  have hw : w ∈ ({v}ᶜ : Set V) := fun hwv => hvw (Set.mem_singleton_iff.mp hwv).symm
  refine (le_card_neighbor_color_of_isErdos944 G h v c (c ⟨w, hw⟩)).trans ?_
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨u, ⟨hadj, hcu⟩, rfl⟩
  simp only [Finset.coe_filter, mem_neighborFinset, Set.mem_ofPred_eq]
  refine ⟨hadj, fun hwu => ?_⟩
  have hind : (G.induce ({v}ᶜ : Set V)).Adj ⟨w, hw⟩ u := by simpa using hwu
  exact c.valid hind hcu.symm

/-- **Independent sets.** In an `IsErdos944 (m + 1) r` graph on `n` vertices, an independent set
`I` with at least two elements satisfies `|I| + (m + 1)(r + 1) ≤ n`. Lean-checked. -/
theorem card_add_mul_le_card_of_isIndepSet {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m r : ℕ} (h : G.IsErdos944 (m + 1) r) {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (hcard : 2 ≤ I.card) :
    I.card + (m + 1) * (r + 1) ≤ Fintype.card V := by
  classical
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp hcard
  have hdeg := mul_succ_le_degree_of_isErdos944 G h w
  have hsep := succ_le_card_neighbor_not_adj_of_isErdos944 G h hvw
  have hd1 : Disjoint I (G.neighborFinset w) := by
    refine Finset.disjoint_left.mpr fun x hx hxN => ?_
    rw [mem_neighborFinset] at hxN
    exact hI (Finset.mem_coe.mpr hw) (Finset.mem_coe.mpr hx) (G.ne_of_adj hxN) hxN
  have hd2 : Disjoint I ((G.neighborFinset v).filter (fun u => ¬ G.Adj w u)) := by
    refine Finset.disjoint_left.mpr fun x hx hxN => ?_
    have hxv : G.Adj v x := (mem_neighborFinset G v x).mp (Finset.mem_filter.mp hxN).1
    exact hI (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hx) (G.ne_of_adj hxv) hxv
  have hd3 : Disjoint (G.neighborFinset w) ((G.neighborFinset v).filter (fun u => ¬ G.Adj w u)) :=
    Finset.disjoint_left.mpr fun x hxw hxN =>
      (Finset.mem_filter.mp hxN).2 ((mem_neighborFinset G w x).mp hxw)
  have hunion : (I ∪ (G.neighborFinset w ∪ ((G.neighborFinset v).filter (fun u => ¬ G.Adj w u)))).card =
      I.card + ((G.neighborFinset w).card + ((G.neighborFinset v).filter (fun u => ¬ G.Adj w u)).card) := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd1, hd2⟩),
      Finset.card_union_of_disjoint hd3]
  have hle := Finset.card_le_univ
    (I ∪ (G.neighborFinset w ∪ ((G.neighborFinset v).filter (fun u => ¬ G.Adj w u))))
  rw [hunion, card_neighborFinset_eq_degree] at hle
  calc I.card + (m + 1) * (r + 1) = I.card + (m * (r + 1) + (r + 1)) := by ring
    _ ≤ _ := by omega

/-- **Vertex count.** An `IsErdos944 (m + 1) r` graph on `n` vertices with `r ≥ 1` satisfies
`m * (m + 1) * (r + 1) ≤ (m - 1) * n + 1`. Each colour class of an `m`-colouring of `G − v` is an
independent set with at least `r + 1 ≥ 2` elements, and these classes cover the `n - 1` vertices
other than `v`. Lean-checked. -/
theorem mul_mul_succ_le_of_isErdos944 {V : Type u} [Fintype V] (G : SimpleGraph V) {m r : ℕ}
    (h : G.IsErdos944 (m + 1) r) (hr : 1 ≤ r) :
    m * (m + 1) * (r + 1) ≤ (m - 1) * Fintype.card V + 1 := by
  classical
  have hne : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    have h0 := h.1.1
    rw [chromaticNumber_eq_zero_of_isEmpty] at h0
    exact absurd h0 (by exact_mod_cast (Nat.succ_ne_zero m).symm)
  obtain ⟨v⟩ := hne
  obtain ⟨c⟩ := colorable_induce_compl_of_isCritical G h.1 v
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  let f : V → Fin m := fun x => if hx : x = v then ⟨0, hm⟩ else c ⟨x, hx⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.erase v)
    (t := Finset.univ) (f := f) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hsum
  -- Each colour class is independent and has at least `r + 1` elements.
  have hclass : ∀ i : Fin m,
      ((Finset.univ.erase v).filter (fun x => f x = i)).card + (m + 1) * (r + 1) ≤
        Fintype.card V := by
    intro i
    apply card_add_mul_le_card_of_isIndepSet G h
    · intro x hx y hy hxy hadj
      simp only [Finset.coe_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Set.mem_ofPred_eq] at hx hy
      obtain ⟨hxv, hfx⟩ := hx
      obtain ⟨hyv, hfy⟩ := hy
      have hind : (G.induce ({v}ᶜ : Set V)).Adj ⟨x, hxv⟩ ⟨y, hyv⟩ := by simpa using hadj
      refine c.valid hind ?_
      simp only [f, hxv, hyv, dite_false] at hfx hfy
      rw [hfx, hfy]
    · refine (Nat.succ_le_succ hr).trans ((le_card_neighbor_color_of_isErdos944 G h v c i).trans ?_)
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro _ ⟨⟨x, hx⟩, ⟨-, hcx⟩, rfl⟩
      have hxv : x ≠ v := fun hxv => hx (Set.mem_singleton_iff.mpr hxv)
      simp only [Finset.coe_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Set.mem_ofPred_eq]
      exact ⟨hxv, by simpa [f, hxv] using hcx⟩
  have hsumle : (∑ i : Fin m, ((Finset.univ.erase v).filter (fun x => f x = i)).card) +
      m * ((m + 1) * (r + 1)) ≤ m * Fintype.card V := by
    have h1 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hclass i)
    rw [Finset.sum_add_distrib] at h1
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h1
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have e1 : (j + 1) * (j + 1 + 1) * (r + 1) =
      j * ((j + 1 + 1) * (r + 1)) + (j + 1 + 1) * (r + 1) := by ring
  have e2 : (j + 1) * ((j + 1 + 1) * (r + 1)) =
      j * ((j + 1 + 1) * (r + 1)) + (j + 1 + 1) * (r + 1) := by ring
  have e3 : (j + 1) * Fintype.card V = j * Fintype.card V + Fintype.card V := by ring
  rw [Nat.add_sub_cancel, e1]
  rw [e2, e3] at hsumle
  omega

/-- `Nat.card` form of `mul_mul_succ_le_of_isErdos944` for `[Finite V]`. Lean-checked. -/
theorem mul_mul_succ_le_natCard_of_isErdos944 {V : Type u} [Finite V] (G : SimpleGraph V)
    {m r : ℕ} (h : G.IsErdos944 (m + 1) r) (hr : 1 ≤ r) :
    m * (m + 1) * (r + 1) ≤ (m - 1) * Nat.card V + 1 := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact mul_mul_succ_le_of_isErdos944 G h hr

/-- A finite `IsErdos944 4 2` graph has at least 18 vertices (`36 ≤ 2n + 1`). Lean-checked. -/
theorem eighteen_le_natCard_of_isErdos944_four_two {V : Type u} [Finite V] (G : SimpleGraph V)
    (h : G.IsErdos944 4 2) : 18 ≤ Nat.card V := by
  have := mul_mul_succ_le_natCard_of_isErdos944 (m := 3) (r := 2) G h (by norm_num)
  omega

/-- A finite `IsErdos944 5 2` graph has at least 20 vertices (`60 ≤ 3n + 1`). Lean-checked. -/
theorem twenty_le_natCard_of_isErdos944_five_two {V : Type u} [Finite V] (G : SimpleGraph V)
    (h : G.IsErdos944 5 2) : 20 ≤ Nat.card V := by
  have := mul_mul_succ_le_natCard_of_isErdos944 (m := 4) (r := 2) G h (by norm_num)
  omega

end ErdosSwarm.Erdos944
