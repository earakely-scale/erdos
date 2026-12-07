import FormalConjectures.ErdosProblems.«944»

/-!
# Erdős Problem 944: Dirac's conjecture for `k = 5`

Dirac asked for a `k`-chromatic graph in which every vertex is critical but no single edge is
critical (FC: `Erdos944.erdos_944.variants.dirac_conjecture.k_eq_5`, proved by Brown in 1992).

We take the circulant graph `C₁₇(1, 3, 4, 5)`: vertices `ℤ/17`, with `x ~ y` iff
`y - x ≡ ±1, ±3, ±4, ±5 (mod 17)`. It was found by an exhaustive search of circulants
(experiments/erdos944/dirac-k5/). We have not checked whether it is the graph of Brown's 1992
construction. Then:

* it is 5-colourable (colour `x` by `x % 2 + 2 * (x / 4 % 2)`, and vertex 16 by 4);
* deleting any vertex leaves a 4-colourable graph (the same colouring, rotated);
* deleting any single edge leaves a graph that is not 4-colourable.

The last fact, which also gives `¬ Colorable 4` of the graph itself, is checked by `search`, an
exhaustive colouring search proved sound in `not_colorable_of_search` and evaluated by the
kernel (`decide +kernel`; nothing is compiled to native code). Each search visits at most about two thousand
partial colourings.
-/

universe u

namespace ErdosSwarm.Erdos944

open SimpleGraph

-- A sound exhaustive colouring search.

/-- `okColor adj cs c`: giving vertex `cs.length` the colour `c` clashes with no earlier vertex
adjacent to it in `adj`, where `cs` lists the colours of vertices `0, …, cs.length - 1`. -/
def okColor (adj : ℕ → ℕ → Bool) (cs : List ℕ) (c : ℕ) : Bool :=
  (List.range cs.length).all fun i => !adj i cs.length || cs.getD i 0 != c

/-- `search adj k fuel cs`: some colouring of the next `fuel` vertices with colours `< k`
extends `cs` without a clash along `adj`. -/
def search (adj : ℕ → ℕ → Bool) (k : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | fuel + 1, cs =>
    (List.range k).any fun c => okColor adj cs c && search adj k fuel (cs ++ [c])

/-- Every proper colouring of `0, …, n - 1` is found by the search. -/
theorem search_of_proper (adj : ℕ → ℕ → Bool) (k n : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < k) (hp : ∀ i j, i < j → j < n → adj i j = true → f i ≠ f j) :
    ∀ fuel m, m + fuel = n → search adj k fuel ((List.range m).map f) = true := by
  intro fuel
  induction fuel with
  | zero => intro m _; simp [search]
  | succ fuel ih =>
    intro m hm
    simp only [search, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    refine ⟨f m, hf m (by omega), ?_, ?_⟩
    · simp only [okColor, List.all_eq_true, List.mem_range, List.length_map, List.length_range]
      intro i hi
      have hget : ((List.range m).map f).getD i 0 = f i := by
        simp [List.getD_eq_getElem?_getD, hi]
      rw [hget]
      by_cases h : adj i m = true
      · have hne := hp i m hi (by omega) h
        simp [hne]
      · simp [h]
    · have e : (List.range m).map f ++ [f m] = (List.range (m + 1)).map f := by
        simp [List.range_succ]
      rw [e]
      exact ih (m + 1) (by omega)

/-- Soundness: if the search over all `n` vertices fails, a graph containing the edges of `adj`
(through an enumeration `e : V ≃ Fin n`) is not `k`-colourable. -/
theorem not_colorable_of_search {V : Type*} {n k : ℕ} (e : V ≃ Fin n) {H : SimpleGraph V}
    (adj : ℕ → ℕ → Bool)
    (hadj : ∀ i j : Fin n, i < j → adj i j = true → H.Adj (e.symm i) (e.symm j))
    (hs : search adj k n [] = false) : ¬ H.Colorable k := by
  rintro ⟨C⟩
  let f : ℕ → ℕ := fun i => if h : i < n then (C (e.symm ⟨i, h⟩) : ℕ) else 0
  have key := search_of_proper adj k n f
    (by intro i hi; simp only [f, hi, dite_true]; exact (C _).isLt)
    (by
      intro i j hij hj ha
      have hi : i < n := by omega
      have hadj' := hadj ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using hij) ha
      simp only [f, hi, hj, dite_true]
      intro heq
      exact C.valid hadj' (Fin.ext heq))
    n 0 (by simp)
  simp only [List.range_zero, List.map_nil] at key
  rw [hs] at key
  exact Bool.false_ne_true key

-- The graph `C₁₇(1, 3, 4, 5)`.

/-- The connection set `±{1, 3, 4, 5}` modulo 17. -/
def diffOK (d : ℕ) : Bool :=
  d == 1 || d == 3 || d == 4 || d == 5 || d == 12 || d == 13 || d == 14 || d == 16

/-- Adjacency of `C₁₇(1, 3, 4, 5)` on the labels `0, …, 16`. -/
def circB (i j : ℕ) : Bool := diffOK ((j + 17 - i) % 17)

theorem circB_symm : ∀ a b : Fin 17, circB a b = circB b a := by decide

theorem circB_irrefl : ∀ a : Fin 17, circB a a = false := by decide

/-- `C₁₇(1, 3, 4, 5)`, on `ULift (Fin 17)` so that it lives in every universe. -/
def G17 : SimpleGraph (ULift.{u} (Fin 17)) where
  Adj x y := circB x.down y.down = true
  symm := ⟨fun x y h => by simpa [circB_symm y.down x.down] using h⟩
  loopless := ⟨fun x h => by simp [circB_irrefl x.down] at h⟩

theorem G17_adj {x y : ULift.{u} (Fin 17)} : G17.Adj x y ↔ circB x.down y.down = true :=
  Iff.rfl

/-- The enumeration of the vertices. -/
def enum : ULift.{u} (Fin 17) ≃ Fin 17 := Equiv.ulift

/-- The 4-colouring of `C₁₇(1, 3, 4, 5)` minus the vertex 16, and (with 16 coloured 4) a
5-colouring of the whole graph. -/
def col5 (x : ℕ) : ℕ := if x = 16 then 4 else x % 2 + 2 * (x / 4 % 2)

theorem col5_lt : ∀ a : Fin 17, col5 a < 5 := by decide

theorem col5_ok : ∀ a b : Fin 17, circB a b = true → col5 a ≠ col5 b := by decide

/-- Rotating the colouring: with `v` deleted, `x ↦ col5 ((x + 16 - v) % 17)` uses colours
`< 4` and is proper. -/
theorem col5_rot_lt : ∀ v x : Fin 17, x ≠ v → col5 ((x + 16 - v) % 17) < 4 := by decide

theorem col5_rot_ok : ∀ v x y : Fin 17, x ≠ v → y ≠ v → circB x y = true →
    col5 ((x + 16 - v) % 17) ≠ col5 ((y + 16 - v) % 17) := by decide

/-- Adjacency of `C₁₇(1, 3, 4, 5)` minus the edge `{a, b}`. -/
def adjDel (a b : ℕ) (i j : ℕ) : Bool :=
  circB i j && !((i == a && j == b) || (i == b && j == a))

/-- The kernel check: deleting the edge `{0, d}`, `d ∈ {1, 3, 4, 5}`, leaves no 4-colouring.
By rotation and reflection this covers every edge (four searches). -/
theorem search_del : ∀ d : Fin 17, (d : ℕ) ≤ 5 → circB 0 d = true →
    search (adjDel 0 d) 4 17 [] = false := by
  decide +kernel

/-- Rotation invariance of the circulant. -/
theorem circB_add : ∀ a i j : Fin 17, circB (i + a : Fin 17) (j + a : Fin 17) = circB i j := by
  decide +kernel

theorem circB_zero_sub : ∀ a b : Fin 17, circB a b = true → circB 0 (b - a : Fin 17) = true := by
  decide +kernel

/-- Every edge has an orientation of length at most 5. -/
theorem circB_short : ∀ a b : Fin 17, circB a b = true →
    ((b - a : Fin 17) : ℕ) ≤ 5 ∨ ((a - b : Fin 17) : ℕ) ≤ 5 := by
  decide +kernel

/-- The colouring classes as a `Fin 5`-valued colouring. -/
theorem G17_colorable5 : G17.{u}.Colorable 5 :=
  ⟨Coloring.mk (fun x => ⟨col5 x.down, col5_lt x.down⟩) fun {x y} h =>
    fun he => col5_ok x.down y.down h (congrArg Fin.val he)⟩

/-- `G17` minus an edge `{x, y}` with `y - x ∈ {1, 3, 4, 5}` is not 4-colourable. -/
theorem not_colorable_deleteEdge_of_short {x y : ULift.{u} (Fin 17)} (hxy : G17.Adj x y)
    (hs : ((y.down - x.down : Fin 17) : ℕ) ≤ 5) :
    ¬ (G17.deleteEdges {s(x, y)}).Colorable 4 := by
  · set a := x.down with ha
    set d := y.down - x.down with hd
    let e : ULift.{u} (Fin 17) ≃ Fin 17 := Equiv.ulift.trans (Equiv.subRight a)
    have he : ∀ i : Fin 17, e.symm i = ULift.up (i + a) := fun i => rfl
    refine not_colorable_of_search e (adjDel 0 d) ?_ (search_del d hs (circB_zero_sub _ _ hxy))
    intro i j _ hij
    simp only [adjDel, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hij
    obtain ⟨hc, ⟨h1, h2⟩⟩ := hij
    rw [he, he, deleteEdges_adj]
    refine ⟨?_, ?_⟩
    · show circB (i + a : Fin 17) (j + a : Fin 17) = true
      rw [circB_add]; exact hc
    · rw [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
      · have hi' : i = 0 := by
          have := congrArg ULift.down hi; simpa [ha] using this
        have hj' : j = d := by
          have := congrArg ULift.down hj
          simp only at this
          rw [hd, ← this, add_sub_cancel_right]
        rcases h1 with h | h
        · exact h (by simp [hi'])
        · exact h (by simp [hj'])
      · have hj' : j = 0 := by
          have := congrArg ULift.down hj; simpa [ha] using this
        have hi' : i = d := by
          have := congrArg ULift.down hi
          simp only at this
          rw [hd, ← this, add_sub_cancel_right]
        rcases h2 with h | h
        · exact h (by simp [hi'])
        · exact h (by simp [hj'])

/-- `G17` minus any edge is not 4-colourable. -/
theorem not_colorable_deleteEdge_of_adj {x y : ULift.{u} (Fin 17)} (hxy : G17.Adj x y) :
    ¬ (G17.deleteEdges {s(x, y)}).Colorable 4 := by
  rcases circB_short x.down y.down hxy with hs | hs
  · exact not_colorable_deleteEdge_of_short hxy hs
  · rw [Sym2.eq_swap]
    exact not_colorable_deleteEdge_of_short hxy.symm hs

/-- `G17` is not 4-colourable. -/
theorem G17_not_colorable4 : ¬ G17.{u}.Colorable 4 := fun hc =>
  not_colorable_deleteEdge_of_adj (x := ULift.up 0) (y := ULift.up 1)
    (G17_adj.2 (by decide))
    (hc.mono_left (deleteEdges_le _))

/-- `G17` minus any `s(x, y)` (an edge or not) is not 4-colourable. -/
theorem not_colorable_deleteEdge (x y : ULift.{u} (Fin 17)) :
    ¬ (G17.deleteEdges {s(x, y)}).Colorable 4 := by
  by_cases hxy : G17.Adj x y
  · exact not_colorable_deleteEdge_of_adj hxy
  · have : G17.deleteEdges {s(x, y)} = G17 := by
      rw [deleteEdges_eq_self, Set.disjoint_singleton_right, mem_edgeSet]
      exact hxy
    rw [this]
    exact G17_not_colorable4
/-- `G17` has chromatic number 5. -/
theorem G17_chromaticNumber : G17.{u}.chromaticNumber = 5 := by
  have := (chromaticNumber_eq_iff_colorable_not_colorable (G := G17.{u}) (n := 4)).2
    ⟨G17_colorable5, G17_not_colorable4⟩
  rw [this]
  norm_num

/-- Deleting any vertex leaves a 4-colourable graph: the colouring `col5`, rotated. -/
theorem G17_deleteVert_colorable (v : ULift.{u} (Fin 17)) :
    ((⊤ : G17.{u}.Subgraph).deleteVerts {v}).coe.Colorable 4 := by
  have hne : ∀ w : ((⊤ : G17.{u}.Subgraph).deleteVerts {v}).verts, w.1.down ≠ v.down := by
    rintro ⟨w, hw⟩ h
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and] at hw
    exact hw (ULift.ext _ _ h)
  refine ⟨Coloring.mk (fun w => ⟨col5 (((w.1.down : ℕ) + 16 - (v.down : ℕ)) % 17),
    col5_rot_lt v.down w.1.down (hne w)⟩) ?_⟩
  intro w w' h he
  rw [Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj] at h
  exact col5_rot_ok v.down w.1.down w'.1.down (hne w) (hne w') h.2.2.2.2
    (congrArg Fin.val he)

/-- Every vertex of `G17` is critical. -/
theorem G17_isCritical : G17.{u}.IsCritical 5 := by
  refine ⟨G17_chromaticNumber, fun v => ?_⟩
  show ((⊤ : G17.{u}.Subgraph).deleteVerts {v}).coe.chromaticNumber <
    (⊤ : G17.{u}.Subgraph).coe.chromaticNumber
  rw [chromaticNumber_congr Subgraph.topIso, G17_chromaticNumber]
  exact lt_of_le_of_lt (G17_deleteVert_colorable v).chromaticNumber_le (by norm_num)

/-- No set of at most one edge is critical in `G17`. -/
theorem G17_one_lt_ncard (edges : Set (Sym2 (ULift.{u} (Fin 17))))
    (h : G17.IsCriticalEdges edges) : 1 < edges.ncard := by
  by_contra hle
  rw [not_lt] at hle
  unfold IsCriticalEdges at h
  rcases (Set.ncard_le_one_iff_eq (Set.toFinite _)).1 hle with rfl | ⟨e, rfl⟩
  · rw [deleteEdges_empty] at h
    exact lt_irrefl _ h
  · induction e using Sym2.ind with
    | h x y =>
      rw [G17_chromaticNumber] at h
      have h5 : ((5 : ℕ) : ℕ∞) ≤ (G17.deleteEdges {s(x, y)}).chromaticNumber :=
        (le_chromaticNumber_iff_not_colorable (n := 5) (by norm_num)).2
          (not_colorable_deleteEdge x y)
      exact absurd h (not_lt.2 (by simpa using h5))

/-- **Dirac's conjecture for `k = 5`** (Brown 1992), FC's
`Erdos944.erdos_944.variants.dirac_conjecture.k_eq_5`: the circulant `C₁₇(1, 3, 4, 5)` has
chromatic number 5, every vertex is critical, and no edge is critical. -/
theorem dirac_conjecture_k_eq_5 :
    type_of% @Erdos944.erdos_944.variants.dirac_conjecture.k_eq_5.{u} :=
  ⟨ULift.{u} (Fin 17), G17, G17_isCritical, G17_one_lt_ncard⟩

end ErdosSwarm.Erdos944
