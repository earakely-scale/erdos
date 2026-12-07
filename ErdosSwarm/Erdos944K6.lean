import ErdosSwarm.Erdos944
import ErdosSwarm.Erdos944Basic
import ErdosSwarm.Erdos944Criterion

/-!
# A six-chromatic witness for Erdős #944

In the circulant on 21 vertices with steps `±1, ±3, ±4, ±5, ±6`, deleting
a vertex leaves five blocks of four vertices. Each block alternates between
two colors, and the first color advances by two modulo five from block to block.

To rule out five colors after deleting an edge, rotate it to `{0,d}` and
choose its orientation so that `d ∈ {1,3,4,5,6}`. All five graphs retain
the clique `6,7,10,11`. A color permutation gives these vertices the colors
`0,1,2,3` in order. The kernel checks the remaining 17 vertices with the
exhaustive coloring search from the five-chromatic construction.
-/

universe u

namespace ErdosSwarm.Erdos944

open SimpleGraph

namespace K6

private def forward (d : Fin 21) : Bool :=
  match d.val with
  | 1 | 3 | 4 | 5 | 6 => true
  | _ => false

private def adjacent (a b : Fin 21) : Bool :=
  forward (b - a) || forward (a - b)

/-- The circulant `C₂₁(1,3,4,5,6)`, lifted to any universe. -/
def graph : SimpleGraph (ULift.{u} (Fin 21)) where
  Adj x y := adjacent x.down y.down = true
  symm := ⟨fun _ _ h => by simpa only [adjacent, Bool.or_comm] using h⟩
  loopless := ⟨fun x => by simp [adjacent, forward]⟩

private def punctureColor (x : Fin 21) : Fin 5 :=
  let i := x.val - 1
  Fin.ofNat 5 (2 * (i / 4) + i % 2)

private theorem punctureColor_valid : ∀ x y : Fin 21, x ≠ 0 → y ≠ 0 →
    adjacent x y = true → punctureColor x ≠ punctureColor y := by decide +kernel

/-- Rotating the coloring of vertices `1,…,20` colors the complement of any vertex. -/
theorem delete_vertex_colorable (v : ULift.{u} (Fin 21)) :
    (graph.induce {v}ᶜ).Colorable 5 := by
  refine ⟨Coloring.mk (fun x => punctureColor (x.1.down - v.down)) ?_⟩
  intro x y h
  apply punctureColor_valid
  · exact sub_ne_zero.mpr fun he => x.2 (ULift.down_injective he)
  · exact sub_ne_zero.mpr fun he => y.2 (ULift.down_injective he)
  · change adjacent x.1.down y.1.down = true at h
    simpa [adjacent] using h

-- Visit 6,7,10,11 first, then 8,9 and the rest in cyclic order.
private def label (i : ℕ) : Fin 21 :=
  let j := match i with
    | 2 => 4
    | 3 => 5
    | 4 => 2
    | 5 => 3
    | n => n
  Fin.ofNat 21 (6 + j)

private def deletedAdj (d : Fin 21) (i j : ℕ) : Bool :=
  adjacent (label i) (label j) && decide (s(label i, label j) ≠ s(0, d))

private theorem first_four_clique : ∀ (d : Fin 21) (i j : Fin 4), i ≠ j →
    deletedAdj d i j = true := by decide +kernel

private theorem search_fails : ∀ d : Fin 21, forward d = true →
    search (deletedAdj d) 5 17 (List.range 4) = false := by decide +kernel

private theorem translated_adj {x y : ULift.{u} (Fin 21)} {i j : ℕ}
    (h : deletedAdj (y.down - x.down) i j = true) :
    (graph.deleteEdges {s(x, y)}).Adj (.up (label i + x.down)) (.up (label j + x.down)) := by
  simp only [deletedAdj, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨?_, fun he => h.2 ?_⟩
  · change adjacent (label i + x.down) (label j + x.down) = true
    simpa [adjacent] using h.1
  · simpa [Sym2.map_mk] using
      congrArg (Sym2.map (fun v : ULift.{u} (Fin 21) => v.down - x.down)) he

private theorem not_colorable_forward (x y : ULift.{u} (Fin 21))
    (hd : forward (y.down - x.down) = true) :
    ¬ (graph.deleteEdges {s(x, y)}).Colorable 5 := by
  rintro ⟨C⟩
  let d := y.down - x.down
  let col (i : ℕ) := C (.up (label i + x.down))
  have proper (i j : ℕ) (h : deletedAdj d i j = true) : col i ≠ col j :=
    C.valid (translated_adj h)
  have hinj : Function.Injective (fun i : Fin 4 => col i) := by
    intro i j he
    exact by_contra fun hij => proper i j (first_four_clique d i j hij) he
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (fun i : Fin 4 => col i)
    Fin.castSucc hinj (Fin.castSucc_injective 4)
  let f (i : ℕ) : ℕ := (π (col i)).val
  have hseed : (List.range 4).map f = List.range 4 := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro i hi
    exact congrArg Fin.val (hπ ⟨i, List.mem_range.mp hi⟩)
  have found := search_of_proper (deletedAdj d) 5 21 f (fun i _ => (π (col i)).isLt)
    (fun i j _ _ ha he => proper i j ha (π.injective (Fin.ext he))) 17 4 rfl
  rw [hseed, search_fails d hd] at found
  contradiction

/-- The full graph needs more than five colors. -/
theorem not_five_colorable : ¬ graph.{u}.Colorable 5 := fun h =>
  not_colorable_forward (.up 0) (.up 1) (by decide) (h.mono_left (graph.deleteEdges_le _))

/-- Deleting any single edge still leaves a graph requiring more than five colors. -/
theorem delete_edge_not_five_colorable (e : Sym2 (ULift.{u} (Fin 21))) :
    ¬ (graph.deleteEdges {e}).Colorable 5 := by
  induction e using Sym2.ind with
  | h x y =>
    by_cases hxy : graph.Adj x y
    · rcases Bool.or_eq_true_iff.mp (show adjacent x.down y.down = true from hxy) with h | h
      · exact not_colorable_forward x y h
      · rw [Sym2.eq_swap]
        exact not_colorable_forward y x h
    · have hG : graph.deleteEdges {s(x, y)} = graph := by
        rwa [deleteEdges_eq_self, Set.disjoint_singleton_right, mem_edgeSet]
      rw [hG]
      exact not_five_colorable

/-- The 21-vertex circulant has chromatic number six. -/
theorem chromatic_number : graph.{u}.chromaticNumber = 6 := by
  apply (chromaticNumber_eq_iff_colorable_not_colorable (n := 5)).2
  exact ⟨colorable_succ_of_induce_compl graph (.up 0) (delete_vertex_colorable _),
    not_five_colorable⟩

/-- Every vertex is critical. -/
theorem isCritical : graph.{u}.IsCritical 6 := by
  refine ⟨chromatic_number, fun v => ?_⟩
  show ((⊤ : graph.{u}.Subgraph).deleteVerts {v}).coe.chromaticNumber <
    (⊤ : graph.{u}.Subgraph).coe.chromaticNumber
  rw [chromaticNumber_congr Subgraph.topIso, chromatic_number]
  exact lt_of_le_of_lt ((delete_vertex_colorable v).of_hom
    (deleteVertsHom graph v)).chromaticNumber_le (by norm_num)

/-- No single edge is critical. -/
theorem no_critical_edge (e : Sym2 (ULift.{u} (Fin 21))) : ¬ graph.IsCriticalEdge e := by
  change ¬ (graph.deleteEdges {e}).chromaticNumber < graph.chromaticNumber
  rw [chromatic_number, not_lt]
  exact (le_chromaticNumber_iff_not_colorable (n := 6) (by decide)).2
    (delete_edge_not_five_colorable e)

end K6

/-- The six-chromatic case of Dirac's conjecture for Erdős #944. -/
theorem dirac_six : ∃ (V : Type u) (G : SimpleGraph V),
    _root_.Erdos944.SimpleGraph.IsErdos944 G 6 1 :=
  ⟨ULift.{u} (Fin 21), K6.graph, (isErdos944_one_iff _ _).2 ⟨K6.isCritical, K6.no_critical_edge⟩⟩

end ErdosSwarm.Erdos944
