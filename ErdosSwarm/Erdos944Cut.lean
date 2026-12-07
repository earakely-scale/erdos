import ErdosSwarm.Erdos944Degree
import ErdosSwarm.Erdos944Finite
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Edge cuts in Erdős problem 944

Colour the two sides of a nontrivial cut with `m` colours using vertex-criticality.
Cyclically shifting the colours on one side makes each crossing edge monochromatic
for exactly one shift. In a witness for `(m + 1, r)`, every shift produces at least
`r + 1` monochromatic edges, so the cut has at least `m * (r + 1)` edges.
-/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944

universe u

/-- The edges with one endpoint in `S` and the other in its complement. -/
def cutEdges {V : Type u} (G : SimpleGraph V) (S : Set V) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ ∃ x ∈ S, ∃ y ∉ S, e = s(x, y)}

/-- The cut around a single vertex consists of its incident edges. -/
theorem cutEdges_singleton {V : Type u} (G : SimpleGraph V) (v : V) :
    cutEdges G {v} = G.incidenceSet v := by
  ext e
  constructor
  · rintro ⟨he, x, hx, y, _, rfl⟩
    obtain rfl : x = v := hx
    exact ⟨he, Sym2.mem_mk_left _ _⟩
  · rintro ⟨he, hv⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
    exact ⟨he, v, rfl, w, (G.mem_edgeSet.mp he).ne.symm, rfl⟩

private theorem colorable_induce_of_nonempty_compl {V : Type u} {G : SimpleGraph V} {m : ℕ}
    (hG : G.IsCritical (m + 1)) {S : Set V} (hSc : Sᶜ.Nonempty) :
    (G.induce S).Colorable m := by
  obtain ⟨v, hv⟩ := hSc
  have hsub : S ⊆ ({v}ᶜ : Set V) := fun x hx he => hv (Set.mem_singleton_iff.mp he ▸ hx)
  exact (colorable_induce_compl_of_isCritical G hG v).of_hom (G.induceHomOfLE hsub).toHom

/-- Every nontrivial cut in a witness for `(m + 1, r)` contains at least
`m * (r + 1)` edges. -/
theorem mul_succ_le_ncard_cutEdges {V : Type u} (G : SimpleGraph V) {m r : ℕ} (hm : 1 ≤ m)
    (h : G.IsErdos944 (m + 1) r) {S : Set V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    m * (r + 1) ≤ (cutEdges G S).ncard := by
  classical
  have : NeZero m := ⟨by omega⟩
  have : Finite V := finite_of_isErdos944 h (by omega)
  obtain ⟨left⟩ := colorable_induce_of_nonempty_compl h.1 hSc
  obtain ⟨right⟩ := colorable_induce_of_nonempty_compl (S := Sᶜ) h.1 (by simpa using hS)
  let color (i : Fin m) (v : V) : Fin m :=
    if hv : v ∈ S then left ⟨v, hv⟩ else right ⟨v, hv⟩ + i
  let mono (i : Fin m) : Set (Sym2 V) :=
    {e | e ∈ G.edgeSet ∧ ∀ x ∈ e, ∀ y ∈ e, color i x = color i y}
  have pair (i : Fin m) (x y : V) :
      s(x, y) ∈ mono i ↔ G.Adj x y ∧ color i x = color i y := by
    change (G.Adj x y ∧ ∀ a ∈ s(x, y), ∀ b ∈ s(x, y), color i a = color i b) ↔ _
    simp [eq_comm (a := color i y) (b := color i x)]
  have crosses (i : Fin m) : mono i ⊆ cutEdges G S := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      obtain ⟨hxy, hc⟩ := (pair i x y).mp he
      refine ⟨hxy, ?_⟩
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · exact (left.valid (show (G.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
          (by simpa [color, hx, hy] using hc)).elim
      · exact ⟨x, hx, y, hy, rfl⟩
      · exact ⟨y, hy, x, hx, Sym2.eq_swap⟩
      · exact (right.valid (show (G.induce Sᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
          (by simpa [color, hx, hy] using hc)).elim
  have disjoint : Pairwise (fun i j => Disjoint (mono i) (mono j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro e hi hj
    obtain ⟨_, x, hx, y, hy, rfl⟩ := crosses i hi
    have hi' := ((pair i x y).mp hi).2
    have hj' := ((pair j x y).mp hj).2
    simp only [color, hx, hy, dite_true, dite_false] at hi' hj'
    exact hij (add_left_cancel (hi'.symm.trans hj'))
  have cover : (⋃ i, mono i) = cutEdges G S := by
    apply Set.Subset.antisymm (Set.iUnion_subset crosses)
    rintro e ⟨hxy, x, hx, y, hy, rfl⟩
    refine Set.mem_iUnion.mpr ⟨left ⟨x, hx⟩ - right ⟨y, hy⟩, (pair _ x y).mpr ⟨hxy, ?_⟩⟩
    simp [color, hx, hy]
  have lower (i : Fin m) : r + 1 ≤ (mono i).ncard :=
    (isErdos944_iff_monochromatic G h.1).mp h (color i)
  calc
    m * (r + 1) = ∑ _ : Fin m, (r + 1) := by simp
    _ ≤ ∑ i, (mono i).ncard := Finset.sum_le_sum fun i _ => lower i
    _ = (⋃ i, mono i).ncard := by
      simpa only [finsum_eq_sum_of_fintype] using
        (Set.ncard_iUnion_of_finite (fun i => (mono i).toFinite) disjoint).symm
    _ = (cutEdges G S).ncard := congrArg Set.ncard cover

end ErdosSwarm.Erdos944
