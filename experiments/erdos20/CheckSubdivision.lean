import ErdosSwarm

/-! Root-import checks for the subdivided bipartite graph and its sunflower bounds. -/

namespace CheckSubdivision

open ErdosSwarm.Erdos20

example (s : ℕ) : Fintype.card (SubdivisionVertex s) = 2 * s + 1 := by
  simp [SubdivisionVertex]

example (s : ℕ) : (subdivisionEdges s).ncard = s ^ 2 + s / 2 :=
  subdivisionEdges_ncard s

example (s : ℕ) : ∀ A ∈ subdivisionEdges s, A.ncard = 2 :=
  fun _ => subdivisionEdges_uniform

example (s : ℕ) (hs : 1 ≤ s) :
    ¬ ∃ S ⊆ subdivisionEdges s, S.ncard = s + 1 ∧ IsSunflower S :=
  subdivisionEdges_no_sunflower hs

example : ∀ s : ℕ, 1 ≤ s → s ^ 2 + s / 2 < _root_.Erdos20.f 2 (s + 1) :=
  subdivision_lt_f_two

example : ∀ s r : ℕ, 1 ≤ s → 1 ≤ r →
    (s ^ 2 + s / 2) ^ r < _root_.Erdos20.f (2 * r) (s + 1) :=
  subdivision_pow_lt_f

example : 1 < _root_.Erdos20.f 2 2 := subdivision_lt_f_two 1 (by decide)
example : 10 < _root_.Erdos20.f 2 4 := subdivision_lt_f_two 3 (by decide)
example : 27 < _root_.Erdos20.f 2 6 := subdivision_lt_f_two 5 (by decide)
example : 729 < _root_.Erdos20.f 4 6 := subdivision_pow_lt_f 5 2 (by decide) (by decide)

#print axioms ErdosSwarm.Erdos20.subdivisionEdges_no_sunflower
#print axioms ErdosSwarm.Erdos20.subdivision_lt_f_two
#print axioms ErdosSwarm.Erdos20.subdivision_pow_lt_f

end CheckSubdivision
