import FormalConjectures.ErdosProblems.«835»

/-!
# A sum coloring of the Johnson graph

Color a `k`-subset of `Fin n` by its element sum modulo `n`. Adjacent vertices each add one
element to their common intersection. Their colors determine the residues of those added elements
after cancelling the common sum.
-/

namespace ErdosSwarm.Erdos835SumColoring

open Finset SimpleGraph

/-- Adjacent vertices have different element sums modulo `n`. -/
theorem sum_mod_ne (n k : ℕ) (hn : 0 < n) {s t : {s : Finset (Fin n) // #s = k}}
    (h : J(n, k).Adj s t) :
    (∑ i ∈ s.val, (i : ℕ)) % n ≠ (∑ i ∈ t.val, (i : ℕ)) % n := by
  let u := s.val ∩ t.val
  have hu : #u + 1 = k := h
  obtain ⟨a, ha, hs⟩ : ∃ a ∉ u, insert a u = s.val :=
    exists_eq_insert_iff.mpr ⟨inter_subset_left, hu.trans s.property.symm⟩
  obtain ⟨b, hb, ht⟩ : ∃ b ∉ u, insert b u = t.val :=
    exists_eq_insert_iff.mpr ⟨inter_subset_right, hu.trans t.property.symm⟩
  intro heq
  rw [← hs, ← ht, sum_insert ha, sum_insert hb] at heq
  let c : Fin n := ⟨(∑ i ∈ u, (i : ℕ)) % n, Nat.mod_lt _ hn⟩
  have hsum : a + c = b + c := Fin.ext (by simpa only [Fin.val_add, c, Nat.add_mod_mod] using heq)
  have hab : a = b := add_right_cancel hsum
  subst b
  exact h.ne (Subtype.ext (hs.symm.trans ht))

/-- The element sum gives an `n`-coloring of `J(n, k)` for positive `n`. -/
theorem colorable (n k : ℕ) (hn : 0 < n) : J(n, k).Colorable n := by
  refine ⟨Coloring.mk (fun s => ⟨(∑ i ∈ s.val, (i : ℕ)) % n, Nat.mod_lt _ hn⟩) ?_⟩
  intro s t h heq
  exact sum_mod_ne n k hn h (congrArg Fin.val heq)

/-- The chromatic number of the middle Johnson graph is at most `2 * k`. -/
theorem chromaticNumber_le (k : ℕ) (hk : 0 < k) :
    J(2 * k, k).chromaticNumber ≤ ((2 * k : ℕ) : ℕ∞) :=
  (colorable (2 * k) k (by omega)).chromaticNumber_le

end ErdosSwarm.Erdos835SumColoring
