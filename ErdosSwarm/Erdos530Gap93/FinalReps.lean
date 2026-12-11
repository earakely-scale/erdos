import ErdosSwarm.Erdos530Gap93.Termination
import ErdosSwarm.Erdos530Gap94.LocalReps

/-!
# Equal sums and differences in the final refinement for Erdős #530

At a terminal state, the two pair queries give strict degree bounds in the stored
triples and the active quadruples. Lemma 5 of
`experiments/erdos530/upper-slope-threshold/NOTES.md` uses thresholds `2L` and
`16L²`, so a matching of pairs with equal sums or equal positive differences has
at most `16L² + 4L − 2` members. The sum count allows one diagonal, and the difference
count splits into two matchings according to the parity of the quotient by the gap.

The initial Sidon containers are described in
[Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset ErdosSwarm.Erdos530Gap Refinement
open ErdosSwarm.Erdos530Gap94 (AdditiveMatchingBound RepBound incident_lt_of_chooseQuery_eq_none
  matching_bound_of_pair_degrees repBound_of_matching)
open scoped Classical

/-- The two pair tests in a terminal run bound every additive matching in an
independent live subset for any choice of the five thresholds. -/
theorem matching_bound_of_queryT_eq_none {s : State} {th : Thresholds}
    (hs : StoredFaces s) (stop : queryT s th = none) {S : Finset ℕ} (hS : S ⊆ s.live)
    (hind : s.leaf.graph.IsIndepSet (S : Set ℕ)) :
    AdditiveMatchingBound S (th.pairActive + 2 * th.pairTriples - 2) := by
  refine matching_bound_of_pair_degrees hs.edges hs.triples ?_ hS hind
  rw [queryT, List.findSome?_eq_none_iff] at stop
  intro p hp hk
  exact ⟨incident_lt_of_chooseQuery_eq_none
      (stop (chooseQuery s s.triples 2 th.pairTriples .removeVertices) (by simp)) hp hk,
    incident_lt_of_chooseQuery_eq_none
      (stop (chooseQuery s (active s) 2 th.pairActive .insertEdges) (by simp)) hp hk⟩

/-- The ordered sum and positive-difference bound of the final five-rule refinement. -/
theorem final_reps {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) {S : Finset ℕ} (hS : S ⊆ P.live)
    (hind : P.graph.IsIndepSet (S : Set ℕ)) :
    RepBound S (32 * (L : ℝ) ^ 2 + 8 * L) := by
  obtain ⟨I, _, rfl⟩ := mem_image.mp hP
  let th := Thresholds.final L
  let answer := fun (_ : ℕ) (p : Finset ℕ) => decide (p ⊆ I)
  have hpos : 0 < L := by omega
  have ht : 0 < th.pairTriples := by dsimp [th, Thresholds.final]; positivity
  have ha : 0 < th.pairActive := by dsimp [th, Thresholds.final]; positivity
  have hs := runT_storedFaces C th answer ht ha (steps C)
  have stop := runT_terminates C th answer ht ha
  have hmatch := matching_bound_of_queryT_eq_none hs stop hS hind
  have budget : 2 * (th.pairActive + 2 * th.pairTriples - 2) + 1 ≤
      32 * L ^ 2 + 8 * L := by
    dsimp [th, Thresholds.final]
    omega
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
    repBound_of_matching hmatch budget

end ErdosSwarm.Erdos530Gap93
