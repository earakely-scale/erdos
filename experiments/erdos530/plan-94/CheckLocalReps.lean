import ErdosSwarm

/-!
# Root-import checks for the local representation bound in Erdős #530

At the minimum level, the five consecutive points of `range 5` form an
independent live set. They have four representations of difference one
and five ordered representations of sum four, including the diagonal.
-/

open Finset ErdosSwarm.Erdos530Gap Refinement Refinement.Accounting ErdosSwarm.Erdos530Gap94
open ErdosSwarm.Erdos530Gap103 (leaves)
open ErdosSwarm.Erdos530Gap96 (diffCount sumCount)
open scoped Classical

example : LocalReps := local_reps

example {C : Finset ℕ} {L : ℕ} (hL : 12 ≤ L) (P) (hP : P ∈ leaves C L)
    (S : Finset ℕ) (hS : S ⊆ P.live) (hind : P.graph.IsIndepSet (S : Set ℕ)) :
    (∀ d, 0 < d → (diffCount S d : ℝ) ≤ 3 * (L : ℝ) ^ 2) ∧
      ∀ j, (sumCount S j : ℝ) ≤ 3 * (L : ℝ) ^ 2 :=
  local_reps hL P hP S hS hind

example : diffCount (range 5) 1 = 4 ∧ sumCount (range 5) 4 = 5 := by decide

example : ∃ P ∈ leaves (range 5) 12, P.live = range 5 ∧ RepBound P.live (3 * (12 : ℝ) ^ 2) := by
  classical
  let C := range 5
  let s : State := ⟨∅, C, ∅, ∅⟩
  have missed (F : Faces) (k d : ℕ) (a : LinkAction) (h : F.card < d) :
      chooseQuery s F k d a = none := by
    unfold chooseQuery
    dsimp only
    split
    next hex =>
      obtain ⟨p, hp⟩ := hex
      exact (h.not_ge ((mem_filter.mp hp).2.trans (card_filter_le _ _))).elim
    rfl
  have ha : (active s).card ≤ 3 := calc
    _ ≤ (quads C).card := card_le_card (active_sub s)
    _ = (additiveQuadruples C).card := card_quads C
    _ = 3 := by decide
  have stop : query s 12 = none := by
    rw [query, missed s.edges 1 12 _ (by decide), missed s.triples 2 12 _ (by decide),
      missed s.triples 1 (12 ^ 2) _ (by decide), missed (active s) 2 (12 ^ 2) _ (by omega),
      missed (active s) 1 (12 ^ 3) _ (by omega)]
    rfl
  have stable (n : ℕ) : run C 12 (fun _ p => decide (p ⊆ (∅ : Finset ℕ))) n = (s, ∅) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [run, ih, stop]
  have leaf : s.leaf ∈ leaves C 12 := by
    simp only [leaves, mem_image, mem_filter, mem_powerset]
    exact ⟨∅, ⟨empty_subset _, by simp [IsSidon]⟩, by rw [follow, stable]⟩
  refine ⟨s.leaf, leaf, rfl, local_reps (by decide) s.leaf leaf C Subset.rfl ?_⟩
  intro x _ y _ _ he
  exact notMem_empty _ he.2

#print axioms ErdosSwarm.Erdos530Gap94.terminal_matching_card_le
#print axioms ErdosSwarm.Erdos530Gap94.local_reps
