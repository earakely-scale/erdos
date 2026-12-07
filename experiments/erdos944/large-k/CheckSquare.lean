import ErdosSwarm

/-! Root-import checks for the square-tile component of Erdős #944. -/

open ErdosSwarm.Erdos944.LargeK
open Erdos944

example {s a b : ℕ} (hs : 0 < s) (u v : ZMod (a * b * s ^ 2 + 1)) :
    ¬ (squareGraph s a b).Adj u v ↔ ∃ i j : ℤ, |i| < s ∧ |j| < s ∧
      v - u = ((i + (a * s : ℤ) * j : ℤ) : ZMod (a * b * s ^ 2 + 1)) :=
  squareGraph_not_adj_iff hs

example (s a b : ℕ) (u v : ZMod (a * b * s ^ 2 + 1)) :
    ¬ (squareGraph s a b).Adj u v ↔ u = v ∨ ∃ i j : ℤ, |i| < s ∧ |j| < s ∧
      v - u = ((i + (a * s : ℤ) * j : ℤ) : ZMod (a * b * s ^ 2 + 1)) :=
  squareGraph_not_adj_iff_eq_or

/-- At side zero, the diagonal has no displacement satisfying the strict bounds. -/
example (a b : ℕ) :
    ¬ (¬ (squareGraph 0 a b).Adj 0 0 ↔ ∃ i j : ℤ, |i| < 0 ∧ |j| < 0 ∧
      (0 : SquareSite 0 a b) - 0 = ((i + (a * 0 : ℤ) * j : ℤ) : SquareSite 0 a b)) := by
  intro h
  obtain ⟨i, _, hi, _⟩ := h.mp ((squareGraph 0 a b).loopless.irrefl 0)
  exact (abs_nonneg i).not_gt hi

example {s a b : ℕ} (hs : 2 ≤ s) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    Hyp944 (squareGraph s a b) (s ^ 2) (a * b) (s - 1) :=
  squareGraph_hyp944 hs ha hb

example : Hyp944 (squareGraph 2 3 3) 4 9 1 :=
  squareGraph_hyp944 (by decide) (by decide) (by decide)
example : Hyp944 (squareGraph 2 3 4) 4 12 1 :=
  squareGraph_hyp944 (by decide) (by decide) (by decide)
example : Hyp944 (squareGraph 3 3 3) 9 9 2 :=
  squareGraph_hyp944 (by decide) (by decide) (by decide)
example : Hyp944 (squareGraph 3 3 4) 9 12 2 :=
  squareGraph_hyp944 (by decide) (by decide) (by decide)

example {s a b : ℕ} (hs : 2 ≤ s) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    (squareGraph s a b).IsErdos944 (a * b + 1) (s - 1) :=
  isErdos944_of_hyp944 (squareGraph_hyp944 hs ha hb)

#print axioms ErdosSwarm.Erdos944.LargeK.squareGraph_hyp944
#print axioms ErdosSwarm.Erdos944.LargeK.squareGraph_not_adj_iff
#print axioms ErdosSwarm.Erdos944.LargeK.squareGraph_not_adj_iff_eq_or
