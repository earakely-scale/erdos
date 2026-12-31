import ErdosSwarm

/-! Root-import tests for substitution and its FC bridge. -/

open ErdosSwarm.Erdos20
open _root_.Erdos20 (f)

example {d n a b : ℕ} (outer : HasBlock d a) (inner : HasBlock n b) :
    HasBlock (d * n) (a * b ^ d) := outer.subst inner

example {n a : ℕ} (h : HasBlock n a) (hn : 1 ≤ n) : a < f n 3 := h.lt_f hn

example : HasBlock 1 1 := HasBlock.one.subst HasBlock.one

example : 1 < f 1 3 := (HasBlock.one.subst HasBlock.one).lt_f (by decide)

#print axioms HasBlock.one
#print axioms HasBlock.lt_f
#print axioms HasBlock.subst
