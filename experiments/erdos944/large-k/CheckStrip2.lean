import ErdosSwarm

/-! Root-import checks for the two-by-`b` square construction for Erdős #944. -/

open ErdosSwarm.Erdos944.LargeK
open Erdos944

example {s b : ℕ} (hs : 2 ≤ s) (hb : 3 ≤ b) :
    Hyp944 (squareGraph s 2 b) (s ^ 2) (2 * b) (s - 1) :=
  squareGraph_two_hyp944 hs hb

example : (squareGraph 2 2 3).IsErdos944 7 1 :=
  isErdos944_of_hyp944 (squareGraph_two_hyp944 (s := 2) (b := 3) (by decide) (by decide))

example : (squareGraph 3 2 4).IsErdos944 9 2 :=
  isErdos944_of_hyp944 (squareGraph_two_hyp944 (s := 3) (b := 4) (by decide) (by decide))

#print axioms ErdosSwarm.Erdos944.LargeK.squareGraph_two_hyp944
