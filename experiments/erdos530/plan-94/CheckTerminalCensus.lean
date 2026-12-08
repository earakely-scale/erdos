import ErdosSwarm

/-!
# Terminal census checks for Erdős #530

The examples apply the root-exported theorem to its full statement and to
an empty initial container at the minimum level and cap.
-/

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap94
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples leaves)
open ErdosSwarm.Erdos530Gap96 (progCount)
open scoped Classical

example : Census := terminal_census

example {M L : ℕ} {C : Finset ℕ} {cap : ℝ} (hC : C ⊆ host M) (hn : (C.card : ℝ) ≤ cap)
    (hL : 12 ≤ L) (hcap : 16 * (L : ℝ) ^ 2 ≤ cap) (P) (hP : P ∈ leaves C L) :
    P.fixed ∪ P.live ⊆ C ∧ (∀ x ∈ P.live, (P.live.filter (P.graph.Adj x)).card ≤ L) ∧
      ((edgeFreeQuadruples P.graph P.live).card : ℝ) ≤ cap * (L : ℝ) ^ 3 ∧
      (progCount P.live : ℝ) ^ 2 ≤ 39 * cap ^ 3 * L :=
  terminal_census hC hn hL hcap P hP

-- At the minimum level the cap can be 2304 even for the empty container.
example (P) (hP : P ∈ leaves ∅ 12) : P.fixed ∪ P.live ⊆ ∅ :=
  (terminal_census (M := 0) (cap := 2304) (empty_subset _) (by norm_num) (by decide)
    (by norm_num) P hP).1

#print axioms ErdosSwarm.Erdos530Gap94.terminal_census
