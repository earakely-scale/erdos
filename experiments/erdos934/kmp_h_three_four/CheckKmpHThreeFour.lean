import ErdosSwarm

/-!
# Check: Erdős #934, `kmp_h_three_four` and `ccjk_conjecture_false`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos934/kmp_h_three_four/CheckKmpHThreeFour.lean`
-/

-- The FC statements, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos934.erdos_934.variants.kmp_h_three_four :=
  ErdosSwarm.Results.erdos_934_variants_kmp_h_three_four
example : type_of% @_root_.Erdos934.erdos_934.variants.ccjk_conjecture_false :=
  ErdosSwarm.Results.erdos_934_variants_ccjk_conjecture_false

-- The same statements, written out token for token as in FC 934.lean.
section Literal

open Erdos934

example : 71 ≤ h 3 4 := ErdosSwarm.Results.erdos_934_variants_kmp_h_three_four

example : ¬ ∀ d : ℕ, h 3 d + d ^ 2 ≤ d ^ 3 + d + 2 :=
  ErdosSwarm.Results.erdos_934_variants_ccjk_conjecture_false

-- `h` unfolded.
example (t d : ℕ) : h t d = sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t} := rfl

-- The conjectured bound at `d = 4` is `54`, below `71`.
example : (4 : ℕ) ^ 3 - 4 ^ 2 + 4 + 2 = 54 := by norm_num

end Literal

section Witness

open ErdosSwarm.Erdos934

-- The odd graph `KG(7,3)` on `Fin 35`: `4`-regular, `70` edges, no two edges at distance `≥ 3`.
example (v : Fin 35) : (kneser.neighborSet v).ncard = 4 := kneser_ncard_neighborSet v
example : kneser.edgeSet.ncard = 70 := kneser_ncard_edgeSet
example : ¬ Erdos934.HasFarEdges kneser 3 := kneser_not_hasFarEdges

-- Vertex `i` is the three-element subset of `{0, …, 6}` with bit mask `mask i`; adjacency is
-- disjointness.
example : mask 0 = 7 ∧ mask 34 = 112 := by decide
example (i j : Fin 35) : kneser.Adj i j ↔ mask i &&& mask j = 0 := kneser_adj i j
example : ∀ i : Fin 35, (List.range 7).countP (fun b => (mask i).testBit b) = 3 := by decide
example : ∀ i j : Fin 35, mask i = mask j → i = j := by decide

-- `{0,1,2}` (mask `7`) and `{3,4,5}` (mask `56`) are adjacent.
example : kneser.Adj 0 19 := by decide

-- The general upper bound `h₃(d) ≤ 2d(1 + d + d²) + 1` (so `h 3 4 ≤ 169`).
example (d : ℕ) : Erdos934.h 3 d ≤ 2 * (d * (1 + d + d * d)) + 1 := h_three_le d
example : Erdos934.h 3 4 ≤ 169 := h_three_le 4

end Witness

#print axioms ErdosSwarm.Results.erdos_934_variants_kmp_h_three_four
#print axioms ErdosSwarm.Results.erdos_934_variants_ccjk_conjecture_false
