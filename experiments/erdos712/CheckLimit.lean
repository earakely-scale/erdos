import ErdosSwarm

/-!
# Check: Erdős #712, `Erdos712.erdos_712.variants.limit_exists`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos712/CheckLimit.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos712.erdos_712.variants.limit_exists :=
  @ErdosSwarm.Results.erdos_712_variants_limit_exists

-- The same statement, written out token for token as in FC 712.lean:56-59.
section Literal

open Erdos712
open Filter Asymptotics
open scoped Topology

example (r k : ℕ) :
    ∃ π ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
        atTop (𝓝 π) :=
  ErdosSwarm.Results.erdos_712_variants_limit_exists r k

end Literal

open ErdosSwarm.Erdos712

-- The ingredients: `ex ≤ C(n, r)`, the averaging inequality and the antitone ratio.
example (n r k : ℕ) : Hypergraph.cliqueExtremalNumber n r k ≤ n.choose r :=
  cliqueExtremalNumber_le_choose n r k

example (n r k : ℕ) :
    Hypergraph.cliqueExtremalNumber (n + 1) r k * (n + 1 - r) ≤
      (n + 1) * Hypergraph.cliqueExtremalNumber n r k :=
  cliqueExtremalNumber_succ_mul_le n r k

-- Triangle-free graphs (`r = 2`, `k = 3`): from `n = 2` on the edge density is antitone.
example (n : ℕ) (hn : 2 ≤ n) :
    (Hypergraph.cliqueExtremalNumber (n + 1) 2 3 : ℝ) / (n + 1).choose 2 ≤
      (Hypergraph.cliqueExtremalNumber n 2 3 : ℝ) / n.choose 2 :=
  ratio_succ_le 3 hn

-- An instance of the limit: `r = 3`, `k = 4` (Turán's tetrahedron problem).
example : ∃ π ∈ Set.Icc (0 : ℝ) 1,
    Filter.Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3)
      Filter.atTop (nhds π) :=
  limit_exists 3 4

-- A deleted vertex: `{1, 2} ⊆ Fin 3` seen after deleting `0` is `{0, 1} ⊆ Fin 2`.
example : restrictAway (0 : Fin 3) {1, 2} = {0, 1} := by decide

#print axioms ErdosSwarm.Erdos712.limit_exists
#print axioms ErdosSwarm.Results.erdos_712_variants_limit_exists
