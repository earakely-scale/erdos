import ErdosSwarm

/-!
Fixture for Erdős #554, `variants.lower_bound`: `n·2ᵏ + 1 ≤ R_k(C_{2n+1})` for `n, k ≥ 1`.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open SimpleGraph ErdosSwarm.Erdos554

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos554.erdos_554.variants.lower_bound :=
  ErdosSwarm.Results.erdos_554_variants_lower_bound

namespace Erdos554

open Filter SimpleGraph

-- the FC statement, token for token (FC 554.lean, inside `namespace Erdos554`)
example :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
      n * 2 ^ k + 1 ≤ multicolourGraphRamsey k (cycleGraph (2 * n + 1)) :=
  ErdosSwarm.Results.erdos_554_variants_lower_bound

end Erdos554

-- instances: `R_1(C_5) ≥ 5`, `R_2(C_3) ≥ 5`, `R_2(C_5) ≥ 9`, `R_3(C_7) ≥ 25`
example : 5 ≤ multicolourGraphRamsey 1 (cycleGraph 5) :=
  ErdosSwarm.Results.erdos_554_variants_lower_bound 2 (by norm_num) 1 le_rfl
example : 5 ≤ multicolourGraphRamsey 2 (cycleGraph 3) :=
  ErdosSwarm.Results.erdos_554_variants_lower_bound 1 le_rfl 2 (by norm_num)
example : 9 ≤ multicolourGraphRamsey 2 (cycleGraph 5) :=
  ErdosSwarm.Results.erdos_554_variants_lower_bound 2 (by norm_num) 2 (by norm_num)
example : 25 ≤ multicolourGraphRamsey 3 (cycleGraph 7) :=
  ErdosSwarm.Results.erdos_554_variants_lower_bound 3 (by norm_num) 3 (by norm_num)

-- with three colours this is #556's odd bound `4L - 3` at `L = 2n + 1`
example (n : ℕ) : n * 2 ^ 3 + 1 = 4 * (2 * n + 1) - 3 := by omega

-- the defining set is nonempty for every positive number of colours and every cycle length
example (k t : ℕ) : ∃ N, ∀ C : TopEdgeLabeling (Fin N) (Fin (k + 1)),
    ∃ i, cycleGraph t ⊑ C.labelGraph i :=
  exists_mem_ramsey k t

-- the construction: a `2`-colouring of `K_8` with no monochromatic `C_5` (`n = 2`, `k = 2`),
-- and a `3`-colouring of `K_24` with no monochromatic `C_7` (`n = 3`, `k = 3`)
example (i : Fin 2) : ¬ cycleGraph (2 * 2 + 1) ⊑ (lab 2 1 8).labelGraph i :=
  not_cycle_lab (by norm_num) (by norm_num) i
example (i : Fin 3) : ¬ cycleGraph (2 * 3 + 1) ⊑ (lab 3 2 24).labelGraph i :=
  not_cycle_lab (by norm_num) (by norm_num) i

-- colour `0` keeps to blocks of `2n` vertices: `q` splits `Fin 8` into `{0..3}`, `{4..7}`
example : q 2 8 3 = 0 ∧ q 2 8 4 = 1 ∧ q 2 8 7 = 1 := by decide

/-- info: 'ErdosSwarm.Results.erdos_554_variants_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_554_variants_lower_bound
