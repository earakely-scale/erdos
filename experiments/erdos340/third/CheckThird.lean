import ErdosSwarm

/-!
# Check: Erdős #340 `variants.third` and Erdős #156 `variants.greedy_lower_bound`

The greedy Sidon sequence `1, 2, 4, 8, 13, …` has `≫ n ^ (1/3)` terms up to `n`.

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos340/third/CheckThird.lean`
-/

-- The FC statements, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos340.erdos_340.variants.third :=
  @ErdosSwarm.Results.erdos_340_variants_third
example : type_of% @_root_.Erdos156.erdos_156.variants.greedy_lower_bound :=
  @ErdosSwarm.Results.erdos_156_variants_greedy_lower_bound

-- The same statements, written out token for token as in FC 340.lean:104 and 156.lean:65.
section Literal

open Filter Finset
open scoped Real Pointwise

example (ε : ℝ) (hε : ε > 0) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[atTop]
      fun n : ℕ ↦ ((Set.range greedySidon ∩ Set.Icc 1 n).ncard : ℝ) :=
  ErdosSwarm.Results.erdos_340_variants_third ε hε

example :
    (fun N ↦ ((Finset.greedySidonBelow N).card : ℝ)) ≫ (fun N ↦ (N : ℝ) ^ (1 / 3 : ℝ)) :=
  ErdosSwarm.Results.erdos_156_variants_greedy_lower_bound

end Literal

open Finset

-- The first term is `1`, the sequence is strictly increasing, and stage `k` has `k + 1` terms.
example : greedySidon 0 = 1 := rfl
example : StrictMono greedySidon := ErdosSwarm.Erdos340.greedySidon_strictMono
example (k : ℕ) : (ErdosSwarm.Erdos340.stage k).card = k + 1 := ErdosSwarm.Erdos340.card_stage k

-- The key count: at most `k³ + k²` numbers are blocked by a `k`-element Sidon set.
example (k : ℕ) : greedySidon k ≤ (k + 1) + (k + 1) ^ 2 + (k + 1) ^ 3 :=
  ErdosSwarm.Erdos340.greedySidon_le k
example : greedySidon 1 ≤ 14 := ErdosSwarm.Erdos340.greedySidon_le 1

-- A concrete instance: at least 4 terms lie in `[1, 1000]`, since `27 · 3³ = 729 < 1000`.
example : 4 ≤ (Set.range greedySidon ∩ Set.Icc 1 1000).ncard := by
  have h := ErdosSwarm.Erdos340.le_cube_of_lt_greedySidon
    (ErdosSwarm.Erdos340.lt_greedySidon_ncard 1000) (ErdosSwarm.Erdos340.one_le_ncard (by norm_num))
  by_contra hc
  have h3 : (Set.range greedySidon ∩ Set.Icc 1 1000).ncard ^ 3 ≤ 3 ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  omega

-- The Finset count of #156 dominates the Set count of #340.
example (N : ℕ) :
    (Set.range greedySidon ∩ Set.Icc 1 N).ncard ≤ (Finset.greedySidonBelow N).card :=
  ErdosSwarm.Erdos340.ncard_le_card_greedySidonBelow N

#print axioms ErdosSwarm.Results.erdos_340_variants_third
#print axioms ErdosSwarm.Results.erdos_156_variants_greedy_lower_bound
#print axioms ErdosSwarm.Erdos340.greedySidon_le
#print axioms ErdosSwarm.Erdos340.isBigO_rpow_third
