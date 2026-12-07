import ErdosSwarm

/-!
# Root-import check: Erdős #944, large `k` for every `r` (t-01e29151c1)

Run from the repository root: `lake env lean experiments/erdos944/large-k/CheckExport.lean`.
Both the module theorem and the Results export close the published statement, taken with
`type_of%`, at an arbitrary universe `u` and at universe `1`. The statement is applied at
`r = 1, 3, 8`, and the explicit cutoff `k ≥ 1 + (2 ^ (r+1) - 1) (3 ^ (r+1) - 1)` (the paper's
Theorem "binary" at `d = r + 1`) is checked at `r = 1` (`k ≥ 25`) and `r = 3` (`k ≥ 1201`).
-/

open Erdos944 ErdosSwarm.Erdos944.LargeK

universe u

example : type_of% @Erdos944.erdos_944.variants.large_k_for_any_r.{u} :=
  large_k_for_any_r
example : type_of% @Erdos944.erdos_944.variants.large_k_for_any_r.{u} :=
  ErdosSwarm.Results.erdos_944_variants_large_k_for_any_r
example : type_of% @Erdos944.erdos_944.variants.large_k_for_any_r.{1} :=
  large_k_for_any_r
example : type_of% @Erdos944.erdos_944.variants.large_k_for_any_r.{1} :=
  ErdosSwarm.Results.erdos_944_variants_large_k_for_any_r

/- `r = 1, 3, 8` through the published statement. -/
example : ∀ᶠ k in Filter.atTop, ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k 1 :=
  ErdosSwarm.Results.erdos_944_variants_large_k_for_any_r 1 le_rfl
example : ∀ᶠ k in Filter.atTop, ∃ (V : Type 1) (G : SimpleGraph V), G.IsErdos944 k 3 :=
  ErdosSwarm.Results.erdos_944_variants_large_k_for_any_r 3 (by norm_num)
example : ∀ᶠ k in Filter.atTop, ∃ (V : Type) (G : SimpleGraph V), G.IsErdos944 k 8 :=
  ErdosSwarm.Results.erdos_944_variants_large_k_for_any_r 8 (by norm_num)

/- Explicit cutoffs, with finite vertex types. -/
example (k : ℕ) (hk : 25 ≤ k) : ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    G.IsErdos944 k 1 :=
  isErdos944_of_cubes hcube_of_cube 1 le_rfl k (by norm_num; omega)
example (k : ℕ) (hk : 1201 ≤ k) : ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V),
    G.IsErdos944 k 3 :=
  isErdos944_of_cubes hcube_of_cube 3 (by norm_num) k (by norm_num; omega)

/- The two generator families, from the accepted cube module. -/
example : Realizable 8 8 3 ∧ Realizable 8 27 3 := hcube_of_cube 3 (by norm_num)

#print axioms ErdosSwarm.Erdos944.LargeK.large_k_for_any_r
#print axioms ErdosSwarm.Results.erdos_944_variants_large_k_for_any_r
