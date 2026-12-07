import ErdosSwarm

/-!
# Check: Erdős #329, `erdos_329.variants.turan_1941`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos329/turan-1941/CheckTuran1941.lean`
-/

open Filter

-- The FC statement, taken verbatim by `type_of%` with a `_root_`-qualified name.
example : type_of% @_root_.Erdos329.erdos_329.variants.turan_1941 :=
  ErdosSwarm.Results.erdos_329_variants_turan_1941

-- The same statement, written out token for token as in FC (line 85 of 329.lean).
open Erdos329 in
example : ∀ (A : Set ℕ), IsSidon A → sidonUpperDensity A ≤ 1 :=
  fun _ hA => ErdosSwarm.Erdos329.sidonUpperDensity_le_one hA

-- The finite window bound behind it: for `N ≥ 1` and `q = N^{1/4}`,
-- `|B ∩ [1, N]| / √N ≤ 1 + (q + 1) / q²`.
example {B : Set ℕ} (hB : IsSidon B) {N : ℕ} (hN : 1 ≤ N) :
    _root_.Erdos329.sqrtPartialDensity B N ≤
      1 + ((N : ℝ) ^ (4⁻¹ : ℝ) + 1) / ((N : ℝ) ^ (4⁻¹ : ℝ)) ^ 2 :=
  ErdosSwarm.Erdos329.sqrtPartialDensity_le_one_add hB hN

-- With the accepted lower bound, the swarm's Sidon set `A` has density in `[1/2, 1]`.
example : 1 / 2 ≤ _root_.Erdos329.sidonUpperDensity ErdosSwarm.Erdos329.A ∧
    _root_.Erdos329.sidonUpperDensity ErdosSwarm.Erdos329.A ≤ 1 :=
  ⟨ErdosSwarm.Erdos329.half_le_A_sidonUpperDensity,
    ErdosSwarm.Erdos329.sidonUpperDensity_le_one ErdosSwarm.Erdos329.A_sidon⟩

#print axioms ErdosSwarm.Results.erdos_329_variants_turan_1941
#print axioms ErdosSwarm.Erdos329.sidonUpperDensity_le_one
#print axioms ErdosSwarm.Erdos329.sqrtPartialDensity_le_one_add
