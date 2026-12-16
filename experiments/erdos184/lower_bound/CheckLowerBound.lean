import ErdosSwarm

/-!
# Check: Erdős #184, `erdos_184.variants.lower_bound`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos184/lower_bound/CheckLowerBound.lean`

The FC statement `erdos_184.variants.lower_bound` is restated token for token and proved from the
Results export. A consequence is then derived: for every large `n`, each decomposition of
`K₃,ₙ₋₃` into cycles and edges has more than `n` members. The axioms of the export are pinned.
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos184.erdos_184.variants.lower_bound :=
  ErdosSwarm.Results.erdos_184_variants_lower_bound

-- The same statement, written out token for token as in FC 184.lean.
section Literal

open Filter SimpleGraph

namespace Erdos184

open scoped Classical in
theorem erdos_184.variants.lower_bound' :
    ∃ c > 0, ∀ᶠ n in atTop,
      let G : SimpleGraph (Fin n) := fromRel (fun (i j : Fin n) => (i : ℕ) < 3 ∧ 3 ≤ (j : ℕ));
      ∀ (D : Finset G.Subgraph),
        (∀ H ∈ D, IsCycleOrEdge H.coe) →
        IsDecomposition G D →
        (1 + c) * (n : ℝ) ≤ (D.card : ℝ) :=
  ErdosSwarm.Results.erdos_184_variants_lower_bound

end Erdos184

end Literal

section Instance

open Filter SimpleGraph Erdos184

open scoped Classical in
/-- For every large `n`, a decomposition of `K₃,ₙ₋₃` into cycles and edges has more than `n`
members. -/
example : ∀ᶠ n in atTop,
    ∀ D : Finset (fromRel (fun (i j : Fin n) => (i : ℕ) < 3 ∧ 3 ≤ (j : ℕ))).Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) →
      IsDecomposition (fromRel (fun (i j : Fin n) => (i : ℕ) < 3 ∧ 3 ≤ (j : ℕ))) D →
      n < D.card := by
  obtain ⟨c, hc, h⟩ := ErdosSwarm.Results.erdos_184_variants_lower_bound
  filter_upwards [h, eventually_ge_atTop 1] with n hn h1 D hD hdec
  have hle : (1 + c) * (n : ℝ) ≤ (D.card : ℝ) := hn D hD hdec
  have hpos : (0 : ℝ) < c * n := mul_pos hc (by exact_mod_cast h1)
  exact_mod_cast (show (n : ℝ) < D.card by linarith)

end Instance

/-- info: 'ErdosSwarm.Results.erdos_184_variants_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_184_variants_lower_bound
