import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos766DiracErdos`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos766/dirac/CheckDiracErdos.lean`

FC `766.lean` (`erdos_766.variants.dirac_erdos`), restated token for token and checked against
`type_of% Erdos766.erdos_766.variants.dirac_erdos` by `rfl`. Then the Results export, the
`n = 5`, `k = 3` instance, the general containment lemma, and axiom pins.
-/

open Filter
open scoped SimpleGraph

namespace Erdos766

example : (type_of% Erdos766.erdos_766.variants.dirac_erdos) =
    ∀ (n k : ℕ) (_ : 3 ≤ k) (_ : k ≤ n), forcingNumber n k (k ^ 2 / 4 + 1) ≤ n ^ 2 / 4 + 1 := rfl

-- The FC statement, from the Results export.
example (n k : ℕ) (hk : 3 ≤ k) (hkn : k ≤ n) :
    forcingNumber n k (k ^ 2 / 4 + 1) ≤ n ^ 2 / 4 + 1 :=
  ErdosSwarm.Results.erdos_766_variants_dirac_erdos n k hk hkn

-- `n = 5`, `k = 3`: every graph on 5 vertices with 7 edges contains a triangle (3 edges on 3
-- vertices), so `f(5; 3, 3) ≤ 7`.
example : forcingNumber 5 3 3 ≤ 7 :=
  ErdosSwarm.Results.erdos_766_variants_dirac_erdos 5 3 le_rfl (by norm_num)

-- The general form: any finite vertex type with `s ≥ k` vertices and more than `⌊s²/4⌋` edges.
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) (hkV : k ≤ Fintype.card V)
    (hG : Fintype.card V ^ 2 / 4 < G.edgeFinset.card) :
    ∃ H : SimpleGraph (Fin k), H.edgeSet.ncard = k ^ 2 / 4 + 1 ∧ H ⊑ G :=
  ErdosSwarm.Erdos766DiracErdos.exists_copy hk hkV G rfl hG

/-- info: 'ErdosSwarm.Results.erdos_766_variants_dirac_erdos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_766_variants_dirac_erdos

/-- info: 'ErdosSwarm.Erdos766DiracErdos.exists_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos766DiracErdos.exists_copy

end Erdos766
