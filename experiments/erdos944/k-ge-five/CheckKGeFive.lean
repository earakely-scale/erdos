import ErdosSwarm

/-! Root-import check for Erdős #944, FC's solved variant `dirac_conjecture.k_ge_five`
(`lake env lean experiments/erdos944/k-ge-five/CheckKGeFive.lean`). -/

universe u

-- The FC statement via `type_of%`, closed by the new theorem and by the Results export.
example : type_of% @Erdos944.erdos_944.variants.dirac_conjecture.k_ge_five.{u} :=
  @ErdosSwarm.Erdos944.dirac_conjecture_k_ge_five.{u}
example : type_of% @Erdos944.erdos_944.variants.dirac_conjecture.k_ge_five.{u} :=
  @ErdosSwarm.Results.erdos_944_variants_dirac_conjecture_k_ge_five.{u}

-- At universe 0 and at universe 2.
example : type_of% @Erdos944.erdos_944.variants.dirac_conjecture.k_ge_five.{0} :=
  @ErdosSwarm.Erdos944.dirac_conjecture_k_ge_five.{0}
example : type_of% @Erdos944.erdos_944.variants.dirac_conjecture.k_ge_five.{0} :=
  @ErdosSwarm.Results.erdos_944_variants_dirac_conjecture_k_ge_five.{0}
example : type_of% @Erdos944.erdos_944.variants.dirac_conjecture.k_ge_five.{2} :=
  @ErdosSwarm.Erdos944.dirac_conjecture_k_ge_five.{2}
example : type_of% @Erdos944.erdos_944.variants.dirac_conjecture.k_ge_five.{2} :=
  @ErdosSwarm.Results.erdos_944_variants_dirac_conjecture_k_ge_five.{2}

-- The statement typed by hand, as FC writes it (`open Erdos944`).
section
open Erdos944
example (k : ℕ) (hk : 5 ≤ k) : ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k 1 :=
  ErdosSwarm.Erdos944.dirac_conjecture_k_ge_five k hk
example (k : ℕ) (hk : 5 ≤ k) : ∃ (V : Type) (G : SimpleGraph V), G.IsErdos944 k 1 :=
  ErdosSwarm.Results.erdos_944_variants_dirac_conjecture_k_ge_five k hk

-- Instances: k = 5 (k − 1 = 4 composite), 6 (C₂₁), 8 (k − 1 = 7, odd family), 14 (k − 1 = 13).
example : ∃ (V : Type) (G : SimpleGraph V), G.IsErdos944 5 1 :=
  ErdosSwarm.Erdos944.dirac_conjecture_k_ge_five 5 (by norm_num)
example : ∃ (V : Type) (G : SimpleGraph V), G.IsErdos944 6 1 :=
  ErdosSwarm.Erdos944.dirac_conjecture_k_ge_five 6 (by norm_num)
example : ∃ (V : Type 1) (G : SimpleGraph V), G.IsErdos944 8 1 :=
  ErdosSwarm.Erdos944.dirac_conjecture_k_ge_five 8 (by norm_num)
example : ∃ (V : Type) (G : SimpleGraph V), G.IsErdos944 14 1 :=
  ErdosSwarm.Results.erdos_944_variants_dirac_conjecture_k_ge_five 14 (by norm_num)
end

#print axioms ErdosSwarm.Erdos944.dirac_conjecture_k_ge_five
#print axioms ErdosSwarm.Results.erdos_944_variants_dirac_conjecture_k_ge_five
