import ErdosSwarm

/-! Checks for the two public Dirac results for Erdős #944 at `r = 1`. -/

universe u

open Erdos944 ErdosSwarm.Results

example : type_of% @Erdos944.erdos_944.variants.dirac_conjecture.k_eq_four.{u} :=
  erdos_944_variants_dirac_conjecture_k_eq_four.{u}

example : type_of% @Erdos944.erdos_944.variants.dirac_conjecture.{u} :=
  erdos_944_variants_dirac_conjecture.{u}

example : ∃ (V : Type) (G : SimpleGraph V), G.IsErdos944 4 1 :=
  erdos_944_variants_dirac_conjecture 4 le_rfl

example : ∃ (V : Type 3) (G : SimpleGraph V), G.IsErdos944 5 1 :=
  erdos_944_variants_dirac_conjecture 5 (by decide)

#print axioms ErdosSwarm.Results.erdos_944_variants_dirac_conjecture_k_eq_four
#print axioms ErdosSwarm.Results.erdos_944_variants_dirac_conjecture
