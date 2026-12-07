import ErdosSwarm

/-! Root-import check for Erdős #944, Dirac's conjecture at `k = 5`
(`lake env lean experiments/erdos944/dirac-k5/CheckDirac5.lean`). -/

universe u

open SimpleGraph

-- The FC statement, verbatim.
example : ∃ (V : Type u) (G : SimpleGraph V), Erdos944.SimpleGraph.IsErdos944 G 5 1 :=
  ErdosSwarm.Erdos944.dirac_conjecture_k_eq_5

example : type_of% @Erdos944.erdos_944.variants.dirac_conjecture.k_eq_5.{u} :=
  ErdosSwarm.Results.erdos_944_variants_dirac_conjecture_k_eq_5

-- Both closures at universe 0 and at universe 2.
example : type_of% @Erdos944.erdos_944.variants.dirac_conjecture.k_eq_5.{0} :=
  ErdosSwarm.Erdos944.dirac_conjecture_k_eq_5
example : type_of% @Erdos944.erdos_944.variants.dirac_conjecture.k_eq_5.{0} :=
  ErdosSwarm.Results.erdos_944_variants_dirac_conjecture_k_eq_5
example : type_of% @Erdos944.erdos_944.variants.dirac_conjecture.k_eq_5.{2} :=
  ErdosSwarm.Erdos944.dirac_conjecture_k_eq_5
example : type_of% @Erdos944.erdos_944.variants.dirac_conjecture.k_eq_5.{2} :=
  ErdosSwarm.Results.erdos_944_variants_dirac_conjecture_k_eq_5

-- The witness: chromatic number 5, every vertex critical, no critical edge.
example : ErdosSwarm.Erdos944.G17.{u}.chromaticNumber = 5 :=
  ErdosSwarm.Erdos944.G17_chromaticNumber
example : ErdosSwarm.Erdos944.G17.{u}.IsCritical 5 := ErdosSwarm.Erdos944.G17_isCritical
example (e : Sym2 (ULift.{u} (Fin 17))) : ¬ ErdosSwarm.Erdos944.G17.IsCriticalEdge e := fun h =>
  absurd (ErdosSwarm.Erdos944.G17_one_lt_ncard _ h) (by simp)

#print axioms ErdosSwarm.Erdos944.dirac_conjecture_k_eq_5
#print axioms ErdosSwarm.Results.erdos_944_variants_dirac_conjecture_k_eq_5
