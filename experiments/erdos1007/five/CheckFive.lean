import ErdosSwarm.Results

/-! Strict fixture for `ErdosSwarm.Erdos1007Five` and its Results export: the statement is FC's
`erdos_1007.variants.dimension_five_extremal`, and the axioms are the standard three. -/

open SimpleGraph Erdos1007 in
example : ((completeGraph (Fin 6)).HasDimension 5 ∧ (completeGraph (Fin 6)).edgeSet.ncard = 15) ∧
    (K133.HasDimension 5 ∧ K133.edgeSet.ncard = 15) :=
  ErdosSwarm.Results.erdos_1007_variants_dimension_five_extremal

example : type_of% @Erdos1007.erdos_1007.variants.dimension_five_extremal :=
  ErdosSwarm.Results.erdos_1007_variants_dimension_five_extremal

example : type_of% @Erdos1007.erdos_1007.variants.dimension_five_extremal :=
  ErdosSwarm.Erdos1007.dimension_five_extremal

/--
info: 'ErdosSwarm.Results.erdos_1007_variants_dimension_five_extremal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Results.erdos_1007_variants_dimension_five_extremal
