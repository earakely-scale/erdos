import ErdosSwarm

/-! # Root-import checks for the composite case of Erdős #944 -/

namespace ErdosSwarm.Erdos944

example {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    _root_.Erdos944.SimpleGraph.IsErdos944 (gridGraph a b) (a * b + 1) 1 :=
  gridGraph_isErdos944 ha hb

example {a b : ℕ} (ha : 0 < a) (v : GridSite a b) :
    ((gridGraph a b).induce {v}ᶜ).Colorable (a * b) :=
  gridGraph_colorable_delete_vertex ha v

example : type_of% @_root_.Erdos944.erdos_944.variants.dirac_conjecture.k_sub_one_not_prime.{0} :=
  @dirac_conjecture_k_sub_one_not_prime.{0}

example : type_of% @_root_.Erdos944.erdos_944.variants.dirac_conjecture.k_sub_one_not_prime.{1} :=
  @dirac_conjecture_k_sub_one_not_prime.{1}

example : type_of% @_root_.Erdos944.erdos_944.variants.dirac_conjecture.k_sub_one_not_prime.{0} :=
  @Results.erdos_944_variants_dirac_conjecture_k_sub_one_not_prime.{0}

example : type_of% @_root_.Erdos944.erdos_944.variants.dirac_conjecture.k_sub_one_not_prime.{1} :=
  @Results.erdos_944_variants_dirac_conjecture_k_sub_one_not_prime.{1}

example : ∃ (V : Type) (G : SimpleGraph V), _root_.Erdos944.SimpleGraph.IsErdos944 G 5 1 :=
  dirac_conjecture_k_sub_one_not_prime 5 (by decide) (by decide)

example : ∃ (V : Type) (G : SimpleGraph V), _root_.Erdos944.SimpleGraph.IsErdos944 G 7 1 :=
  dirac_conjecture_k_sub_one_not_prime 7 (by decide) (by decide)

example : ∃ (V : Type 1) (G : SimpleGraph V), _root_.Erdos944.SimpleGraph.IsErdos944 G 10 1 :=
  Results.erdos_944_variants_dirac_conjecture_k_sub_one_not_prime 10 (by decide) (by decide)

#print axioms gridGraph_colorable_delete_vertex
#print axioms gridGraph_isErdos944
#print axioms dirac_conjecture_k_sub_one_not_prime
#print axioms Results.erdos_944_variants_dirac_conjecture_k_sub_one_not_prime

end ErdosSwarm.Erdos944
