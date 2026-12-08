import ErdosSwarm

/-!
# Fixture: Erdős #16, Erdős's covering progression

Checks through `import ErdosSwarm` that the Formal Conjectures statement
`Erdos16.erdos_16.variant.erdos`, restated token for token, follows from
`ErdosSwarm.Erdos16.exists_progression_subset`. It also checks the per-member lemma and
two members of the progression.
-/

open Nat Filter Set
open scoped Topology

namespace Erdos16

/-- The FC statement `erdos_16.variant.erdos`, token for token. -/
example :
    ∃ a d : ℕ, d > 0 ∧ { x | ∃ m : ℕ, x = a + m * d } ⊆ Erdos16Set :=
  ErdosSwarm.Erdos16.exists_progression_subset

example : type_of% @Erdos16.erdos_16.variant.erdos :=
  ErdosSwarm.Results.erdos_16_variant_erdos

/-- The per-member statement. -/
example (m k p : ℕ) (hp : p.Prime) : 7629217 + m * 11184810 ≠ 2 ^ k + p :=
  ErdosSwarm.Erdos16.not_eq_two_pow_add_prime m k p hp

/-- The first two members of the progression lie in `Erdos16Set`. -/
example : 7629217 ∈ Erdos16Set :=
  ErdosSwarm.Erdos16.progression_subset ⟨0, by norm_num⟩

example : 7629217 + 11184810 ∈ Erdos16Set :=
  ErdosSwarm.Erdos16.progression_subset ⟨1, by norm_num⟩

end Erdos16

#print axioms ErdosSwarm.Erdos16.not_eq_two_pow_add_prime
#print axioms ErdosSwarm.Erdos16.exists_progression_subset
#print axioms ErdosSwarm.Results.erdos_16_variant_erdos
