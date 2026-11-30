import ErdosSwarm.Erdos770

/-!
# Results

Each theorem here proves one Formal Conjectures statement, taken verbatim with `type_of% @<upstream name>`, or
disproves one as `¬ (type_of% @<upstream name>)`:

    theorem erdos_138_monoAPNumber_two_one : type_of% @Erdos138.monoAPNumber_two_one :=
      ErdosSwarm.Erdos138.monoAPNumber_two_one

Put helper lemmas in their own files under `ErdosSwarm/`, import them here, and add each file to `ErdosSwarm.lean`.
-/

namespace ErdosSwarm.Results

theorem erdos_770_Nat_Prime_h_eq_add_one : type_of% @Erdos770.Nat.Prime.h_eq_add_one :=
  @ErdosSwarm.Erdos770.h_eq_add_one

end ErdosSwarm.Results
