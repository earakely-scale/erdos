import ErdosSwarm

/-! Root-import checks for the twenty-triple family and its products. -/

namespace CheckTwentyTriples

open ErdosSwarm.Erdos20
open _root_.Erdos20 (f)

example : twentyTriples.card = 20 := twentyTriples_card
example : ∀ A ∈ twentyTriples, A.card = 3 := twentyTriples_uniform

-- The edge {0,1} with the extra point, and a diagonal complement in the other copy.
example : {0, 1, 5} ∈ twentyTriples ∧ {7, 9, 10} ∈ twentyTriples := by decide +kernel

example : ¬ ∃ S ⊆ twentyTriples, S.card = 3 ∧
    ∃ K : Finset (Fin 12), ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K :=
  twentyTriples_no_sunflower

example : 20 < f 3 3 := twenty_lt_f_three_three
example : ∀ r : ℕ, 1 ≤ r → 20 ^ r < f (3 * r) 3 := twenty_pow_lt_f_three_mul
example : 400 < f 6 3 := twenty_pow_lt_f_three_mul 2 (by decide)

#print axioms ErdosSwarm.Erdos20.twentyTriples_no_sunflower
#print axioms ErdosSwarm.Erdos20.twenty_lt_f_three_three
#print axioms ErdosSwarm.Erdos20.twenty_pow_lt_f_three_mul

end CheckTwentyTriples
