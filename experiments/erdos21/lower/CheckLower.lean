import ErdosSwarm

/-! Check the Erdős–Lovász lower bound `(8/3) n - 3 ≤ f n` (Erdős #21) through the root import. -/

open ErdosSwarm.Erdos21.Lower

/-- The card-level bound for every Erdős–Lovász family, restated. -/
example (n : ℕ) (F : Finset (Finset ℕ)) (hF : Erdos21.IsErdosLovaszFamily n F) :
    8 * n ≤ 3 * F.card + 9 :=
  eight_mul_le_card n F hF

/-- The bound on `f`, restated. -/
example (n : ℕ) : (8 / 3 : ℝ) * n - 3 ≤ Erdos21.f n := lower n

/-- The Results export is the pinned Formal Conjectures statement. -/
example : type_of% @Erdos21.erdos_21.variants.lower :=
  ErdosSwarm.Results.erdos_21_variants_lower

section
open Erdos21

/-- The export, written out token for token as in Formal Conjectures. -/
example : ∀ (n : ℕ), (8 / 3 : ℝ) * n - 3 ≤ f n :=
  ErdosSwarm.Results.erdos_21_variants_lower

end

/-- `n = 3` from `eight_mul_le_card`: at least 5 members. -/
example (F : Finset (Finset ℕ)) (hF : Erdos21.IsErdosLovaszFamily 3 F) : 5 ≤ F.card := by
  have := eight_mul_le_card 3 F hF
  omega

/-- `n = 3`: the greedy bound at `k = 2` gives at least 6 members (sharp: `f 3 = 6`). -/
example (F : Finset (Finset ℕ)) (hF : Erdos21.IsErdosLovaszFamily 3 F) : 6 ≤ F.card := by
  have := (greedy 3 (by norm_num) 2 F hF.1 hF.2.1 hF.2.2).2.2
  norm_num at this
  omega

/-- `n = 3` at the level of `f`: `5 ≤ f 3`. -/
example : 5 ≤ Erdos21.f 3 := by
  have := lower 3
  norm_num at this
  exact_mod_cast this

/-- `n = 4` from `eight_mul_le_card`: at least 8 members (`f 4 = 9`). -/
example (F : Finset (Finset ℕ)) (hF : Erdos21.IsErdosLovaszFamily 4 F) : 8 ≤ F.card := by
  have := eight_mul_le_card 4 F hF
  omega

#print axioms eight_mul_le_card
#print axioms lower
#print axioms ErdosSwarm.Results.erdos_21_variants_lower
