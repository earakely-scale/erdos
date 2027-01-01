import ErdosSwarm

/-! Same-base and exact FC statements, including two small bases. -/

open ErdosSwarm.Erdos20 Finset
open Erdos20 (f)

example {k C : ℕ} (hk : 2 ≤ k) :
    (∀ n ≥ 1, f n k ≤ C ^ n + 1) ↔
      ∀ n ≥ 1, ∀ (α : Type) [DecidableEq α] (T : Finset (Finset α)),
        (∀ A ∈ T, A.card = n) → T.Nonempty → StrictSpread C T → HasFlower k T :=
  f_le_pow_add_one_iff_spread hk

example : (type_of% @_root_.Erdos20.erdos_20) ↔
    ∀ k ≥ 2, ∃ C : ℕ, 1 ≤ C ∧ SpreadFlowerBound k C := erdos_20_iff_spread

example (h : ∀ k ≥ 2, ∃ C : ℕ, 1 ≤ C ∧ ∀ n ≥ 1, ∀ (α : Type) [DecidableEq α]
    (T : Finset (Finset α)), (∀ A ∈ T, A.card = n) → T.Nonempty → StrictSpread C T →
      ∃ D ⊆ T, D.card = k ∧ (D : Set (Finset α)).PairwiseDisjoint id) :
    type_of% @_root_.Erdos20.erdos_20 := erdos_20_of_spread_matching h

example : SpreadFlowerBound 2 1 := by
  apply (f_le_pow_add_one_iff_spread le_rfl).mp
  intro n hn
  have h : f n 2 - 1 ≤ 1 ^ n :=
    (growthRate_le_natCast_iff (k := 2) (C := 1)).mp (by simp [growthRate_two]) n hn
  omega

example : ¬ SpreadFlowerBound 3 2 := by
  intro h
  have bad := (f_le_pow_add_one_iff_spread (by decide : 2 ≤ 3)).mpr h 2 (by decide)
  rw [f_two_three] at bad
  norm_num at bad

#print axioms StrictSpread.pow_lt_card
#print axioms f_le_of_exact_spread
#print axioms f_le_pow_add_one_iff_spread
#print axioms erdos_20_iff_spread
#print axioms erdos_20_of_spread_matching
