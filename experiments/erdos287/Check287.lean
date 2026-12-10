import ErdosSwarm

/-!
Fixture for Erdős #287, `variants.gap_at_least_two` (Erdős 1932): if `1 < n₁ < ⋯ < n_k`
(`k ≥ 2`) and `∑ 1/nᵢ = 1`, then some gap `n_{i+1} - nᵢ` is at least `2`.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open ErdosSwarm.Erdos287

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos287.erdos_287.variants.gap_at_least_two :=
  ErdosSwarm.Results.erdos_287_variants_gap_at_least_two

example : type_of% @_root_.Erdos287.erdos_287.variants.gap_at_least_two :=
  ErdosSwarm.Erdos287.gap_at_least_two

namespace Erdos287

-- the FC statement, token for token (FC 287.lean, inside `namespace Erdos287`)
example :
    ∀ (k : ℕ) (_ : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    2 ≤ max_gap k s :=
  ErdosSwarm.Results.erdos_287_variants_gap_at_least_two

end Erdos287

-- the key step: among `3, 4, 5, 6, 7` only `4` has 2-adic valuation `2`; `6` has valuation `1`,
-- and between two numbers of equal valuation (`2 = 2·1`, `6 = 2·3`) lies `4 = 2·2`
example : padicValNat 2 4 = 2 ∧ padicValNat 2 6 = 1 ∧ padicValNat 2 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  · rw [show (6 : ℕ) = 2 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]
  · exact padicValNat.self (by norm_num)
example : ∃ y, 2 < y ∧ y < 6 ∧ padicValNat 2 6 < padicValNat 2 y := by
  have h6 : padicValNat 2 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]
  exact exists_between_of_padicValNat_eq (by norm_num) (by norm_num)
    (by rw [h6, padicValNat.self (by norm_num)])

-- `1/2 + 1/3 ≠ 1` and `1/3 + 1/4 + 1/5 + 1/6 + 1/7 ≠ 1`, by the lemma and by direct computation
example : ∑ x ∈ Finset.Ico (2 : ℕ) (2 + 2), (x : ℚ)⁻¹ ≠ 1 :=
  sum_Ico_inv_ne_one (by norm_num) le_rfl
example : ∑ x ∈ Finset.Ico (3 : ℕ) (3 + 5), (x : ℚ)⁻¹ ≠ 1 :=
  sum_Ico_inv_ne_one (by norm_num) (by norm_num)
example : ∑ x ∈ Finset.Ico (3 : ℕ) (3 + 5), (x : ℚ)⁻¹ = 459 / 420 := by
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

-- `1 = 1/2 + 1/3 + 1/6` has largest gap `3`, consistent with the bound
example : Erdos287.max_gap 3 ![2, 3, 6] = 3 := by rfl
example : 2 ≤ Erdos287.max_gap 3 ![2, 3, 6] :=
  gap_at_least_two 3 (by norm_num) ![2, 3, 6] (by decide) (by decide) (by
    norm_num [Fin.sum_univ_three, show (![2, 3, 6] : Fin 3 → ℕ) 0 = 2 from rfl,
      show (![2, 3, 6] : Fin 3 → ℕ) 1 = 3 from rfl, show (![2, 3, 6] : Fin 3 → ℕ) 2 = 6 from rfl])

-- a strictly increasing sequence with all gaps `≤ 1` is consecutive
example (s : Fin 4 → ℕ) (hs : StrictMono s) (hg : Erdos287.max_gap 4 s < 2) :
    s 3 = s 0 + 3 :=
  eq_add_of_max_gap_lt_two (by norm_num) s hs hg 3

/--
info: 'ErdosSwarm.Erdos287.gap_at_least_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos287.gap_at_least_two

/--
info: 'ErdosSwarm.Results.erdos_287_variants_gap_at_least_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_287_variants_gap_at_least_two
