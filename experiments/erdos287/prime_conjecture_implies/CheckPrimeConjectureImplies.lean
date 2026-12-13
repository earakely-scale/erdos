import ErdosSwarm

/-!
Fixture for Erdős #287, `variants.prime_conjecture_implies`: if for all large `N` there is a prime
`p ∈ [N, 2N]` with `(p + 1)/2` prime, then every long enough `1 = ∑ 1/nᵢ` with `1 < n₁ < ⋯ < n_k`
has a gap `n_{i+1} - nᵢ ≥ 3`.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open ErdosSwarm.Erdos287

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos287.erdos_287.variants.prime_conjecture_implies :=
  ErdosSwarm.Results.erdos_287_variants_prime_conjecture_implies

example : type_of% @_root_.Erdos287.erdos_287.variants.prime_conjecture_implies :=
  ErdosSwarm.Erdos287.prime_conjecture_implies

namespace Erdos287

-- the FC statement, token for token (FC 287.lean:109-113, inside `namespace Erdos287`);
-- FC's binder name `hk₀` is unused, hence the linter option
set_option linter.unusedVariables false in
example : type_of% erdos_287.variants.prime_conjecture →
    ∃ (k₀ : ℕ), ∀ᵉ (k : ℕ) (hk₀ : k₀ ≤ k) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
      3 ≤ max_gap k s :=
  ErdosSwarm.Results.erdos_287_variants_prime_conjecture_implies

-- the hypothesis is FC's open `variants.prime_conjecture`, unfolded
example : type_of% erdos_287.variants.prime_conjecture =
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ N ≤ p ∧ p ≤ 2 * N ∧ Nat.Prime ((p + 1) / 2) := rfl

end Erdos287

-- the key lemma at `r = 53`: `{2, 53, 106}` (with `106 = 2 · 53 ≤ 4 · 53`) has sum `≠ 1`
example : ∑ n ∈ ({2, 53, 106} : Finset ℕ), (1 : ℚ) / n ≠ 1 :=
  sum_inv_ne_one_of_prime (by decide) (by norm_num) (by norm_num) ⟨53, by decide, dvd_rfl⟩
    (by decide)
-- and directly: `1/2 + 1/53 + 1/106 = 28/53`
example : ∑ n ∈ ({2, 53, 106} : Finset ℕ), (1 : ℚ) / n = 28 / 53 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

-- `[a, 2a]` has reciprocal sum `< 1`: `∑_{n=4}^{8} 1/n = 743/840`
example : ∑ n ∈ Finset.Icc (4 : ℕ) 8, (1 : ℚ) / (n : ℚ) < 1 :=
  sum_inv_lt_one_of_subset (a := 4) le_rfl (fun _ hn => Finset.mem_Icc.1 hn)
example : ∑ n ∈ Finset.Icc (4 : ℕ) 8, (1 : ℚ) / (n : ℚ) = 743 / 840 := by
  rw [show Finset.Icc (4 : ℕ) 8 = {4, 5, 6, 7, 8} by decide]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

-- gaps `≤ 2`: in `2, 4, 5` the missing `3` forces `4`
example : ∃ i, (![2, 4, 5] : Fin 3 → ℕ) i = 3 + 1 :=
  succ_mem_of_max_gap_le_two (k := 3) (by norm_num) ![2, 4, 5] (by decide) (by decide)
    (by decide) (by decide)
example : Erdos287.max_gap 3 ![2, 4, 5] = 2 := by rfl

-- `n₁ + i ≤ nᵢ` for strictly monotone sequences
example : (![2, 4, 5] : Fin 3 → ℕ) ⟨0, by omega⟩ + 2 ≤ (![2, 4, 5] : Fin 3 → ℕ) ⟨2, by omega⟩ :=
  add_le_of_strictMono (by norm_num) ![2, 4, 5] (by decide) 2 (by omega)

-- the conclusion is sharp in kind: `1 = 1/2 + 1/3 + 1/6` has largest gap exactly `3`
example : Erdos287.max_gap 3 ![2, 3, 6] = 3 := by rfl

/--
info: 'ErdosSwarm.Results.erdos_287_variants_prime_conjecture_implies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_287_variants_prime_conjecture_implies

/--
info: 'ErdosSwarm.Erdos287.sum_inv_ne_one_of_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos287.sum_inv_ne_one_of_prime

/--
info: 'ErdosSwarm.Erdos287.sum_inv_lt_one_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos287.sum_inv_lt_one_of_subset
