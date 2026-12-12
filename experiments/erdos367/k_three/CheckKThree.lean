import ErdosSwarm

/-!
# Check: Erdős #367, `erdos_367.variants.k_ge_three_lower` and `erdos_367.parts.ii`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos367/k_three/CheckKThree.lean`
-/

-- The FC statements, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos367.erdos_367.variants.k_ge_three_lower :=
  ErdosSwarm.Results.erdos_367_variants_k_ge_three_lower

example : type_of% @_root_.Erdos367.erdos_367.parts.ii :=
  ErdosSwarm.Results.erdos_367_parts_ii

-- The same statements, written out token for token as in FC 367.lean:59-61 and 79-82.
section Literal

open Asymptotics Filter Erdos367

example : ¬ ∀ k : ℕ, 1 ≤ k →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ) :=
  ErdosSwarm.Results.erdos_367_parts_ii

example : ∃ c > (0 : ℝ), ∃ᶠ (n : ℕ) in atTop,
      c * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
        ((∏ m ∈ .Ico n (n + 3), B 2 m : ℕ) : ℝ) :=
  ErdosSwarm.Results.erdos_367_variants_k_ge_three_lower

end Literal

-- The orbit `(1 + √2)(3 + 2√2)^t` at `t = 1, 2` is `7 + 5√2` and `41 + 29√2`;
-- `7² + 1 = 2 · 5²` and `41² + 1 = 2 · 29²`.
example : ((⟨1, 1⟩ : ℤ√2) * ⟨3, 2⟩ ^ 1) = ⟨7, 5⟩ := by decide
example : ((⟨1, 1⟩ : ℤ√2) * ⟨3, 2⟩ ^ 2) = ⟨41, 29⟩ := by decide
example : 7 ^ 2 + 1 = 2 * 5 ^ 2 ∧ 41 ^ 2 + 1 = 2 * 29 ^ 2 := by norm_num

-- The 2-adic step at `j = 1`: `(3 + 2√2)² − 1 = 16 + 12√2 = 4 · (4 + 3√2)`.
example : (2 : ℤ√2) ^ (1 + 1) ∣ (⟨3, 2⟩ : ℤ√2) ^ 2 ^ 1 - 1 :=
  ErdosSwarm.Erdos367.two_pow_dvd_unit_pow_sub_one 1
example : (⟨3, 2⟩ : ℤ√2) ^ 2 ^ 1 - 1 = 2 ^ (1 + 1) * ⟨4, 3⟩ := by decide

-- `j = 0`: `n = 7² − 1 = 48`, with `B₂(48) = 16`, `B₂(49) = 49`, `B₂(50) = 25`, and the
-- product `19600 ≥ 2 · 48² = 4608`.
example : Erdos367.B 2 48 = 16 ∧ Erdos367.B 2 49 = 49 ∧ Erdos367.B 2 50 = 25 := by
  decide +kernel
example : ∏ m ∈ Finset.Ico 48 (48 + 3), Erdos367.B 2 m = 19600 := by
  rw [ErdosSwarm.Erdos367.prod_Ico_three]
  decide +kernel
example : 2 ^ (0 + 1) * 48 ^ 2 ≤ 19600 := by norm_num

-- `j = 1`: `n = 41² − 1 = 1680 = 2⁴ · 105`. The lemma `le_B_of_dvd` gives
-- `B₂(1680) ≥ 2⁴`, `B₂(1681) ≥ 41²` and `B₂(1682) ≥ 29²`, so the product is at least
-- `2⁴ · 41² · 29² ≥ 2² · 1680²`.
example : 2 ^ 4 ≤ Erdos367.B 2 1680 :=
  ErdosSwarm.Erdos367.le_B_of_dvd (by norm_num) (by norm_num)
    (ErdosSwarm.Erdos367.two_pow_powerful (by norm_num))
example : 41 ^ 2 ≤ Erdos367.B 2 1681 :=
  ErdosSwarm.Erdos367.le_B_of_dvd (by norm_num) (by norm_num)
    (ErdosSwarm.Erdos367.sq_powerful (by norm_num))
example : 29 ^ 2 ≤ Erdos367.B 2 1682 :=
  ErdosSwarm.Erdos367.le_B_of_dvd (by norm_num) (by norm_num)
    (ErdosSwarm.Erdos367.sq_powerful (by norm_num))
example : 2 ^ (1 + 1) * 1680 ^ 2 ≤ 2 ^ 4 * 41 ^ 2 * 29 ^ 2 := by norm_num

-- The engine, for every `j`.
example (j : ℕ) : ∃ n : ℕ, 2 ^ (j + 2) ≤ n ∧ n < 49 ^ 2 ^ j ∧
    2 ^ (j + 1) * n ^ 2 ≤ ∏ m ∈ Finset.Ico n (n + 3), Erdos367.B 2 m :=
  ErdosSwarm.Erdos367.exists_good j

/--
info: 'ErdosSwarm.Results.erdos_367_variants_k_ge_three_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_367_variants_k_ge_three_lower

/--
info: 'ErdosSwarm.Results.erdos_367_parts_ii' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_367_parts_ii

/--
info: 'ErdosSwarm.Erdos367.exists_good' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos367.exists_good
