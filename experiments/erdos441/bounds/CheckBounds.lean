import ErdosSwarm

/-!
Fixture for Erdős #441: Erdős' bounds `√(9N/8) - 3 ≤ g N ≤ √(4N) + 1`
(FC `erdos_441.variants.lower_bound` and `erdos_441.variants.erdos_upper_bound`).
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

/-- The Results exports have the verbatim FC types. -/
example : type_of% @_root_.Erdos441.erdos_441.variants.lower_bound :=
  ErdosSwarm.Results.erdos_441_lower_bound

example : type_of% @_root_.Erdos441.erdos_441.variants.erdos_upper_bound :=
  ErdosSwarm.Results.erdos_441_upper_bound

section Literal

open Erdos441

/-- FC `lower_bound`, token for token (FC is inside `namespace Erdos441`). -/
example : ∃ C : ℝ, ∀ N : ℕ, √(9 / 8 * N) - C ≤ g N :=
  ErdosSwarm.Results.erdos_441_lower_bound

/-- FC `erdos_upper_bound`, token for token. -/
example : ∃ C : ℝ, ∀ N : ℕ, (g N : ℝ) ≤ √(4 * N) + C :=
  ErdosSwarm.Results.erdos_441_upper_bound

end Literal

/-- The explicit constants: `C = 3` below and `C = 1` above. -/
example (N : ℕ) : √(9 / 8 * N) - 3 ≤ Erdos441.g N ∧ (Erdos441.g N : ℝ) ≤ √(4 * N) + 1 := by
  constructor
  · -- from `3 ⌊√⌊N/2⌋⌋ ≤ 2 g N`, as in the module
    set t := Nat.sqrt (N / 2)
    have h1 : 3 * t ≤ 2 * Erdos441.g N := ErdosSwarm.Erdos441.three_mul_le_two_mul_g N
    have h2 : N / 2 < (t + 1) * (t + 1) := Nat.lt_succ_sqrt _
    have h3 : N ≤ 2 * (t + 2) ^ 2 := by
      nlinarith [Nat.div_add_mod N 2, Nat.mod_lt N two_pos]
    have h1' : (3 : ℝ) * t ≤ 2 * Erdos441.g N := by exact_mod_cast h1
    have h3' : (N : ℝ) ≤ 2 * ((t : ℝ) + 2) ^ 2 := by exact_mod_cast h3
    rw [sub_le_iff_le_add, Real.sqrt_le_left (by positivity)]
    nlinarith
  · have h1 : (Erdos441.g N : ℝ) ≤ 2 * (Nat.sqrt N : ℝ) + 1 := by
      exact_mod_cast ErdosSwarm.Erdos441.g_le_two_mul_sqrt_add_one N
    have h2 : (Nat.sqrt N : ℝ) ≤ √(N : ℝ) := Real.nat_sqrt_le_real_sqrt
    have h3 : √(4 * (N : ℝ)) = 2 * √(N : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    linarith

/-- The key separation step: `lcm 6 8 = 24 ≤ 24` forces `24 / 8 < 24 / 6`. -/
example : 24 / 8 < 24 / 6 :=
  ErdosSwarm.Erdos441.div_lt_div_of_lcm_le (by norm_num) (by norm_num) (by decide)

/-- Nat forms at `N = 100`: `⌊√100⌋ = 10`, so `g 100 ≤ 21`; `⌊√50⌋ = 7`, so `11 ≤ g 100`. -/
example : Erdos441.g 100 ≤ 21 := by
  have := ErdosSwarm.Erdos441.g_le_two_mul_sqrt_add_one 100
  have h : Nat.sqrt 100 = 10 := by
    rw [show (100 : ℕ) = 10 * 10 by norm_num, Nat.sqrt_eq]
  omega

example : 11 ≤ Erdos441.g 100 := by
  have := ErdosSwarm.Erdos441.three_mul_le_two_mul_g 100
  have h : Nat.sqrt (100 / 2) = 7 := by
    rw [eq_comm, Nat.eq_sqrt]
    norm_num
  omega

/-- The construction `[1, 7] ∪ 2·[1, 7]` at `N = 98 = 2 · 7²` is admissible and has 11 elements. -/
example : ErdosSwarm.Erdos441.twoBlock 7 = {1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14} := by decide

example : 11 ≤ Erdos441.g 98 := by
  obtain ⟨hA, hl⟩ := ErdosSwarm.Erdos441.twoBlock_admissible (N := 98) (t := 7) (by norm_num)
  have h := ErdosSwarm.Erdos441.card_le_g hA hl
  have hc : (ErdosSwarm.Erdos441.twoBlock 7).card = 11 := by decide
  omega

#print axioms ErdosSwarm.Results.erdos_441_lower_bound
#print axioms ErdosSwarm.Results.erdos_441_upper_bound
#print axioms ErdosSwarm.Erdos441.g_le_two_mul_sqrt_add_one
#print axioms ErdosSwarm.Erdos441.three_mul_le_two_mul_g
