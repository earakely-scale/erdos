import ErdosSwarm

/-!
Fixture for Erdős #267, the case `c ≥ 2` of `erdos_267`: if `n_{k+1} ≥ 2 n_k` (and `n_0 ≥ 1`),
then `∑' k, 1 / F(n_k)` is irrational.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

-- the core theorem
example (n : ℕ → ℕ) (h0 : 1 ≤ n 0) (h2 : ∀ k, 2 * n k ≤ n (k + 1)) :
    Irrational (∑' k, (1 : ℝ) / Nat.fib (n k)) :=
  ErdosSwarm.Erdos267.irrational_of_two_mul_le n h0 h2

-- the bounds it uses: F(m) φ ≤ φ^m and φ^m ≤ φ² F(m) for m ≥ 1, and ∑_{k ≤ K} n_k ≤ n_{K+1}
open Real goldenRatio in
example (m : ℕ) (hm : 1 ≤ m) : (Nat.fib m : ℝ) * φ ≤ φ ^ m ∧ φ ^ m ≤ φ ^ 2 * Nat.fib m :=
  ⟨ErdosSwarm.Erdos267.fib_mul_goldenRatio_le m hm, ErdosSwarm.Erdos267.goldenRatio_pow_le_fib m hm⟩

example (n : ℕ → ℕ) (h2 : ∀ k, 2 * n k ≤ n (k + 1)) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), n k ≤ n (K + 1) :=
  ErdosSwarm.Erdos267.sum_range_le n h2 K

namespace Erdos267

-- FC's `erdos_267` (267.lean:37-38), token for token, with `c > (1 : ℚ)` replaced by `c ≥ (2 : ℚ)`
example : ∀ᵉ (n : ℕ → ℕ) (c ≥ (2 : ℚ)), StrictMono n → (∀ k, c ≤ n (k+1) / n k) →
    Irrational (∑' k, 1 / (Nat.fib <| n k)) :=
  ErdosSwarm.Erdos267.erdos_267_of_two_le

-- the remaining case `1 < c < 2` gives FC's `erdos_267` (267.lean:37-38, token for token)
example (h : ∀ᵉ (n : ℕ → ℕ) (c > (1 : ℚ)), c < 2 → StrictMono n → (∀ k, c ≤ n (k+1) / n k) →
      Irrational (∑' k, 1 / (Nat.fib <| n k))) :
    ∀ᵉ (n : ℕ → ℕ) (c > (1 : ℚ)), StrictMono n → (∀ k, c ≤ n (k+1) / n k) →
      Irrational (∑' k, 1 / (Nat.fib <| n k)) :=
  ErdosSwarm.Erdos267.erdos_267_of_lt_two h

end Erdos267

-- both type_of% forms of the reduction
example (h : ∀ᵉ (n : ℕ → ℕ) (c > (1 : ℚ)), c < 2 → StrictMono n →
      (∀ k, c ≤ n (k+1) / n k) → Irrational (∑' k, 1 / (Nat.fib <| n k))) :
    type_of% @Erdos267.erdos_267 :=
  ErdosSwarm.Erdos267.erdos_267_of_lt_two h
example (h : ∀ᵉ (n : ℕ → ℕ) (c > (1 : ℚ)), c < 2 → StrictMono n →
      (∀ k, c ≤ n (k+1) / n k) → Irrational (∑' k, 1 / (Nat.fib <| n k))) :
    type_of% @_root_.Erdos267.erdos_267 :=
  ErdosSwarm.Erdos267.erdos_267_of_lt_two h

-- instance n_k = 2^k (c = 2): FC's `variants.specialization_pow_two` statement (267.lean:64-65)
example : Irrational <| ∑' k, 1 / (Nat.fib <| 2^k) :=
  ErdosSwarm.Erdos267.irrational_of_two_mul_le (fun k => 2 ^ k) (by simp)
    (fun k => by rw [pow_succ]; omega)
example : type_of% @Erdos267.erdos_267.variants.specialization_pow_two :=
  ErdosSwarm.Erdos267.irrational_of_two_mul_le (fun k => 2 ^ k) (by simp)
    (fun k => by rw [pow_succ]; omega)

-- instance n_k = 3^k through the FC-shaped statement with c = 3
example : Irrational (∑' k, 1 / (Nat.fib <| 3 ^ k)) :=
  ErdosSwarm.Erdos267.erdos_267_of_two_le (fun k => 3 ^ k) 3 (by norm_num)
    (pow_right_strictMono₀ (by norm_num)) (fun k => by
      rw [le_div_iff₀ (by positivity)]; push_cast; rw [pow_succ]; ring_nf; rfl)

-- instance n_k = 2^(k+1) - 1 = 1, 3, 7, 15, …: ratios above 2, not a power-of-two family
example : Irrational (∑' k, 1 / (Nat.fib <| 2 ^ (k + 1) - 1)) :=
  ErdosSwarm.Erdos267.irrational_of_two_mul_le (fun k => 2 ^ (k + 1) - 1) (by simp)
    (fun k => by
      have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pow_succ 2 (k + 1)]; omega)

-- the first terms: F(1), F(3), F(7), F(15) = 1, 2, 13, 610
example : Nat.fib (2 ^ 1 - 1) = 1 ∧ Nat.fib (2 ^ 2 - 1) = 2 ∧ Nat.fib (2 ^ 3 - 1) = 13 ∧
    Nat.fib (2 ^ 4 - 1) = 610 := by
  decide

/--
info: 'ErdosSwarm.Erdos267.irrational_of_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos267.irrational_of_two_mul_le

/--
info: 'ErdosSwarm.Erdos267.erdos_267_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos267.erdos_267_of_two_le

/--
info: 'ErdosSwarm.Erdos267.erdos_267_of_lt_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos267.erdos_267_of_lt_two
