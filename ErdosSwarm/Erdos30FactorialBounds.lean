import ErdosSwarm.Erdos30Chebyshev
import ErdosSwarm.Erdos30FactorialWeights

/-!
# Finite Chebyshev bounds for signed factorial sums

In the log factorial sum at scale `D * n`, the coefficient of `Λ m` is the
divisor weight at the natural quotient `D * n / m`. For a balanced row,
its bounds on one period control the full sum. If the weight is also large
at the quotients from `1` through `K - 1`, the interval `((D / K) * n, D * n]`
contributes at least the corresponding multiple of the increment in `ψ`.
These two inequalities supply the finite estimates for the `457/500`
certificate in `experiments/erdos30/factorial-interval/`.
-/

namespace ErdosSwarm.Erdos30

open Finset ArithmeticFunction Chebyshev

/-- The signed sum of log factorials with arguments `(D / d) * n` for `d ∣ D`. -/
noncomputable def factorialLogSum (D : ℕ) (c : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∑ d ∈ D.divisors, (c d : ℝ) * Real.log (((D / d) * n).factorial : ℝ)

/-- The coefficient of each von Mangoldt term is the signed divisor weight at its quotient. -/
theorem factorialLogSum_eq_sum_vonMangoldt (D : ℕ) (c : ℕ → ℤ) (n : ℕ) :
    factorialLogSum D c n =
      ∑ m ∈ Ioc 0 (D * n), Λ m * (factorialWeight D c (D * n / m) : ℝ) := by
  unfold factorialLogSum
  calc
    _ = ∑ d ∈ D.divisors, ∑ m ∈ Ioc 0 (D * n),
          Λ m * ((c d : ℝ) * ((D * n / m / d : ℕ) : ℝ)) := by
      refine sum_congr rfl fun d hd => ?_
      rw [log_factorial_eq_sum (Nat.mul_le_mul_right n (Nat.div_le_self D d)), mul_sum]
      refine sum_congr rfl fun m _ => ?_
      have hdiv : D * n / m / d = D / d * n / m := by
        rw [Nat.div_right_comm, Nat.mul_comm D n,
          Nat.mul_div_assoc n (Nat.dvd_of_mem_divisors hd), Nat.mul_comm n]
      rw [hdiv]
      ring
    _ = _ := by
      rw [sum_comm]
      simp only [factorialWeight, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_sum]

/-- An upper bound on a full period of weights bounds the factorial sum by `s * ψ(Dn)`. -/
theorem factorialLogSum_le_mul_psi {D : ℕ} {c : ℕ → ℤ} {s : ℝ} (hD : 0 < D)
    (hb : factorialWeight D c D = 0) (hupper : ∀ k < D, (factorialWeight D c k : ℝ) ≤ s)
    (n : ℕ) : factorialLogSum D c n ≤ s * ψ ((D : ℝ) * n) := by
  rw [factorialLogSum_eq_sum_vonMangoldt, ← Nat.cast_mul, Chebyshev.psi, Nat.floor_natCast,
    mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [mul_comm s, ← factorialWeight_mod hb (D * n / m)]
  exact mul_le_mul_of_nonneg_left (hupper _ (Nat.mod_lt _ hD)) vonMangoldt_nonneg

/-- Nonnegative weights that are at least `s` on the first `K - 1` positive residues
give the corresponding lower bound on the interval `((D / K) * n, D * n]`. -/
theorem mul_psi_sub_le_factorialLogSum {D K : ℕ} {c : ℕ → ℤ} {s : ℝ}
    (hK : 1 < K) (hKD : K ≤ D) (hdvd : K ∣ D) (hb : factorialWeight D c D = 0)
    (hnonneg : ∀ k < D, 0 ≤ factorialWeight D c k)
    (hlower : ∀ k, 1 ≤ k → k < K → s ≤ (factorialWeight D c k : ℝ)) (n : ℕ) :
    s * (ψ ((D : ℝ) * n) - ψ ((D / K : ℕ) * (n : ℝ))) ≤ factorialLogSum D c n := by
  have hKpos := Nat.zero_lt_one.trans hK
  have hle := Nat.mul_le_mul_right n (Nat.div_le_self D K)
  rw [← Nat.cast_mul, ← Nat.cast_mul, psi_sub_eq_sum_Ioc hle, mul_sum,
    factorialLogSum_eq_sum_vonMangoldt]
  calc
    _ ≤ ∑ m ∈ Ioc (D / K * n) (D * n), Λ m * (factorialWeight D c (D * n / m) : ℝ) := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm
      have hmpos : 0 < m := (Nat.zero_le _).trans_lt hlo
      have hlt : D * n < K * m := calc
        D * n = K * (D / K * n) := by rw [← Nat.mul_assoc, Nat.mul_div_cancel' hdvd]
        _ < K * m := Nat.mul_lt_mul_of_pos_left hlo hKpos
      rw [mul_comm s]
      exact mul_le_mul_of_nonneg_left
        (hlower _ (Nat.div_pos hhi hmpos) ((Nat.div_lt_iff_lt_mul hmpos).mpr hlt))
        vonMangoldt_nonneg
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le _)) fun m _ _ => ?_
      apply mul_nonneg vonMangoldt_nonneg
      rw [← factorialWeight_mod hb (D * n / m)]
      exact_mod_cast hnonneg _ (Nat.mod_lt _ (hKpos.trans_le hKD))

end ErdosSwarm.Erdos30
