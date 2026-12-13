import ErdosSwarm.Erdos28BaseFiveBlockSwap

/-!
# Counts at powers of five in the base-five example for Erdős #28

Let `R(n)` count ordered representations of `n` by two numbers whose base-five digits lie
in `{0, 1, 3}`. This file computes `R` at `5^k − 1` and at `5^k`.

* `5^k − 1` has `k` base-five digits `4`. The digit `4` sends the carry pair `(a, b)` to
  `(2a + 2b, 0)`, so starting from the empty pair `(1, 0)` the `k` fours give `(2^k, 0)`:
  `R(5^k − 1) = 2^k`.
* `5^k` has `k` zeros below a single digit `1`. The zeros keep the pair `(1, 0)`, and the
  digit `1` sends it to `(2, 1)`: `R(5^k) = 2`.

Both follow from `sumRep_baseFive_word_context` with no low digits and high part `0`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics

/-- `k` digits `4` multiply the count of a pair with no overflow by `2^k`. -/
theorem foldl_baseFive_fours (k a : ℕ) :
    (List.replicate k 4).foldl (fun p r => baseFiveStep r p) (a, 0) = (2 ^ k * a, 0) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons,
      show baseFiveStep 4 (a, 0) = (2 * a, 0) by simp [baseFiveStep], ih, pow_succ,
      Nat.mul_assoc]

/-- The word of `k` digits `4` is the number `5^k − 1`. -/
theorem ofDigits_replicate_four (k : ℕ) : Nat.ofDigits 5 (List.replicate k 4) = 5 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ]
    have := Nat.one_le_pow k 5 (by norm_num)
    omega

/-- `R(5^k − 1) = 2^k`: the `k` digits `4` each double the count. -/
theorem sumRep_baseFive_five_pow_sub_one (k : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (5 ^ k - 1) = 2 ^ k := by
  have h := sumRep_baseFive_word_context (List.replicate k 4)
    (fun r hr => by rw [List.eq_of_mem_replicate hr]; norm_num) (k := 0) (u := 0)
    (by norm_num) 0
  rw [baseFivePair_zero, foldl_baseFive_fours, Nat.digits_zero, List.foldl_nil,
    ofDigits_replicate_four] at h
  simpa using h

/-- `R(5^k) = 2`: the `k` zeros keep the pair `(1, 0)` and the top digit `1` gives `(2, 1)`. -/
theorem sumRep_baseFive_five_pow (k : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (5 ^ k) = 2 := by
  have h := sumRep_baseFive_word_context (List.replicate k 0 ++ [1])
    (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · rw [List.eq_of_mem_replicate hr]; norm_num
      · rw [List.mem_singleton.mp hr]; norm_num) (k := 0) (u := 0) (by norm_num) 0
  rw [baseFivePair_zero, List.foldl_append, foldl_zeros_of_no_overflow, Nat.digits_zero,
    List.foldl_nil, Nat.ofDigits_append, Nat.ofDigits_replicate_zero,
    List.length_replicate] at h
  simpa [baseFiveStep, Nat.ofDigits] using h

end ErdosSwarm.Erdos28Windows
