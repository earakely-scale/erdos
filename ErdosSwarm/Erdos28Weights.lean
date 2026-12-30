import ErdosSwarm.Erdos28FiniteObstruction

/-!
# Erdős Problem 28 with weights

Replace the indicator function of `A` by a weight `f`, and the representation count by the
convolution `∑ f i * f j` over `i + j = n`.

* For weights in `ℕ` the problem stays the same: the support of `f` has counts at most the
  convolution of `f`, and it represents the same numbers.
* For positive real weights the analogue is false: `f n = centralBinom n / 4 ^ n` has convolution
  exactly `1` at every `n`.

So a proof of Problem 28 has to use that the weights are integers. This gives no new bound for the
limsup.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise

open private finite_compl_add_iff from ErdosSwarm.Erdos28FiniteObstruction

/-- The counts of the support of `f` are at most the convolution of `f` with itself. -/
theorem sumRep_support_le (f : ℕ → ℕ) (n : ℕ) :
    sumRep {a | f a ≠ 0} n ≤ ∑ p ∈ antidiagonal n, f p.1 * f p.2 := by
  classical
  rw [sumRep_def, card_filter]
  refine sum_le_sum fun p _ => ?_
  split_ifs with h
  · exact Nat.mul_pos (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2)
  · exact Nat.zero_le _

/-- **Integer weights.** Problem 28 holds if and only if the convolution of `f` with itself is
unbounded for every `f : ℕ → ℕ` for which it is positive at every large `n`. The right side is the
open part. -/
theorem erdos_28_iff_nat_weights :
    (type_of% @_root_.Erdos28.erdos_28) ↔
      ∀ f : ℕ → ℕ, (∀ᶠ n in atTop, 0 < ∑ p ∈ antidiagonal n, f p.1 * f p.2) →
        limsup (fun n : ℕ => ((∑ p ∈ antidiagonal n, f p.1 * f p.2 : ℕ) : ℕ∞)) atTop = ⊤ := by
  classical
  constructor
  · intro h f hf
    refine top_le_iff.1 ((h {a | f a ≠ 0} ((finite_compl_add_iff _).2 ?_)).ge.trans
      (limsup_le_limsup (Eventually.of_forall fun n => Nat.cast_le.2 (sumRep_support_le f n))))
    refine hf.mono fun n hn => ?_
    obtain ⟨p, hp, hne⟩ := exists_ne_zero_of_sum_ne_zero hn.ne'
    rw [sumRep_def]
    exact card_pos.2 ⟨p, (@mem_filter _ _ (_) _ _).2 ⟨hp,
      left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩⟩
  · intro h A hA
    have key : ∀ n, ∑ p ∈ antidiagonal n, (if p.1 ∈ A then 1 else 0) * (if p.2 ∈ A then 1 else 0) =
        sumRep A n := by
      intro n
      rw [sumRep_def, card_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> simp [h1, h2]
    have h1 := h (fun a => if a ∈ A then 1 else 0)
      (((finite_compl_add_iff A).1 hA).mono fun n hn => by rw [key]; exact hn)
    simpa only [key] using h1

/-- The weight `centralBinom n / 4 ^ n`, the coefficients of `(1 - x) ^ (-1 / 2)`. -/
noncomputable def halfWeight (n : ℕ) : ℝ := n.centralBinom / 4 ^ n

theorem halfWeight_pos (n : ℕ) : 0 < halfWeight n :=
  div_pos (Nat.cast_pos.2 n.centralBinom_pos) (by positivity)

private theorem succ_mul_halfWeight (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * halfWeight (n + 1) = (n + 1 / 2) * halfWeight n := by
  have h : ((n + 1 : ℕ) : ℝ) * ((n + 1).centralBinom : ℝ) =
      2 * (2 * n + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  rw [halfWeight, halfWeight, ← mul_div_assoc, h, pow_succ]
  field_simp
  ring

/-- The convolution of `halfWeight` with itself is `1` everywhere. -/
theorem sum_halfWeight_mul (n : ℕ) :
    ∑ p ∈ antidiagonal n, halfWeight p.1 * halfWeight p.2 = 1 := by
  -- by symmetry, weighting by the first coordinate multiplies the sum by `n / 2`
  have hsym : ∀ m : ℕ, 2 * ∑ p ∈ antidiagonal m, (p.1 : ℝ) * (halfWeight p.1 * halfWeight p.2) =
      m * ∑ p ∈ antidiagonal m, halfWeight p.1 * halfWeight p.2 := by
    intro m
    have h := Nat.sum_antidiagonal_swap (n := m)
      (f := fun p : ℕ × ℕ => (p.1 : ℝ) * (halfWeight p.1 * halfWeight p.2))
    rw [two_mul]
    nth_rw 1 [← h]
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.1 hp]
    simp only [Prod.fst_swap, Prod.snd_swap]
    push_cast
    ring
  induction n with
  | zero => simp [halfWeight]
  | succ n ih =>
    have h1 := hsym (n + 1)
    have h2 := hsym n
    rw [Nat.sum_antidiagonal_succ] at h1
    have h3 : ∑ p ∈ antidiagonal n,
        ((p.1 + 1 : ℕ) : ℝ) * (halfWeight (p.1 + 1) * halfWeight p.2) =
        ∑ p ∈ antidiagonal n, (p.1 : ℝ) * (halfWeight p.1 * halfWeight p.2) +
          1 / 2 * ∑ p ∈ antidiagonal n, halfWeight p.1 * halfWeight p.2 := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [← mul_assoc, succ_mul_halfWeight]
      ring
    dsimp only at h1
    rw [h3, Nat.cast_zero, zero_mul, zero_add] at h1
    rw [ih] at h1 h2
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
    refine mul_left_cancel₀ hn ?_
    rw [← h1]
    push_cast
    linarith

/-- **Real weights.** The analogue of Problem 28 for positive real weights is false: some positive
weight has convolution with itself equal to `1` everywhere. -/
theorem exists_real_weight_sum_eq_one :
    ∃ f : ℕ → ℝ, (∀ n, 0 < f n) ∧ ∀ n, ∑ p ∈ antidiagonal n, f p.1 * f p.2 = 1 :=
  ⟨halfWeight, halfWeight_pos, sum_halfWeight_mul⟩

end ErdosSwarm.Erdos28
