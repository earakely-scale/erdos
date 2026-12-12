import ErdosSwarm

/-! Base-five carry transitions for the digits `{0, 1, 3}` (Erdős #28): the five updates of the
pair (representations of `n`, of `5^k + n`) for every `k` and `n < 5^k`, the empty block `k = 0`,
an overflow count `1` that the digits `3` and `4` clear, the product of the five carry mixtures,
the bounds `log 12 ≤ ∑ log Mθ(r) ≤ log 18` and the exact equality cases. -/

open ErdosSwarm.Erdos28Windows AdditiveCombinatorics Finset

-- The five transitions for every `k` and `n < 5^k`, written with the ordered counts.
example {k n : ℕ} (hn : n < 5 ^ k) :
    let A := sumRep (digitBlock 5 {0, 1, 3} k : Set ℕ) n
    let B := sumRep (digitBlock 5 {0, 1, 3} k : Set ℕ) (5 ^ k + n)
    let P : ℕ → ℕ × ℕ := fun r =>
      (sumRep (digitBlock 5 {0, 1, 3} (k + 1) : Set ℕ) (n + 5 ^ k * r),
        sumRep (digitBlock 5 {0, 1, 3} (k + 1) : Set ℕ) (5 ^ (k + 1) + (n + 5 ^ k * r)))
    P 0 = (A, 2 * B) ∧ P 1 = (2 * A + B, A) ∧ P 2 = (A + 2 * B, B) ∧
      P 3 = (2 * A + B, 0) ∧ P 4 = (2 * A + 2 * B, 0) :=
  ⟨baseFivePair_succ hn (by norm_num), baseFivePair_succ hn (by norm_num),
    baseFivePair_succ hn (by norm_num), baseFivePair_succ hn (by norm_num),
    baseFivePair_succ hn (by norm_num)⟩

-- The digits 3 and 4 restore the zero outgoing carry.
example {k n r : ℕ} (hn : n < 5 ^ k) (hr : r = 3 ∨ r = 4) :
    sumRep (digitBlock 5 {0, 1, 3} (k + 1) : Set ℕ) (5 ^ (k + 1) + (n + 5 ^ k * r)) = 0 :=
  baseFivePair_succ_snd_eq_zero hn hr

-- The empty block k = 0 (so n = 0): the start pair is (1, 0).
example : sumRep (digitBlock 5 {0, 1, 3} 0 : Set ℕ) 0 = 1 ∧
    sumRep (digitBlock 5 {0, 1, 3} 0 : Set ℕ) (5 ^ 0 + 0) = 0 :=
  Prod.mk.inj baseFivePair_zero

-- k = 0 through the general update: the one-digit pairs are (1,0), (2,1), (1,0), (2,0), (2,0).
theorem one_digit {r : ℕ} (hr : r < 5) : baseFivePair 1 r = baseFiveStep r (1, 0) := by
  have h := baseFivePair_succ (k := 0) (n := 0) (by norm_num) hr
  rw [baseFivePair_zero] at h
  simpa using h

example : baseFivePair 1 0 = (1, 0) ∧ baseFivePair 1 1 = (2, 1) ∧ baseFivePair 1 2 = (1, 0) ∧
    baseFivePair 1 3 = (2, 0) ∧ baseFivePair 1 4 = (2, 0) :=
  ⟨one_digit (by norm_num), one_digit (by norm_num), one_digit (by norm_num),
    one_digit (by norm_num), one_digit (by norm_num)⟩

-- A nonzero incoming overflow count: 6 = 3 + 3 is the one overflow representation of n = 1
-- (one digit), so the pair is (2, 1).
theorem overflow_one : baseFivePair 1 1 = (2, 1) :=
  one_digit (by norm_num)

-- The high digits 3 and 4 clear it: 16 = 31₅ gives (5, 0) and 21 = 41₅ gives (6, 0).
example : baseFivePair 2 16 = (5, 0) ∧ baseFivePair 2 21 = (6, 0) := by
  constructor
  · have h := baseFivePair_succ (k := 1) (n := 1) (r := 3) (by norm_num) (by norm_num)
    rw [overflow_one] at h
    exact h
  · have h := baseFivePair_succ (k := 1) (n := 1) (r := 4) (by norm_num) (by norm_num)
    rw [overflow_one] at h
    exact h

-- Independent kernel count of the same four values, from the definition of `digitBlock`.
example : cnt (digitBlock 5 {0, 1, 3} 1) 1 = 2 ∧ cnt (digitBlock 5 {0, 1, 3} 1) 6 = 1 ∧
    cnt (digitBlock 5 {0, 1, 3} 2) 16 = 5 ∧ cnt (digitBlock 5 {0, 1, 3} 2) 41 = 0 ∧
    cnt (digitBlock 5 {0, 1, 3} 2) 21 = 6 ∧ cnt (digitBlock 5 {0, 1, 3} 2) 46 = 0 := by
  decide

-- The five carry mixtures multiply to 2(2 + u)(3 + 4u) with u = θ(1 - θ).
example (θ : ℝ) :
    ∏ r ∈ range 5, digitResidueMixture 5 {0, 1, 3} θ r =
      2 * (2 + θ * (1 - θ)) * (3 + 4 * (θ * (1 - θ))) :=
  prod_digitResidueMixture_baseFive θ

-- log 12 ≤ ∑ log Mθ(r) ≤ log 18 on [0, 1].
example {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Real.log 12 ≤ ∑ r ∈ range 5, Real.log (digitResidueMixture 5 {0, 1, 3} θ r) ∧
      ∑ r ∈ range 5, Real.log (digitResidueMixture 5 {0, 1, 3} θ r) ≤ Real.log 18 :=
  sum_log_digitResidueMixture_baseFive hθ

-- Sharpness: the minimum exactly at θ ∈ {0, 1}, the maximum exactly at θ = 1/2.
example {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ r ∈ range 5, Real.log (digitResidueMixture 5 {0, 1, 3} θ r) = Real.log 12 ↔
      θ = 0 ∨ θ = 1 :=
  sum_log_digitResidueMixture_baseFive_eq_log_twelve_iff hθ

example {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ r ∈ range 5, Real.log (digitResidueMixture 5 {0, 1, 3} θ r) = Real.log 18 ↔
      θ = 1 / 2 :=
  sum_log_digitResidueMixture_baseFive_eq_log_eighteen_iff hθ

-- The bounds are attained.
example : ∑ r ∈ range 5, Real.log (digitResidueMixture 5 {0, 1, 3} 0 r) = Real.log 12 ∧
    ∑ r ∈ range 5, Real.log (digitResidueMixture 5 {0, 1, 3} (1 / 2) r) = Real.log 18 :=
  ⟨(sum_log_digitResidueMixture_baseFive_eq_log_twelve_iff (by norm_num)).2 (Or.inl rfl),
    (sum_log_digitResidueMixture_baseFive_eq_log_eighteen_iff (by norm_num)).2 rfl⟩

#print axioms baseFivePair_succ
#print axioms baseFivePair_succ_snd_eq_zero
#print axioms baseFivePair_zero
#print axioms overflow_one
#print axioms prod_digitResidueMixture_baseFive
#print axioms sum_log_digitResidueMixture_baseFive
#print axioms sum_log_digitResidueMixture_baseFive_eq_log_twelve_iff
#print axioms sum_log_digitResidueMixture_baseFive_eq_log_eighteen_iff
