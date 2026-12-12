import ErdosSwarm.Erdos28BaseFiveCarry
import ErdosSwarm.Erdos28DigitPolynomialGrowth

/-!
# The largest representation count for the base-five digits `{0, 1, 3}`

Below `5^(2j)` the maximum ordered representation count is `6^j`. Below
`5^(2j+3)` it is `14 * 6^j`, and below five it is two. Appending the two
high digits 1 then 4 multiplies a count with zero overflow by six.
Starting at 0 or 106 gives the witnesses for the even or odd widths.

For the upper bounds we enclose both carry coordinates. In units of `6^j`,
at width `2j` every pair is bounded coordinatewise by one of `(1,0)`,
`(5/6,1/3)`, `(7/9,7/18)`. At width `2j+1` the two bounds are `(7/3,0)`
and `(2,1)`. The five digit transitions preserve these alternating bounds.

The even-width maximum has a unique target. Equality forces the last two
digits, read low to high, to be 1 then 4 and the shorter target to attain
its own maximum. Thus the digits are `j` copies of this pair, giving
`7 * (25^j - 1) / 8` as in `experiments/erdos28/base_five_maximizers/README.md`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics

private def evenBounds (s : ℕ) (p : ℕ × ℕ) : Prop :=
  (p.1 ≤ s ∧ p.2 = 0) ∨ (6 * p.1 ≤ 5 * s ∧ 3 * p.2 ≤ s) ∨
    (9 * p.1 ≤ 7 * s ∧ 18 * p.2 ≤ 7 * s)

private def oddBounds (s : ℕ) (p : ℕ × ℕ) : Prop :=
  (3 * p.1 ≤ 7 * s ∧ p.2 = 0) ∨ (p.1 ≤ 2 * s ∧ p.2 ≤ s)

private theorem even_to_odd {s : ℕ} (p : ℕ × ℕ) (hp : evenBounds s p) (r : ℕ) (hr : r < 5) :
    oddBounds s (baseFiveStep r p) := by
  obtain ⟨a, b⟩ := p
  interval_cases r <;> simp only [evenBounds, oddBounds, baseFiveStep, and_true] at * <;> omega

private theorem odd_to_even {s : ℕ} (p : ℕ × ℕ) (hp : oddBounds s p) (r : ℕ) (hr : r < 5) :
    evenBounds (s * 6) (baseFiveStep r p) := by
  obtain ⟨a, b⟩ := p
  interval_cases r <;> simp only [evenBounds, oddBounds, baseFiveStep, and_true] at * <;> omega

private theorem split_high_digit {k n : ℕ} (hn : n < 5 ^ (k + 1)) :
    ∃ m < 5 ^ k, ∃ r < 5, n = m + 5 ^ k * r := by
  have hpow : 0 < 5 ^ k := by positivity
  exact ⟨_, Nat.mod_lt n hpow, _, (Nat.div_lt_iff_lt_mul hpow).2 (by
    simpa [pow_succ'] using hn), (Nat.mod_add_div n _).symm⟩

private theorem bounds_succ {k : ℕ} {P Q : ℕ × ℕ → Prop}
    (lower : ∀ n < 5 ^ k, P (baseFivePair k n))
    (step : ∀ p, P p → ∀ r < 5, Q (baseFiveStep r p)) :
    ∀ n < 5 ^ (k + 1), Q (baseFivePair (k + 1) n) := by
  intro n hn
  obtain ⟨m, hm, r, hr, rfl⟩ := split_high_digit hn
  rw [baseFivePair_succ hm hr]
  exact step _ (lower m hm) r hr

private theorem even_bounds (j : ℕ) :
    ∀ n < 5 ^ (2 * j), evenBounds (6 ^ j) (baseFivePair (2 * j) n) := by
  induction j with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    simp [this, baseFivePair_zero, evenBounds]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, pow_succ 6]
    exact bounds_succ (bounds_succ ih even_to_odd) odd_to_even

private theorem odd_bounds (j : ℕ) :
    ∀ n < 5 ^ (2 * j + 1), oddBounds (6 ^ j) (baseFivePair (2 * j + 1) n) :=
  bounds_succ (even_bounds j) even_to_odd

/-- Append the high digit 1 and then 4 to a target below `5^k`.
The first digit creates an overflow and the second clears it. -/
theorem baseFivePair_append_one_four {k n : ℕ} (hn : n < 5 ^ k) :
    baseFivePair (k + 2) (n + 21 * 5 ^ k) =
      (6 * (baseFivePair k n).1 + 2 * (baseFivePair k n).2, 0) := by
  have hlow : n + 5 ^ k * 1 < 5 ^ (k + 1) := by rw [pow_succ]; omega
  rw [show n + 21 * 5 ^ k = n + 5 ^ k * 1 + 5 ^ (k + 1) * 4 by ring,
    baseFivePair_succ hlow (by decide), baseFivePair_succ hn (by decide)]
  simp only [baseFiveStep, Prod.mk.injEq, and_true]
  ring

private theorem extend_witness {k n a : ℕ} (hn : n < 5 ^ k) (hp : baseFivePair k n = (a, 0))
    (j : ℕ) : ∃ m < 5 ^ (2 * j + k), baseFivePair (2 * j + k) m = (a * 6 ^ j, 0) := by
  induction j with
  | zero => simpa using ⟨n, hn, hp⟩
  | succ j ih =>
    obtain ⟨m, hm, hpair⟩ := ih
    rw [show 2 * (j + 1) + k = 2 * j + k + 2 by omega, pow_succ 6]
    refine ⟨m + 21 * 5 ^ (2 * j + k), ?_, ?_⟩
    · rw [pow_add 5 (2 * j + k) 2]
      change m + 21 * 5 ^ (2 * j + k) < 5 ^ (2 * j + k) * 25
      omega
    · rw [baseFivePair_append_one_four hm, hpair]
      simp [Nat.mul_comm, Nat.mul_left_comm]

private theorem pair_one : baseFivePair 1 1 = (2, 1) := by
  simpa [baseFivePair_zero, baseFiveStep] using
    (baseFivePair_succ (k := 0) (n := 0) (r := 1) (by decide) (by decide))

private theorem sumRep_eq_fst {k n : ℕ} (hn : n < 5 ^ k) :
    sumRep (digitFamily 5 {0, 1, 3}) n = (baseFivePair k n).1 :=
  sumRep_digitFamily_eq_block_of_lt (by decide) (by decide) hn

private theorem greatest_of_pair {k m : ℕ}
    (upper : ∀ n < 5 ^ k, (baseFivePair k n).1 ≤ m)
    (witness : ∃ n < 5 ^ k, (baseFivePair k n).1 = m) :
    IsGreatest (sumRep (digitFamily 5 {0, 1, 3}) '' Set.Iio (5 ^ k)) m := by
  obtain ⟨n, hn, heq⟩ := witness
  refine ⟨⟨n, hn, (sumRep_eq_fst hn).trans heq⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (sumRep_eq_fst hx).le.trans (upper x hx)

/-- The largest ordered representation count below `5^(2j)` is `6^j`. -/
theorem isGreatest_sumRep_baseFive_even (j : ℕ) :
    IsGreatest (sumRep (digitFamily 5 {0, 1, 3}) '' Set.Iio (5 ^ (2 * j))) (6 ^ j) := by
  apply greatest_of_pair
  · intro n hn
    have h := even_bounds j n hn
    unfold evenBounds at h
    omega
  · obtain ⟨m, hm, hp⟩ := extend_witness (k := 0) (by decide) baseFivePair_zero j
    exact ⟨m, by simpa using hm, by simpa using congrArg Prod.fst hp⟩

/-- The largest ordered representation count below five is two. -/
theorem isGreatest_sumRep_baseFive_one :
    IsGreatest (sumRep (digitFamily 5 {0, 1, 3}) '' Set.Iio 5) 2 := by
  apply greatest_of_pair (k := 1)
  · intro n hn
    have h := odd_bounds 0 n hn
    norm_num [oddBounds] at h
    omega
  · exact ⟨1, by decide, congrArg Prod.fst pair_one⟩

/-- The largest ordered representation count below `5^(2j+3)` is `14 * 6^j`. -/
theorem isGreatest_sumRep_baseFive_odd (j : ℕ) :
    IsGreatest (sumRep (digitFamily 5 {0, 1, 3}) '' Set.Iio (5 ^ (2 * j + 3)))
      (14 * 6 ^ j) := by
  apply greatest_of_pair
  · intro n hn
    have hw : 2 * j + 3 = 2 * (j + 1) + 1 := by omega
    rw [hw] at hn ⊢
    have h := odd_bounds (j + 1) n hn
    simp only [oddBounds, pow_succ] at h
    omega
  · have h106 : baseFivePair 3 106 = (14, 0) := by
      simpa [pair_one] using (baseFivePair_append_one_four (k := 1) (n := 1) (by decide))
    obtain ⟨m, hm, hp⟩ := extend_witness (by decide) h106 j
    exact ⟨m, hm, congrArg Prod.fst hp⟩

-- Only digit 4 can take an odd-width pair to the next even maximum.
private theorem odd_step_reaches_max {s r : ℕ} (hs : 0 < s) (p : ℕ × ℕ)
    (hp : oddBounds s p) (hr : r < 5) (h : (baseFiveStep r p).1 = s * 6) :
    r = 4 ∧ p = (2 * s, s) := by
  obtain ⟨a, c⟩ := p
  interval_cases r <;> simp only [baseFiveStep, oddBounds, Prod.mk.injEq, true_and] at * <;> omega

-- At even width, only digit 1 can produce the required intermediate pair.
private theorem even_step_reaches_double {s r : ℕ} (hs : 0 < s) (p : ℕ × ℕ)
    (hp : evenBounds s p) (hr : r < 5) (h : baseFiveStep r p = (2 * s, s)) :
    r = 1 ∧ p.1 = s := by
  obtain ⟨a, c⟩ := p
  interval_cases r <;> simp only [baseFiveStep, evenBounds, Prod.mk.injEq, true_and] at * <;> omega

private theorem target_of_even_max (j : ℕ) {n : ℕ} (hn : n < 5 ^ (2 * j))
    (hmax : (baseFivePair (2 * j) n).1 = 6 ^ j) : 8 * n + 7 = 7 * 25 ^ j := by
  induction j generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this]
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] at hn hmax
    obtain ⟨u, hu, t, ht, rfl⟩ := split_high_digit hn
    obtain ⟨m, hm, r, hr, rfl⟩ := split_high_digit hu
    rw [baseFivePair_succ hu ht, pow_succ] at hmax
    have hs : 0 < 6 ^ j := by positivity
    obtain ⟨rfl, hpair⟩ := odd_step_reaches_max hs _ (odd_bounds j _ hu) ht hmax
    rw [baseFivePair_succ hm hr] at hpair
    obtain ⟨rfl, hprev⟩ := even_step_reaches_double hs _ (even_bounds j m hm) hr hpair
    have h := ih hm hprev
    rw [pow_succ 5, pow_mul, show (5 : ℕ) ^ 2 = 25 by decide, pow_succ 25]
    omega

/-- At even width the unique maximizing word, read low to high, repeats 1 then 4. -/
theorem sumRep_baseFive_even_eq_max_iff {j n : ℕ} (hn : n < 5 ^ (2 * j)) :
    sumRep (digitFamily 5 {0, 1, 3}) n = 6 ^ j ↔ 8 * n + 7 = 7 * 25 ^ j := by
  have locate {m : ℕ} (hm : m < 5 ^ (2 * j))
      (hmax : sumRep (digitFamily 5 {0, 1, 3}) m = 6 ^ j) : 8 * m + 7 = 7 * 25 ^ j :=
    target_of_even_max j hm ((sumRep_eq_fst hm).symm.trans hmax)
  refine ⟨locate hn, fun heq => ?_⟩
  obtain ⟨m, hm, hmax⟩ := (isGreatest_sumRep_baseFive_even j).1
  have := locate hm hmax
  rwa [show n = m by omega]

/-- The targets attaining the even-width maximum form this singleton, including at width zero. -/
theorem filter_sumRep_baseFive_even_max (j : ℕ) :
    ((Finset.range (5 ^ (2 * j))).filter fun n => sumRep (digitFamily 5 {0, 1, 3}) n = 6 ^ j) =
      {7 * (25 ^ j - 1) / 8} := by
  obtain ⟨m, hm, hmax⟩ := (isGreatest_sumRep_baseFive_even j).1
  have htarget := (sumRep_baseFive_even_eq_max_iff (j := j) hm).1 hmax
  rw [show 7 * (25 ^ j - 1) / 8 = m by omega]
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hn, heq⟩
    have := (sumRep_baseFive_even_eq_max_iff hn).1 heq
    omega
  · rintro rfl
    exact ⟨hm, hmax⟩

/-- The one-digit targets attaining the maximum of two are 1, 3 and 4. -/
theorem sumRep_baseFive_one_eq_max_iff {n : ℕ} (hn : n < 5) :
    sumRep (digitFamily 5 {0, 1, 3}) n = 2 ↔ n = 1 ∨ n = 3 ∨ n = 4 := by
  have hpair : baseFivePair 1 n = baseFiveStep n (1, 0) := by
    simpa [baseFivePair_zero] using (baseFivePair_succ (k := 0) (n := 0) (by decide) hn)
  rw [sumRep_eq_fst (k := 1) (by simpa using hn), hpair]
  interval_cases n <;> decide

end ErdosSwarm.Erdos28Windows
