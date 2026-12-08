import ErdosSwarm

/-! Checks for the quadratic bounds on short windows with two or three primes (Erdős #5). -/

open Filter Finset Real
open ErdosSwarm.Erdos5
open scoped Classical

/-- Both claims with one constant, with `twoPrimeStarts` written out. -/
example : ∃ C > (0 : ℝ), ∀ c > (0 : ℝ),
    (∀ᶠ X : ℕ in atTop,
      ∑ x ∈ range X,
        ((((Ioc x (x + ⌊c * Real.log X⌋₊)).filter Nat.Prime).card.choose 2 : ℕ) : ℝ) ≤
          C * c ^ 2 * X) ∧
    {x : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x < p ∧ p < q ∧
      (q : ℝ) ≤ x + c * log x}.upperDensity Set.univ ≤ C * c ^ 2 :=
  twoPrimeWindows_quadratic_bound

/-- The same statement through `type_of%`. -/
example : type_of% @twoPrimeWindows_quadratic_bound :=
  twoPrimeWindows_quadratic_bound

/-- The factorial-moment bound on its own. -/
example : ∃ C > (0 : ℝ), ∀ c > (0 : ℝ), ∀ᶠ X : ℕ in atTop,
    ∑ x ∈ range X,
      ((((Ioc x (x + ⌊c * Real.log X⌋₊)).filter Nat.Prime).card.choose 2 : ℕ) : ℝ) ≤
        C * c ^ 2 * X :=
  exists_sum_choose_two_le

/-- The finite pair count, written out with `primePairCount` unfolded. -/
example (X H : ℕ) :
    ∑ x ∈ range X, ((Ioc x (x + H)).filter Nat.Prime).card.choose 2 ≤
      H * ∑ h ∈ Ioc 0 H,
        ((range (X + H + 1)).filter fun p => p.Prime ∧ (p + h).Prime).card :=
  sum_choose_two_card_primes_Ioc_le X H

/-- At `X = 8`, `H = 4` the moment is `1 + 3 + 1 + 1 + 1 + 0 + 0 + 0 = 7`; the window `(1, 5]`
holds the three primes `2, 3, 5`. The prime pairs up to `12` with shifts `1, 2, 3, 4` number
`1, 3, 1, 2`, so the bound reads `7 ≤ 4 · 7`. -/
example : ∑ x ∈ range 8, ((Ioc x (x + 4)).filter Nat.Prime).card.choose 2 = 7 := by
  decide +kernel

example : ((Ioc 1 5).filter Nat.Prime).card = 3 := by decide +kernel

example : (primePairCount 12 1, primePairCount 12 2, primePairCount 12 3, primePairCount 12 4) =
    (1, 3, 1, 2) := by
  decide +kernel

example : 7 ≤ 4 * ∑ h ∈ Ioc 0 4, primePairCount (8 + 4) h :=
  (show 7 = ∑ x ∈ range 8, ((Ioc x (x + 4)).filter Nat.Prime).card.choose 2 by
    decide +kernel) ▸ sum_choose_two_card_primes_Ioc_le 8 4

/-- With `H = 0` every window is empty and the bound is `0 ≤ 0`. -/
example (X : ℕ) : ∑ x ∈ range X, ((Ioc x (x + 0)).filter Nat.Prime).card.choose 2 = 0 :=
  Nat.le_zero.mp ((sum_choose_two_card_primes_Ioc_le X 0).trans (by simp))

/-- Starts of two-prime intervals below `X` are counted by the moment. -/
example (c : ℝ) (hc : 0 ≤ c) (X : ℕ) :
    ((range X).filter (· ∈ twoPrimeStarts c)).card ≤
      ∑ x ∈ range X, ((Ioc x (x + ⌊c * Real.log X⌋₊)).filter Nat.Prime).card.choose 2 :=
  card_twoPrimeStarts_le_sum_choose_two c hc X

/-- Three primes: `C(3, 2) = 3`, and the same constant bounds three times the count. -/
example : (3 : ℕ).choose 2 = 3 := by decide

example : ∃ C > (0 : ℝ), ∀ c > (0 : ℝ), ∀ᶠ X : ℕ in atTop,
    3 * (((range X).filter fun x =>
        3 ≤ ((Ioc x (x + ⌊c * Real.log X⌋₊)).filter Nat.Prime).card).card : ℝ) ≤
      C * c ^ 2 * X :=
  eventually_three_mul_card_threePrimeWindows_le

/-- The two bounds share their constant: the three-prime count is at most a third of the
moment bound, for the same `C`, at every `c > 0`. -/
example : ∃ C > (0 : ℝ), ∀ c > (0 : ℝ),
    (∀ᶠ X : ℕ in atTop,
      3 * (((range X).filter fun x =>
          3 ≤ ((Ioc x (x + ⌊c * Real.log X⌋₊)).filter Nat.Prime).card).card : ℝ) ≤
        C * c ^ 2 * X) ∧
    (twoPrimeStarts c).upperDensity Set.univ ≤ C * c ^ 2 := by
  obtain ⟨C, hC, h⟩ := twoPrimeWindows_quadratic_bound
  refine ⟨C, hC, fun c hc => ⟨?_, (h c hc).2⟩⟩
  filter_upwards [(h c hc).1] with X hX
  refine le_trans ?_ hX
  have hnat : 3 * ((range X).filter fun x =>
      3 ≤ ((Ioc x (x + ⌊c * Real.log X⌋₊)).filter Nat.Prime).card).card ≤
        ∑ x ∈ range X, ((Ioc x (x + ⌊c * Real.log X⌋₊)).filter Nat.Prime).card.choose 2 := by
    rw [card_filter, mul_sum]
    refine sum_le_sum fun x _ => ?_
    split_ifs with h3
    · exact (show 3 * 1 = (3 : ℕ).choose 2 by decide).trans_le (Nat.choose_le_choose 2 h3)
    · simp
  exact_mod_cast hnat

/-- At `c = 1` the upper density of starts of `(x, x + log x]` with two primes is at most `C`,
and it tends to `0` like `c²` as `c → 0`. -/
example : ∃ C > (0 : ℝ), (twoPrimeStarts 1).upperDensity Set.univ ≤ C ∧
    (twoPrimeStarts (1 / 2)).upperDensity Set.univ ≤ C / 4 := by
  obtain ⟨C, hC, h⟩ := twoPrimeWindows_quadratic_bound
  refine ⟨C, hC, by simpa using (h 1 one_pos).2, ?_⟩
  have := (h (1 / 2) (by norm_num)).2
  linarith

#print axioms twoPrimeWindows_quadratic_bound
#print axioms exists_sum_choose_two_le
#print axioms sum_choose_two_card_primes_Ioc_le
#print axioms card_twoPrimeStarts_le_sum_choose_two
#print axioms eventually_three_mul_card_threePrimeWindows_le
