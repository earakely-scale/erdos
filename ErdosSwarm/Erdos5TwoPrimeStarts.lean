import ErdosSwarm.Erdos5PrimeFreeLowerDensity
import ErdosSwarm.Erdos5SmallGapWindows

/-!
# Integer intervals containing two primes

Write `pₙ` for the zero-indexed primes and `gₙ` for their gaps divided by `log n`.
If `gₙ ≥ η` and `gₙ₊₁ ≤ 1 - η`, the last `⌊(η/2) log n⌋` integers before
`pₙ₊₁` start intervals of length `(1 - η/2) log x` containing both `pₙ₊₁`
and `pₙ₊₂`. These starts lie in `[pₙ, pₙ₊₁)`, so different indices give
disjoint sets of starts. The finite-window small-gap estimate supplies a
positive proportion of such indices at every large cutoff. The prime-index
cutoff estimate from the prime-free interval theorem then gives the bound at
every sufficiently large integer.
-/

open Filter Finset Real
open _root_.Erdos5 (normalizedGap)
open scoped Classical

namespace ErdosSwarm.Erdos5

local notation "nthPrime" => Nat.nth Nat.Prime

/-- Integer starts of intervals `(x, x + c log x]` containing two distinct primes. -/
def twoPrimeStarts (c : ℝ) : Set ℕ :=
  {x | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x < p ∧ p < q ∧ (q : ℝ) ≤ x + c * log x}

/-- Increasing the length preserves both prime witnesses. -/
theorem twoPrimeStarts_mono : Monotone twoPrimeStarts := by
  intro c d hcd x hx
  obtain ⟨p, q, hp, hq, hxp, hpq, hend⟩ := hx
  exact ⟨p, q, hp, hq, hxp, hpq, hend.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hcd (log_natCast_nonneg x)) _)⟩

/-- The last `H` integers before each selected prime give separate starts. -/
private theorem card_mul_le_twoPrimeStarts {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    {N H : ℕ} {S : Finset ℕ}
    (hS : ∀ n ∈ S, n < N ∧ η ≤ normalizedGap n ∧ normalizedGap (n + 1) ≤ 1 - η ∧
      (H : ℝ) ≤ η / 2 * log n) :
    S.card * H ≤ ((range (nthPrime N)).filter (· ∈ twoPrimeStarts (1 - η / 2))).card := by
  let I (n : ℕ) := Ico (nthPrime (n + 1) - H) (nthPrime (n + 1))
  have hmono : StrictMono nthPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hfits (n : ℕ) (hn : n ∈ S) : nthPrime n + H ≤ nthPrime (n + 1) := by
    obtain ⟨-, hprev, -, hH⟩ := hS n hn
    obtain ⟨hlog, hgap⟩ := mul_log_le_primeGap hη hprev
    have h : (H : ℝ) ≤ primeGap n :=
      hH.trans ((mul_le_mul_of_nonneg_right (half_le_self hη.le) hlog.le).trans hgap)
    have hnat : H ≤ nthPrime (n + 1) - nthPrime n := Nat.cast_le.mp h
    have hinc : nthPrime n ≤ nthPrime (n + 1) := hmono.monotone (Nat.le_succ n)
    omega
  have hsep {i j : ℕ} (hij : i < j) (hj : j ∈ S) : Disjoint (I i) (I j) := by
    apply disjoint_left.mpr
    intro x hxi hxj
    have hi := (mem_Ico.mp hxi).2
    have hjx := (mem_Ico.mp hxj).1
    have hstep : nthPrime (i + 1) ≤ nthPrime j := hmono.monotone hij
    have := hfits j hj
    omega
  have hdis : (S : Set ℕ).PairwiseDisjoint I := by
    intro i hi j hj hij
    exact (lt_or_gt_of_ne hij).elim (fun h => hsep h hj) (fun h => (hsep h hi).symm)
  have hcard : (S.biUnion I).card = S.card * H := by
    rw [card_biUnion hdis]
    calc ∑ n ∈ S, (I n).card = ∑ _n ∈ S, H := by
          refine sum_congr rfl fun n hn => ?_
          have := hfits n hn
          simp only [I, Nat.card_Ico]
          omega
      _ = _ := by simp
  rw [← hcard]
  apply card_le_card
  intro x hx
  obtain ⟨n, hn, hxI⟩ := mem_biUnion.mp hx
  obtain ⟨hxlo, hxhi⟩ := mem_Ico.mp hxI
  obtain ⟨hnN, hprev, hshort, hH⟩ := hS n hn
  have hpn : nthPrime n ≤ x := by
    have := hfits n hn
    omega
  have hnx : n + 1 ≤ x := by
    have h : n + 2 ≤ nthPrime n := by
      simpa only [Nat.nth_prime_zero_eq_two, add_zero] using hmono.add_le_nat n 0
    omega
  refine mem_filter.mpr ⟨mem_range.mpr (hxhi.trans_le (hmono.monotone hnN)), ?_⟩
  refine ⟨_, _, Nat.prime_nth_prime (n + 1), Nat.prime_nth_prime (n + 1 + 1),
    hxhi, hmono (Nat.lt_succ_self _), ?_⟩
  have hnpos : 1 < n := by
    exact_mod_cast (log_pos_iff (Nat.cast_nonneg n)).mp (mul_log_le_primeGap hη hprev).1
  have hsucc : 0 < log ((n + 1 : ℕ) : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n + 1))
  have hdiff := (div_le_iff₀ hsucc).mp hshort
  have hgap_eq : nthPrime (n + 1 + 1) = nthPrime (n + 1) + primeGap (n + 1) := by
    unfold primeGap
    have hinc : nthPrime (n + 1) ≤ nthPrime (n + 1 + 1) := hmono.monotone (Nat.le_succ _)
    omega
  have hnear : (nthPrime (n + 1) : ℝ) ≤ x + (H : ℝ) := by
    exact_mod_cast (show nthPrime (n + 1) ≤ x + H by omega)
  have hlog₁ : log (n : ℝ) ≤ log x := log_le_log
    (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (by omega : n ≤ x))
  have hlog₂ : log ((n + 1 : ℕ) : ℝ) ≤ log x := log_le_log (by positivity) (by exact_mod_cast hnx)
  rw [hgap_eq, Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left hlog₁ (by positivity : 0 ≤ η / 2),
    mul_le_mul_of_nonneg_left hlog₂ (sub_nonneg.mpr hη₁)]

/-- Past the first `⌈θ N / 4⌉` indices, `log n ≥ (log N)/2` eventually.
Each retained index contributes at least `⌊(η/4) log N⌋` starts below `p_N`. -/
private theorem eventually_count_at_primes {η θ : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (hθ : 0 < θ)
    (hgood : ∀ᶠ N : ℕ in atTop, θ * N ≤
      (((range N).filter fun n => η ≤ normalizedGap n ∧ normalizedGap (n + 1) ≤ 1 - η).card : ℝ)) :
    ∀ᶠ N : ℕ in atTop, (θ / 2 * (η / 8)) * (N * log N) ≤
      (((range (nthPrime N)).filter (· ∈ twoPrimeStarts (1 - η / 2))).card : ℝ) := by
  let δ := θ / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlogTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hgood, (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually_ge_atTop 1,
    hlogTop.eventually_ge_atTop (-2 * log δ),
    (hlogTop.const_mul_atTop (by positivity : 0 < η / 8)).eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℕ)] with N hcount hδN hlogN hlarge hN
  let M := ⌈δ * N⌉₊
  let H := ⌊η / 4 * log N⌋₊
  let A := (range N).filter fun n => η ≤ normalizedGap n ∧ normalizedGap (n + 1) ≤ 1 - η
  let S := A \ range M
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hM : (M : ℝ) ≤ δ * N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hScard : θ / 2 * N ≤ (S.card : ℝ) := by
    have hsplit : (A.card : ℝ) ≤ S.card + M := by
      exact_mod_cast (show A.card ≤ S.card + M by
        simpa only [card_range] using (card_le_card_sdiff_add_card (s := A) (t := range M)))
    change θ * N ≤ (A.card : ℝ) at hcount
    change 1 ≤ δ * N at hδN
    dsimp [δ] at hδN hM
    linarith
  have hH : (H : ℝ) ≤ η / 4 * log N :=
    Nat.floor_le (mul_nonneg (by positivity) (log_natCast_nonneg _))
  have hHlower : η / 8 * log N ≤ H := by
    have hf : η / 4 * log N < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    change 1 ≤ η / 8 * log N at hlarge
    linarith
  have hstarts : S.card * H ≤
      ((range (nthPrime N)).filter (· ∈ twoPrimeStarts (1 - η / 2))).card := by
    apply card_mul_le_twoPrimeStarts hη hη₁
    intro n hn
    obtain ⟨hnA, hnM⟩ := mem_sdiff.mp hn
    obtain ⟨hnN, hprev, hnext⟩ := mem_filter.mp hnA
    refine ⟨mem_range.mp hnN, hprev, hnext, hH.trans ?_⟩
    have hδn : δ * N ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (show M ≤ n from not_lt.mp (fun h => hnM (mem_range.mpr h))))
    have hlog := log_le_log (mul_pos hδ hNr) hδn
    rw [log_mul hδ.ne' hNr.ne'] at hlog
    change -2 * log δ ≤ log (N : ℝ) at hlogN
    have hhalf : log (N : ℝ) / 2 ≤ log n := by linarith
    linarith [mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ η / 2)]
  calc (θ / 2 * (η / 8)) * (N * log N) = (θ / 2 * N) * (η / 8 * log N) := by ring
    _ ≤ (S.card : ℝ) * H :=
      mul_le_mul hScard hHlower (mul_nonneg (by positivity) (log_natCast_nonneg _)) (by positivity)
    _ ≤ _ := by exact_mod_cast hstarts

private theorem le_lowerDensity_of_count {A : Set ℕ} {d : ℝ}
    (hcount : ∀ᶠ X : ℕ in atTop, d * X < (((range X).filter (· ∈ A)).card : ℝ)) :
    d ≤ A.lowerDensity Set.univ := by
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (A.partialDensity_le_one Set.univ)) ?_
  filter_upwards [hcount, eventually_gt_atTop 0] with X hX hpos
  rw [partialDensity_univ_eq, le_div_iff₀ (by exact_mod_cast hpos)]
  exact hX.le

/-- For some fixed `0 < c < 1`, the count of starts of two-prime intervals of
length `c log x` exceeds `d X` below every large `X`, with `d > 0`. -/
theorem exists_twoPrimeStarts_bounds :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∃ d > (0 : ℝ),
      (∀ᶠ X : ℕ in atTop, d * X < (((range X).filter (· ∈ twoPrimeStarts c)).card : ℝ)) ∧
      d ≤ (twoPrimeStarts c).lowerDensity Set.univ := by
  obtain ⟨η, ⟨hη, hηhalf⟩, θ, hθ, hw⟩ := exists_pos_eventually_mul_le_card_smallGapWindow 1
  have hgood : ∀ᶠ N : ℕ in atTop, θ * N ≤
      (((range N).filter fun n => η ≤ normalizedGap n ∧ normalizedGap (n + 1) ≤ 1 - η).card : ℝ) := by
    filter_upwards [hw] with N hN
    refine hN.trans (Nat.cast_le.mpr (card_le_card (monotone_filter_right _ ?_)))
    intro n _ hn
    exact ⟨by simpa using hn.2 0 (by decide), hn.1⟩
  obtain ⟨d, hd, hcard⟩ := exists_pos_eventually_mul_le_card_of_nth_prime
    (by positivity : 0 < θ / 2 * (η / 8)) (eventually_count_at_primes hη (by linarith) hθ hgood)
  have hcount : ∀ᶠ X : ℕ in atTop, d / 2 * X <
      (((range X).filter (· ∈ twoPrimeStarts (1 - η / 2))).card : ℝ) := by
    filter_upwards [hcard, eventually_gt_atTop 0] with X hx hX
    exact (mul_lt_mul_of_pos_right (half_lt_self hd) (Nat.cast_pos.mpr hX)).trans_le hx
  exact ⟨1 - η / 2, ⟨by linarith, by linarith⟩, d / 2, half_pos hd, hcount,
    le_lowerDensity_of_count hcount⟩

/-- A positive lower density of integers start a two-prime interval at a fixed
length strictly below `log x`. -/
theorem exists_lowerDensity_twoPrimeStarts_pos :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, 0 < (twoPrimeStarts c).lowerDensity Set.univ := by
  obtain ⟨c, hc, _, hd, _, hlower⟩ := exists_twoPrimeStarts_bounds
  exact ⟨c, hc, hd.trans_le hlower⟩

/-- At length `log x` the same count and lower-density bounds hold by inclusion. -/
theorem twoPrimeStarts_one_bounds :
    ∃ d > (0 : ℝ),
      (∀ᶠ X : ℕ in atTop, d * X < (((range X).filter (· ∈ twoPrimeStarts 1)).card : ℝ)) ∧
      d ≤ (twoPrimeStarts 1).lowerDensity Set.univ := by
  obtain ⟨c, hc, d, hd, hcount, -⟩ := exists_twoPrimeStarts_bounds
  have hone : ∀ᶠ X : ℕ in atTop, d * X < (((range X).filter (· ∈ twoPrimeStarts 1)).card : ℝ) := by
    filter_upwards [hcount] with X hX
    exact hX.trans_le (Nat.cast_le.mpr (card_le_card
      (monotone_filter_right _ fun _ _ hx => twoPrimeStarts_mono hc.2.le hx)))
  exact ⟨d, hd, hone, le_lowerDensity_of_count hone⟩

end ErdosSwarm.Erdos5
