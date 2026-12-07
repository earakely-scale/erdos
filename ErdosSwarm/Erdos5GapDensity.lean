import ErdosSwarm.Erdos5
import ErdosSwarm.Erdos5Telescope
import FormalConjectures.ErdosProblems.«5»
import FormalConjecturesForMathlib.Data.Set.Density

/-!
# Erdős #5 and #234: how often normalized prime gaps are large

Unconditional partial results on the distribution of `normalizedGap n = (p_{n+1} - p_n) / log n`.

* `upperDensity_le_normalizedGap_le`: there is `C > 0` such that for every `T > 0` the set
  `{n | T ≤ normalizedGap n}` has upper natural density at most `C / T`.
* `hasDensity_zero_le_normalizedGap`: for every cutoff `u n → ∞` (no monotonicity or sign
  assumption) the set `{n | u n ≤ normalizedGap n}` has natural density `0`.

Proof (Markov). For `n < N` with `N ≤ n * n` we have `log N ≤ 2 log n`, so each such `n` with
`T ≤ normalizedGap n` has gap at least `(T / 2) log N`. The gaps below `N` telescope to
`p_N - 2 ≤ C₀ N log N` (Chebyshev), so there are at most `2 C₀ N / T` of them. The remaining
`n` satisfy `n * n < N`, at most `√N + 1` of them.
-/

open Real Filter Finset

namespace ErdosSwarm.Erdos5

open scoped Classical

/-- Natural partial density counts members strictly below the cutoff. -/
theorem partialDensity_univ_eq (A : Set ℕ) (N : ℕ) :
    A.partialDensity Set.univ N = (((range N).filter (· ∈ A)).card : ℝ) / N := by
  have heq : A ∩ Set.Iio N = (↑((range N).filter (· ∈ A)) : Set ℕ) := by
    ext n
    simp [and_comm]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, heq,
    Set.ncard_coe_finset, Set.ncard_Iio_nat]

/-- A positive normalized gap forces `log n > 0`, and then `T log n` bounds the gap. -/
theorem mul_log_le_primeGap {T : ℝ} (hT : 0 < T) {n : ℕ}
    (h : T ≤ _root_.Erdos5.normalizedGap n) : 0 < log n ∧ T * log n ≤ primeGap n := by
  rw [_root_.Erdos5.normalizedGap] at h
  have hlog : 0 < log (n : ℝ) := by
    by_contra hle
    have : (primeGap n : ℝ) / log n ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.mp hle)
    linarith
  exact ⟨hlog, (le_div_iff₀ hlog).mp h⟩

/-- Markov's inequality on the telescoping gap sum, restricted to `n` with `N ≤ n * n`. -/
theorem card_large_mul_log_le {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    (((range N).filter (fun n => N ≤ n * n ∧ T ≤ _root_.Erdos5.normalizedGap n)).card : ℝ) *
      (T / 2 * log N) ≤ Nat.nth Nat.Prime N := by
  set F := (range N).filter (fun n => N ≤ n * n ∧ T ≤ _root_.Erdos5.normalizedGap n)
  have hterm : ∀ n ∈ F, T / 2 * log N ≤ (primeGap n : ℝ) := by
    intro n hn
    obtain ⟨-, hNn, hTn⟩ := mem_filter.mp hn
    obtain ⟨hlog, hle⟩ := mul_log_le_primeGap hT hTn
    have hn0 : (0 : ℝ) < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · simp [h0] at hlog
      · exact_mod_cast h0
    have hlogN : log (N : ℝ) ≤ 2 * log n := by
      have : log (N : ℝ) ≤ log ((n : ℝ) * n) :=
        log_le_log (by exact_mod_cast hN) (by exact_mod_cast hNn)
      rw [log_mul hn0.ne' hn0.ne'] at this
      linarith
    nlinarith
  have hsum : ∑ n ∈ F, (primeGap n : ℝ) ≤ ∑ n ∈ range N, (primeGap n : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  have htel : ∑ n ∈ range N, (primeGap n : ℝ) ≤ Nat.nth Nat.Prime N := by
    rw [← Nat.cast_sum, sum_primeGap]
    exact_mod_cast Nat.sub_le _ _
  calc (F.card : ℝ) * (T / 2 * log N) = ∑ _n ∈ F, T / 2 * log N := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ F, (primeGap n : ℝ) := sum_le_sum hterm
    _ ≤ _ := hsum.trans htel

/-- The `n < N` with `n * n < N` number at most `√N + 1`. -/
theorem card_small_le (N : ℕ) :
    ((range N).filter (fun n => n * n < N)).card ≤ Nat.sqrt N + 1 := by
  calc ((range N).filter (fun n => n * n < N)).card ≤ (range (Nat.sqrt N + 1)).card := by
        apply card_le_card
        intro n hn
        obtain ⟨-, hn⟩ := mem_filter.mp hn
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr hn.le))
    _ = Nat.sqrt N + 1 := card_range _

/-- Uniform eventual count: there is `C > 0` such that for every `T > 0`, eventually at most
`(C / T) · N` of the `n < N` have `T ≤ normalizedGap n`. -/
theorem exists_eventually_card_le :
    ∃ C > (0 : ℝ), ∀ T > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (((range N).filter (fun n => T ≤ _root_.Erdos5.normalizedGap n)).card : ℝ) ≤
        C / T * N := by
  obtain ⟨C₀, hC₀⟩ := nth_prime_le
  set K := max C₀ 1 with hK
  refine ⟨2 * K + 1, by positivity, fun T hT => ?_⟩
  set m := ⌈2 * T⌉₊ + 1
  filter_upwards [hC₀, eventually_ge_atTop (m * m), eventually_ge_atTop 3] with N hpN hmN hN3
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hlogN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  -- split into small `n` (`n * n < N`) and large `n`
  set S := (range N).filter (fun n => T ≤ _root_.Erdos5.normalizedGap n)
  set L := (range N).filter (fun n => N ≤ n * n ∧ T ≤ _root_.Erdos5.normalizedGap n)
  set M := (range N).filter (fun n => n * n < N)
  have hsplit : S.card ≤ M.card + L.card := by
    refine (card_le_card ?_).trans (card_union_le M L)
    intro n hn
    obtain ⟨hnN, hTn⟩ := mem_filter.mp hn
    rcases lt_or_ge (n * n) N with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hnN, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hnN, h, hTn⟩)
  -- large part via Markov
  have hL : (L.card : ℝ) ≤ 2 * K / T * N := by
    have h1 := card_large_mul_log_le hT hN0
    have hp : (Nat.nth Nat.Prime N : ℝ) ≤ K * N * log N := by
      have : C₀ * N * log N ≤ K * N * log N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hNr.le)
          hlogN.le
      linarith
    have h2 : (L.card : ℝ) * (T / 2 * log N) ≤ (2 * K / T * N) * (T / 2 * log N) := by
      have : (2 * K / T * N) * (T / 2 * log N) = K * N * log N := by
        field_simp
      rw [this]
      exact h1.trans hp
    exact le_of_mul_le_mul_right h2 (by positivity)
  -- small part: `√N + 1 ≤ N / T`
  have hM : (M.card : ℝ) ≤ 1 / T * N := by
    have hs : m ≤ Nat.sqrt N := Nat.le_sqrt.mpr hmN
    have hsN : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    set s := Nat.sqrt N
    have hceil : 2 * T ≤ (⌈2 * T⌉₊ : ℝ) := Nat.le_ceil _
    have hsr : (2 * T + 1 : ℝ) ≤ s := by
      have : ((⌈2 * T⌉₊ + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast hs
      push_cast at this
      linarith
    have hsNr : (s : ℝ) * s ≤ N := by exact_mod_cast hsN
    have hcard : (M.card : ℝ) ≤ s + 1 := by exact_mod_cast card_small_le N
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hT]
    nlinarith
  calc (S.card : ℝ) ≤ M.card + L.card := by exact_mod_cast hsplit
    _ ≤ 1 / T * N + 2 * K / T * N := add_le_add hM hL
    _ = (2 * K + 1) / T * N := by ring

/-- **Erdős #5 / #234 (unconditional).** There is `C > 0` such that for every `T > 0` the
normalized prime gaps `≥ T` have upper natural density at most `C / T`. -/
theorem upperDensity_le_normalizedGap_le :
    ∃ C > (0 : ℝ), ∀ T > (0 : ℝ),
      ({n : ℕ | T ≤ _root_.Erdos5.normalizedGap n} : Set ℕ).upperDensity ≤ C / T := by
  obtain ⟨C, hC, hcount⟩ := exists_eventually_card_le
  refine ⟨C, hC, fun T hT => ?_⟩
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := 0) fun _ => by positivity)
  filter_upwards [hcount T hT, eventually_gt_atTop 0] with N hN hN0
  rw [partialDensity_univ_eq, div_le_iff₀ (by exact_mod_cast hN0)]
  simpa only [Set.mem_ofPred_eq] using hN

/-- **Erdős #5 / #234 (unconditional).** For every cutoff `u n → ∞`, the set of `n` whose
normalized prime gap is at least `u n` has natural density `0`. -/
theorem hasDensity_zero_le_normalizedGap (u : ℕ → ℝ) (hu : Tendsto u atTop atTop) :
    Set.HasDensity {n : ℕ | u n ≤ _root_.Erdos5.normalizedGap n} 0 := by
  obtain ⟨C, hC, hcount⟩ := exists_eventually_card_le
  rw [Set.HasDensity]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun N => ?_, fun ε hε => ?_⟩
  · exact ha.trans_le (by rw [partialDensity_univ_eq]; positivity)
  set T := 2 * C / ε with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hu.eventually_ge_atTop T)
  have hsmall : ∀ᶠ N : ℕ in atTop, (n₀ : ℝ) ≤ ε / 4 * N := by
    have := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [this.eventually_ge_atTop (4 * n₀ / ε)] with N hN
    rw [div_le_iff₀ hε] at hN
    linarith
  filter_upwards [hcount T hT, hsmall, eventually_gt_atTop 0] with N hN hsN hN0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set A := (range N).filter (fun n => u n ≤ _root_.Erdos5.normalizedGap n)
  have hsub : A ⊆ range n₀ ∪ (range N).filter (fun n => T ≤ _root_.Erdos5.normalizedGap n) := by
    intro n hn
    obtain ⟨hnN, hun⟩ := mem_filter.mp hn
    rcases lt_or_ge n n₀ with h | h
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hnN, (hn₀ n h).trans hun⟩)
  have hA : (A.card : ℝ) ≤ n₀ + C / T * N := by
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at this
    have hc : (A.card : ℝ) ≤ (n₀ : ℝ) +
        ((range N).filter (fun n => T ≤ _root_.Erdos5.normalizedGap n)).card := by
      exact_mod_cast this
    linarith
  have hCT : C / T = ε / 2 := by
    rw [hTdef]; field_simp
  rw [partialDensity_univ_eq, div_lt_iff₀ hNr]
  have : (A.card : ℝ) ≤ 3 * ε / 4 * N := by rw [hCT] at hA; linarith
  simp only [Set.mem_ofPred_eq]
  nlinarith

end ErdosSwarm.Erdos5
