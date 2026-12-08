import ErdosSwarm.Erdos5Mean
import ErdosSwarm.Erdos5Normalization
import ErdosSwarm.Erdos5PrefixMeanFrequency
import ErdosSwarm.Erdos5GapDensity
import ErdosSwarm.Erdos5PrimeFreeStarts
import ErdosSwarm.Erdos5MeanExcess

/-!
# Erdős #5: prime-free intervals `(x, x + c log x]` start at a positive proportion of `x`

Let `B(c) = primeFreeStarts c = {x : ℕ | ∀ p, p.Prime → x < p → x + c log x < p}`
(from `Erdos5PrimeFreeStarts`), the integers `x` whose interval
`(x, x + c log x]` contains no prime. A valid start may itself be prime, and a prime at the
right endpoint is excluded.

**Transfer.** Let `0 ≤ c < b` and `a > 0`. Suppose the normalized gaps have mean excess
above `b`, that is, eventually `a N ≤ ∑_{n<N} max (normalizedGap n - b) 0`. Then `B(c)` has
positive lower density.

Proof. The accepted mean bound `normalizedGapMean M ≤ K` lets us discard indices below
`M = N / D` for `D ≥ 2K/a`, which keeps excess at least `a N / 2` on `[M, N)`. There
`c log p_(n+1) ≤ b log n` and `log n ≥ log M ≥ (log N) / 2`. So the gap-to-start count over
`[p_M, p_N)` is at least `(a/4) N log N`. Since `p_(N+1) ≪ N log N`, this gives a linear
lower bound at every integer cutoff.

**Unconditional.** The mean excess of `exists_pos_eventually_mul_le_sum_gapExcess` holds above
`b = 1 + σ` for some `σ > 0`. With `c = 1 + σ / 2` this gives
`exists_one_lt_lowerDensity_primeFreeStarts_pos`: for some `c > 1`, the starts of prime-free
intervals `(x, x + c log x]` have positive lower density. The case `c = 1` is
`lowerDensity_primeFreeStarts_one_pos`. Each statement also comes as an eventual linear lower
bound on the literal counts `#{y < x | ∀ p, p.Prime → y < p → y + c log y < p}`.
-/

open Filter Finset Real
open scoped Topology

namespace ErdosSwarm.Erdos5

open scoped Classical

/-- For `0 ≤ c < b`, eventually `c log p_(n+1) ≤ b log n`. -/
theorem eventually_mul_log_nth_prime_succ_le {c b : ℝ} (hc : 0 ≤ c) (hcb : c < b) :
    ∀ᶠ n : ℕ in atTop, c * log (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ b * log n := by
  set b' := (c + b) / 2 with hb'
  have hcb' : c < b' := by linarith
  have hb'b : b' < b := by linarith
  have hb'0 : 0 < b' := by linarith
  have hr : Tendsto (fun n : ℕ => log (Nat.nth Nat.Prime (n + 1) : ℝ) / log ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 1) :=
    tendsto_log_nth_prime_div_log.comp (tendsto_add_atTop_nat 1)
  have h1 : ∀ᶠ n : ℕ in atTop,
      c * (log (Nat.nth Nat.Prime (n + 1) : ℝ) / log ((n + 1 : ℕ) : ℝ)) < b' :=
    (hr.const_mul c).eventually (gt_mem_nhds (by simpa using hcb'))
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h1, hlog.eventually_ge_atTop (b' / (b - b')), eventually_ge_atTop 1]
    with n hn1 hn2 hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl1 : 0 < log ((n + 1 : ℕ) : ℝ) := log_pos (by push_cast; linarith)
  have hstep : log ((n + 1 : ℕ) : ℝ) ≤ log n + 1 := by
    have h2n : log ((n + 1 : ℕ) : ℝ) ≤ log (2 * n) :=
      log_le_log (by positivity) (by push_cast; linarith)
    rw [log_mul (by norm_num) (by positivity)] at h2n
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hA : c * log (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ b' * log ((n + 1 : ℕ) : ℝ) := by
    rw [mul_div_assoc', div_lt_iff₀ hl1] at hn1
    exact hn1.le
  have h3 : b' ≤ log n * (b - b') := by
    rwa [div_le_iff₀ (by linarith)] at hn2
  nlinarith [mul_le_mul_of_nonneg_left hstep hb'0.le]

/-- Pointwise comparison: at an index where `c log p_(n+1) ≤ b log n`, and for
`0 ≤ L ≤ log n`, the gap-to-start excess dominates `L` times the normalized excess. -/
theorem mul_max_normalizedGap_sub_le {c b L : ℝ} {n : ℕ} (hL0 : 0 ≤ L) (hL : L ≤ log n)
    (hcb : c * log (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ b * log n) :
    L * max (_root_.Erdos5.normalizedGap n - b) 0 ≤
      max ((primeGap n : ℝ) - c * log (Nat.nth Nat.Prime (n + 1) : ℝ)) 0 := by
  have hlog : 0 ≤ log (n : ℝ) := hL0.trans hL
  have hg : log n * _root_.Erdos5.normalizedGap n ≤ primeGap n := by
    rw [_root_.Erdos5.normalizedGap]
    rcases hlog.eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact Nat.cast_nonneg _
    · rw [mul_div_cancel₀ _ h.ne']
  calc L * max (_root_.Erdos5.normalizedGap n - b) 0
      ≤ log n * max (_root_.Erdos5.normalizedGap n - b) 0 :=
        mul_le_mul_of_nonneg_right hL (le_max_right _ _)
    _ = max (log n * _root_.Erdos5.normalizedGap n - log n * b) 0 := by
        rw [mul_max_of_nonneg _ _ hlog, mul_sub, mul_zero]
    _ ≤ _ := max_le_max (by linarith) le_rfl

/-- **Counting core.** Under mean excess above `b`, the gap-to-start count
`sum_gap_excess_le_card_primeFreeStarts` puts at least `κ N log N` starts below `p_N` for large `N`. -/
theorem exists_pos_eventually_mul_le_card_nth_prime_of_sum_le {c b a : ℝ}
    (hc : 0 ≤ c) (hcb : c < b) (ha : 0 < a)
    (hexc : ∀ᶠ N : ℕ in atTop,
      a * N ≤ ∑ n ∈ range N, max (_root_.Erdos5.normalizedGap n - b) 0) :
    ∃ κ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, κ * (N * log N) ≤
      (((range (Nat.nth Nat.Prime N)).filter (· ∈ primeFreeStarts c)).card : ℝ) := by
  obtain ⟨_, _, K, hK, hmean⟩ := eventually_normalizedGapMean_bounds
  set D : ℕ := ⌈2 * K / a⌉₊ + 1 with hD
  have hD0 : 0 < D := Nat.succ_pos _
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hKD : K / D ≤ a / 2 := by
    have h2 : 2 * K / a ≤ D := by
      rw [hD]
      push_cast
      linarith [Nat.le_ceil (2 * K / a)]
    rw [div_le_iff₀ ha] at h2
    rw [div_le_iff₀ hDr]
    linarith
  obtain ⟨M₀, hM₀⟩ :=
    eventually_atTop.mp (hmean.and (eventually_mul_log_nth_prime_succ_le hc hcb))
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨a / 4, by positivity, ?_⟩
  filter_upwards [hexc, hlog.eventually_ge_atTop (2 * log (2 * D)),
    eventually_ge_atTop (2 * D * (M₀ + 2))] with N hN hlN hND
  set M := N / D with hM
  have hMN : M ≤ N := Nat.div_le_self N D
  have hM₀M : M₀ + 2 ≤ M := by
    rw [hM, Nat.le_div_iff_mul_le hD0]
    nlinarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  -- real bounds on `M`
  have hMle : (M : ℝ) ≤ N / D := Nat.cast_div_le
  have hNlt : (N : ℝ) < D * ((M : ℝ) + 1) := by
    have : N < D * (M + 1) := Nat.lt_mul_div_succ N hD0
    exact_mod_cast this
  have hN2D : (2 * D : ℝ) ≤ N := by
    have : 2 * D ≤ N := by nlinarith
    exact_mod_cast this
  have hMge : (N : ℝ) / (2 * D) ≤ M := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogM : log N / 2 ≤ log M := by
    have h1 : log ((N : ℝ) / (2 * D)) ≤ log M := log_le_log (by positivity) hMge
    rw [log_div hNpos.ne' (by positivity)] at h1
    linarith
  have hlogN0 : 0 ≤ log (N : ℝ) := log_natCast_nonneg N
  -- excess on `[M, N)`
  obtain ⟨⟨-, hmeanM⟩, -⟩ := hM₀ M (by omega)
  have hgM : ∑ n ∈ range M, _root_.Erdos5.normalizedGap n ≤ K * M := by
    rw [normalizedGapMean, div_le_iff₀ hMpos] at hmeanM
    exact hmeanM
  have hb0 : 0 ≤ b := hc.trans hcb.le
  have hprefix : ∑ n ∈ range M, max (_root_.Erdos5.normalizedGap n - b) 0 ≤
      ∑ n ∈ range M, _root_.Erdos5.normalizedGap n := by
    apply sum_le_sum
    intro n _
    have hg : 0 ≤ _root_.Erdos5.normalizedGap n :=
      div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg n)
    exact max_le (by linarith) hg
  have hKM : K * M ≤ a / 2 * N := by
    calc K * (M : ℝ) ≤ K * (N / D) := mul_le_mul_of_nonneg_left hMle hK.le
      _ = K / D * N := by ring
      _ ≤ a / 2 * N := mul_le_mul_of_nonneg_right hKD hNpos.le
  have hS : a / 2 * N ≤ ∑ n ∈ Ico M N, max (_root_.Erdos5.normalizedGap n - b) 0 := by
    rw [sum_Ico_eq_sub _ hMN]
    linarith
  -- pointwise comparison on `[M, N)`
  have hpt : ∑ n ∈ Ico M N, log (M : ℝ) * max (_root_.Erdos5.normalizedGap n - b) 0 ≤
      ∑ n ∈ Ico M N, max ((primeGap n : ℝ) - c * log (Nat.nth Nat.Prime (n + 1) : ℝ)) 0 := by
    apply sum_le_sum
    intro n hn
    rw [mem_Ico] at hn
    exact mul_max_normalizedGap_sub_le (log_natCast_nonneg M)
      (log_le_log hMpos (by exact_mod_cast hn.1)) (hM₀ n (by omega)).2
  rw [← mul_sum] at hpt
  have hsub : (((Ico (Nat.nth Nat.Prime M) (Nat.nth Nat.Prime N)).filter
      (· ∈ primeFreeStarts c)).card : ℝ) ≤
      (((range (Nat.nth Nat.Prime N)).filter (· ∈ primeFreeStarts c)).card : ℝ) := by
    exact_mod_cast card_le_card (filter_subset_filter _ (by
      intro x hx
      rw [mem_Ico] at hx
      exact mem_range.mpr hx.2))
  calc a / 4 * (N * log N) = (log N / 2) * (a / 2 * N) := by ring
    _ ≤ log M * ∑ n ∈ Ico M N, max (_root_.Erdos5.normalizedGap n - b) 0 :=
        mul_le_mul hlogM hS (by positivity) (log_natCast_nonneg M)
    _ ≤ _ := hpt
    _ ≤ _ := sum_gap_excess_le_card_primeFreeStarts hc
    _ ≤ _ := hsub

/-- **Cutoffs.** A bound `κ N log N` on the members of `A` below `p_N` gives a linear lower
bound on the members of `A` below every large integer cutoff. -/
theorem exists_pos_eventually_mul_le_card_of_nth_prime {A : Set ℕ} {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ᶠ N : ℕ in atTop,
      κ * (N * log N) ≤ (((range (Nat.nth Nat.Prime N)).filter (· ∈ A)).card : ℝ)) :
    ∃ θ > (0 : ℝ), ∀ᶠ x : ℕ in atTop, θ * x ≤ (((range x).filter (· ∈ A)).card : ℝ) := by
  obtain ⟨C, hC⟩ := nth_prime_le
  set C' := max C 1 with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h.and ((tendsto_add_atTop_nat 1).eventually hC))
  refine ⟨κ / (4 * C'), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Nat.nth Nat.Prime (N₁ + 2))] with x hx
  have hlt := lt_primeCounting_of_nth_prime_le hx
  obtain ⟨N, hN⟩ : ∃ N, Nat.primeCounting x = N + 1 := ⟨Nat.primeCounting x - 1, by omega⟩
  obtain ⟨hpN, hxN⟩ := nth_prime_le_and_lt_of_primeCounting hN
  obtain ⟨hcard, hp⟩ := hN₁ N (by omega)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hlogN : 0 < log (N : ℝ) := log_pos (by linarith)
  have hmono : (((range (Nat.nth Nat.Prime N)).filter (· ∈ A)).card : ℝ) ≤
      (((range x).filter (· ∈ A)).card : ℝ) := by
    exact_mod_cast card_le_card (filter_subset_filter _ (range_subset_range.mpr hpN))
  have hlog1 : log ((N + 1 : ℕ) : ℝ) ≤ 2 * log N := by
    have h2 : log ((N + 1 : ℕ) : ℝ) ≤ log ((N : ℝ) ^ 2) :=
      log_le_log (by positivity) (by push_cast; nlinarith)
    rw [log_pow] at h2
    exact_mod_cast h2
  have hl1 : 0 ≤ log ((N + 1 : ℕ) : ℝ) := log_natCast_nonneg _
  have hx' : (x : ℝ) ≤ 4 * C' * (N * log N) := by
    have h1 : (x : ℝ) < Nat.nth Nat.Prime (N + 1) := by exact_mod_cast hxN
    have h2 : C * ((N + 1 : ℕ) : ℝ) * log ((N + 1 : ℕ) : ℝ) ≤
        C' * ((N + 1 : ℕ) : ℝ) * log ((N + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Nat.cast_nonneg _)) hl1
    have h3 : ((N + 1 : ℕ) : ℝ) * log ((N + 1 : ℕ) : ℝ) ≤ (2 * N) * (2 * log N) :=
      mul_le_mul (by push_cast; linarith) hlog1 hl1 (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 hC'pos.le
    nlinarith
  calc κ / (4 * C') * x ≤ κ / (4 * C') * (4 * C' * (N * log N)) :=
        mul_le_mul_of_nonneg_left hx' (by positivity)
    _ = κ * (N * log N) := by field_simp
    _ ≤ _ := hcard
    _ ≤ _ := hmono

/-- A linear lower bound on the literal counts gives positive lower density. -/
theorem lowerDensity_pos_of_eventually_mul_le_card {A : Set ℕ} {θ : ℝ} (hθ : 0 < θ)
    (h : ∀ᶠ x : ℕ in atTop, θ * x ≤ (((range x).filter (· ∈ A)).card : ℝ)) :
    0 < A.lowerDensity Set.univ := by
  refine hθ.trans_le ?_
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (A.partialDensity_le_one Set.univ)) ?_
  filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
  rw [partialDensity_univ_eq, le_div_iff₀ (by exact_mod_cast hx0)]
  exact hx

/-- **Transfer, literal counts.** For `0 ≤ c < b`, a linear mean excess of the normalized gaps
above `b` gives a linear lower bound on the number of starts `y < x` of prime-free intervals
`(y, y + c log y]`. -/
theorem exists_pos_eventually_mul_le_card_primeFreeStarts_of_sum_le {c b a : ℝ}
    (hc : 0 ≤ c) (hcb : c < b) (ha : 0 < a)
    (hexc : ∀ᶠ N : ℕ in atTop,
      a * N ≤ ∑ n ∈ range N, max (_root_.Erdos5.normalizedGap n - b) 0) :
    ∃ θ > (0 : ℝ), ∀ᶠ x : ℕ in atTop, θ * x ≤
      (((range x).filter
        (fun y => ∀ p : ℕ, p.Prime → y < p → (y : ℝ) + c * Real.log y < p)).card : ℝ) := by
  obtain ⟨κ, hκ, h⟩ := exists_pos_eventually_mul_le_card_nth_prime_of_sum_le hc hcb ha hexc
  exact exists_pos_eventually_mul_le_card_of_nth_prime hκ h

/-- **Transfer.** For `0 ≤ c < b`, a linear mean excess of the normalized gaps above `b`
gives positive lower density of the starts of prime-free intervals `(x, x + c log x]`. -/
theorem lowerDensity_primeFreeStarts_pos_of_sum_le {c b a : ℝ}
    (hc : 0 ≤ c) (hcb : c < b) (ha : 0 < a)
    (hexc : ∀ᶠ N : ℕ in atTop,
      a * N ≤ ∑ n ∈ range N, max (_root_.Erdos5.normalizedGap n - b) 0) :
    0 < (primeFreeStarts c).lowerDensity Set.univ := by
  obtain ⟨θ, hθ, h⟩ := exists_pos_eventually_mul_le_card_primeFreeStarts_of_sum_le hc hcb ha hexc
  exact lowerDensity_pos_of_eventually_mul_le_card hθ h

/-- **Unconditional, literal counts.** For some `c > 1`, a positive proportion of the integers
`y < x` start a prime-free interval `(y, y + c log y]`, at every large cutoff `x`. -/
theorem exists_one_lt_pos_eventually_mul_le_card_primeFreeStarts :
    ∃ c > (1 : ℝ), ∃ θ > (0 : ℝ), ∀ᶠ x : ℕ in atTop, θ * x ≤
      (((range x).filter
        (fun y => ∀ p : ℕ, p.Prime → y < p → (y : ℝ) + c * Real.log y < p)).card : ℝ) := by
  obtain ⟨σ, hσ, a, ha, hexc⟩ := exists_pos_eventually_mul_le_sum_gapExcess
  exact ⟨1 + σ / 2, by linarith,
    exists_pos_eventually_mul_le_card_primeFreeStarts_of_sum_le (by linarith) (by linarith) ha
      hexc⟩

/-- **Unconditional.** For some `c > 1`, the integers `x` whose interval `(x, x + c log x]`
contains no prime have positive lower density. -/
theorem exists_one_lt_lowerDensity_primeFreeStarts_pos :
    ∃ c > (1 : ℝ), 0 < (primeFreeStarts c).lowerDensity Set.univ := by
  obtain ⟨c, hc, θ, hθ, h⟩ := exists_one_lt_pos_eventually_mul_le_card_primeFreeStarts
  exact ⟨c, hc, lowerDensity_pos_of_eventually_mul_le_card hθ h⟩

/-- **The case `c = 1`, literal counts.** -/
theorem exists_pos_eventually_mul_le_card_primeFreeStarts_one :
    ∃ θ > (0 : ℝ), ∀ᶠ x : ℕ in atTop, θ * x ≤
      (((range x).filter
        (fun y => ∀ p : ℕ, p.Prime → y < p → (y : ℝ) + 1 * Real.log y < p)).card : ℝ) := by
  obtain ⟨σ, hσ, a, ha, hexc⟩ := exists_pos_eventually_mul_le_sum_gapExcess
  exact exists_pos_eventually_mul_le_card_primeFreeStarts_of_sum_le zero_le_one (by linarith) ha
    hexc

/-- **The case `c = 1`.** The integers `x` whose interval `(x, x + log x]` contains no prime
have positive lower density. -/
theorem lowerDensity_primeFreeStarts_one_pos :
    0 < (primeFreeStarts 1).lowerDensity Set.univ := by
  obtain ⟨θ, hθ, h⟩ := exists_pos_eventually_mul_le_card_primeFreeStarts_one
  exact lowerDensity_pos_of_eventually_mul_le_card hθ h

end ErdosSwarm.Erdos5
