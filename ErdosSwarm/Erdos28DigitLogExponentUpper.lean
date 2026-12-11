import ErdosSwarm.Erdos28DigitLogExponent

/-!
# The upper tail of the typical representation exponent for radix digit families

Let `q ≥ 2` and `D ⊆ range q`, and suppose every `r < q` is an ordinary sum of two digits of
`D`. Write `R(n)` for the ordered representation count of `n` in the digit family and
`τ = digitLogExponent q D`, the supremum of the block log means `L(k) / (k log q)`.
Carries between digits are allowed.

For every `β > τ`, the targets with `n^β ≤ R(n)` have natural density zero. Together with the
lower tail below `τ` from `Erdos28DigitLogExponent`, `log R(n) / log n` tends to `τ` in density.

The proof is a first-moment argument at the radix powers `N = q^k`, with `Λ = k log q`.
* `L(k) ≤ τ Λ` by the definition of `τ` as a supremum. No convergence of `L(k) / Λ` is needed.
* For `0 < a < τ`, few `n < N` have `R(n) ≤ N^a`. Discarding `n < N^t` with `t < 1` turns
  this into `R(n) ≤ n^(a/t)`, which is the lower tail when `a / t < τ`.
* Since `log R(n) ≥ 0`, the mean bound then forces the count of `n < N` with `R(n) ≥ N^b` to
  be `o(N)` for every `b > τ`. The case `τ = 0` is handled by the mean bound alone.
* Discarding `n < N^t` once more turns `n^β ≤ R(n)` into `N^(tβ) ≤ R(n)`. Monotonicity of
  the counts extends density zero from the powers of `q` to all cutoffs.

The analytic part, `hasDensity_zero_rpow_le_of_sum_log_le`, holds for any `R ≥ 1`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset Filter Topology

/-- Natural density zero follows from vanishing proportions at the radix powers. -/
theorem hasDensity_zero_of_tendsto_radix {S : Set ℕ} {q : ℕ} (hq : 1 < q)
    (h : Tendsto (fun k : ℕ => ((S ∩ Set.Iio (q ^ k)).ncard : ℝ) / (q : ℝ) ^ k) atTop (𝓝 0)) :
    S.HasDensity 0 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlog : Tendsto (Nat.log q) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k => ⟨q ^ k, fun _ h => Nat.le_log_of_pow_le hq h⟩
  have hlim : Tendsto (fun N : ℕ => (q : ℝ) *
      (((S ∩ Set.Iio (q ^ (Nat.log q N + 1))).ncard : ℝ) / (q : ℝ) ^ (Nat.log q N + 1)))
      atTop (𝓝 0) := by
    simpa using ((h.comp (tendsto_add_atTop_nat 1)).comp hlog).const_mul (q : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  filter_upwards [eventually_gt_atTop 0] with N hN
  set k := Nat.log q N
  have hlo : q ^ k ≤ N := Nat.pow_log_le_self q hN.ne'
  have hhi : N < q ^ (k + 1) := Nat.lt_pow_succ_log_self hq N
  have hsub' : (S ∩ Set.univ) ∩ Set.Iio N ⊆ S ∩ Set.Iio (q ^ (k + 1)) :=
    fun n hn => ⟨hn.1.1, lt_trans hn.2 hhi⟩
  have hsub : (((S ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ) ≤ (S ∩ Set.Iio (q ^ (k + 1))).ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub' ((Set.finite_Iio _).inter_of_right _)
  have hN' : (q : ℝ) ^ k ≤ ((Set.univ ∩ Set.Iio N).ncard : ℝ) := by
    simp only [Set.univ_inter, Nat.ncard_Iio]
    exact_mod_cast hlo
  calc S.partialDensity Set.univ N ≤ ((S ∩ Set.Iio (q ^ (k + 1))).ncard : ℝ) / (q : ℝ) ^ k :=
        div_le_div₀ (Nat.cast_nonneg _) hsub (pow_pos hq0 _) hN'
    _ = _ := by rw [pow_succ (q : ℝ) k]; field_simp

/-- At most `x + 1` naturals lie below a nonnegative real `x`. -/
theorem card_filter_lt_le_add_one (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (((range N).filter fun n : ℕ => (n : ℝ) < x).card : ℝ) ≤ x + 1 := by
  have hsub : (range N).filter (fun n : ℕ => (n : ℝ) < x) ⊆ range ⌈x⌉₊ :=
    fun n hn => mem_range.mpr (Nat.lt_ceil.mpr (mem_filter.mp hn).2)
  calc (((range N).filter fun n : ℕ => (n : ℝ) < x).card : ℝ) ≤ ((range ⌈x⌉₊).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ = ⌈x⌉₊ := by rw [card_range]
    _ ≤ x + 1 := (Nat.ceil_lt_add_one hx).le

/-- Targets below `N` with a property `p` lie below `x` or have the property `r`. -/
theorem card_filter_le_add_card_filter {N : ℕ} {x : ℝ} (hx : 0 ≤ x) {p r : ℕ → Prop}
    [DecidablePred p] [DecidablePred r] (h : ∀ n < N, p n → x ≤ n → r n) :
    (((range N).filter p).card : ℝ) ≤ x + 1 + ((range N).filter r).card := by
  have hsub : (range N).filter p ⊆
      (range N).filter (fun n : ℕ => (n : ℝ) < x) ∪ (range N).filter r := by
    intro n hn
    obtain ⟨hnN, hp⟩ := mem_filter.mp hn
    by_cases hlt : (n : ℝ) < x
    · exact mem_union_left _ (mem_filter.mpr ⟨hnN, hlt⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hnN, h n (mem_range.mp hnN) hp (not_lt.mp hlt)⟩)
  calc (((range N).filter p).card : ℝ) ≤
        (((range N).filter fun n : ℕ => (n : ℝ) < x).card : ℝ) + ((range N).filter r).card := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ _ := by linarith [card_filter_lt_le_add_one N hx]

/-- The initial segment below `(q^k)^t` is negligible for `t < 1`. -/
theorem tendsto_rpow_add_one_div_pow {q : ℕ} (hq : 1 < q) {t : ℝ} (ht : t < 1) :
    Tendsto (fun k : ℕ => (((q : ℝ) ^ k) ^ t + 1) / (q : ℝ) ^ k) atTop (𝓝 0) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hpow : Tendsto (fun k : ℕ => (q : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hqR
  have h := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - t)).comp hpow).add
    (tendsto_inv_atTop_zero.comp hpow)
  rw [add_zero] at h
  refine h.congr' (.of_forall fun k => ?_)
  have hx : 0 < (q : ℝ) ^ k := by positivity
  simp only [Function.comp, add_div, neg_sub, Real.rpow_sub hx, Real.rpow_one, one_div]

/-- Partial densities of a predicate as a filtered count. -/
theorem partialDensity_setOf_eq (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    ({n | p n} : Set ℕ).partialDensity Set.univ N = (((range N).filter p).card : ℝ) / N := by
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  congr 2
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp [and_comm]

/-- Averaging at one level: a mean bound `τ` limits the targets at least `b > a`
in terms of those at most `a`. -/
theorem card_filter_ge_mul_le {N : ℕ} {ℓ : ℕ → ℝ} {τ a b Λ : ℝ} (hℓ : ∀ n, 0 ≤ ℓ n)
    (hΛ : 0 < Λ) (hab : a < b) (hmean : ∑ n ∈ range N, ℓ n ≤ τ * Λ * N) :
    (((range N).filter fun n => b * Λ ≤ ℓ n).card : ℝ) * (b - a) ≤
      (τ - a) * N + a * ((range N).filter fun n => ℓ n ≤ a * Λ).card := by
  have hlt : a * Λ < b * Λ := mul_lt_mul_of_pos_right hab hΛ
  have hpt : ∑ n ∈ range N, (a * Λ - (if ℓ n ≤ a * Λ then a * Λ else 0) +
      (if b * Λ ≤ ℓ n then (b - a) * Λ else 0)) ≤ ∑ n ∈ range N, ℓ n := by
    refine sum_le_sum fun n _ => ?_
    have := hℓ n
    split_ifs with h1 h2 h2
    · linarith
    · linarith
    · linarith
    · linarith
  rw [sum_add_distrib, sum_sub_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at hpt
  refine le_of_mul_le_mul_right ?_ hΛ
  linarith

section Abstract

variable {q : ℕ} {R : ℕ → ℕ} {τ : ℝ}

/-- A mean bound at the first level forces `τ ≥ 0` when `R ≥ 1`. -/
theorem nonneg_of_sum_log_le (hq : 1 < q) (hR : ∀ n, 1 ≤ R n)
    (hmean : ∀ k : ℕ, 1 ≤ k →
      ∑ n ∈ range (q ^ k), Real.log (R n : ℝ) ≤ τ * (k * Real.log q) * (q : ℝ) ^ k) :
    0 ≤ τ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 := hmean 1 le_rfl
  have h0 : 0 ≤ ∑ n ∈ range (q ^ 1), Real.log (R n : ℝ) :=
    sum_nonneg fun n _ => Real.log_nonneg (by exact_mod_cast hR n)
  by_contra! hneg
  have : τ * ((1 : ℕ) * Real.log q) * (q : ℝ) ^ 1 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (by simpa using hlogq)) (by positivity)
  linarith

/-- Low deviations at the radix powers: `R(n) ≤ N^a` with `0 < a < τ` and `N = q^k`
is rare, by discarding `n < N^t` and applying the lower tail at the exponent `a / t`. -/
theorem tendsto_card_filter_log_le_div_pow (hq : 1 < q) (hR : ∀ n, 1 ≤ R n)
    (hlow : ∀ α : ℝ, 0 ≤ α → α < τ → {n : ℕ | (R n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0)
    {a : ℝ} (ha : 0 < a) (haτ : a < τ) :
    Tendsto (fun k : ℕ => (((range (q ^ k)).filter fun n =>
      Real.log (R n : ℝ) ≤ a * (k * Real.log q)).card : ℝ) / (q : ℝ) ^ k) atTop (𝓝 0) := by
  set α := (a + τ) / 2 with hα
  have hα0 : 0 < α := by linarith
  have haα : a < α := by linarith
  set t := a / α with ht
  have ht1 : t < 1 := (div_lt_one hα0).mpr haα
  have htα : t * α = a := div_mul_cancel₀ a hα0.ne'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hden := (hlow α hα0.le (by linarith)).comp (tendsto_pow_atTop_atTop_of_one_lt hq)
  have hsum := (tendsto_rpow_add_one_div_pow hq ht1).add hden
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun k => by positivity) fun k => ?_
  have hN : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hq0 k
  have hx : 0 ≤ ((q : ℝ) ^ k) ^ t := Real.rpow_nonneg hN.le t
  have hcard := card_filter_le_add_card_filter (N := q ^ k) hx
    (p := fun n => Real.log (R n : ℝ) ≤ a * (k * Real.log q))
    (r := fun n => (R n : ℝ) ≤ (n : ℝ) ^ α) fun n _ hp hn => by
      have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hN t) hn
      have hR0 : 0 < (R n : ℝ) := by exact_mod_cast hR n
      rw [← Real.log_le_log_iff hR0 (Real.rpow_pos_of_pos hn0 α), Real.log_rpow hn0]
      calc Real.log (R n : ℝ) ≤ a * (k * Real.log q) := hp
        _ = α * Real.log (((q : ℝ) ^ k) ^ t) := by
          rw [Real.log_rpow hN, Real.log_pow, ← htα]; ring
        _ ≤ α * Real.log n := mul_le_mul_of_nonneg_left
          (Real.log_le_log (Real.rpow_pos_of_pos hN t) hn) hα0.le
  simp only [Function.comp, partialDensity_setOf_eq, Nat.cast_pow]
  rw [← add_div]
  exact div_le_div_of_nonneg_right hcard hN.le

/-- High deviations at the radix powers: `N^b ≤ R(n)` with `b > τ` and `N = q^k` is rare.
The mean of `log R(n)` is at most `τ log N`, and values far below it are rare. -/
theorem tendsto_card_filter_log_ge_div_pow (hq : 1 < q) (hR : ∀ n, 1 ≤ R n)
    (hmean : ∀ k : ℕ, 1 ≤ k →
      ∑ n ∈ range (q ^ k), Real.log (R n : ℝ) ≤ τ * (k * Real.log q) * (q : ℝ) ^ k)
    (hlow : ∀ α : ℝ, 0 ≤ α → α < τ → {n : ℕ | (R n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0)
    {b : ℝ} (hb : τ < b) :
    Tendsto (fun k : ℕ => (((range (q ^ k)).filter fun n =>
      b * (k * Real.log q) ≤ Real.log (R n : ℝ)).card : ℝ) / (q : ℝ) ^ k) atTop (𝓝 0) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hℓ : ∀ n, 0 ≤ Real.log (R n : ℝ) := fun n => Real.log_nonneg (by exact_mod_cast hR n)
  have hΛ : ∀ k : ℕ, 1 ≤ k → 0 < (k : ℝ) * Real.log q := fun k hk =>
    mul_pos (by exact_mod_cast hk) hlogq
  have hτ0 := nonneg_of_sum_log_le hq hR hmean
  have hbτ : 0 < b - τ := by linarith
  refine tendsto_order.2 ⟨fun c hc => .of_forall fun k => lt_of_lt_of_le hc (by positivity),
    fun ε hε => ?_⟩
  rcases hτ0.eq_or_lt with hτ | hτ
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have h := card_filter_ge_mul_le (N := q ^ k) hℓ (hΛ k hk) (by linarith : (0 : ℝ) < b)
      (by rw [Nat.cast_pow]; exact hmean k hk)
    rw [← hτ, Nat.cast_pow] at h
    have hHi : (((range (q ^ k)).filter fun n =>
        b * (k * Real.log q) ≤ Real.log (R n : ℝ)).card : ℝ) ≤ 0 := by
      nlinarith
    exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hHi (by positivity)) hε
  · set δ := min (τ / 2) (ε * (b - τ) / 4) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
    have hδτ : δ ≤ τ / 2 := min_le_left _ _
    have hδε : δ ≤ ε * (b - τ) / 4 := min_le_right _ _
    set a := τ - δ with ha
    have ha0 : 0 < a := by linarith
    have haτ : a < τ := by linarith
    have hlo := tendsto_card_filter_log_le_div_pow hq hR hlow ha0 haτ
    have hc : 0 < ε * (b - τ) / (4 * a) := by positivity
    filter_upwards [eventually_ge_atTop 1, (tendsto_order.1 hlo).2 _ hc] with k hk hk'
    have h := card_filter_ge_mul_le (N := q ^ k) hℓ (hΛ k hk) (by linarith : a < b)
      (by rw [Nat.cast_pow]; exact hmean k hk)
    rw [Nat.cast_pow] at h
    have hN : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hq0 k
    set Hi := (((range (q ^ k)).filter fun n =>
      b * (k * Real.log q) ≤ Real.log (R n : ℝ)).card : ℝ)
    set Lo := (((range (q ^ k)).filter fun n =>
      Real.log (R n : ℝ) ≤ a * (k * Real.log q)).card : ℝ)
    rw [div_lt_iff₀ hN] at hk' ⊢
    have hHi0 : 0 ≤ Hi := Nat.cast_nonneg _
    have h1 : a * Lo ≤ ε * (b - τ) / 4 * (q : ℝ) ^ k := calc
      a * Lo ≤ a * (ε * (b - τ) / (4 * a) * (q : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hk'.le ha0.le
      _ = ε * (b - τ) / 4 * (q : ℝ) ^ k := by field_simp
    have h2 : Hi * (b - τ) ≤ Hi * (b - a) := mul_le_mul_of_nonneg_left (by linarith) hHi0
    have h3 : δ * (q : ℝ) ^ k ≤ ε * (b - τ) / 4 * (q : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hδε hN.le
    have h4 : Hi * (b - τ) ≤ (ε * (q : ℝ) ^ k / 2) * (b - τ) := by
      have hτa : τ - a = δ := by rw [ha]; ring
      rw [hτa] at h
      linarith
    have h5 : Hi ≤ ε * (q : ℝ) ^ k / 2 := le_of_mul_le_mul_right h4 hbτ
    linarith [mul_pos hε hN]

/-- **Upper tail from a log-mean bound.** Let `R ≥ 1`. Suppose the mean of `log R(n)` over
`n < q^k` is at most `τ k log q` for every `k ≥ 1`, and `R(n) ≤ n^α` has density zero for
every `0 ≤ α < τ`. Then `n^β ≤ R(n)` has density zero for every `β > τ`. -/
theorem hasDensity_zero_rpow_le_of_sum_log_le (hq : 1 < q) (hR : ∀ n, 1 ≤ R n)
    (hmean : ∀ k : ℕ, 1 ≤ k →
      ∑ n ∈ range (q ^ k), Real.log (R n : ℝ) ≤ τ * (k * Real.log q) * (q : ℝ) ^ k)
    (hlow : ∀ α : ℝ, 0 ≤ α → α < τ → {n : ℕ | (R n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0)
    {β : ℝ} (hβ : τ < β) :
    {n : ℕ | (n : ℝ) ^ β ≤ (R n : ℝ)}.HasDensity 0 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hτ0 := nonneg_of_sum_log_le hq hR hmean
  have hβ0 : 0 < β := by linarith
  set b := (τ + β) / 2 with hb
  have hτb : τ < b := by linarith
  have hbβ : b < β := by linarith
  set t := b / β with ht
  have ht1 : t < 1 := (div_lt_one hβ0).mpr hbβ
  have htβ : t * β = b := div_mul_cancel₀ b hβ0.ne'
  apply hasDensity_zero_of_tendsto_radix hq
  have hsum := (tendsto_rpow_add_one_div_pow hq ht1).add
    (tendsto_card_filter_log_ge_div_pow hq hR hmean hlow hτb)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun k => by positivity) fun k => ?_
  have hN : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hq0 k
  have hx : 0 ≤ ((q : ℝ) ^ k) ^ t := Real.rpow_nonneg hN.le t
  have hcard := card_filter_le_add_card_filter (N := q ^ k) hx
    (p := fun n => (n : ℝ) ^ β ≤ (R n : ℝ))
    (r := fun n => b * (k * Real.log q) ≤ Real.log (R n : ℝ)) fun n _ hp hn => by
      have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hN t) hn
      calc b * (k * Real.log q) = β * Real.log (((q : ℝ) ^ k) ^ t) := by
            rw [Real.log_rpow hN, Real.log_pow, ← htβ]; ring
        _ ≤ β * Real.log n := mul_le_mul_of_nonneg_left
          (Real.log_le_log (Real.rpow_pos_of_pos hN t) hn) hβ0.le
        _ = Real.log ((n : ℝ) ^ β) := (Real.log_rpow hn0 β).symm
        _ ≤ Real.log (R n : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hn0 β) hp
  have hset : {n : ℕ | (n : ℝ) ^ β ≤ (R n : ℝ)} ∩ Set.Iio (q ^ k) =
      ↑((range (q ^ k)).filter fun n : ℕ => (n : ℝ) ^ β ≤ (R n : ℝ)) := by
    ext n
    simp [and_comm]
  dsimp only
  rw [hset, Set.ncard_coe_finset, ← add_div]
  exact div_le_div_of_nonneg_right hcard hN.le

end Abstract

/-- **Upper tail of the typical exponent.** For a covering digit alphabet `D ⊆ range q` with
`q ≥ 2`, carries allowed, the targets with at least `n^β` ordered representations in the digit
family have natural density zero for every `β > digitLogExponent q D`. -/
theorem hasDensity_zero_rpow_le_sumRep_digitFamily_of_digitLogExponent_lt
    {q : ℕ} {D : Finset ℕ} {β : ℝ} (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (hβ : digitLogExponent q D < β) :
    {n : ℕ | (n : ℝ) ^ β ≤ (sumRep (digitFamily q D) n : ℝ)}.HasDensity 0 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine hasDensity_zero_rpow_le_of_sum_log_le hq (R := sumRep (digitFamily q D))
    (fun n => Nat.one_le_two_pow.trans (two_pow_onesCount_le_sumRep hq hD hcover n))
    (fun k _ => ?_)
    (fun α hα hατ => hasDensity_zero_sumRep_digitFamily_le_rpow_of_lt_digitLogExponent
      hq hD hcover hα hατ) hβ
  have h := digitBlockLogMean_le_digitLogExponent_mul D hq k
  rw [digitBlockLogMean, div_le_iff₀ (pow_pos hq0 k)] at h
  linarith

end ErdosSwarm.Erdos28Windows
