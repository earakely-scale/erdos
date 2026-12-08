import ErdosSwarm.Erdos5SieveRicci
import ErdosSwarm.Erdos5PrimePairWeight

/-!
# Erdős #5: the sieve hypothesis from a fixed-shift prime-pair upper bound

`ErdosSwarm.Erdos5SieveRicci` derives the Erdős–Ricci theorem (the limit points of
`(p_{n+1} - p_n) / log n` have positive Lebesgue measure) from `SieveBound K`. This file reduces
`∃ K, SieveBound K` to an arithmetic upper bound for prime pairs with a fixed shift.

Write `primePairCount X h` for the number of `p ≤ X` with `p` and `p + h` both prime. The hypothesis
(`PrimePairBound W C`) is the Brun/Selberg-type bound
`primePairCount X h ≤ C · W h · X / (log X)²` for all large `X` and `0 < h ≤ (log X)²`, with a weight
`W` whose sums over windows of shifts satisfy `∑_{H < h ≤ H + L} W h ≤ A L + B (1 + log (H + L))`.
**The prime-pair bound is assumed here, not proved.**

The finite input is `card_normalizedGap_mem_Ioo_le`: among the indices `n ≤ N`, those with
normalized gap in `(a, b)` and `n ≥ M ≥ 2` have prime gap in a window of integer shifts
`(⌊max a 0 · log M⌋, ⌊b · log N⌋]`. Each such index gives a prime pair `(p_n, p_n + h)` with
`p_n ≤ p_N`. Discarding `n < δ N` and using Chebyshev's `p_N ≤ C₀ N log N` then gives
`SieveBound (C · C₀ · A)`.
-/

open Filter MeasureTheory Real Set Finset
open scoped Topology NNReal

namespace ErdosSwarm.Erdos5

/-- The number of `p ≤ X` such that `p` and `p + h` are both prime. -/
def primePairCount (X h : ℕ) : ℕ :=
  ((Finset.range (X + 1)).filter fun p => p.Prime ∧ (p + h).Prime).card

/-- Indices `n ≤ N` whose prime gap is `h` inject into prime pairs `(p, p + h)` with `p ≤ p_N`. -/
theorem card_primeGap_eq_le_primePairCount (N h : ℕ) :
    ((Finset.range (N + 1)).filter fun n => primeGap n = h).card ≤
      primePairCount (Nat.nth Nat.Prime N) h := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine Finset.card_le_card_of_injOn (fun n => Nat.nth Nat.Prime n) ?_ (hmono.injective.injOn)
  intro n hn
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
  obtain ⟨hnN, hgap⟩ := hn
  refine ⟨Nat.lt_succ_of_le (hmono.monotone (Nat.lt_succ_iff.mp hnN)),
    Nat.prime_nth_prime n, ?_⟩
  have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) := hmono (Nat.lt_succ_self n)
  have : Nat.nth Nat.Prime n + h = Nat.nth Nat.Prime (n + 1) := by
    rw [← hgap]; unfold primeGap; omega
  rw [this]
  exact Nat.prime_nth_prime (n + 1)

/-- **Finite prefix bound.** For `2 ≤ M`, the indices `n ≤ N` with normalized gap in `(a, b)` number
at most `M` plus the prime pairs below `p_N` whose shift lies in the window
`(⌊max a 0 · log M⌋, ⌊b · log N⌋]`. Intervals with `a < 0` are allowed. -/
theorem card_normalizedGap_mem_Ioo_le (a b : ℝ) (N M : ℕ) (hM : 2 ≤ M) :
    ((Finset.range (N + 1)).filter fun n => _root_.Erdos5.normalizedGap n ∈ Ioo a b).card ≤
      M + ∑ h ∈ Finset.Ioc ⌊max a 0 * Real.log M⌋₊ ⌊b * Real.log N⌋₊,
        primePairCount (Nat.nth Nat.Prime N) h := by
  set S := (Finset.range (N + 1)).filter fun n => _root_.Erdos5.normalizedGap n ∈ Ioo a b
  set I := Finset.Ioc ⌊max a 0 * Real.log M⌋₊ ⌊b * Real.log N⌋₊
  have hsplit : S ⊆ Finset.range M ∪
      I.biUnion (fun h => (Finset.range (N + 1)).filter fun n => primeGap n = h) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, hab⟩ := hn
    rcases lt_or_ge n M with hnM | hnM
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hnM)
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨primeGap n, ?_, ?_⟩)
    · have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      have hlogn : 0 < Real.log n := Real.log_pos hn1
      have hg : (0 : ℝ) < primeGap n := by exact_mod_cast primeGap_pos n
      obtain ⟨ha, hb⟩ := hab
      unfold _root_.Erdos5.normalizedGap at ha hb
      rw [lt_div_iff₀ hlogn] at ha
      rw [div_lt_iff₀ hlogn] at hb
      have hb0 : 0 < b := by
        by_contra! h
        nlinarith
      have hlogMn : Real.log M ≤ Real.log n :=
        Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) (by exact_mod_cast hnM)
      have hlognN : Real.log n ≤ Real.log N :=
        Real.log_le_log (by linarith) (by exact_mod_cast (show n ≤ N by omega))
      have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
      rw [Finset.mem_Ioc]
      constructor
      · rw [Nat.floor_lt (by positivity)]
        rcases le_total a 0 with ha0 | ha0
        · rw [max_eq_right ha0, zero_mul]; exact hg
        · rw [max_eq_left ha0]
          calc a * Real.log M ≤ a * Real.log n := mul_le_mul_of_nonneg_left hlogMn ha0
            _ < _ := by linarith
      · apply Nat.le_floor
        calc (primeGap n : ℝ) ≤ b * Real.log n := hb.le
          _ ≤ b * Real.log N := mul_le_mul_of_nonneg_left hlognN hb0.le
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hnN, rfl⟩
  calc S.card ≤ (Finset.range M ∪
        I.biUnion (fun h => (Finset.range (N + 1)).filter fun n => primeGap n = h)).card :=
        Finset.card_le_card hsplit
    _ ≤ (Finset.range M).card +
        (I.biUnion (fun h => (Finset.range (N + 1)).filter fun n => primeGap n = h)).card :=
        Finset.card_union_le _ _
    _ ≤ M + ∑ h ∈ I, ((Finset.range (N + 1)).filter fun n => primeGap n = h).card := by
        rw [Finset.card_range]
        exact Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ M + ∑ h ∈ I, primePairCount (Nat.nth Nat.Prime N) h := by
        gcongr with h
        exact card_primeGap_eq_le_primePairCount N h

/-- `log x ≤ 2 √x` for `x ≥ 0`. -/
theorem log_le_two_mul_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * √x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h1
  linarith

/-- **The fixed-shift prime-pair upper bound (a hypothesis, not proved here).** For all large `X`
and every shift `0 < h ≤ (log X)²`, at most `C · W h · X / (log X)²` primes `p ≤ X` have `p + h`
prime. Brun's or Selberg's sieve gives this with the singular-series weight `W`. -/
def PrimePairBound (W : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h → (h : ℝ) ≤ Real.log X ^ 2 →
    (primePairCount X h : ℝ) ≤ C * W h * X / Real.log X ^ 2

/-- Sums of the weight over windows of shifts are at most `A · L + B · (1 + log (H + L))`. -/
def WindowSumBound (W : ℕ → ℝ) (A B : ℝ) : Prop :=
  ∀ H L : ℕ, ∑ h ∈ Finset.Ioc H (H + L), W h ≤ A * L + B * (1 + Real.log ((H + L : ℕ) : ℝ))

private lemma key_identity (C C₁ A B D bp e N s : ℝ) (hs : 0 < s) :
    C * (C₁ * N / s ^ 2) * (A * (e * s ^ 2 + D) + B * (1 + 2 * (√bp * s))) =
      C * C₁ * A * e * N + N * (C * C₁ * (A * D + B) * (s ^ 2)⁻¹ + 2 * C * C₁ * B * √bp * s⁻¹) := by
  field_simp
  ring

private lemma final_arith {card M S N δ η K E : ℝ} (hcard : card ≤ M + S)
    (hS : S ≤ K * N + N * E) (hM : M ≤ δ * N + 1) (hδη : δ ≤ η / 3) (hN : 0 ≤ N)
    (hN3 : 3 ≤ N * η) (hK : 0 ≤ K) (hE0 : 0 ≤ E) (hE : E < η / 3) :
    card ≤ (K + η) * (N + 1) := by
  nlinarith

/-- **Reduction.** A fixed-shift prime-pair upper bound with a weight whose window sums are
`O(L + log (H + L))` gives the sieve hypothesis `SieveBound (C · C₀ · A)` of
`ErdosSwarm.Erdos5SieveRicci`, where `C₀` is the constant in Chebyshev's `p_N ≤ C₀ N log N`. -/
theorem exists_sieveBound_of_primePairBound {W : ℕ → ℝ} {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hW : WindowSumBound W A B) (hP : PrimePairBound W C) :
    ∃ K : ℝ≥0, SieveBound K := by
  obtain ⟨C₀, hC₀⟩ := nth_prime_le
  have hC₁ : (0 : ℝ) ≤ max C₀ 1 := le_trans zero_le_one (le_max_right _ _)
  refine ⟨(C * max C₀ 1 * A).toNNReal, ?_⟩
  intro a b hab η hη
  rw [Real.coe_toNNReal _ (by positivity)]
  have hδ : 0 < min (η / 3) (1 / 2) := lt_min (by positivity) (by norm_num)
  have hap : 0 ≤ max a 0 := le_max_right _ _
  have hbp : 0 ≤ max b 0 := le_max_right _ _
  have hD : 1 ≤ max a 0 * |Real.log (min (η / 3) (1 / 2))| + 1 := by
    have := mul_nonneg hap (abs_nonneg (Real.log (min (η / 3) (1 / 2)))); linarith
  have hE : Tendsto (fun t : ℝ => C * max C₀ 1 * (A * (max a 0 *
      |Real.log (min (η / 3) (1 / 2))| + 1) + B) * t⁻¹ +
      2 * C * max C₀ 1 * B * √(max b 0) * (√t)⁻¹) atTop (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul
      (C * max C₀ 1 * (A * (max a 0 * |Real.log (min (η / 3) (1 / 2))| + 1) + B))
    have h2 := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp Real.tendsto_sqrt_atTop).const_mul
      (2 * C * max C₀ 1 * B * √(max b 0))
    simpa using h1.add h2
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hprime : Tendsto (fun N : ℕ => Nat.nth Nat.Prime N) atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  filter_upwards [hC₀, hprime.eventually hP,
    hlog.eventually ((tendsto_order.1 hE).2 (η / 3) (by positivity)),
    hlog.eventually_ge_atTop (max b 1),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (2 / min (η / 3) (1 / 2)) (3 / η))]
    with N hpN hPN hEN hlogN hN
  set δ := min (η / 3) (1 / 2) with hδdef
  set ap := max a 0 with hapdef
  set bp := max b 0 with hbpdef
  set D := ap * |Real.log δ| + 1 with hDdef
  set C₁ := max C₀ 1 with hC₁def
  set X := Nat.nth Nat.Prime N with hX
  set t := Real.log N with ht
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) hlogN
  have ht0 : 0 < t := by linarith
  have hbt : b ≤ t := le_trans (le_max_left _ _) hlogN
  have hbpt : bp ≤ t := max_le hbt ht0.le
  have hN2δ : 2 / δ ≤ N := le_trans (le_max_left _ _) hN
  have hN3η : 3 / η ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN2δ
  have hδN : 2 ≤ δ * N := by rwa [div_le_iff₀ hδ, mul_comm] at hN2δ
  have hδη : δ ≤ η / 3 := min_le_left _ _
  have hδh : δ ≤ 1 / 2 := min_le_right _ _
  set M := ⌈δ * N⌉₊ with hMdef
  have hMge : δ * N ≤ M := Nat.le_ceil _
  have hM2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ M := le_trans hδN hMge
    exact_mod_cast this
  have hMle : (M : ℝ) ≤ δ * N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hMN : (M : ℝ) ≤ N := by nlinarith
  have hMpos : (0 : ℝ) < M := by positivity
  have hlogM : Real.log δ + t ≤ Real.log M := by
    rw [ht, ← Real.log_mul hδ.ne' hNpos.ne']
    exact Real.log_le_log (by positivity) hMge
  have hlogMN : Real.log M ≤ t := Real.log_le_log hMpos hMN
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  have hNX : N ≤ X := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le N
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (Nat.prime_nth_prime N).pos
  have hlogX : t ≤ Real.log X := Real.log_le_log hNpos (by exact_mod_cast hNX)
  have hXle : (X : ℝ) ≤ C₁ * N * t :=
    le_trans hpN (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hNpos.le) ht0.le)
  -- the window of shifts
  set H := ⌊ap * Real.log M⌋₊ with hHdef
  set H' := ⌊b * t⌋₊ with hH'def
  set L := H' - H with hLdef
  have hcard := card_normalizedGap_mem_Ioo_le a b N M hM2
  have hIoc : Finset.Ioc H H' = Finset.Ioc H (H + L) := by
    ext h; simp only [Finset.mem_Ioc]; omega
  rw [hIoc] at hcard
  have hH'le : (H' : ℝ) ≤ bp * t :=
    le_trans (Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right (le_max_left _ _)
      ht0.le))) (Nat.floor_le (by positivity))
  have hHle : (H : ℝ) ≤ bp * t :=
    le_trans (Nat.floor_le (by positivity))
      (mul_le_mul (max_le_max hab.le le_rfl) hlogMN hlogM0 hbp)
  have hHgt : ap * Real.log M < H + 1 := Nat.lt_floor_add_one _
  have hHLle : ((H + L : ℕ) : ℝ) ≤ bp * t := by
    have : H + L = max H H' := by omega
    rw [this, Nat.cast_max]
    exact max_le hHle hH'le
  have hlogHL : Real.log ((H + L : ℕ) : ℝ) ≤ 2 * (√bp * √t) := by
    rw [← Real.sqrt_mul hbp]
    exact le_trans (log_le_two_mul_sqrt (Nat.cast_nonneg _))
      (by gcongr)
  have hgap : max b 0 - max a 0 ≤ b - a := by
    rcases le_total b 0 with hb0 | hb0
    · rw [max_eq_right hb0, max_eq_right (by linarith : a ≤ 0)]; linarith
    · rw [max_eq_left hb0]; linarith [le_max_left a 0]
  have hL : (L : ℝ) ≤ (b - a) * t + D := by
    rcases le_total H H' with hHH | hHH
    · rw [hLdef, Nat.cast_sub hHH]
      have h1 : ap * (Real.log δ + t) ≤ ap * Real.log M := mul_le_mul_of_nonneg_left hlogM hap
      have h2 : -(ap * |Real.log δ|) ≤ ap * Real.log δ := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hap
      have h3 : (bp - ap) * t ≤ (b - a) * t := mul_le_mul_of_nonneg_right hgap ht0.le
      rw [hDdef]
      nlinarith
    · have : L = 0 := by omega
      rw [this, Nat.cast_zero]
      have : 0 ≤ (b - a) * t := mul_nonneg (by linarith) ht0.le
      linarith
  -- sum the prime-pair bound over the window
  have hsum : (∑ h ∈ Finset.Ioc H (H + L), (primePairCount X h : ℝ)) ≤
      C * (C₁ * N / t) * (A * ((b - a) * t + D) + B * (1 + 2 * (√bp * √t))) := by
    have hXt : (X : ℝ) / Real.log X ^ 2 ≤ C₁ * N / t ^ 2 * t := by
      calc (X : ℝ) / Real.log X ^ 2 ≤ X / t ^ 2 :=
            div_le_div_of_nonneg_left hXpos.le (by positivity) (by gcongr)
        _ ≤ C₁ * N * t / t ^ 2 := by gcongr
        _ = C₁ * N / t ^ 2 * t := by ring
    have hwin := hW H L
    calc (∑ h ∈ Finset.Ioc H (H + L), (primePairCount X h : ℝ))
        ≤ ∑ h ∈ Finset.Ioc H (H + L), C * W h * X / Real.log X ^ 2 := by
          refine Finset.sum_le_sum fun h hh => hPN h ?_ ?_
          · rw [Finset.mem_Ioc] at hh; omega
          · have hhH' : h ≤ H' := by rw [Finset.mem_Ioc] at hh; omega
            calc (h : ℝ) ≤ H' := by exact_mod_cast hhH'
              _ ≤ bp * t := hH'le
              _ ≤ t * t := mul_le_mul_of_nonneg_right hbpt ht0.le
              _ = t ^ 2 := by ring
              _ ≤ Real.log X ^ 2 := by gcongr
      _ = C * (X / Real.log X ^ 2) * ∑ h ∈ Finset.Ioc H (H + L), W h := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          ring
      _ ≤ C * (X / Real.log X ^ 2) * (A * L + B * (1 + Real.log ((H + L : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hwin (by positivity)
      _ ≤ C * (C₁ * N / t ^ 2 * t) * (A * L + B * (1 + Real.log ((H + L : ℕ) : ℝ))) := by
          have : 0 ≤ A * L + B * (1 + Real.log ((H + L : ℕ) : ℝ)) := by
            have := Real.log_natCast_nonneg (H + L)
            positivity
          gcongr
      _ ≤ C * (C₁ * N / t ^ 2 * t) * (A * ((b - a) * t + D) + B * (1 + 2 * (√bp * √t))) := by
          gcongr
      _ = _ := by
          congr 2
          field_simp
  have hkey := key_identity C C₁ A B D bp (b - a) N (√t) (Real.sqrt_pos.mpr ht0)
  rw [Real.sq_sqrt ht0.le] at hkey
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have hE0 : 0 ≤ C * C₁ * (A * D + B) * t⁻¹ + 2 * C * C₁ * B * √bp * (√t)⁻¹ :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hC₁) (add_nonneg (mul_nonneg hA hD0) hB))
      (inv_nonneg.mpr ht0.le))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC) hC₁) hB)
        (Real.sqrt_nonneg _)) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have hcardR : (((Finset.range (N + 1)).filter
      fun n => _root_.Erdos5.normalizedGap n ∈ Ioo a b).card : ℝ) ≤
      M + ∑ h ∈ Finset.Ioc H (H + L), (primePairCount X h : ℝ) := by
    exact_mod_cast hcard
  rw [measureReal_def, empiricalGapLaw_apply N measurableSet_Ioo,
    ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _)
      (add_nonneg (Nat.cast_nonneg _) zero_le_one)),
    div_le_iff₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)]
  refine (le_of_eq ?_).trans (final_arith hcardR (hsum.trans hkey.le) hMle hδη hNpos.le
    ((div_le_iff₀ hη).mp hN3η)
    (mul_nonneg (mul_nonneg (mul_nonneg hC hC₁) hA) (sub_nonneg.mpr hab.le)) hE0 hEN)
  congr 2
  ext n
  simp only [Finset.mem_filter]

/-- **Conditional Erdős–Ricci.** Under the prime-pair bound with a weight whose window sums are
`O(L + log (H + L))`, the limit points of `(p_{n+1} - p_n) / log n` have positive Lebesgue measure
(the literal Formal Conjectures statement). The prime-pair bound is assumed. -/
theorem erdos_ricci_of_primePairBound {W : ℕ → ℝ} {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hW : WindowSumBound W A B) (hP : PrimePairBound W C) :
    type_of% @_root_.Erdos5.erdos_5.variants.erdos_ricci := by
  obtain ⟨K, hK⟩ := exists_sieveBound_of_primePairBound hA hB hC hW hP
  exact erdos_ricci_of_sieveBound hK

/-- The accepted step-1 bound `sum_primePairWeight_Ioc_le` (t-39b4672004): the singular-series
weight `primePairWeight` has window sums at most `6 L + 3 (1 + log (H + L))`. -/
theorem windowSumBound_primePairWeight : WindowSumBound primePairWeight 6 3 := by
  intro H L
  have h := sum_primePairWeight_Ioc_le H L
  push_cast
  exact h

/-- **The sieve hypothesis from the prime-pair bound with the step-1 weight.** Suppose that for
some `C > 0`, all large `X` and every shift `0 < h ≤ (log X)²`, at most
`C · W(h) · X / (log X)²` primes `p ≤ X` have `p + h` prime, where
`W(h) = ∏_{p ∣ h, p > 2} (p - 1)/(p - 2)`. Then `∃ K, SieveBound K`.
**This prime-pair upper bound is a hypothesis; it is not proved here.** -/
theorem exists_sieveBound_of_primePairCount_le
    (hP : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h → (h : ℝ) ≤ Real.log X ^ 2 →
      (primePairCount X h : ℝ) ≤ C * primePairWeight h * X / Real.log X ^ 2) :
    ∃ K : ℝ≥0, SieveBound K := by
  obtain ⟨C, hC, hP⟩ := hP
  exact exists_sieveBound_of_primePairBound (by norm_num) (by norm_num) hC.le
    windowSumBound_primePairWeight hP

/-- **Conditional Erdős–Ricci from the prime-pair bound with the step-1 weight.** Under the same
assumed prime-pair upper bound, the limit points of `(p_{n+1} - p_n) / log n` have positive
Lebesgue measure: the literal Formal Conjectures statement `erdos_5.variants.erdos_ricci`, via the
accepted `erdos_ricci_of_sieveBound` (t-246bc47f9e). The prime-pair bound is assumed. -/
theorem erdos_ricci_of_primePairCount_le
    (hP : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h → (h : ℝ) ≤ Real.log X ^ 2 →
      (primePairCount X h : ℝ) ≤ C * primePairWeight h * X / Real.log X ^ 2) :
    type_of% @_root_.Erdos5.erdos_5.variants.erdos_ricci := by
  obtain ⟨K, hK⟩ := exists_sieveBound_of_primePairCount_le hP
  exact erdos_ricci_of_sieveBound hK

end ErdosSwarm.Erdos5
