import ErdosSwarm.Erdos955

/-!
# Aliquot collisions from products of two distinct primes

Let `M(X)` count ordered pairs of inputs below `X` with the same aliquot
sum in `(1, X]`. The products of distinct primes up to `T` give
`choose (π T) 2` inputs and at most `2T` outputs whenever `T² < X` and
`2T + 1 ≤ X`. Their collisions force `M(X) / X` to tend to infinity.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Topology

/-- Number of ordered collisions below the strict input cutoff `X`, summed
over the outputs `1 < a ≤ X`. Pairs with the same input are included. -/
def truncatedAliquotCollisions (X : ℕ) : ℕ :=
  ∑ a ∈ (range (X + 1)).filter (fun a => 1 < a),
    ((range X).filter (fun n => s n = a)).card ^ 2

/-- Products of two distinct primes, both at most `T`. -/
def distinctPrimeProducts (T : ℕ) : Finset ℕ :=
  ((T.primesLE ×ˢ T.primesLE).filter fun pq => pq.1 < pq.2).image fun pq => pq.1 * pq.2

/-- Multiplication gives one distinct input for each unordered pair of primes. -/
theorem card_distinctPrimeProducts (T : ℕ) :
    (distinctPrimeProducts T).card = T.primeCounting.choose 2 := by
  unfold distinctPrimeProducts
  rw [card_image_of_injOn]
  · rw [card_product_filter_lt, Nat.primesLE_card_eq_primeCounting]
  · rintro ⟨p, q⟩ hpq ⟨r, t⟩ hrt (heq : p * q = r * t)
    obtain ⟨⟨hp, _⟩, hpq'⟩ : (p ∈ T.primesLE ∧ q ∈ T.primesLE) ∧ p < q := by
      simpa using hpq
    obtain ⟨⟨hr, ht⟩, hrt'⟩ : (r ∈ T.primesLE ∧ t ∈ T.primesLE) ∧ r < t := by
      simpa using hrt
    have hp' := Nat.prime_of_mem_primesLE hp
    have hd : p ∣ r * t := heq ▸ dvd_mul_right p q
    rcases hp'.dvd_mul.mp hd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp' (Nat.prime_of_mem_primesLE hr)).mp h
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp'.pos heq)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp' (Nat.prime_of_mem_primesLE ht)).mp h
      rw [Nat.mul_comm r p] at heq
      have := Nat.eq_of_mul_eq_mul_left hp'.pos heq
      omega

/-- These inputs lie in `(0, T²]` and their aliquot sums lie in `(1, 2T + 1]`. -/
theorem bounds_of_mem_distinctPrimeProducts {n T : ℕ} (hn : n ∈ distinctPrimeProducts T) :
    n ∈ Ioc 0 (T ^ 2) ∧ s n ∈ Ioc 1 (2 * T + 1) := by
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hn
  obtain ⟨⟨hp, hq⟩, hlt⟩ : (p ∈ T.primesLE ∧ q ∈ T.primesLE) ∧ p < q := by
    simpa using hpq
  obtain ⟨hpT, hp'⟩ := Nat.mem_primesLE.mp hp
  obtain ⟨hqT, hq'⟩ := Nat.mem_primesLE.mp hq
  change p * q ∈ Ioc 0 (T ^ 2) ∧ s (p * q) ∈ Ioc 1 (2 * T + 1)
  rw [s_mul_prime hp' hq' hlt.ne]
  refine ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp'.pos hq'.pos, ?_⟩, mem_Ioc.mpr ⟨?_, ?_⟩⟩
  · simpa only [sq] using Nat.mul_le_mul hpT hqT
  · omega
  · omega

/-- The products of distinct primes through `T` force collisions among the
outputs in `(1, 2T + 1]`. Each unordered pair of primes supplies one input. -/
theorem primePairs_sq_le_mul_truncatedAliquotCollisions {T X : ℕ}
    (hinput : T ^ 2 < X) (houtput : 2 * T + 1 ≤ X) :
    (T.primeCounting.choose 2) ^ 2 ≤ 2 * T * truncatedAliquotCollisions X := by
  let A := Set.Iic (2 * T + 1)
  let D := (range X).filter (fun n => 1 < s n ∧ s n < X + 1 ∧ s n ∈ A)
  have hin : T.primeCounting.choose 2 ≤ D.card := by
    rw [← card_distinctPrimeProducts]
    apply card_le_card
    intro n hn
    obtain ⟨hi, ho⟩ := bounds_of_mem_distinctPrimeProducts hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp ho
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_Ioc.mp hi).2.trans_lt hinput),
      hlo, Nat.lt_succ_of_le (hhi.trans houtput), hhi⟩
  have htargets : (range (X + 1)).filter (fun a => 1 < a ∧ a ∈ A) = Ioc 1 (2 * T + 1) := by
    ext a
    simp only [mem_filter, mem_range, A, Set.mem_Iic, mem_Ioc]
    omega
  have hcs := card_preimage_sq_le_card_mul_sum_fiber_sq X (X + 1) A
  rw [htargets, Nat.card_Ioc, Nat.add_sub_cancel] at hcs
  exact (Nat.pow_le_pow_left hin 2).trans hcs

private theorem eventually_le_primeCounting_mul_log :
    ∀ᶠ T : ℕ in atTop, (Real.log 2 / 2) * T ≤ (T.primeCounting : ℝ) * Real.log T := by
  have hshift : Tendsto (fun T : ℕ => (T : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun T : ℕ => Real.log ((T : ℝ) + 1) / T) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hshift
  filter_upwards [hsmall.eventually_lt_const (show 0 < Real.log 2 / 2 by positivity),
    eventually_gt_atTop (1 : ℕ)] with T hsmallT hT
  have hTr : (1 : ℝ) < T := by exact_mod_cast hT
  have hπ := (div_le_iff₀ (Real.log_pos hTr)).mp (Chebyshev.pi_ge T)
  linarith [(div_lt_iff₀ (zero_lt_one.trans hTr)).mp hsmallT]

/-- The fourth power of the logarithm in the denominator of the prime-pair
estimate grows more slowly than the remaining power of `T`. -/
theorem eventually_mul_cube_le_primePairs_sq {K : ℝ} (hK : 0 < K) :
    ∀ᶠ T : ℕ in atTop, K * (T : ℝ) ^ 3 ≤ (T.primeCounting.choose 2 : ℝ) ^ 2 := by
  let c := Real.log 2 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hlog : Tendsto (fun T : ℕ => (Real.log T) ^ 4 / T) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_le_primeCounting_mul_log, Nat.tendsto_primeCounting.eventually_ge_atTop 2,
    eventually_gt_atTop (1 : ℕ), hlog.eventually_lt_const (show 0 < c ^ 4 / (16 * K) by positivity)]
    with T hπ htwo hT hlogT
  have hTr : (1 : ℝ) < T := by exact_mod_cast hT
  have hL := Real.log_pos hTr
  have htwo' : (2 : ℝ) ≤ T.primeCounting := by exact_mod_cast htwo
  have hchoose : (T.primeCounting : ℝ) ^ 2 ≤ 4 * (T.primeCounting.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T.primeCounting) (sub_nonneg.mpr htwo')]
  have hscale : (Real.log T) ^ 4 * (16 * K) ≤ c ^ 4 * T := by
    apply (div_le_div_iff₀ (zero_lt_one.trans hTr) (by positivity : 0 < 16 * K)).mp
    exact hlogT.le
  apply le_of_mul_le_mul_right (a := 16 * (Real.log T) ^ 4) _ (by positivity)
  calc
    K * (T : ℝ) ^ 3 * (16 * (Real.log T) ^ 4) =
        ((Real.log T) ^ 4 * (16 * K)) * T ^ 3 := by ring
    _ ≤ (c ^ 4 * T) * T ^ 3 := mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = (c * T) ^ 4 := by ring
    _ ≤ ((T.primeCounting : ℝ) * Real.log T) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hπ 4
    _ = ((T.primeCounting : ℝ) ^ 2) ^ 2 * (Real.log T) ^ 4 := by ring
    _ ≤ (4 * (T.primeCounting.choose 2 : ℝ)) ^ 2 * (Real.log T) ^ 4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hchoose 2) (by positivity)
    _ = (T.primeCounting.choose 2 : ℝ) ^ 2 * (16 * (Real.log T) ^ 4) := by ring

/-- The truncated collision count divided by the input cutoff tends to infinity
along all natural cutoffs. -/
theorem tendsto_truncatedAliquotCollisions_div :
    Tendsto (fun X : ℕ => (truncatedAliquotCollisions X : ℝ) / X) atTop atTop := by
  let T (X : ℕ) := (X - 1).sqrt
  have hT : Tendsto T atTop atTop := by
    refine tendsto_atTop.2 fun t => (eventually_ge_atTop (t ^ 2 + 1)).mono fun X hX => ?_
    exact Nat.le_sqrt'.mpr (by omega)
  refine tendsto_atTop.2 fun b => ?_
  let B := |b| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  filter_upwards [hT (eventually_mul_cube_le_primePairs_sq (show 0 < 8 * B by positivity)),
    hT.eventually_ge_atTop 2, eventually_gt_atTop (0 : ℕ)] with X hbig htwo hX
  have hlow : T X ^ 2 < X := (Nat.sqrt_le' (X - 1)).trans_lt (by omega)
  have hout : 2 * T X + 1 ≤ X := by
    have := Nat.mul_le_mul_right (T X) htwo
    nlinarith
  have hhigh : X ≤ 4 * T X ^ 2 := by
    have hu : X - 1 < (T X + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have hs : X ≤ (T X + 1) ^ 2 := by omega
    calc
      X ≤ (T X + 1) ^ 2 := hs
      _ ≤ (2 * T X) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * T X ^ 2 := by ring
  have hTX : (X : ℝ) ≤ 4 * (T X : ℝ) ^ 2 := by exact_mod_cast hhigh
  have hcs : ((T X).primeCounting.choose 2 : ℝ) ^ 2 ≤
      (2 * (T X : ℝ)) * (truncatedAliquotCollisions X : ℝ) := by
    exact_mod_cast primePairs_sq_le_mul_truncatedAliquotCollisions hlow hout
  have htpos : (0 : ℝ) < T X := by exact_mod_cast (by omega : 0 < T X)
  apply (le_div_iff₀ (Nat.cast_pos.mpr hX : (0 : ℝ) < X)).mpr
  calc
    b * X ≤ B * X := mul_le_mul_of_nonneg_right
      ((le_abs_self b).trans (by dsimp [B]; linarith)) (Nat.cast_nonneg X)
    _ ≤ truncatedAliquotCollisions X := by
      apply le_of_mul_le_mul_left (a := 2 * (T X : ℝ)) _ (by positivity)
      calc
        (2 * (T X : ℝ)) * (B * X) ≤ (2 * T X) * (B * (4 * (T X : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTX hB.le) (by positivity)
        _ = (8 * B) * (T X : ℝ) ^ 3 := by ring
        _ ≤ _ := hbig.trans hcs

/-- The eventual linear bound at `C = 1` required by the truncated
second-moment reduction is false. -/
theorem not_exists_eventually_truncated_second_moment_le :
    ¬ ∃ K : ℝ, ∀ᶠ X : ℕ in atTop,
      (∑ a ∈ (range (X + 1)).filter (fun a => 1 < a),
        (((range X).filter (fun n => s n = a)).card : ℝ) ^ 2) ≤ K * X := by
  rintro ⟨K, hK⟩
  obtain ⟨X, ⟨hbound, hlt⟩, hX⟩ :=
    ((hK.and (tendsto_truncatedAliquotCollisions_div.eventually_gt_atTop K)).and
      (eventually_gt_atTop (0 : ℕ))).exists
  have h := (lt_div_iff₀ (Nat.cast_pos.mpr hX : (0 : ℝ) < X)).mp hlt
  exact h.not_ge (by simpa [truncatedAliquotCollisions] using hbound)

end ErdosSwarm.Erdos955
