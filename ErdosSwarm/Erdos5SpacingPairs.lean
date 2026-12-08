import ErdosSwarm.Erdos5CappedWindows
import ErdosSwarm.Erdos5PrimePairSelberg

/-!
# Counting forward prime spacings of all orders

A prime pair `(p, p+h)` with `p ≤ p_N` determines its starting index and its
order uniquely. Grouping the spacings by their length therefore uses the
fixed-shift Selberg bound just once for each shift, even if the two primes
have many other primes between them.
-/

open Finset Filter Real
open scoped Topology

namespace ErdosSwarm.Erdos5

local notation "nthPrime" => Nat.nth Nat.Prime

/-- Every positive step in prime index increases the prime by at least one. -/
theorem order_le_primeSpacing (n k : ℕ) : k ≤ primeSpacing n k := by
  have h : k + nthPrime n ≤ nthPrime (k + n) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).add_le_nat k n
  rw [Nat.add_comm k n] at h
  unfold primeSpacing
  omega

private theorem nthPrime_add_spacing (n k : ℕ) :
    nthPrime n + primeSpacing n k = nthPrime (n + k) := by
  have h : nthPrime n ≤ nthPrime (n + k) :=
    (Nat.nth_monotone Nat.infinite_setOfPred_prime) (Nat.le_add_right n k)
  unfold primeSpacing
  omega

/-- For `0 < h ≤ L`, the spacings of length `h` and order at most `L`
are in bijection with the prime pairs counted by `primePairCount p_N h`. -/
theorem card_primeSpacing_eq_primePairCount (N : ℕ) {h L : ℕ} (hh : 0 < h) (hL : h ≤ L) :
    (((range (N + 1)) ×ˢ Ioc 0 L).filter fun z => primeSpacing z.1 z.2 = h).card =
      primePairCount (nthPrime N) h := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  unfold primePairCount
  apply card_bij (fun z _ => nthPrime z.1)
  · rintro ⟨n, k⟩ hz
    obtain ⟨hpair, hspace⟩ := mem_filter.mp hz
    have hn : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hpair).1)
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hmono.monotone hn)),
      Nat.prime_nth_prime n, ?_⟩
    have heq : nthPrime n + h = nthPrime (n + k) := hspace ▸ nthPrime_add_spacing n k
    rw [heq]
    exact Nat.prime_nth_prime _
  · rintro ⟨n, k⟩ hx ⟨m, j⟩ hy heq
    obtain rfl : n = m := hmono.injective heq
    have hspace : primeSpacing n k = primeSpacing n j :=
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hend : nthPrime (n + k) = nthPrime (n + j) := by
      rw [← nthPrime_add_spacing n k, ← nthPrime_add_spacing n j, hspace]
    exact Prod.ext rfl (Nat.add_left_cancel (hmono.injective hend))
  · intro p hp
    obtain ⟨hpN, hp, hph⟩ := mem_filter.mp hp
    let n := Nat.count Nat.Prime p
    let m := Nat.count Nat.Prime (p + h)
    have hn : nthPrime n = p := Nat.nth_count hp
    have hm : nthPrime m = p + h := Nat.nth_count hph
    have hnm : n < m := hmono.lt_iff_lt.mp (by rw [hn, hm]; omega)
    have hnN : n ≤ N := hmono.le_iff_le.mp (hn ▸ Nat.lt_succ_iff.mp (mem_range.mp hpN))
    have heq : n + (m - n) = m := by omega
    have hspace : primeSpacing n (m - n) = h := by
      simp [primeSpacing, heq, hn, hm]
    have horder := (order_le_primeSpacing n (m - n)).trans (hspace.le.trans hL)
    exact ⟨(n, m - n), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hnN), mem_Ioc.mpr ⟨by omega, horder⟩⟩, hspace⟩, hn⟩

/-- Number of forward prime spacings with starting index at most `N` and length
in `(H,L]`. The length bound already implies that the order is at most `L`. -/
noncomputable def spacingPairCount (N H L : ℕ) : ℕ :=
  (((range (N + 1)) ×ˢ Ioc 0 L).filter fun z => primeSpacing z.1 z.2 ∈ Ioc H L).card

/-- Grouping by the integer shift counts every pair once, including when the
interval is empty or a terminal prime lies above `p_N`. -/
theorem spacingPairCount_eq_sum (N H L : ℕ) :
    spacingPairCount N H L = ∑ h ∈ Ioc H L, primePairCount (nthPrime N) h := by
  unfold spacingPairCount
  rw [← sum_card_fiberwise_eq_card_filter]
  exact sum_congr rfl fun h hh => card_primeSpacing_eq_primePairCount N
    ((Nat.zero_le H).trans_lt (mem_Ioc.mp hh).1) (mem_Ioc.mp hh).2

/-- The sum of the counts for any finite selection of positive orders is
bounded by the all-orders count. The selection can contain orders above `L`. -/
theorem sum_card_primeSpacing_mem_Ioc_le (N H L : ℕ) (orders : Finset ℕ)
    (hpos : ∀ k ∈ orders, 0 < k) :
    ∑ k ∈ orders, ((range (N + 1)).filter fun n => primeSpacing n k ∈ Ioc H L).card ≤
      spacingPairCount N H L := by
  calc ∑ k ∈ orders, ((range (N + 1)).filter fun n => primeSpacing n k ∈ Ioc H L).card
      = (((range (N + 1)) ×ˢ orders).filter fun z => primeSpacing z.1 z.2 ∈ Ioc H L).card := by
        simp only [card_filter, sum_product_right]
    _ ≤ spacingPairCount N H L := by
      apply card_le_card
      intro z hz
      obtain ⟨hzNK, hzlen⟩ := mem_filter.mp hz
      obtain ⟨hn, hk⟩ := mem_product.mp hzNK
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hn, mem_Ioc.mpr
        ⟨hpos _ hk, (order_le_primeSpacing _ _).trans (mem_Ioc.mp hzlen).2⟩⟩, hzlen⟩

/-- On a fixed logarithmic interval, the rounding error and the logarithmic
remainder in the sum of sieve weights together cost at most one extra copy
of the interval length, for all sufficiently large `N`. -/
private theorem eventually_weight_sum_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ N : ℕ in atTop,
      ∑ h ∈ Ioc ⌊a * log N⌋₊ ⌊b * log N⌋₊, primePairWeight h ≤ 7 * (b - a) * log N := by
  have hb := ha.trans hab.le
  have hd := sub_pos.mpr hab
  have hroot := Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hroot.eventually_ge_atTop (max 1 ((9 + 6 * √b) / (b - a)))] with N hN
  let t := log (N : ℝ)
  let H := ⌊a * t⌋₊
  let L := ⌊b * t⌋₊
  have ht : 0 ≤ t := Real.log_natCast_nonneg N
  have hs : 1 ≤ √t := (le_max_left _ _).trans hN
  have hbig : 9 + 6 * √b ≤ √t * (b - a) :=
    (div_le_iff₀ hd).mp ((le_max_right _ _).trans hN)
  have hHL : H ≤ L := Nat.floor_mono (mul_le_mul_of_nonneg_right hab.le ht)
  have hL : (L : ℝ) ≤ b * t := Nat.floor_le (mul_nonneg hb ht)
  have hH : a * t < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlen : ((L - H : ℕ) : ℝ) ≤ (b - a) * t + 1 := by
    rw [Nat.cast_sub hHL]
    linarith
  have hlogL : log L ≤ 2 * (√b * √t) := by
    rw [← Real.sqrt_mul hb]
    exact (log_le_two_mul_sqrt (Nat.cast_nonneg L)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL) (by norm_num))
  have herr : 9 + 6 * √b * √t ≤ (b - a) * t := by
    calc 9 + 6 * √b * √t ≤ (9 + 6 * √b) * √t := by linarith
      _ ≤ (√t * (b - a)) * √t := mul_le_mul_of_nonneg_right hbig (Real.sqrt_nonneg _)
      _ = (b - a) * t := by rw [mul_comm (√t) (b - a), mul_assoc, Real.mul_self_sqrt ht]
  have hw := windowSumBound_primePairWeight H (L - H)
  rw [show H + (L - H) = L by omega] at hw
  change (∑ h ∈ Ioc H L, primePairWeight h) ≤ 7 * (b - a) * t
  linarith

/-- One absolute constant bounds the number of spacings of **all** positive
orders in `(a log N, b log N]` for each fixed `0 ≤ a < b` and all sufficiently
large `N`. The endpoint prime may have index greater than `N`. -/
theorem exists_spacingPairCount_le :
    ∃ K > (0 : ℝ), ∀ a b : ℝ, 0 ≤ a → a < b → ∀ᶠ N : ℕ in atTop,
      (spacingPairCount N ⌊a * log N⌋₊ ⌊b * log N⌋₊ : ℝ) ≤ K * (b - a) * (N + 1) := by
  obtain ⟨C, hC⟩ := nth_prime_le
  let D := max C 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨7 * 80001 * D, by positivity, ?_⟩
  intro a b ha hab
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hC, hmono.tendsto_atTop.eventually primePairBound_primePairWeight,
    eventually_weight_sum_le ha hab, hlog.eventually_ge_atTop (max 1 b),
    eventually_gt_atTop 0] with N hprime hpair hweight ht hN
  let X := nthPrime N
  let t := log (N : ℝ)
  let H := ⌊a * t⌋₊
  let L := ⌊b * t⌋₊
  have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have hbt : b ≤ t := (le_max_right _ _).trans ht
  have hNX : (N : ℝ) ≤ X := by exact_mod_cast hmono.id_le N
  have htX : t ≤ log X := Real.log_le_log (by exact_mod_cast hN) hNX
  have hL : (L : ℝ) ≤ log X ^ 2 := calc
    (L : ℝ) ≤ b * t := Nat.floor_le (mul_nonneg (ha.trans hab.le) ht0.le)
    _ ≤ t * t := mul_le_mul_of_nonneg_right hbt ht0.le
    _ ≤ log X ^ 2 := by rw [← sq]; gcongr
  have hX : (X : ℝ) ≤ D * N * t :=
    hprime.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg _)) ht0.le)
  have hfac : (X : ℝ) / log X ^ 2 ≤ D * N / t := calc
    (X : ℝ) / log X ^ 2 ≤ X / t ^ 2 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by gcongr)
    _ ≤ (D * N * t) / t ^ 2 := by gcongr
    _ = D * N / t := by field_simp
  have hsum : (spacingPairCount N H L : ℝ) ≤
      80001 * ((X : ℝ) / log X ^ 2) * ∑ h ∈ Ioc H L, primePairWeight h := by
    rw [spacingPairCount_eq_sum, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun h hh => ?_
    have hp := hpair h ((Nat.zero_le H).trans_lt (mem_Ioc.mp hh).1)
      ((Nat.cast_le.mpr (mem_Ioc.mp hh).2).trans hL)
    calc (primePairCount X h : ℝ) ≤ 80001 * primePairWeight h * X / log X ^ 2 := hp
      _ = _ := by ring
  change (spacingPairCount N H L : ℝ) ≤ 7 * 80001 * D * (b - a) * (N + 1)
  calc (spacingPairCount N H L : ℝ)
      ≤ 80001 * ((X : ℝ) / log X ^ 2) * (7 * (b - a) * t) :=
        hsum.trans (mul_le_mul_of_nonneg_left hweight (by positivity))
    _ ≤ 80001 * (D * N / t) * (7 * (b - a) * t) := by
      gcongr
    _ = 7 * 80001 * D * (b - a) * N := by field_simp
    _ ≤ 7 * 80001 * D * (b - a) * (N + 1) := by gcongr; linarith

end ErdosSwarm.Erdos5
