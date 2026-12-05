import ErdosSwarm.Erdos955CoprimeCofactor
import ErdosSwarm.Erdos955DivisorBound
import ErdosSwarm.Erdos955MaximalFactor
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Aliquot preimages of targets below the square-root exponent

For every fixed real `β < 1/2`, if the number of elements of `A` below `t` is eventually
at most `t ^ β`, its aliquot preimage has natural density zero. The pinned
Pollack–Pomerance–Thompson variant of Erdős problem 955 allows the larger exponent
`1/2 + ε(t)` for a function `ε` tending to zero.

The coprime factorization of a good input gives a fixed-divisor bound on each fiber.
For output `a`, group the possible factors `d` by `g = gcd(d, s(d))`, which divides
`a`. When the input has no divisor in `(D, ⌊√X⌋]`, summing over `d/g` costs at most
the harmonic sum up to `D` for each `g`. Taking `D = ⌊√X⌋` covers all good inputs.
The exceptional inputs are counted
once across all outputs. See §2 of Pollack, Pomerance and Thompson,
[*Divisor-sum fibers*](https://arxiv.org/abs/1706.03120).
-/

namespace ErdosSwarm.Erdos955

open Finset Filter
open _root_.Erdos955 (s)
open scoped Classical Topology

/-- Each admissible factor is recovered from the pair `(g, d/g)`. -/
private theorem sum_inv_reduced_factor_le {a D : ℕ} (ha : 0 < a) (F : Finset ℕ)
    (hF : ∀ d ∈ F, 0 < d ∧ d ≤ D ∧ d.gcd (s d) ∣ a) :
    ∑ d ∈ F, ((d / d.gcd (s d) : ℕ) : ℝ)⁻¹ ≤ a.divisors.card * (harmonic D : ℝ) := by
  let key (d : ℕ) := (d.gcd (s d), d / d.gcd (s d))
  have hprod (d : ℕ) : (key d).1 * (key d).2 = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hinj : Function.Injective key := fun d e h =>
    (hprod d).symm.trans (by rw [h, hprod])
  have hsub : F.image key ⊆ a.divisors ×ˢ Icc 1 D := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := mem_image.mp ht
    obtain ⟨hd0, hdD, hga⟩ := hF d hd
    have hj := Nat.div_pos (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d (s d)))
      (Nat.gcd_pos_of_pos_left _ hd0)
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hga, ha.ne'⟩,
      mem_Icc.mpr ⟨hj, (Nat.div_le_self ..).trans hdD⟩⟩
  calc
    _ = ∑ t ∈ F.image key, (t.2 : ℝ)⁻¹ := (sum_image hinj.injOn).symm
    _ ≤ ∑ t ∈ a.divisors ×ˢ Icc 1 D, (t.2 : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = _ := by
      rw [sum_product]
      simp [harmonic_eq_sum_Icc, nsmul_eq_mul]

/-- The cofactor count has weight at most `L*S / (d/g)` beyond its constant term. -/
private theorem cofactor_quotient_le {L d S : ℕ} (hd : 0 < d) (hdL : d ≤ L * s d) :
    (↑(S / (s d / d.gcd (s d))) : ℝ) ≤
      L * (S : ℝ) * ((d / d.gcd (s d) : ℕ) : ℝ)⁻¹ := by
  let g := d.gcd (s d)
  have hj : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left ..))
    (Nat.gcd_pos_of_pos_left _ hd)
  have hjL : d / g ≤ L * (s d / g) := by
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right d (s d))]
    exact Nat.div_le_div_right hdL
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (Nat.cast_pos.mpr hj)).mpr
  exact_mod_cast calc
    S / (s d / g) * (d / g) ≤ S / (s d / g) * (L * (s d / g)) := Nat.mul_le_mul_left _ hjL
    _ = L * (S / (s d / g) * (s d / g)) := by ring
    _ ≤ L * S := Nat.mul_le_mul_left L (Nat.div_mul_le_self ..)

/-- Count good inputs in one positive aliquot fiber with no divisor in `(D, ⌊√X⌋]`.
The factor ranges up to `D` and the complementary aliquot sum is bounded by `K² D U`. -/
theorem card_goodFactorizationInput_divisorGap_fiber_le {L K X D a : ℕ}
    (hLX : L ^ 2 ≤ X) (ha : 0 < a)
    {U : ℝ} (hU : 0 ≤ U) (hdiv : ∀ e : ℕ, 0 < e → e ≤ X → (e.divisors.card : ℝ) ≤ U) :
    (((Ioc 0 X).filter fun n =>
      GoodFactorizationInput L K n ∧ DivisorGap X D n ∧ s n = a).card : ℝ) ≤
      D + (L : ℝ) * ((K : ℝ) ^ 2 * D * U) * a.divisors.card * (harmonic D : ℝ) := by
  let S := ⌊(K : ℝ) ^ 2 * D * U⌋₊
  let F := (Ioc 0 D).filter fun d => 1 < d ∧ d ≤ L * s d ∧ d.gcd (s d) ∣ a
  let E (d : ℕ) := (range (X + 1)).filter fun e => d.Coprime e ∧ s (d * e) = a ∧ s e ≤ S
  have hcover : ((Ioc 0 X).filter fun n =>
      GoodFactorizationInput L K n ∧ DivisorGap X D n ∧ s n = a) ⊆
      F.biUnion (fun d => (E d).image (d * ·)) := by
    intro n hn
    obtain ⟨hnI, ⟨⟨p, hp, hpL, hpn, hp2⟩, hsquares⟩, hgap, hna⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnX⟩ := mem_Ioc.mp hnI
    obtain ⟨d, e, hde, hcop, _, hd, hdD, hdL, hse, _⟩ :=
      exists_maximal_coprime_factorization_of_divisorGap hn0 hnX hLX hp hpL hpn hp2 hsquares hgap
    have he : 0 < e := Nat.pos_of_ne_zero fun he => hn0.ne' (by simpa [he] using hde)
    have heX := (Nat.le_of_dvd hn0 (show e ∣ n from ⟨d, hde.trans (mul_comm ..)⟩)).trans hnX
    have hout := hde ▸ hna
    have hdF : d ∈ F := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hdD⟩, hd, hdL,
      hout ▸ gcd_dvd_s_mul_of_coprime hcop⟩
    have hse' : (s e : ℝ) ≤ (K : ℝ) ^ 2 * D * e.divisors.card := by exact_mod_cast hse
    have heE : e ∈ E d := mem_filter.mpr ⟨mem_range.mpr (by omega), hcop, hout,
      Nat.le_floor (hse'.trans (mul_le_mul_of_nonneg_left (hdiv e he heX) (by positivity)))⟩
    exact mem_biUnion.mpr ⟨d, hdF, mem_image.mpr ⟨e, heE, hde.symm⟩⟩
  have hF : (F.card : ℝ) ≤ D := by
    exact_mod_cast (card_filter_le ..).trans_eq (by simp [Nat.card_Ioc] : (Ioc 0 D).card = _)
  have hsum := sum_inv_reduced_factor_le ha F (fun d hd =>
    ⟨(mem_Ioc.mp (mem_filter.mp hd).1).1, (mem_Ioc.mp (mem_filter.mp hd).1).2,
      (mem_filter.mp hd).2.2.2⟩)
  have hS : (S : ℝ) ≤ (K : ℝ) ^ 2 * D * U := Nat.floor_le (by positivity)
  calc
    _ ≤ (↑(∑ d ∈ F, ((E d).image (d * ·)).card) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hcover).trans card_biUnion_le)
    _ ≤ ∑ d ∈ F, (1 + L * (S : ℝ) * ((d / d.gcd (s d) : ℕ) : ℝ)⁻¹) := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro d hd
      obtain ⟨_, hd1, hdL, _⟩ := mem_filter.mp hd
      have hcard := (card_image_le (s := E d) (f := (d * ·))).trans
        (card_coprime_cofactor_fiber_le hd1 a (X + 1) S)
      exact (Nat.cast_le.mpr hcard).trans (by
        push_cast
        exact add_le_add le_rfl (cofactor_quotient_le (by omega) hdL))
    _ = F.card + L * (S : ℝ) * ∑ d ∈ F, ((d / d.gcd (s d) : ℕ) : ℝ)⁻¹ := by
      rw [sum_add_distrib, mul_sum]
      simp
    _ ≤ D + L * ((K : ℝ) ^ 2 * D * U) * (a.divisors.card * (harmonic D : ℝ)) :=
      add_le_add hF (mul_le_mul (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg L))
        hsum (by positivity) (by positivity))
    _ = _ := by rw [mul_assoc _ (a.divisors.card : ℝ) (harmonic D : ℝ)]

/-- Good inputs in one positive aliquot fiber. The same upper bound `U` on divisor
counts is used for all complementary factors up to `X`. -/
theorem card_goodFactorizationInput_fiber_le {L K X a : ℕ} (hLX : L ^ 2 ≤ X) (ha : 0 < a)
    {U : ℝ} (hU : 0 ≤ U) (hdiv : ∀ e : ℕ, 0 < e → e ≤ X → (e.divisors.card : ℝ) ≤ U) :
    (((Ioc 0 X).filter fun n => GoodFactorizationInput L K n ∧ s n = a).card : ℝ) ≤
      X.sqrt + (L : ℝ) * ((K : ℝ) ^ 2 * Real.sqrt X * U) * a.divisors.card *
        (harmonic X.sqrt : ℝ) := by
  have h := card_goodFactorizationInput_divisorGap_fiber_le (K := K) (D := X.sqrt) hLX ha hU hdiv
  simp only [divisorGap_sqrt, true_and] at h
  apply h.trans
  have hH : 0 ≤ (harmonic X.sqrt : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    positivity
  gcongr
  exact Real.nat_sqrt_le_real_sqrt

/-- Count the inputs failing `good` once, then sum the retained fibers over the target set. -/
private theorem card_truncated_preimage_le_exceptional_add (A : Set ℕ) (good : ℕ → Prop)
    [DecidablePred good] (X T : ℕ)
    {B : ℝ} (hB : 0 ≤ B) (hfiber : ∀ a, 1 < a → a < T →
      (((Ioc 0 X).filter fun n => good n ∧ s n = a).card : ℝ) ≤ B) :
    (((range X).filter fun n => 1 < s n ∧ s n < T ∧ s n ∈ A).card : ℝ) ≤
      ((Ioc 0 X).filter fun n => ¬good n).card + (Nat.count (· ∈ A) T : ℝ) * B := by
  let bad := (Ioc 0 X).filter fun n => ¬good n
  let outputs := (range T).filter fun a => 1 < a ∧ a ∈ A
  let fiber (a : ℕ) := (Ioc 0 X).filter fun n => good n ∧ s n = a
  have hcover : ((range X).filter fun n => 1 < s n ∧ s n < T ∧ s n ∈ A) ⊆
      bad ∪ outputs.biUnion fiber := by
    intro n hn
    obtain ⟨hnX, hs, hT, hA⟩ := mem_filter.mp hn
    have hpos : 0 < n := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz, _root_.Erdos955.s] at hs
    have hnI := mem_Ioc.mpr ⟨hpos, (mem_range.mp hnX).le⟩
    by_cases hgood : good n
    · exact mem_union_right _ (mem_biUnion.mpr ⟨s n, mem_filter.mpr ⟨mem_range.mpr hT, hs, hA⟩,
        mem_filter.mpr ⟨hnI, hgood, rfl⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hnI, hgood⟩)
  have houtputs : outputs.card ≤ Nat.count (· ∈ A) T := by
    rw [Nat.count_eq_card_filter_range]
    exact card_le_card (monotone_filter_right _ (p := fun a => 1 < a ∧ a ∈ A)
      (fun _ _ ha => ha.2))
  calc
    _ ≤ (bad.card : ℝ) + ↑(∑ a ∈ outputs, (fiber a).card) := by
      exact_mod_cast (card_le_card hcover).trans
        ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
    _ ≤ (bad.card : ℝ) + outputs.card * B := by
      rw [Nat.cast_sum, ← nsmul_eq_mul]
      exact add_le_add le_rfl (sum_le_card_nsmul _ _ _ fun a ha =>
        hfiber a (mem_filter.mp ha).2.1 (mem_range.mp (mem_filter.mp ha).1))
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr houtputs) hB)

/-- Absorb the harmonic sum up to any `D ≤ X` into a small positive power of `X`. -/
private theorem harmonic_le_mul_rpow {D X : ℕ} (hX : 0 < X) (hDX : D ≤ X)
    {δ : ℝ} (hδ : 0 < δ) : (harmonic D : ℝ) ≤ (1 + δ⁻¹) * (X : ℝ) ^ δ := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp only [harmonic_zero, Rat.cast_zero]
    positivity
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ ≤ 1 + Real.log D := harmonic_le_one_add_log _
    _ ≤ 1 + Real.log X := add_le_add le_rfl (Real.log_le_log
      (Nat.cast_pos.mpr hD) (Nat.cast_le.mpr hDX))
    _ ≤ 1 + (X : ℝ) ^ δ / δ := add_le_add le_rfl (Real.log_le_rpow_div (Nat.cast_nonneg X) hδ)
    _ ≤ (X : ℝ) ^ δ + (X : ℝ) ^ δ / δ :=
      add_le_add (Real.one_le_rpow hx hδ.le) le_rfl
    _ = _ := by ring

/-- The proper divisors lie below `n`, so both their number and their size are at most `n`. -/
private theorem s_le_sq (n : ℕ) : s n ≤ n ^ 2 := by
  have hsub : n.properDivisors ⊆ range n :=
    fun _ hd => mem_range.mpr (Nat.mem_properDivisors.mp hd).2
  rw [s_eq_sum_properDivisors, pow_two]
  calc
    _ ≤ ∑ _d ∈ n.properDivisors, n :=
      sum_le_sum fun _ hd => (Nat.mem_properDivisors.mp hd).2.le
    _ = n.properDivisors.card * n := by simp
    _ ≤ n * n := Nat.mul_le_mul_right _ (by simpa using card_le_card hsub)

/-- For a divisor gap down to `D ≤ X ^ θ`, each good fiber has size at most a constant
times `X ^ (θ + 3 * δ)`. An attained output is at most `X²`, so a divisor bound
with exponent `δ / 2` costs at most `X ^ δ` for either divisor count.
The constant and cutoff are uniform over all natural outputs. -/
theorem exists_divisorGap_fiber_le_rpow (L K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (X D : ℕ) (θ : ℝ), 0 < X → L ^ 2 ≤ X → θ ≤ 1 →
      (D : ℝ) ≤ (X : ℝ) ^ θ → ∀ a : ℕ,
      (((Ioc 0 X).filter fun n =>
        GoodFactorizationInput L K n ∧ DivisorGap X D n ∧ s n = a).card : ℝ) ≤
        M * (X : ℝ) ^ (θ + 3 * δ) := by
  obtain ⟨B, hB, hdiv⟩ := exists_divisors_card_le_cutoff_rpow (half_pos hδ)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  let P := (L : ℝ) * (K : ℝ) ^ 2 * B * B * (1 + δ⁻¹)
  refine ⟨1 + P, by dsimp [P]; positivity, fun X D θ hX hLX hθ hcut a => ?_⟩
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hx₁ : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hDX : (D : ℝ) ≤ X :=
    hcut.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx₁ hθ)
  obtain hempty | ⟨n, hn⟩ := ((Ioc 0 X).filter fun n =>
    GoodFactorizationInput L K n ∧ DivisorGap X D n ∧ s n = a).eq_empty_or_nonempty
  · rw [hempty, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hnI, hgood, _, hout⟩ := mem_filter.mp hn
  obtain ⟨hn₀, hnX⟩ := mem_Ioc.mp hnI
  obtain ⟨p, hp, _, hpn, _⟩ := hgood.1
  have ha : 0 < a := by
    rw [← hout, s_eq_sum_properDivisors]
    exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr (hp.one_lt.trans_le (Nat.le_of_dvd hn₀ hpn)))
  have htau (m : ℕ) (hm : 0 < m) (hmX : m ≤ X ^ 2) :
      (m.divisors.card : ℝ) ≤ B * (X : ℝ) ^ δ := by
    calc
      _ ≤ B * (↑(X ^ 2) : ℝ) ^ (δ / 2) := hdiv _ _ hm hmX
      _ = _ := by
        rw [Nat.cast_pow, ← Real.rpow_natCast_mul hx.le]
        norm_num [show (2 : ℝ) * (δ / 2) = δ by ring]
  have hH := harmonic_le_mul_rpow hX (Nat.cast_le.mp hDX) hδ
  have hH₀ : 0 ≤ (harmonic D : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    positivity
  have hD : (D : ℝ) ≤ (X : ℝ) ^ (θ + 3 * δ) :=
    hcut.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith))
  have hexp : (X : ℝ) ^ (θ + 3 * δ) =
      (X : ℝ) ^ θ * (X : ℝ) ^ δ * (X : ℝ) ^ δ * (X : ℝ) ^ δ := by
    rw [show θ + 3 * δ = θ + δ + δ + δ by ring, Real.rpow_add hx,
      Real.rpow_add hx, Real.rpow_add hx]
  calc
    _ ≤ D + (L : ℝ) * ((K : ℝ) ^ 2 * D * (B * (X : ℝ) ^ δ)) *
        a.divisors.card * (harmonic D : ℝ) :=
      card_goodFactorizationInput_divisorGap_fiber_le hLX ha (by positivity)
        (fun e he heX => htau e he (heX.trans (Nat.le_self_pow (by decide) X)))
    _ ≤ (X : ℝ) ^ (θ + 3 * δ) +
        (L : ℝ) * ((K : ℝ) ^ 2 * (X : ℝ) ^ θ * (B * (X : ℝ) ^ δ)) *
          (B * (X : ℝ) ^ δ) * ((1 + δ⁻¹) * (X : ℝ) ^ δ) := by
      have haX : a ≤ X ^ 2 := hout ▸ (s_le_sq n).trans (Nat.pow_le_pow_left hnX 2)
      exact add_le_add hD (by gcongr; exact htau a ha haX)
    _ = _ := by rw [hexp]; dsimp [P]; ring

/-- At the inclusive cutoff `C*X`, the counting function is evaluated at `C*X+1`. -/
private theorem eventually_count_linear_le_mul_rpow {A : Set ℕ} {β : ℝ}
    (hA : ∀ᶠ t : ℕ in atTop, (Nat.count (· ∈ A) t : ℝ) ≤ (t : ℝ) ^ β) {C : ℕ} (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, (Nat.count (· ∈ A) (C * X + 1) : ℝ) ≤
      ((C : ℝ) + 1) ^ (max β 0) * (X : ℝ) ^ (max β 0) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp hA
  filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (0 : ℕ)] with X hTX hX
  have hXT : X ≤ C * X + 1 := by
    have := Nat.mul_le_mul_right X hC
    omega
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ ≤ (↑(C * X + 1) : ℝ) ^ β := hT _ (hTX.trans hXT)
    _ ≤ (↑(C * X + 1) : ℝ) ^ (max β 0) :=
      Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ C * X + 1 by omega)) (le_max_left ..)
    _ ≤ (((C : ℝ) + 1) * X) ^ (max β 0) := by
      apply Real.rpow_le_rpow (by positivity) _ (le_max_right ..)
      push_cast
      linarith
    _ = _ := Real.mul_rpow (by positivity) (Nat.cast_nonneg X)

/-- If the target exponent and the divisor cutoff leave a power saving, the retained
fibers together account for at most `η * X` inputs eventually. All rejected inputs
are counted once, independently of the inclusive output cutoff `C * X`. -/
theorem eventually_card_truncated_preimage_le_of_divisorGap {A : Set ℕ} {C : ℕ}
    (hC : 0 < C) (L K : ℕ) (D : ℕ → ℕ) {β θ κ : ℝ} (hθ : θ ≤ 1) (hκ : 0 < κ)
    (hsum : max β 0 + (θ + 3 * κ) < 1)
    (hA : ∀ᶠ t : ℕ in atTop, (Nat.count (· ∈ A) t : ℝ) ≤ (t : ℝ) ^ β)
    (hD : ∀ᶠ X : ℕ in atTop, (D X : ℝ) ≤ (X : ℝ) ^ θ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop,
      (((range X).filter fun n => 1 < s n ∧ s n < C * X + 1 ∧ s n ∈ A).card : ℝ) ≤
        ((Ioc 0 X).filter fun n => ¬(GoodFactorizationInput L K n ∧ DivisorGap X (D X) n)).card +
          η * X := by
  let b := max β 0
  let α := θ + 3 * κ
  let Q := ((C : ℝ) + 1) ^ b
  obtain ⟨M, hM, hfib⟩ := exists_divisorGap_fiber_le_rpow L K hκ
  have hdecay : Tendsto (fun X : ℕ => Q * M * (X : ℝ) ^ (-(1 - (b + α)))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (sub_pos.mpr hsum)).comp
      tendsto_natCast_atTop_atTop).const_mul (Q * M))
  filter_upwards [hD, eventually_count_linear_le_mul_rpow hA hC, hdecay.eventually_lt_const hη,
    eventually_ge_atTop (L ^ 2), eventually_gt_atTop (0 : ℕ)] with X hDX hcount hsmall hLX hX
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hmiddle := card_truncated_preimage_le_exceptional_add A
    (fun n => GoodFactorizationInput L K n ∧ DivisorGap X (D X) n)
    X (C * X + 1) (show 0 ≤ M * (X : ℝ) ^ α by positivity) (fun a _ _ => by
      simpa only [and_assoc] using hfib X (D X) θ hX hLX hθ hDX a)
  refine hmiddle.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ (Q * (X : ℝ) ^ b) * (M * (X : ℝ) ^ α) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = (Q * M * (X : ℝ) ^ (-(1 - (b + α)))) * X := by
      rw [neg_sub, Real.rpow_sub hx, Real.rpow_add hx b α, Real.rpow_one]
      field_simp
    _ ≤ η * X := mul_le_mul_of_nonneg_right hsmall.le hx.le

/-- Aliquot preimages have density zero for any target with counting function eventually
bounded by a fixed power strictly below the square-root exponent. -/
theorem preimage_hasDensity_zero_of_exponent_lt_half {A : Set ℕ} {β : ℝ} (hβ : β < 1 / 2)
    (hA : ∀ᶠ t : ℕ in atTop, (Nat.count (· ∈ A) t : ℝ) ≤ (t : ℝ) ^ β) :
    {n : ℕ | s n ∈ A}.HasDensity 0 := by
  apply preimage_hasDensity_zero_of_truncated_counts
  intro C hC
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
  intro ε hε
  let b := max β 0
  have hb : b < 1 / 2 := max_lt hβ (by norm_num)
  let δ := (1 / 2 - b) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hgap : b + (1 / 2 + 3 * δ) < 1 := by dsimp [δ]; linarith
  obtain ⟨L, _, K, _, hbad⟩ :=
    exists_cutoffs_card_not_goodFactorizationInput_lt (show 0 < ε / 2 by positivity)
  have hmiddle := eventually_card_truncated_preimage_le_of_divisorGap hC L K Nat.sqrt
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hδ hgap hA
    (.of_forall fun X => Real.sqrt_eq_rpow X ▸ Real.nat_sqrt_le_real_sqrt)
    (show 0 < ε / 2 by positivity)
  filter_upwards [hbad, hmiddle, eventually_gt_atTop (0 : ℕ)] with X hbadX hm hX
  simp only [divisorGap_sqrt, and_true] at hm
  apply (div_lt_iff₀ (Nat.cast_pos.mpr hX : 0 < (X : ℝ))).2 (hm.trans_lt ?_)
  linarith

/-- In particular, an eventual cube-root bound on the target count suffices. -/
theorem preimage_hasDensity_zero_of_cube_root {A : Set ℕ}
    (hA : ∀ᶠ t : ℕ in atTop, (Nat.count (· ∈ A) t : ℝ) ≤ (t : ℝ) ^ (1 / 3 : ℝ)) :
    {n : ℕ | s n ∈ A}.HasDensity 0 :=
  preimage_hasDensity_zero_of_exponent_lt_half (by norm_num) hA

end ErdosSwarm.Erdos955
