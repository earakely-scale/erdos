import ErdosSwarm.Erdos955
import ErdosSwarm.Erdos955PrimeDivisorSieve
import ErdosSwarm.Erdos955SmoothNumbers

/-!
# A maximal coprime factorization for aliquot preimages

Outside a set of arbitrarily small proportion, an integer has a bounded prime divisor
of exponent one, and every square dividing it has bounded base. Choose the largest
unitary divisor containing this prime that is at most the square root of the cutoff.
Moving a full prime power out of its cofactor bounds each proper divisor of the cofactor.
For the application to aliquot preimages, see §2 of Pollack, Pomerance and Thompson,
[*Divisor-sum fibers*](https://arxiv.org/abs/1706.03120).
-/

namespace ErdosSwarm.Erdos955

open Finset Filter
open _root_.Erdos955 (s)

/-- Two conditions on a positive input for the maximal coprime factorization. -/
def GoodFactorizationInput (L K n : ℕ) : Prop :=
  (∃ p : ℕ, p.Prime ∧ p ≤ L ∧ p ∣ n ∧ ¬p ^ 2 ∣ n) ∧
    ∀ t : ℕ, t ^ 2 ∣ n → t ≤ K

open scoped Classical in
/-- For fixed cutoffs chosen from `η`, fewer than `η * X` positive inputs up to `X`
eventually fail the two conditions. The square bases can be composite. -/
theorem exists_cutoffs_card_not_goodFactorizationInput_lt {η : ℝ} (hη : 0 < η) :
    ∃ L ≥ 2, ∃ K ≥ 1, ∀ᶠ X : ℕ in atTop,
      (((Ioc 0 X).filter fun n => ¬GoodFactorizationInput L K n).card : ℝ) < η * X := by
  have htail (Y : ℕ) (T : ℝ) : ∃ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ Y < p) ∧ T < ∑ p ∈ S, (p : ℝ)⁻¹ := by
    obtain ⟨S, hS, hsum⟩ := exists_finset_prime_reciprocals_in_residueClass_gt
      (m := 1) (a := 1) (by decide) isUnit_one Y T
    exact ⟨S, fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩, hsum⟩
  obtain ⟨S, hS, δ, hδ, hden⟩ := exists_finset_no_prime_divides_once_density_lt
    (P := {p : ℕ | p.Prime}) (fun _ hp => hp) htail 0 (show 0 < η / 4 by positivity)
  let B : Set ℕ := {n | ∀ p ∈ S, p ∣ n → p ^ 2 ∣ n}
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hden.eventually_lt_const hδ)
  let L := max 2 (S.sup id)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / η)
  have hKr : (0 : ℝ) < K := (show 0 < 2 / η by positivity).trans hK
  have hKpos : 0 < K := Nat.cast_pos.mp hKr
  have hinv : 1 / (K : ℝ) ≤ η / 2 := by
    apply (div_le_iff₀ hKr).mpr
    linarith [(div_lt_iff₀ hη).mp hK]
  refine ⟨L, le_max_left _ _, K, hKpos, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop K] with X hNX hKX
  have hB := hN (X + 1) (by omega)
  change B.partialDensity Set.univ (X + 1) < η / 4 at hB
  rw [partialDensity_eq_filter] at hB
  let unsieved := (range (X + 1)).filter (· ∈ B)
  have hBX : (unsieved.card : ℝ) < η / 4 * ↑(X + 1) :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < ↑(X + 1))).mp hB
  have hfirst : (unsieved.card : ℝ) < η / 2 * X := by
    apply hBX.trans_le
    push_cast
    have hX : (1 : ℝ) ≤ X := by exact_mod_cast hKpos.trans_le hKX
    calc
      _ ≤ η / 4 * (2 * X) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hsecond : ((largeSquareInputs X K).card : ℝ) ≤ η / 2 * X := calc
    _ ≤ (X : ℝ) / K := card_largeSquareInputs_le hKpos hKX
    _ = 1 / (K : ℝ) * X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg X)
  have hsub : ((Ioc 0 X).filter fun n => ¬GoodFactorizationInput L K n) ⊆
      unsieved ∪ largeSquareInputs X K := by
    intro n hn
    obtain ⟨hnX, hbad⟩ := mem_filter.mp hn
    by_cases hsquares : ∀ t : ℕ, t ^ 2 ∣ n → t ≤ K
    · apply mem_union_left
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hnX).2), ?_⟩
      intro p hp hpn
      by_contra hpsq
      have hpL : p ≤ L := (le_sup (f := id) hp).trans (le_max_right _ _)
      exact hbad ⟨⟨p, (hS p hp).1, hpL, hpn, hpsq⟩, hsquares⟩
    · push Not at hsquares
      obtain ⟨t, ht, hKt⟩ := hsquares
      exact mem_union_right _ (mem_largeSquareInputs.mpr ⟨hnX, t, hKt, ht⟩)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  calc
    _ ≤ (unsieved.card : ℝ) + (largeSquareInputs X K).card := by exact_mod_cast hcard
    _ < η * X := by linarith

/-- Unitary divisors of `n` up to `D` that are divisible by `p`. -/
def unitaryDivisorsContaining (n p D : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => p ∣ d ∧ d ≤ D ∧ d.Coprime (n / d)

theorem mem_unitaryDivisorsContaining {n p D d : ℕ} (hn : n ≠ 0) :
    d ∈ unitaryDivisorsContaining n p D ↔
      p ∣ d ∧ d ≤ D ∧ ∃ e : ℕ, n = d * e ∧ d.Coprime e := by
  simp only [unitaryDivisorsContaining, mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdvd, _⟩, hp, hd, hcop⟩
    exact ⟨hp, hd, n / d, (Nat.mul_div_cancel' hdvd).symm, hcop⟩
  · rintro ⟨hp, hd, e, rfl, hcop⟩
    exact ⟨⟨dvd_mul_right _ _, hn⟩, hp, hd, by
      rwa [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (Nat.mul_ne_zero_iff.mp hn).1)]⟩

/-- Every divisor of `n` at most `⌊√X⌋` is at most `D`. -/
def DivisorGap (X D n : ℕ) : Prop :=
  ∀ b : ℕ, b ∣ n → b ≤ X.sqrt → b ≤ D

@[simp] theorem divisorGap_sqrt (X n : ℕ) : DivisorGap X X.sqrt n :=
  fun _ _ hb => hb

/-- Transferring the entire `q`-power of `e` to a greatest admissible `d` leaves
a divisor at most `⌊√X⌋`, hence at most `D`. The square-base bound controls the rest of `e / q`. -/
private theorem div_prime_le_of_greatest {X D n p K d e q : ℕ} (hn : 0 < n) (hnX : n ≤ X)
    (hde : n = d * e) (hcop : d.Coprime e) (hpd : p ∣ d)
    (hmax : IsGreatest (unitaryDivisorsContaining n p X.sqrt : Set ℕ) d)
    (hsquares : ∀ t : ℕ, t ^ 2 ∣ n → t ≤ K) (hgap : DivisorGap X D n)
    (hq : q.Prime) (hqe : q ∣ e) : e / q ≤ K ^ 2 * D := by
  have hne : d * e ≠ 0 := hde ▸ hn.ne'
  obtain ⟨hd0, he0⟩ := Nat.mul_ne_zero_iff.mp hne
  let v := e.factorization q
  let b := ordCompl[q] e
  have hsplit : q ^ v * b = e := Nat.ordProj_mul_ordCompl_eq_self e q
  have hprod : n = (d * q ^ v) * b := by rw [mul_assoc, hsplit, hde]
  have hqpow : 1 < q ^ v := hq.one_lt.trans_le <|
    Nat.le_of_dvd (Nat.ordProj_pos e q) (Nat.dvd_ordProj_of_dvd he0 hq hqe)
  have hcompl : b ≤ X.sqrt := by
    rcases Nat.le_sqrt_of_eq_mul hprod with hsmall | hb
    · have hc : (d * q ^ v).Coprime b :=
        (hcop.of_dvd_right (Nat.ordCompl_dvd e q)).mul_left ((Nat.coprime_ordCompl hq he0).pow_left v)
      have hmem := (mem_unitaryDivisorsContaining hn.ne').mpr
        ⟨dvd_mul_of_dvd_left hpd (q ^ v), hsmall.trans (Nat.sqrt_le_sqrt hnX), b, hprod, hc⟩
      exact ((lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hd0) hqpow).not_ge (hmax.2 hmem)).elim
    · exact hb.trans (Nat.sqrt_le_sqrt hnX)
  have hen : e ∣ n := ⟨d, hde.trans (mul_comm _ _)⟩
  have hhalf : q ^ (v / 2) ≤ K := by
    apply hsquares
    rw [← pow_mul]
    exact (pow_dvd_pow q (by omega : v / 2 * 2 ≤ v)).trans ((Nat.ordProj_dvd e q).trans hen)
  have hpow : q ^ (v - 1) ≤ K ^ 2 := calc
    _ ≤ q ^ (v / 2 * 2) := Nat.pow_le_pow_right hq.pos (by omega)
    _ = (q ^ (v / 2)) ^ 2 := pow_mul q _ _
    _ ≤ _ := Nat.pow_le_pow_left hhalf 2
  have hv : 1 ≤ v := (hq.dvd_iff_one_le_factorization he0).mp hqe
  have he : e = (q ^ (v - 1) * b) * q := calc
    _ = q ^ v * b := hsplit.symm
    _ = (q ^ (v - 1) * q) * b := by rw [← pow_succ, Nat.sub_add_cancel hv]
    _ = _ := by ac_rfl
  calc
    e / q = q ^ (v - 1) * b := (congrArg (· / q) he).trans (Nat.mul_div_cancel _ hq.pos)
    _ ≤ _ := Nat.mul_le_mul hpow (hgap b ((Nat.ordCompl_dvd e q).trans hen) hcompl)

/-- The greatest unitary divisor up to `⌊√X⌋` containing the given prime is at most `D`
under the divisor gap. Each proper divisor of its cofactor is then at most `K²D`. -/
theorem exists_maximal_coprime_factorization_of_divisorGap {X D n L K p : ℕ}
    (hn : 0 < n) (hnX : n ≤ X) (hLX : L ^ 2 ≤ X) (hp : p.Prime) (hpL : p ≤ L)
    (hpn : p ∣ n) (hp2 : ¬p ^ 2 ∣ n) (hsquares : ∀ t : ℕ, t ^ 2 ∣ n → t ≤ K)
    (hgap : DivisorGap X D n) :
    ∃ d e : ℕ, n = d * e ∧ d.Coprime e ∧ p ∣ d ∧ 1 < d ∧ d ≤ D ∧
      d ≤ L * s d ∧ s e ≤ K ^ 2 * D * e.divisors.card ∧
      IsGreatest (unitaryDivisorsContaining n p X.sqrt : Set ℕ) d := by
  let S := unitaryDivisorsContaining n p X.sqrt
  have hpS : p ∈ S := by
    obtain ⟨k, hpk⟩ := hpn
    apply (mem_unitaryDivisorsContaining hn.ne').mpr
    refine ⟨dvd_rfl, hpL.trans (Nat.le_sqrt'.mpr hLX), k, hpk, hp.coprime_iff_not_dvd.mpr ?_⟩
    intro hdvd
    exact hp2 (by rw [hpk, pow_two]; exact Nat.mul_dvd_mul_left p hdvd)
  let d := S.max' ⟨p, hpS⟩
  have hmax : IsGreatest (S : Set ℕ) d := S.isGreatest_max' _
  obtain ⟨hpd, hdX, e, hde, hcop⟩ := (mem_unitaryDivisorsContaining hn.ne').mp hmax.1
  have hd : 1 < d := hp.one_lt.trans_le (hmax.2 hpS)
  have hsd : d ≤ L * s d := by
    obtain ⟨a, ha⟩ := hpd
    have ha' : a ∈ d.properDivisors := (Nat.mem_properDivisors_iff_exists (by omega)).mpr
      ⟨p, hp.one_lt, ha.trans (mul_comm _ _)⟩
    have has : a ≤ s d := by
      rw [s_eq_sum_properDivisors]
      exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha'
    exact ha.le.trans (Nat.mul_le_mul hpL has)
  refine ⟨d, e, hde, hcop, hpd, hd, hgap d ⟨e, hde⟩ hdX, hsd, ?_, hmax⟩
  have he0 : e ≠ 0 := (Nat.mul_ne_zero_iff.mp (hde ▸ hn.ne')).2
  have hbound (u : ℕ) (hu : u ∈ e.properDivisors) : u ≤ K ^ 2 * D := by
    obtain ⟨k, hk, hek⟩ := (Nat.mem_properDivisors_iff_exists he0).mp hu
    obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk.ne'
    have hqe : q ∣ e := hqk.trans ⟨u, hek.trans (mul_comm _ _)⟩
    apply le_trans _ (div_prime_le_of_greatest hn hnX hde hcop hpd hmax hsquares hgap hq hqe)
    exact (Nat.le_div_iff_mul_le hq.pos).mpr
      ((Nat.mul_le_mul_left u (Nat.le_of_dvd (by omega) hqk)).trans_eq hek.symm)
  rw [s_eq_sum_properDivisors]
  calc
    _ ≤ e.properDivisors.card • (K ^ 2 * D) := sum_le_card_nsmul _ id _ hbound
    _ ≤ _ := by
      simp only [nsmul_eq_mul, Nat.cast_id]
      rw [mul_comm e.properDivisors.card]
      exact Nat.mul_le_mul_left _ (card_le_card Nat.properDivisors_subset_divisors)

/-- For each eligible prime, choose the greatest unitary divisor containing it up to
`⌊√X⌋`. The two aliquot bounds hold also when its complementary factor is one. -/
theorem exists_maximal_coprime_factorization {X n L K p : ℕ}
    (hn : 0 < n) (hnX : n ≤ X) (hLX : L ^ 2 ≤ X) (hp : p.Prime) (hpL : p ≤ L)
    (hpn : p ∣ n) (hp2 : ¬p ^ 2 ∣ n) (hsquares : ∀ t : ℕ, t ^ 2 ∣ n → t ≤ K) :
    ∃ d e : ℕ, n = d * e ∧ d.Coprime e ∧ p ∣ d ∧ 1 < d ∧ d ≤ X.sqrt ∧
      d ≤ L * s d ∧ (s e : ℝ) ≤ (K : ℝ) ^ 2 * Real.sqrt X * e.divisors.card ∧
      IsGreatest (unitaryDivisorsContaining n p X.sqrt : Set ℕ) d := by
  obtain ⟨d, e, hde, hcop, hpd, hd, hdX, hsd, hsum, hmax⟩ :=
    exists_maximal_coprime_factorization_of_divisorGap hn hnX hLX hp hpL hpn hp2 hsquares
      (divisorGap_sqrt X n)
  refine ⟨d, e, hde, hcop, hpd, hd, hdX, hsd, ?_, hmax⟩
  calc
    (s e : ℝ) ≤ (K : ℝ) ^ 2 * X.sqrt * e.divisors.card := by exact_mod_cast hsum
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (sq_nonneg (K : ℝ))) (Nat.cast_nonneg _)

end ErdosSwarm.Erdos955
