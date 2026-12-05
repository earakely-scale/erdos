import ErdosSwarm.Erdos955SmoothNumbers

/-!
# A finite tuple cover for the divisor window in Erdős problem 955

Given a divisor in the window, mark a large prime on each side of the
factorization. Removing the marked primes gives a cofactor `m`. The large
prime factors of `m` determine a finite list of possible products `v`.
The count in equations (7)–(10) of `experiments/erdos955/divisor-window/NOTES.md`
enumerates `m, v, p, q` in that order.
-/

namespace ErdosSwarm.Erdos955

open Finset

/-- The distinct prime divisors of `m` strictly above `Y`. -/
def largePrimeFactors (Y m : ℕ) : Finset ℕ := m.primeFactors.filter (Y < ·)

/-- The count `w_Y(m)` of distinct large prime divisors. -/
abbrev largePrimeCount (Y m : ℕ) : ℕ := (largePrimeFactors Y m).card

/-- All products of subsets of the large prime factors, including the empty product. -/
def largePrimeProducts (Y m : ℕ) : Finset ℕ :=
  (largePrimeFactors Y m).powerset.image fun T => ∏ r ∈ T, r

theorem largePrimeFactors_subset_of_dvd {Y a m : ℕ} (ham : a ∣ m) (hm : 0 < m) :
    largePrimeFactors Y a ⊆ largePrimeFactors Y m :=
  filter_subset_filter _ (Nat.primeFactors_mono ham hm.ne')

theorem pos_of_mem_largePrimeProducts {Y m v : ℕ} (hv : v ∈ largePrimeProducts Y m) : 0 < v := by
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hv
  exact prod_pos fun r hr =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_powerset.mp hT hr)).1).pos

theorem card_largePrimeProducts_le {Y m k : ℕ} (h : largePrimeCount Y m ≤ k) :
    (largePrimeProducts Y m).card ≤ 2 ^ k := calc
  _ ≤ (largePrimeFactors Y m).powerset.card := card_image_le
  _ = 2 ^ largePrimeCount Y m := card_powerset _
  _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h

/-- When no prime above the cutoff divides `a` twice, its large part is a
product of distinct primes. The small part retains its full multiplicities. -/
theorem smallPrimePart_mul_prod_largePrimeFactors {Y a : ℕ} (ha : 0 < a)
    (hsq : ∀ r : ℕ, r.Prime → Y < r → ¬r ^ 2 ∣ a) :
    smallPrimePart Y a * (∏ r ∈ largePrimeFactors Y a, r) = a := by
  have hsmall : (∏ r ∈ a.primeFactors.filter (· ≤ Y), r ^ a.factorization r) =
      smallPrimePart Y a := by
    apply prod_subset
    · intro r hr
      obtain ⟨hr, hrY⟩ := mem_filter.mp hr
      exact Nat.mem_primesLE.mpr ⟨hrY, Nat.prime_of_mem_primeFactors hr⟩
    · intro r hr h
      obtain ⟨hrY, hprime⟩ := Nat.mem_primesLE.mp hr
      have hnd : ¬r ∣ a := fun hd =>
        h (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hd, ha.ne'⟩, hrY⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd hnd]
  have hlarge : (∏ r ∈ largePrimeFactors Y a, r ^ a.factorization r) =
      ∏ r ∈ largePrimeFactors Y a, r := by
    apply prod_congr rfl
    intro r hr
    obtain ⟨hr, hYr⟩ := mem_filter.mp hr
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hr
    have hpos := hprime.factorization_pos_of_dvd ha.ne' hdvd
    have hlt := mt (hprime.pow_dvd_iff_le_factorization (k := 2) ha.ne').2 (hsq r hprime hYr)
    simp [show a.factorization r = 1 by omega]
  rw [← hsmall, ← hlarge]
  calc
    _ = ∏ r ∈ a.primeFactors, r ^ a.factorization r := by
      simpa only [largePrimeFactors, not_le] using
        prod_filter_mul_prod_filter_not a.primeFactors (· ≤ Y) (fun r => r ^ a.factorization r)
    _ = a := (Nat.prod_primeFactors_pow_factorization ha.ne').symm

/-- Ordered choices of the cofactor, a product from its large prime divisors,
and two marked primes. Each successive upper bound uses only earlier choices. -/
def divisorWindowTuples (X A B Y Z S k : ℕ) : Finset ((_ : ℕ) × (_ : ℕ) × (_ : ℕ) × ℕ) :=
  ((Ioc 0 X).filter (fun m => largePrimeCount Y m ≤ k)).sigma fun m =>
    (largePrimeProducts Y m).sigma fun v =>
      ((Ioc Z (B / v)).filter (fun p => p.Prime ∧ A < p * v * S)).sigma fun p =>
        (Ioc Z (X / (m * p))).filter Nat.Prime

theorem mem_divisorWindowTuples {X A B Y Z S k m v p q : ℕ} :
    ⟨m, v, p, q⟩ ∈ divisorWindowTuples X A B Y Z S k ↔
      0 < m ∧ m ≤ X ∧ largePrimeCount Y m ≤ k ∧ v ∈ largePrimeProducts Y m ∧
      p.Prime ∧ Z < p ∧ A < p * v * S ∧ p * v ≤ B ∧ q.Prime ∧ Z < q ∧ m * p * q ≤ X := by
  simp only [divisorWindowTuples, mem_sigma, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hm, hmX⟩, hk⟩, hv, ⟨⟨hZp, hBp⟩, hp, hA⟩, ⟨hZq, hXq⟩, hq⟩
    refine ⟨hm, hmX, hk, hv, hp, hZp, hA, (Nat.le_div_iff_mul_le
      (pos_of_mem_largePrimeProducts hv)).mp hBp, hq, hZq, ?_⟩
    simpa only [Nat.mul_comm q] using (Nat.le_div_iff_mul_le (Nat.mul_pos hm hp.pos)).mp hXq
  · rintro ⟨hm, hmX, hk, hv, hp, hZp, hA, hpv, hq, hZq, hmpq⟩
    exact ⟨⟨⟨hm, hmX⟩, hk⟩, hv, ⟨⟨hZp, (Nat.le_div_iff_mul_le
      (pos_of_mem_largePrimeProducts hv)).mpr hpv⟩, hp, hA⟩,
      ⟨hZq, (Nat.le_div_iff_mul_le (Nat.mul_pos hm hp.pos)).mpr (by rwa [Nat.mul_comm q])⟩, hq⟩

/-- The tuple cardinality is the iterated count used when summing first over `q`. -/
theorem card_divisorWindowTuples (X A B Y Z S k : ℕ) :
    (divisorWindowTuples X A B Y Z S k).card =
      ∑ m ∈ (Ioc 0 X).filter (fun m => largePrimeCount Y m ≤ k),
        ∑ v ∈ largePrimeProducts Y m,
          ∑ p ∈ (Ioc Z (B / v)).filter (fun p => p.Prime ∧ A < p * v * S),
            ((Ioc Z (X / (m * p))).filter Nat.Prime).card := by
  simp only [divisorWindowTuples, card_sigma]

/-- Each divisor in the window supplies a tuple. The primes divide opposite
sides of `d * (n / d)`, and `u` is the small-prime part of `d / p`. -/
theorem exists_divisorWindowTuple {X A B Y Z S M k n d : ℕ}
    (hYZ : Y ≤ Z) (hMA : M ≤ A) (hn : n ∈ Ioc 0 X) (hsize : M * B < n)
    (hZ : smallPrimePart Z n ≤ M) (hY : smallPrimePart Y n ≤ S)
    (hk : largePrimeCount Y n ≤ k) (hsq : ∀ r : ℕ, r.Prime → Y < r → ¬r ^ 2 ∣ n)
    (hdn : d ∣ n) (hd : d ∈ Ioc A B) :
    ∃ m v p q u : ℕ, ⟨m, v, p, q⟩ ∈ divisorWindowTuples X A B Y Z S k ∧
      n = m * p * q ∧ d = p * u * v ∧ p ∣ d ∧ q ∣ n / d ∧ p ≠ q ∧
      u = smallPrimePart Y (d / p) ∧ 1 ≤ u ∧ u ≤ S := by
  obtain ⟨hn₀, hnX⟩ := mem_Ioc.mp hn
  obtain ⟨hAd, hdB⟩ := mem_Ioc.mp hd
  have hde := Nat.mul_div_cancel' hdn
  have he : M < n / d := by
    by_contra! h
    exact hsize.not_ge (calc
      n = d * (n / d) := hde.symm
      _ ≤ B * M := Nat.mul_le_mul hdB h
      _ = M * B := Nat.mul_comm ..)
  obtain ⟨p, hp, hpd, hZp⟩ := exists_prime_dvd_of_smallPrimePart_lt hdn hn₀
    ((hZ.trans hMA).trans_lt hAd)
  obtain ⟨q, hq, hqe, hZq⟩ := exists_prime_dvd_of_smallPrimePart_lt (Nat.div_dvd_of_dvd hdn)
    hn₀ (hZ.trans_lt he)
  obtain ⟨a, hda⟩ := hpd
  obtain ⟨b, heb⟩ := hqe
  let m := a * b
  have hnprod : n = m * p * q := calc
    n = d * (n / d) := hde.symm
    _ = (p * a) * (q * b) := congrArg₂ (· * ·) hda heb
    _ = m * p * q := by dsimp [m]; ac_rfl
  have hmn : m ∣ n := ⟨p * q, hnprod.trans (Nat.mul_assoc ..)⟩
  have hm := Nat.pos_of_dvd_of_pos hmn hn₀
  have ham : a ∣ m := Nat.dvd_mul_right a b
  have han := ham.trans hmn
  have hpq : p ≠ q := by
    intro heq
    apply hsq p hp (hYZ.trans_lt hZp)
    exact ⟨m, by rw [hnprod, ← heq, pow_two]; ac_rfl⟩
  let u := smallPrimePart Y a
  let v := ∏ r ∈ largePrimeFactors Y a, r
  have huv : u * v = a := smallPrimePart_mul_prod_largePrimeFactors
    (Nat.pos_of_dvd_of_pos han hn₀) (fun r hr hYr h₂ => hsq r hr hYr (h₂.trans han))
  have hv : v ∈ largePrimeProducts Y m := mem_image.mpr ⟨largePrimeFactors Y a,
    mem_powerset.mpr (largePrimeFactors_subset_of_dvd ham hm), rfl⟩
  have hu₀ := smallPrimePart_pos Y a
  have huS : u ≤ S := (Nat.le_of_dvd (smallPrimePart_pos Y n)
    (smallPrimePart_dvd_of_dvd han hn₀)).trans hY
  have hdprod : d = p * u * v := calc
    d = p * a := hda
    _ = p * (u * v) := congrArg (p * ·) huv.symm
    _ = p * u * v := (Nat.mul_assoc ..).symm
  have hdvu : d = p * v * u := hdprod.trans (by ac_rfl)
  rw [hdvu] at hAd hdB
  have ht : ⟨m, v, p, q⟩ ∈ divisorWindowTuples X A B Y Z S k := by
    apply mem_divisorWindowTuples.mpr
    exact ⟨hm, (Nat.le_of_dvd hn₀ hmn).trans hnX,
      (card_le_card (largePrimeFactors_subset_of_dvd hmn hn₀)).trans hk, hv, hp, hZp,
      hAd.trans_le (Nat.mul_le_mul_left _ huS), (Nat.le_mul_of_pos_right (p * v) hu₀).trans hdB,
      hq, hZq, hnprod ▸ hnX⟩
  refine ⟨m, v, p, q, u, ht, hnprod, hdprod, ⟨a, hda⟩, ⟨b, heb⟩, hpq, ?_, hu₀, huS⟩
  rw [hda, Nat.mul_div_cancel_left a hp.pos]

/-- Positive inputs with an eligible divisor. Both the square test and the
divisor search range over finite sets attached to the input. -/
def goodDivisorWindowInputs (X A B Y Z S M k : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun n =>
    M * B < n ∧ smallPrimePart Z n ≤ M ∧ smallPrimePart Y n ≤ S ∧
    largePrimeCount Y n ≤ k ∧ (∀ r ∈ largePrimeFactors Y n, ¬r ^ 2 ∣ n) ∧
    ∃ d ∈ n.divisors, d ∈ Ioc A B

theorem mem_goodDivisorWindowInputs {X A B Y Z S M k n : ℕ} :
    n ∈ goodDivisorWindowInputs X A B Y Z S M k ↔
      n ∈ Ioc 0 X ∧ M * B < n ∧ smallPrimePart Z n ≤ M ∧ smallPrimePart Y n ≤ S ∧
      largePrimeCount Y n ≤ k ∧ (∀ r : ℕ, r.Prime → Y < r → ¬r ^ 2 ∣ n) ∧
      ∃ d : ℕ, d ∣ n ∧ d ∈ Ioc A B := by
  rw [goodDivisorWindowInputs, mem_filter]
  constructor
  · rintro ⟨hn, hsize, hZ, hY, hk, hsq, d, hdn, hd⟩
    refine ⟨hn, hsize, hZ, hY, hk, ?_, d, (Nat.mem_divisors.mp hdn).1, hd⟩
    intro r hr hYr h₂
    have hrn := (dvd_pow_self r (by decide : 2 ≠ 0)).trans h₂
    exact hsq r (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hr, hrn, (mem_Ioc.mp hn).1.ne'⟩, hYr⟩) h₂
  · rintro ⟨hn, hsize, hZ, hY, hk, hsq, d, hdn, hd⟩
    refine ⟨hn, hsize, hZ, hY, hk, ?_, d, Nat.mem_divisors.mpr ⟨hdn, (mem_Ioc.mp hn).1.ne'⟩, hd⟩
    intro r hr
    obtain ⟨hr, hYr⟩ := mem_filter.mp hr
    exact hsq r (Nat.prime_of_mem_primeFactors hr) hYr

/-- Recovering the input as `m*p*q` counts it once even when it admits several
divisors or several choices of marked primes. -/
theorem goodDivisorWindowInputs_subset_image {X A B Y Z S M k : ℕ} (hYZ : Y ≤ Z) (hMA : M ≤ A) :
    goodDivisorWindowInputs X A B Y Z S M k ⊆
      (divisorWindowTuples X A B Y Z S k).image (fun ⟨m, _, p, q⟩ => m * p * q) := by
  intro n hn
  obtain ⟨hn, hsize, hZ, hY, hk, hsq, d, hdn, hd⟩ := mem_goodDivisorWindowInputs.mp hn
  obtain ⟨m, v, p, q, _, ht, hprod, _⟩ :=
    exists_divisorWindowTuple hYZ hMA hn hsize hZ hY hk hsq hdn hd
  exact mem_image.mpr ⟨⟨m, v, p, q⟩, ht, hprod.symm⟩

/-- The number of distinct eligible inputs is at most the number of ordered tuples. -/
theorem card_goodDivisorWindowInputs_le {X A B Y Z S M k : ℕ} (hYZ : Y ≤ Z) (hMA : M ≤ A) :
    (goodDivisorWindowInputs X A B Y Z S M k).card ≤ (divisorWindowTuples X A B Y Z S k).card :=
  (card_le_card (goodDivisorWindowInputs_subset_image hYZ hMA)).trans card_image_le

end ErdosSwarm.Erdos955
