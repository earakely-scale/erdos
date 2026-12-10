import Mathlib
import FormalConjectures.ErdosProblems.«961»
import FormalConjectures.ErdosProblems.«683»

/-!
# The Sylvester–Schur theorem (Erdős 1934)

For `0 < k` and `2k ≤ n`, some prime `p > k` divides `C(n, k)`. Equivalently, `k` consecutive
integers above `k` contain one with a prime factor `> k`. This gives the Formal Conjectures
statements `erdos_961.sylvester_schur`, `erdos_961.variants.well_defined` and
`erdos_683.variant.sylvester_schur`.

Proof. Suppose every prime factor of `C(n,k)` is `≤ k` (hypothesis `H`).
* `n ≥ 14k`, `k < 400`: `n^k ≤ k^k C(n,k) ≤ k^k n^{π k}`, with `π` evaluated at 20 checkpoints.
* `n ≥ 100k`, `400 ≤ k ≤ 9000`: the same with the 6-wheel bound `3 π k ≤ k + 9`.
* `n ≥ 100k`, `k ≥ 9000`: the same with `π k ≤ √k + 2 log 4 · k / log k` (from `primorial ≤ 4^k`).
* `3k ≤ n < 100k`, `k ≥ 400`: `(2n)^k ≤ 3 k^k C(n,k)` against `C(n,k) ≤ n^{π √n} 4^k`, in three
  windows, each closed by concavity of `√x log x` and two numeric checkpoints.
* `2k ≤ n < 3k`, `n ≥ 972`: primes in `(n/3, k]` do not divide `C(n,k)`, so `C(n,k) ≤ n^{π √n} 4^{n/3}`
  against `6^{n/3} ≤ 3 C(n,k)`.
* `127 ≤ n < 5600`, `n < 14k`: a ladder of 57 primes puts a prime in `[n - n/14, n] ⊆ (n-k, n]`.
* `n < 127`, `n < 14k`: a kernel-checked witness table (`decide +kernel`, no `native_decide`).
-/

namespace ErdosSwarm.Erdos961

open Nat Finset


/-- Under "all prime factors ≤ B", the binomial coefficient is a product over primes ≤ B. -/
theorem choose_eq_prod_filter {n k B : ℕ} (hkn : k ≤ n)
    (hB : ∀ p, p.Prime → p ∣ n.choose k → p ≤ B) :
    n.choose k = ∏ p ∈ (range (n + 1)).filter (fun p => p.Prime ∧ p ≤ B),
      p ^ (n.choose k).factorization p := by
  rw [Finset.prod_filter_of_ne, prod_pow_factorization_choose n k hkn]
  intro p _ hp
  have hf : (n.choose k).factorization p ≠ 0 := by
    intro h; rw [h, pow_zero] at hp; exact hp rfl
  have hpr : p.Prime := by
    by_contra h; exact hf (factorization_eq_zero_of_not_prime _ h)
  exact ⟨hpr, hB p hpr (Nat.dvd_of_factorization_pos hf)⟩

theorem card_filter_prime_le {n B : ℕ} :
    ((range (n + 1)).filter (fun p => p.Prime ∧ p ≤ B)).card ≤ primeCounting B := by
  rw [← primesLE_card_eq_primeCounting]
  apply card_le_card
  intro p hp
  simp only [mem_filter, mem_range] at hp
  simp [primesLE, primesBelow, hp.2.1, Nat.lt_succ_of_le hp.2.2]

/-- U1. -/
theorem choose_le_pow_primeCounting {n k B : ℕ} (hkn : k ≤ n) (hn : 0 < n)
    (hB : ∀ p, p.Prime → p ∣ n.choose k → p ≤ B) :
    n.choose k ≤ n ^ primeCounting B := by
  rw [choose_eq_prod_filter hkn hB]
  calc _ ≤ ∏ _p ∈ (range (n + 1)).filter (fun p => p.Prime ∧ p ≤ B), n :=
        prod_le_prod' fun p _ => pow_factorization_choose_le hn
    _ = n ^ ((range (n + 1)).filter (fun p => p.Prime ∧ p ≤ B)).card := prod_const n
    _ ≤ n ^ primeCounting B := Nat.pow_le_pow_right hn card_filter_prime_le

/-- U2. -/
theorem choose_le_sqrt_mul_four_pow {n k B : ℕ} (hkn : k ≤ n) (hn : 0 < n)
    (hB : ∀ p, p.Prime → p ∣ n.choose k → p ≤ B) :
    n.choose k ≤ n ^ primeCounting (Nat.sqrt n) * 4 ^ B := by
  rw [choose_eq_prod_filter hkn hB,
    ← prod_filter_mul_prod_filter_not _ (· ≤ Nat.sqrt n)]
  apply Nat.mul_le_mul
  · rw [filter_filter]
    calc _ ≤ ∏ _p ∈ (range (n + 1)).filter (fun p => (p.Prime ∧ p ≤ B) ∧ p ≤ Nat.sqrt n), n :=
          prod_le_prod' fun p _ => pow_factorization_choose_le hn
      _ = n ^ ((range (n + 1)).filter
            (fun p => (p.Prime ∧ p ≤ B) ∧ p ≤ Nat.sqrt n)).card := prod_const n
      _ ≤ n ^ primeCounting (Nat.sqrt n) := by
          apply Nat.pow_le_pow_right hn
          refine le_trans (card_le_card ?_) (card_filter_prime_le (n := n) (B := Nat.sqrt n))
          intro p hp
          simp only [mem_filter] at hp ⊢
          exact ⟨hp.1, hp.2.1.1, hp.2.2⟩
  · refine le_trans ?_ (primorial_le_four_pow B)
    rw [filter_filter]
    calc _ ≤ ∏ p ∈ (range (n + 1)).filter (fun p => (p.Prime ∧ p ≤ B) ∧ ¬ p ≤ Nat.sqrt n), p := by
          refine prod_le_prod' fun p hp => ?_
          simp only [mem_filter] at hp
          have h1 : (n.choose k).factorization p ≤ 1 :=
            factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hp.2.2))
          calc p ^ (n.choose k).factorization p ≤ p ^ 1 :=
                Nat.pow_le_pow_right hp.2.1.1.pos h1
            _ = p := pow_one p
      _ ≤ primorial B := by
          unfold primorial
          apply prod_le_prod_of_subset_of_one_le'
          · intro p hp
            simp only [mem_filter, mem_range] at hp ⊢
            exact ⟨Nat.lt_succ_of_le hp.2.1.2, hp.2.1.1⟩
          · intro p hp _
            simp only [mem_filter] at hp
            exact hp.2.one_lt.le

/-- L1: n^k ≤ k^k · C(n,k). -/
theorem pow_le_pow_mul_choose {n k : ℕ} (hkn : k ≤ n) : n ^ k ≤ k ^ k * n.choose k := by
  have hfact : k ! = ∏ i ∈ range k, (k - i) := by
    rw [factorial_eq_prod_range_add_one, ← prod_range_reflect]
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.mp hi; omega
  have key : n ^ k * k ! ≤ k ^ k * n.descFactorial k := by
    have h1 : n ^ k = ∏ _i ∈ range k, n := by rw [prod_const, card_range]
    have h2 : k ^ k = ∏ _i ∈ range k, k := by rw [prod_const, card_range]
    rw [descFactorial_eq_prod_range, hfact, h1, h2, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod' fun i hi => ?_
    have hi' := mem_range.mp hi
    have e1 : n * (k - i) = n * k - n * i := Nat.mul_sub n k i
    have e2 : k * (n - i) = k * n - k * i := Nat.mul_sub k n i
    have e3 : k * i ≤ n * i := Nat.mul_le_mul_right i hkn
    have e4 : n * k = k * n := Nat.mul_comm n k
    have e5 : n * i ≤ n * k := Nat.mul_le_mul_left n hi'.le
    omega
  rw [descFactorial_eq_factorial_mul_choose, ← mul_assoc, mul_comm _ (k !), mul_comm (k ^ k) (k !),
    mul_assoc] at key
  exact Nat.le_of_mul_le_mul_left key (factorial_pos k)

/-- L2: 6^m ≤ 3 · C(3m, m). -/
theorem six_pow_le_choose (m : ℕ) : 6 ^ m ≤ 3 * (3 * m).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.lt_or_ge m 4 with hm | hm
    · interval_cases m <;> decide
    · -- C(3m+3, m+1) * (m+1) * (2m+1) * (2m+2) = C(3m,m) * (3m+1)(3m+2)(3m+3)
      have hrec : (3 * (m + 1)).choose (m + 1) * ((m + 1) * (2 * m + 1) * (2 * m + 2)) =
          (3 * m).choose m * ((3 * m + 1) * (3 * m + 2) * (3 * m + 3)) := by
        have a1 : (3 * m).choose m * (3 * m + 1) = (3 * m + 1).choose m * (2 * m + 1) := by
          have := Nat.choose_mul_succ_eq (3 * m) m
          rwa [show 3 * m + 1 - m = 2 * m + 1 by omega] at this
        have a2 : (3 * m + 1).choose m * (3 * m + 2) = (3 * m + 2).choose m * (2 * m + 2) := by
          have := Nat.choose_mul_succ_eq (3 * m + 1) m
          rwa [show 3 * m + 1 + 1 - m = 2 * m + 2 by omega] at this
        have a3 : (3 * m + 2 + 1) * (3 * m + 2).choose m = (3 * m + 2 + 1).choose (m + 1) * (m + 1) :=
          Nat.add_one_mul_choose_eq (3 * m + 2) m
        rw [show 3 * (m + 1) = 3 * m + 2 + 1 by ring]
        calc (3 * m + 2 + 1).choose (m + 1) * ((m + 1) * (2 * m + 1) * (2 * m + 2))
            = ((3 * m + 2 + 1).choose (m + 1) * (m + 1)) * (2 * m + 1) * (2 * m + 2) := by ring
          _ = ((3 * m + 2 + 1) * (3 * m + 2).choose m) * (2 * m + 1) * (2 * m + 2) := by rw [a3]
          _ = (3 * m + 3) * (2 * m + 1) * ((3 * m + 2).choose m * (2 * m + 2)) := by ring
          _ = (3 * m + 3) * (2 * m + 1) * ((3 * m + 1).choose m * (3 * m + 2)) := by rw [a2]
          _ = (3 * m + 3) * (3 * m + 2) * ((3 * m + 1).choose m * (2 * m + 1)) := by ring
          _ = (3 * m + 3) * (3 * m + 2) * ((3 * m).choose m * (3 * m + 1)) := by rw [a1]
          _ = _ := by ring
      have hpos : 0 < (m + 1) * (2 * m + 1) * (2 * m + 2) := by positivity
      have h6 : 6 * ((m + 1) * (2 * m + 1) * (2 * m + 2)) ≤ (3 * m + 1) * (3 * m + 2) * (3 * m + 3) := by
        nlinarith
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc 6 ^ (m + 1) * ((m + 1) * (2 * m + 1) * (2 * m + 2))
          = 6 ^ m * (6 * ((m + 1) * (2 * m + 1) * (2 * m + 2))) := by ring
        _ ≤ 3 * (3 * m).choose m * ((3 * m + 1) * (3 * m + 2) * (3 * m + 3)) :=
            Nat.mul_le_mul ih h6
        _ = 3 * (3 * (m + 1)).choose (m + 1) * ((m + 1) * (2 * m + 1) * (2 * m + 2)) := by
            rw [mul_assoc, ← hrec]; ring

/-- L3 (general): for k ≤ a ≤ n, C(a,k) n^k ≤ a^k C(n,k). -/
theorem choose_mul_pow_le {a n k : ℕ} (hka : k ≤ a) (han : a ≤ n) :
    a.choose k * n ^ k ≤ a ^ k * n.choose k := by
  have key : a.descFactorial k * n ^ k ≤ a ^ k * n.descFactorial k := by
    have h1 : n ^ k = ∏ _i ∈ range k, n := by rw [prod_const, card_range]
    have h2 : a ^ k = ∏ _i ∈ range k, a := by rw [prod_const, card_range]
    rw [descFactorial_eq_prod_range, descFactorial_eq_prod_range, h1, h2, ← prod_mul_distrib,
      ← prod_mul_distrib]
    refine prod_le_prod' fun i hi => ?_
    have hi' := mem_range.mp hi
    have e1 : (a - i) * n = a * n - i * n := Nat.sub_mul a i n
    have e2 : a * (n - i) = a * n - a * i := Nat.mul_sub a n i
    have e3 : a * i ≤ n * i := Nat.mul_le_mul_right i han
    have e4 : i * n = n * i := Nat.mul_comm i n
    have e5 : a * i ≤ a * n := Nat.mul_le_mul_left a (by omega)
    omega
  rw [descFactorial_eq_factorial_mul_choose, descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_left_comm (a ^ k)] at key
  exact Nat.le_of_mul_le_mul_left key (factorial_pos k)

/-- L4: C(n, ·) is monotone below n/2. -/
theorem choose_le_choose_of_le_half {n m k : ℕ} (hmk : m ≤ k) (hk : k ≤ n / 2) :
    n.choose m ≤ n.choose k := by
  induction k, hmk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (choose_le_succ_of_lt_half_left (by omega))

/-- Window: for 2k ≤ n, every prime factor p ≤ k of C(n,k) with p ≠ 2 has 3p ≤ n. -/
theorem three_mul_le_of_dvd {n k p : ℕ} (hn : 2 * k ≤ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpk : p ≤ k) (hdvd : p ∣ n.choose k) : 3 * p ≤ n := by
  by_contra h
  have h0 := factorization_choose_of_lt_three_mul (n := n) hp2 hpk (by omega) (by omega)
  have hpos : 0 < (n.choose k).factorization p :=
    hp.factorization_pos_of_dvd (choose_pos (by omega)).ne' hdvd
  omega


theorem primeCounting_six : primeCounting 6 = 3 := by decide

theorem totient_six' : totient 6 = 2 := by decide

/-- P1: the 6-wheel bound, 3·π(x) ≤ x + 9. -/
theorem three_mul_primeCounting_le (x : ℕ) : 3 * primeCounting x ≤ x + 9 := by
  rcases Nat.lt_or_ge x 6 with hx | hx
  · have : primeCounting x ≤ primeCounting 6 := monotone_primeCounting hx.le
    rw [primeCounting_six] at this; omega
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hx
    have h := primeCounting_add_le (a := 6) (k := 6) (by norm_num) le_rfl n
    rw [primeCounting_six, totient_six'] at h
    omega


/-- The tail function `Real.log 3 + (√(b x)/3 + 3) Real.log (b x) - x Real.log c`. -/
noncomputable def tailF (b c x : ℝ) : ℝ := Real.log 3 + (√(b * x) / 3 + 3) * Real.log (b * x) - x * Real.log c

theorem tailF_concave {b c : ℝ} :
    ConcaveOn ℝ ((b • LinearMap.id : ℝ →ₗ[ℝ] ℝ) ⁻¹' Set.Ioi 1) (tailF b c) := by
  have h1 := strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap
    (b • LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have h2 := (strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ioi_subset_Ioi zero_le_one)
    (convex_Ioi 1)).comp_linearMap (b • LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have h3 : ConcaveOn ℝ ((b • LinearMap.id : ℝ →ₗ[ℝ] ℝ) ⁻¹' Set.Ioi 1)
      (fun x : ℝ => Real.log 3 - x * Real.log c) := by
    refine ⟨h1.1, fun x _ y _ a a' _ _ hab => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    have : a' = 1 - a := by linarith
    subst this; ring
  have := ((h1.smul (by norm_num : (0:ℝ) ≤ 1 / 3)).add (h2.smul (by norm_num : (0:ℝ) ≤ 3))).add h3
  refine this.congr fun x _ => ?_
  simp only [tailF, Function.comp, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
    Pi.add_apply]
  ring

theorem tailF_neg {b c x1 x2 x : ℝ} (hb : 0 < b) (hx1 : 1 < b * x1) (h12 : x1 < x2)
    (hx : x2 ≤ x) (h1 : 0 ≤ tailF b c x1) (h2 : tailF b c x2 < 0) : tailF b c x < 0 := by
  have hc := tailF_concave (b := b) (c := c)
  have hm1 : x1 ∈ (b • LinearMap.id : ℝ →ₗ[ℝ] ℝ) ⁻¹' Set.Ioi 1 := by
    simpa using hx1
  have hm : x ∈ (b • LinearMap.id : ℝ →ₗ[ℝ] ℝ) ⁻¹' Set.Ioi 1 := by
    show 1 < b * x; nlinarith
  exact lt_of_le_of_lt (hc.right_le_of_le_left'' hm1 hm h12 hx (h2.le.trans h1)) h2

theorem tailF_eq {b c x : ℝ} {s e N : ℕ} (_hc : 0 < c) (hs : 0 < s) (hbx : b * x = (s : ℝ) ^ 2)
    (he : (s : ℝ) / 3 + 3 = e) (hxN : x = N) :
    tailF b c x = Real.log (3 * ((s : ℝ) ^ 2) ^ e) - Real.log (c ^ N) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  unfold tailF
  rw [hbx, Real.sqrt_sq hs'.le, he, hxN, Real.log_mul (by norm_num) (by positivity)]
  simp only [Real.log_pow]

theorem tailF_lt_zero_of {b c x : ℝ} {s e N : ℕ} (hc : 0 < c) (hs : 0 < s)
    (hbx : b * x = (s : ℝ) ^ 2) (he : (s : ℝ) / 3 + 3 = e) (hxN : x = N)
    (h : (3 : ℝ) * ((s : ℝ) ^ 2) ^ e < c ^ N) : tailF b c x < 0 := by
  rw [tailF_eq hc hs hbx he hxN, sub_neg]
  exact Real.log_lt_log (by positivity) h

theorem tailF_nonneg_of {b c x : ℝ} {s e N : ℕ} (hc : 0 < c) (hs : 0 < s)
    (hbx : b * x = (s : ℝ) ^ 2) (he : (s : ℝ) / 3 + 3 = e) (hxN : x = N)
    (h : c ^ N ≤ (3 : ℝ) * ((s : ℝ) ^ 2) ^ e) : 0 ≤ tailF b c x := by
  rw [tailF_eq hc hs hbx he hxN, sub_nonneg]
  exact Real.log_le_log (by positivity) h

set_option exponentiation.threshold 2000 in
/-- Case C tail: for real x ≥ 324, tailF 4 (3/2) x < 0. -/
theorem tailC {x : ℝ} (hx : 324 ≤ x) : tailF 4 (3 / 2) x < 0 :=
  tailF_neg (x1 := 9) (x2 := 324) (by norm_num) (by norm_num) (by norm_num) hx
    (tailF_nonneg_of (s := 6) (e := 5) (N := 9) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
    (tailF_lt_zero_of (s := 36) (e := 15) (N := 324) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [div_pow, lt_div_iff₀ (by positivity)]; norm_num))


open Real in
/-- Case C: 2k ≤ n < 3k with n ≥ 972 is impossible when every prime factor of C(n,k) is ≤ k. -/
theorem caseC {n k : ℕ} (h2 : 2 * k ≤ n) (h3 : n < 3 * k) (hn : 972 ≤ n)
    (H : ∀ p, p.Prime → p ∣ n.choose k → p ≤ k) : False := by
  set m := n / 3 with hm_def
  have hm : 324 ≤ m := by omega
  have hB : ∀ p, p.Prime → p ∣ n.choose k → p ≤ m := by
    intro p hp hd
    rcases eq_or_ne p 2 with rfl | hp2
    · omega
    · have := three_mul_le_of_dvd h2 hp hp2 (H p hp hd) hd; omega
  have hU := choose_le_sqrt_mul_four_pow (B := m) (k := k) (by omega) (by omega) hB
  have hL : 6 ^ m ≤ 3 * n.choose k := by
    refine (six_pow_le_choose m).trans (Nat.mul_le_mul_left 3 ?_)
    exact (Nat.choose_le_choose m (by omega)).trans (choose_le_choose_of_le_half (by omega) (by omega))
  have hP := three_mul_primeCounting_le (Nat.sqrt n)
  set q := primeCounting (Nat.sqrt n)
  have hnat : 6 ^ m ≤ 3 * (n ^ q * 4 ^ m) := hL.trans (Nat.mul_le_mul_left 3 hU)
  -- move to the reals
  have hmR : (324 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (n : ℝ) ≤ 4 * m := by
    have : n ≤ 4 * m := by omega
    exact_mod_cast this
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hreal : (6 : ℝ) ^ m ≤ 3 * ((n : ℝ) ^ q * 4 ^ m) := by exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hq : (q : ℝ) ≤ √(4 * m) / 3 + 3 := by
    have h1 : (3 * q : ℝ) ≤ Nat.sqrt n + 9 := by exact_mod_cast hP
    have h2 : (Nat.sqrt n : ℝ) ≤ √n := Real.nat_sqrt_le_real_sqrt
    have h3 : √(n : ℝ) ≤ √(4 * m) := Real.sqrt_le_sqrt hnR
    linarith
  have hlogn : Real.log n ≤ Real.log (4 * m) := Real.log_le_log (by linarith) hnR
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hsq0 : 0 ≤ √(4 * (m : ℝ)) / 3 + 3 := by positivity
  have key : 0 ≤ tailF 4 (3 / 2) m := by
    unfold tailF
    have e1 : Real.log (3 / 2) = Real.log 6 - Real.log 4 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    rw [e1]
    have : (q : ℝ) * Real.log n ≤ (√(4 * m) / 3 + 3) * Real.log (4 * m) :=
      mul_le_mul hq hlogn hlogn0 hsq0
    nlinarith
  exact absurd (tailC hmR) (not_lt.mpr key)

/-- L1+L2+L3: for 3k ≤ n, (2n)^k ≤ 3 k^k C(n,k). -/
theorem two_mul_pow_le {n k : ℕ} (h3 : 3 * k ≤ n) : (2 * n) ^ k ≤ 3 * (k ^ k * n.choose k) := by
  have h1 := six_pow_le_choose k
  have h2 := choose_mul_pow_le (a := 3 * k) (n := n) (k := k) (by omega) h3
  have key : 3 ^ k * (2 * n) ^ k ≤ 3 ^ k * (3 * (k ^ k * n.choose k)) := by
    calc 3 ^ k * (2 * n) ^ k = 6 ^ k * n ^ k := by
          rw [← mul_pow, ← mul_pow, ← mul_assoc]; norm_num
      _ ≤ 3 * (3 * k).choose k * n ^ k := Nat.mul_le_mul_right _ h1
      _ = 3 * ((3 * k).choose k * n ^ k) := by ring
      _ ≤ 3 * ((3 * k) ^ k * n.choose k) := Nat.mul_le_mul_left 3 h2
      _ = 3 ^ k * (3 * (k ^ k * n.choose k)) := by rw [mul_pow]; ring
  exact Nat.le_of_mul_le_mul_left key (by positivity)

open Real in
/-- Case B window: a k ≤ n ≤ b k with 3 ≤ a, and the tail inequality at k, is impossible under H. -/
theorem caseB {n k a b : ℕ} {c : ℝ} (hc : (2 * a : ℝ) = 4 * c) (hcpos : 0 < c) (hk : 1 ≤ k)
    (h3 : 3 ≤ a) (ha : a * k ≤ n) (hb : n ≤ b * k)
    (htail : tailF b c k < 0) (H : ∀ p, p.Prime → p ∣ n.choose k → p ≤ k) : False := by
  have hkn : k ≤ n := by nlinarith
  have hU := choose_le_sqrt_mul_four_pow (B := k) (k := k) hkn (by omega) H
  have hL := two_mul_pow_le (n := n) (k := k) (by nlinarith)
  have hP := three_mul_primeCounting_le (Nat.sqrt n)
  set q := primeCounting (Nat.sqrt n)
  have hnat : (2 * a) ^ k * k ^ k ≤ 3 * (k ^ k * (n ^ q * 4 ^ k)) := by
    calc (2 * a) ^ k * k ^ k = (2 * (a * k)) ^ k := by rw [← mul_pow]; ring_nf
      _ ≤ (2 * n) ^ k := Nat.pow_le_pow_left (by omega) k
      _ ≤ 3 * (k ^ k * n.choose k) := hL
      _ ≤ 3 * (k ^ k * (n ^ q * 4 ^ k)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hU)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR : (n : ℝ) ≤ b * k := by exact_mod_cast hb
  have hreal : ((2 * a : ℕ) : ℝ) ^ k * (k : ℝ) ^ k ≤ 3 * ((k : ℝ) ^ k * ((n : ℝ) ^ q * 4 ^ k)) := by
    exact_mod_cast hnat
  have h2a : (0 : ℝ) < ((2 * a : ℕ) : ℝ) := by
    have : 0 < 2 * a := by omega
    exact_mod_cast this
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have h2a' : Real.log ((2 * a : ℕ) : ℝ) = Real.log 4 + Real.log c := by
    rw [← Real.log_mul (by norm_num) hcpos.ne', ← hc]; push_cast; ring_nf
  rw [h2a'] at hlog
  have hq : (q : ℝ) ≤ √(b * k) / 3 + 3 := by
    have h1 : (3 * q : ℝ) ≤ Nat.sqrt n + 9 := by exact_mod_cast hP
    have h2 : (Nat.sqrt n : ℝ) ≤ √n := Real.nat_sqrt_le_real_sqrt
    have h3 : √(n : ℝ) ≤ √(b * k) := Real.sqrt_le_sqrt hnR
    linarith
  have hlogn : Real.log n ≤ Real.log (b * k) := Real.log_le_log (by linarith) hnR
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hsq0 : 0 ≤ √((b : ℝ) * k) / 3 + 3 := by positivity
  have key : 0 ≤ tailF b c k := by
    unfold tailF
    have : (q : ℝ) * Real.log n ≤ (√(b * k) / 3 + 3) * Real.log (b * k) :=
      mul_le_mul hq hlogn hlogn0 hsq0
    nlinarith
  exact absurd htail (not_lt.mpr key)

set_option exponentiation.threshold 2000 in
theorem tailB1 {x : ℝ} (hx : 384 ≤ x) : tailF 6 (3 / 2) x < 0 :=
  tailF_neg (x1 := 6) (x2 := 384) (by norm_num) (by norm_num) (by norm_num) hx
    (tailF_nonneg_of (s := 6) (e := 5) (N := 6) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
    (tailF_lt_zero_of (s := 48) (e := 19) (N := 384) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [div_pow, lt_div_iff₀ (by positivity)]; norm_num))

set_option exponentiation.threshold 2000 in
theorem tailB2 {x : ℝ} (hx : 384 ≤ x) : tailF 24 3 x < 0 :=
  tailF_neg (x1 := 6) (x2 := 384) (by norm_num) (by norm_num) (by norm_num) hx
    (tailF_nonneg_of (s := 12) (e := 7) (N := 6) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
    (tailF_lt_zero_of (s := 96) (e := 35) (N := 384) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))

set_option exponentiation.threshold 2000 in
theorem tailB3 {x : ℝ} (hx : 324 ≤ x) : tailF 100 12 x < 0 :=
  tailF_neg (x1 := 9) (x2 := 324) (by norm_num) (by norm_num) (by norm_num) hx
    (tailF_nonneg_of (s := 30) (e := 13) (N := 9) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
    (tailF_lt_zero_of (s := 180) (e := 63) (N := 324) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))

/-- Case B: 3k ≤ n < 100k with k ≥ 384 is impossible under H. -/
theorem caseB_all {n k : ℕ} (hk : 384 ≤ k) (h3 : 3 * k ≤ n) (h100 : n ≤ 100 * k)
    (H : ∀ p, p.Prime → p ∣ n.choose k → p ≤ k) : False := by
  have hkR : (384 : ℝ) ≤ k := by exact_mod_cast hk
  rcases Nat.lt_or_ge n (6 * k) with h6 | h6
  · exact caseB (a := 3) (b := 6) (c := 3 / 2) (by norm_num) (by norm_num) (by omega) le_rfl h3
      h6.le (by exact_mod_cast tailB1 hkR) H
  rcases Nat.lt_or_ge n (24 * k) with h24 | h24
  · exact caseB (a := 6) (b := 24) (c := 3) (by norm_num) (by norm_num) (by omega) (by norm_num)
      h6 h24.le (by exact_mod_cast tailB2 hkR) H
  · exact caseB (a := 24) (b := 100) (c := 12) (by norm_num) (by norm_num) (by omega)
      (by norm_num) h24 h100 (by exact_mod_cast tailB3 (by linarith)) H


/-- Primes above `√k`: `(s+1)^(π k - s) ≤ 4^k` with `s = Nat.sqrt k`. -/
theorem sqrt_succ_pow_le (k : ℕ) :
    (Nat.sqrt k + 1) ^ (primeCounting k - Nat.sqrt k) ≤ 4 ^ k := by
  set s := Nat.sqrt k
  set P := (range (k + 1)).filter Nat.Prime with hP
  have hcard : P.card = primeCounting k := by
    rw [← primesLE_card_eq_primeCounting]; rfl
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun p => p ≤ s)
  have hsmall : (P.filter (fun p => p ≤ s)).card ≤ s := by
    calc _ ≤ (Finset.Icc 1 s).card := by
          apply card_le_card
          intro p hp
          simp only [hP, mem_filter, mem_range, mem_Icc] at hp ⊢
          exact ⟨hp.1.2.one_lt.le, hp.2⟩
      _ = s := by simp
  have hbig : primeCounting k - s ≤ (P.filter (fun p => ¬ p ≤ s)).card := by omega
  calc (s + 1) ^ (primeCounting k - s) ≤ (s + 1) ^ (P.filter (fun p => ¬ p ≤ s)).card :=
        Nat.pow_le_pow_right (by omega) hbig
    _ = ∏ _p ∈ P.filter (fun p => ¬ p ≤ s), (s + 1) := by rw [prod_const]
    _ ≤ ∏ p ∈ P.filter (fun p => ¬ p ≤ s), p := by
        apply prod_le_prod'
        intro p hp
        simp only [mem_filter] at hp
        omega
    _ ≤ ∏ p ∈ P, p := by
        apply prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
        intro p hp _
        simp only [hP, mem_filter] at hp
        exact hp.2.one_lt.le
    _ = primorial k := rfl
    _ ≤ 4 ^ k := primorial_le_four_pow k

open Real in
/-- Chebyshev-type bound: `π k ≤ √k + 2 log 4 · k / log k`. -/
theorem primeCounting_le_real {k : ℕ} (hk : 2 ≤ k) :
    (primeCounting k : ℝ) ≤ √k + 2 * Real.log 4 * k / Real.log k := by
  set s := Nat.sqrt k
  have h := sqrt_succ_pow_le k
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlogk : 0 < Real.log k := Real.log_pos (by linarith)
  have hR : ((s : ℝ) + 1) ^ (primeCounting k - s) ≤ (4 : ℝ) ^ k := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_pow, Real.log_pow] at hlog
  have hks : (k : ℝ) < ((s : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' k
  have hlogs : Real.log k ≤ 2 * Real.log ((s : ℝ) + 1) := by
    rw [← Real.log_rpow (by positivity)]
    exact Real.log_le_log (by linarith) (by norm_num; linarith)
  set c : ℕ := primeCounting k - s
  have hc : (c : ℝ) * Real.log k ≤ 2 * Real.log 4 * k := by
    have h0 : (0 : ℝ) ≤ c := by positivity
    nlinarith
  have hc' : (c : ℝ) ≤ 2 * Real.log 4 * k / Real.log k := by
    rw [le_div_iff₀ hlogk]; exact hc
  have hpi : primeCounting k ≤ s + c := by omega
  have hpiR : (primeCounting k : ℝ) ≤ s + c := by exact_mod_cast hpi
  have hs : (s : ℝ) ≤ √k := Real.nat_sqrt_le_real_sqrt
  linarith

open Real in
theorem log_four_lt : Real.log 4 < 1.3863 := by
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [this]; linarith [Real.log_two_lt_d9]

open Real in
theorem exp_nat_lt (m : ℕ) (hm : 0 < m) : Real.exp m < 2.7182818286 ^ m := by
  rw [← Real.exp_one_pow]
  exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le hm.ne'

open Real in
theorem exp_nat_gt (m : ℕ) (hm : 0 < m) : 2.7182818283 ^ m < Real.exp m := by
  rw [← Real.exp_one_pow]
  exact pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) hm.ne'

open Real in
theorem log_hundred_ge : (4.6 : ℝ) ≤ Real.log 100 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h23 : Real.exp 4.6 ^ 5 < 100 ^ 5 := by
    rw [← Real.exp_nat_mul]
    have := exp_nat_lt 23 (by norm_num)
    norm_num at this ⊢
    linarith
  by_contra hc
  exact absurd h23 (not_lt.mpr (pow_le_pow_left₀ (by norm_num) (not_le.mp hc).le 5))

open Real in
theorem log_ge_nine {k : ℝ} (hk : 9000 ≤ k) : 9 ≤ Real.log k := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := exp_nat_lt 9 (by norm_num)
  norm_num at this
  linarith

open Real in
theorem log_lt_fourteen : Real.log 900000 < 14 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := exp_nat_gt 14 (by norm_num)
  norm_num at this
  linarith

open Real in
/-- `√k · log(100k) ≤ 0.1477 k` for `k ≥ 9000`. -/
theorem sqrt_mul_log_le {k : ℝ} (hk : 9000 ≤ k) : √k * Real.log (100 * k) ≤ 0.1477 * k := by
  have hanti := Real.log_div_sqrt_antitoneOn
  have he2 : Real.exp 2 ≤ 900000 := by
    have := exp_nat_lt 2 (by norm_num); norm_num at this; linarith
  have h1 : Real.log (100 * k) / √(100 * k) ≤ Real.log 900000 / √900000 :=
    hanti (Set.mem_Ici.mpr he2) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hs9 : (948 : ℝ) ≤ √900000 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hl0 : 0 ≤ Real.log 900000 := Real.log_nonneg (by norm_num)
  have h2 : Real.log 900000 / √900000 ≤ 14 / 948 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [log_lt_fourteen]
  have hsq : √(100 * k) = 10 * √k := by
    rw [Real.sqrt_mul (by norm_num), show (100 : ℝ) = 10 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hk0 : 0 < √k := Real.sqrt_pos.mpr (by linarith)
  have h3 : Real.log (100 * k) ≤ 14 / 948 * (10 * √k) := by
    have := h1.trans h2
    rw [hsq, div_le_iff₀ (by positivity)] at this
    exact this
  have hkk : √k * √k = k := Real.mul_self_sqrt (by linarith)
  calc √k * Real.log (100 * k) ≤ √k * (14 / 948 * (10 * √k)) :=
        mul_le_mul_of_nonneg_left h3 hk0.le
    _ = 140 / 948 * (√k * √k) := by ring
    _ ≤ 0.1477 * k := by rw [hkk]; nlinarith

open Real in
/-- Case A, large k: `n ≥ 100k`, `k ≥ 9000` and `n^(k - π k) ≤ k^k` is impossible. -/
theorem caseA_theta {n k : ℕ} (hk : 9000 ≤ k) (hn : 100 * k ≤ n) (hpik : primeCounting k ≤ k)
    (hcore : n ^ (k - primeCounting k) ≤ k ^ k) : False := by
  have hkR : (9000 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (100 : ℝ) * k ≤ n := by exact_mod_cast hn
  have hcR : (n : ℝ) ^ (k - primeCounting k) ≤ (k : ℝ) ^ k := by exact_mod_cast hcore
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog := Real.log_le_log (pow_pos hn0 _) hcR
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub hpik] at hlog
  have hpiR : (primeCounting k : ℝ) ≤ k := by exact_mod_cast hpik
  set π' : ℝ := (primeCounting k : ℝ)
  set ℓ := Real.log k
  set M := Real.log 100
  set L := Real.log 4
  have hℓ : 9 ≤ ℓ := log_ge_nine hkR
  have hM : 4.6 ≤ M := log_hundred_ge
  have hL : L < 1.3863 := log_four_lt
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hpi := primeCounting_le_real (k := k) (by omega)
  have hx := sqrt_mul_log_le hkR
  have hlog100 : Real.log (100 * k) = M + ℓ := Real.log_mul (by norm_num) (by linarith)
  have hlogn : M + ℓ ≤ Real.log n := by
    rw [← hlog100]; exact Real.log_le_log (by positivity) hnR
  -- (k - π') (M + ℓ) ≤ k ℓ
  have h1 : ((k : ℝ) - π') * (M + ℓ) ≤ k * ℓ :=
    (mul_le_mul_of_nonneg_left hlogn (by linarith)).trans hlog
  set t := 2 * L * k / ℓ with ht
  have htℓ : t * ℓ = 2 * L * k := by rw [ht]; field_simp
  have h2 : ((k : ℝ) - √k - t) * (M + ℓ) ≤ k * ℓ := by
    refine le_trans ?_ h1
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have htM : t * M ≤ 2 * L * k * M / 9 := by
    rw [ht, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    have : 0 ≤ 2 * L * k * M := by positivity
    nlinarith
  have h3 : (k : ℝ) * M - √k * (M + ℓ) - 2 * L * k - 2 * L * k * M / 9 ≤ 0 := by
    have e : ((k : ℝ) - √k - t) * (M + ℓ) = k * M + k * ℓ - √k * (M + ℓ) - t * M - t * ℓ := by
      ring
    rw [e, htℓ] at h2
    linarith
  rw [← hlog100] at h3
  have hkey : (k : ℝ) * (M - 2 * L - 2 * L * M / 9) ≤ 0.1477 * k := by nlinarith
  have hpos : (0.26 : ℝ) ≤ M - 2 * L - 2 * L * M / 9 := by nlinarith
  nlinarith

/-- One piece of the wheel case: `a ≤ k ≤ b ≤ 10000` with `b^(a+9) < 100^(2a-9)`. -/
theorem caseA_wheel_piece {n k : ℕ} (a b : ℕ) (ha : 9 ≤ a) (hb : b ≤ 10000)
    (hab : b ^ (a + 9) < 100 ^ (2 * a - 9)) (hk : a ≤ k) (hkb : k ≤ b) (hn : 100 * k ≤ n)
    (hP : 3 * primeCounting k ≤ k + 9) (hpik : primeCounting k ≤ k)
    (hcore : n ^ (k - primeCounting k) ≤ k ^ k) : False := by
  set j := k - primeCounting k
  have hj : 2 * k - 9 ≤ 3 * j := by omega
  have hk0 : 0 < k := by omega
  -- (100k)^(2k-9) ≤ k^(3k)
  have h1 : (100 * k) ^ (2 * k - 9) ≤ k ^ (3 * k) := by
    calc (100 * k) ^ (2 * k - 9) ≤ (100 * k) ^ (3 * j) := Nat.pow_le_pow_right (by omega) hj
      _ = ((100 * k) ^ j) ^ 3 := by rw [← pow_mul, Nat.mul_comm j 3]
      _ ≤ (n ^ j) ^ 3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hn j) 3
      _ ≤ (k ^ k) ^ 3 := Nat.pow_le_pow_left hcore 3
      _ = k ^ (3 * k) := by rw [← pow_mul, Nat.mul_comm k 3]
  -- 100^(2k-9) ≤ k^(k+9)
  have h2 : 100 ^ (2 * k - 9) ≤ k ^ (k + 9) := by
    have e1 : (100 * k) ^ (2 * k - 9) = 100 ^ (2 * k - 9) * k ^ (2 * k - 9) := mul_pow _ _ _
    have e2 : k ^ (3 * k) = k ^ (k + 9) * k ^ (2 * k - 9) := by
      rw [← pow_add]; congr 1; omega
    rw [e1, e2] at h1
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  -- push to the endpoints
  have h3 : 100 ^ (2 * a - 9) * b ^ (k - a) ≤ 100 ^ (2 * k - 9) := by
    have e : 100 ^ (2 * k - 9) = 100 ^ (2 * a - 9) * (100 ^ 2) ^ (k - a) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have h4 : k ^ (k + 9) ≤ b ^ (a + 9) * b ^ (k - a) := by
    rw [← pow_add]
    calc k ^ (k + 9) ≤ b ^ (k + 9) := Nat.pow_le_pow_left hkb _
      _ = b ^ (a + 9 + (k - a)) := by congr 1; omega
  have h5 : 100 ^ (2 * a - 9) * b ^ (k - a) ≤ b ^ (a + 9) * b ^ (k - a) := (h3.trans h2).trans h4
  have h6 := Nat.le_of_mul_le_mul_right h5 (pow_pos (by omega) _)
  omega


/-- A prime `p > k` dividing one of `n, n-1, …, n-k+1` divides `C(n,k)`. -/
theorem dvd_choose_of_dvd_sub {n k i p : ℕ} (hp : p.Prime) (hkp : k < p) (hi : i < k)
    (hd : p ∣ n - i) : p ∣ n.choose k := by
  have h1 : p ∣ n.descFactorial k := by
    rw [descFactorial_eq_prod_range]
    exact hd.trans (Finset.dvd_prod_of_mem _ (mem_range.mpr hi))
  rw [descFactorial_eq_factorial_mul_choose] at h1
  rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
  · exact absurd ((Nat.Prime.dvd_factorial hp).mp h) (by omega)
  · exact h

/-- Exact-π piece of case A: `a ≤ k ≤ b`, `π b ≤ P`, `n ≥ c k` and `b^P < c^(a-P)`. -/
theorem caseA_exact_piece {n k : ℕ} (a b P c : ℕ) (hab : b ^ P < c ^ (a - P)) (hc : 1 ≤ c)
    (hk0 : 0 < k) (hk : a ≤ k) (hkb : k ≤ b) (hπ : primeCounting b ≤ P) (hn : c * k ≤ n)
    (hcore : n ^ (k - primeCounting k) ≤ k ^ k) : False := by
  have hπk : primeCounting k ≤ P := (monotone_primeCounting hkb).trans hπ
  have h1 : (c * k) ^ (k - P) ≤ k ^ k :=
    calc (c * k) ^ (k - P) ≤ (c * k) ^ (k - primeCounting k) :=
          Nat.pow_le_pow_right (by positivity) (by omega)
      _ ≤ n ^ (k - primeCounting k) := Nat.pow_le_pow_left hn _
      _ ≤ k ^ k := hcore
  rcases Nat.lt_or_ge k P with hkP | hkP
  · -- then a ≤ k < P, so a - P = 0 and hab says b^P < 1
    have : a - P = 0 := by omega
    rw [this, pow_zero] at hab
    have : 0 < b ^ P := pow_pos (by omega) _
    omega
  have h2 : c ^ (k - P) ≤ k ^ P := by
    rw [mul_pow] at h1
    have e : k ^ k = k ^ P * k ^ (k - P) := by rw [← pow_add]; congr 1; omega
    rw [e] at h1
    exact Nat.le_of_mul_le_mul_right h1 (pow_pos hk0 _)
  have h3 : c ^ (a - P) ≤ c ^ (k - P) := Nat.pow_le_pow_right hc (by omega)
  have h4 : k ^ P ≤ b ^ P := Nat.pow_le_pow_left hkb _
  omega

theorem primeCounting_1 : primeCounting 1 = 0 := by decide +kernel

theorem primeCounting_2 : primeCounting 2 = 1 := by decide +kernel

theorem primeCounting_3 : primeCounting 3 = 2 := by decide +kernel

theorem primeCounting_4 : primeCounting 4 = 2 := by decide +kernel

theorem primeCounting_5 : primeCounting 5 = 3 := by decide +kernel

theorem primeCounting_6 : primeCounting 6 = 3 := by decide +kernel

theorem primeCounting_7 : primeCounting 7 = 4 := by decide +kernel

theorem primeCounting_10 : primeCounting 10 = 4 := by decide +kernel

theorem primeCounting_12 : primeCounting 12 = 5 := by decide +kernel

theorem primeCounting_16 : primeCounting 16 = 6 := by decide +kernel

theorem primeCounting_19 : primeCounting 19 = 8 := by decide +kernel

theorem primeCounting_25 : primeCounting 25 = 9 := by decide +kernel

theorem primeCounting_36 : primeCounting 36 = 11 := by decide +kernel

theorem primeCounting_47 : primeCounting 47 = 15 := by decide +kernel

theorem primeCounting_66 : primeCounting 66 = 18 := by decide +kernel

theorem primeCounting_96 : primeCounting 96 = 24 := by decide +kernel

theorem primeCounting_138 : primeCounting 138 = 33 := by decide +kernel

theorem primeCounting_207 : primeCounting 207 = 46 := by decide +kernel

theorem primeCounting_316 : primeCounting 316 = 65 := by decide +kernel

theorem primeCounting_399 : primeCounting 399 = 78 := by decide +kernel

/-- Case A for `k < 400`: `n ≥ 14k` is impossible. -/
theorem caseA_small {n k : ℕ} (hk0 : 0 < k) (hk : k < 400) (hn : 14 * k ≤ n)
    (hcore : n ^ (k - primeCounting k) ≤ k ^ k) : False := by
  rcases Nat.lt_or_ge k 2 with h | h
  · exact caseA_exact_piece 1 1 0 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_1.le hn hcore
  rcases Nat.lt_or_ge k 3 with h | h
  · exact caseA_exact_piece 2 2 1 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_2.le hn hcore
  rcases Nat.lt_or_ge k 4 with h | h
  · exact caseA_exact_piece 3 3 2 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_3.le hn hcore
  rcases Nat.lt_or_ge k 5 with h | h
  · exact caseA_exact_piece 4 4 2 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_4.le hn hcore
  rcases Nat.lt_or_ge k 6 with h | h
  · exact caseA_exact_piece 5 5 3 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_5.le hn hcore
  rcases Nat.lt_or_ge k 7 with h | h
  · exact caseA_exact_piece 6 6 3 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_6.le hn hcore
  rcases Nat.lt_or_ge k 8 with h | h
  · exact caseA_exact_piece 7 7 4 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_7.le hn hcore
  rcases Nat.lt_or_ge k 11 with h | h
  · exact caseA_exact_piece 8 10 4 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_10.le hn hcore
  rcases Nat.lt_or_ge k 13 with h | h
  · exact caseA_exact_piece 11 12 5 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_12.le hn hcore
  rcases Nat.lt_or_ge k 17 with h | h
  · exact caseA_exact_piece 13 16 6 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_16.le hn hcore
  rcases Nat.lt_or_ge k 20 with h | h
  · exact caseA_exact_piece 17 19 8 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_19.le hn hcore
  rcases Nat.lt_or_ge k 26 with h | h
  · exact caseA_exact_piece 20 25 9 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_25.le hn hcore
  rcases Nat.lt_or_ge k 37 with h | h
  · exact caseA_exact_piece 26 36 11 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_36.le hn hcore
  rcases Nat.lt_or_ge k 48 with h | h
  · exact caseA_exact_piece 37 47 15 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_47.le hn hcore
  rcases Nat.lt_or_ge k 67 with h | h
  · exact caseA_exact_piece 48 66 18 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_66.le hn hcore
  rcases Nat.lt_or_ge k 97 with h | h
  · exact caseA_exact_piece 67 96 24 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_96.le hn hcore
  rcases Nat.lt_or_ge k 139 with h | h
  · exact caseA_exact_piece 97 138 33 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_138.le hn hcore
  rcases Nat.lt_or_ge k 208 with h | h
  · exact caseA_exact_piece 139 207 46 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_207.le hn hcore
  rcases Nat.lt_or_ge k 317 with h | h
  · exact caseA_exact_piece 208 316 65 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
      primeCounting_316.le hn hcore
  exact caseA_exact_piece 317 399 78 14 (by norm_num) (by norm_num) hk0 (by omega) (by omega)
    primeCounting_399.le hn hcore

/-- The prime ladder: every `127 ≤ n < 5600` has a prime in `[n - n/14, n]`. -/
theorem ladder {n : ℕ} (h0 : 127 ≤ n) (h1 : n < 5600) :
    ∃ p, p.Prime ∧ n - n / 14 ≤ p ∧ p ≤ n := by
  rcases Nat.lt_or_ge n 137 with h | h
  · exact ⟨127, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 139 with h | h
  · exact ⟨137, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 149 with h | h
  · exact ⟨139, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 157 with h | h
  · exact ⟨149, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 167 with h | h
  · exact ⟨157, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 179 with h | h
  · exact ⟨167, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 193 with h | h
  · exact ⟨179, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 199 with h | h
  · exact ⟨193, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 211 with h | h
  · exact ⟨199, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 227 with h | h
  · exact ⟨211, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 241 with h | h
  · exact ⟨227, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 257 with h | h
  · exact ⟨241, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 277 with h | h
  · exact ⟨257, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 293 with h | h
  · exact ⟨277, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 313 with h | h
  · exact ⟨293, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 337 with h | h
  · exact ⟨313, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 359 with h | h
  · exact ⟨337, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 383 with h | h
  · exact ⟨359, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 409 with h | h
  · exact ⟨383, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 439 with h | h
  · exact ⟨409, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 467 with h | h
  · exact ⟨439, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 503 with h | h
  · exact ⟨467, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 541 with h | h
  · exact ⟨503, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 577 with h | h
  · exact ⟨541, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 619 with h | h
  · exact ⟨577, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 661 with h | h
  · exact ⟨619, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 709 with h | h
  · exact ⟨661, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 761 with h | h
  · exact ⟨709, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 811 with h | h
  · exact ⟨761, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 863 with h | h
  · exact ⟨811, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 929 with h | h
  · exact ⟨863, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 997 with h | h
  · exact ⟨929, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1069 with h | h
  · exact ⟨997, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1151 with h | h
  · exact ⟨1069, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1237 with h | h
  · exact ⟨1151, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1327 with h | h
  · exact ⟨1237, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1429 with h | h
  · exact ⟨1327, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1531 with h | h
  · exact ⟨1429, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1637 with h | h
  · exact ⟨1531, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1759 with h | h
  · exact ⟨1637, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 1889 with h | h
  · exact ⟨1759, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2029 with h | h
  · exact ⟨1889, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2179 with h | h
  · exact ⟨2029, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2347 with h | h
  · exact ⟨2179, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2521 with h | h
  · exact ⟨2347, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2713 with h | h
  · exact ⟨2521, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2917 with h | h
  · exact ⟨2713, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3137 with h | h
  · exact ⟨2917, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3373 with h | h
  · exact ⟨3137, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3631 with h | h
  · exact ⟨3373, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3911 with h | h
  · exact ⟨3631, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4211 with h | h
  · exact ⟨3911, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4523 with h | h
  · exact ⟨4211, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4871 with h | h
  · exact ⟨4523, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5237 with h | h
  · exact ⟨4871, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5639 with h | h
  · exact ⟨5237, by norm_num, by omega, by omega⟩
  omega

/-- Primes below 127. -/
def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

/-- Witness search: some `n - i` (`i < k`) has a prime factor `> k` from `smallPrimes`. -/
def chk (n k : ℕ) : Bool :=
  (List.range k).any fun i => smallPrimes.any fun p => decide (k < p) && (n - i) % p == 0

/-- All pairs `2k ≤ n < 127` with `n < 14k`. -/
def allChk : Bool :=
  (List.range 127).all fun n => (List.range (n / 2 + 1)).all fun k =>
    k == 0 || decide (14 * k ≤ n) || chk n k

theorem allChk_eq : allChk = true := by decide +kernel

theorem direct {n k : ℕ} (hn : n < 127) (hk : 0 < k) (h2 : 2 * k ≤ n) (h14 : n < 14 * k) :
    ∃ p, p.Prime ∧ k < p ∧ p ∣ n.choose k := by
  have h := allChk_eq
  simp only [allChk, List.all_eq_true, List.mem_range] at h
  have h' := h n hn k (by omega)
  have hc : chk n k = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
    rcases h' with (h' | h') | h'
    · omega
    · omega
    · exact h'
  simp only [chk, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hc
  obtain ⟨i, hi, p, hp, hkp, hmod⟩ := hc
  exact ⟨p, smallPrimes_prime p hp, hkp,
    dvd_choose_of_dvd_sub (smallPrimes_prime p hp) hkp hi (Nat.dvd_of_mod_eq_zero hmod)⟩


/-- `π k ≤ k`. -/
theorem primeCounting_le_self (k : ℕ) : primeCounting k ≤ k := by
  have := three_mul_primeCounting_le k
  rcases Nat.lt_or_ge k 5 with h | h
  · interval_cases k <;> decide
  · omega

/-- Under `H`, `n^(k - π k) ≤ k^k`. -/
theorem caseA_core {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (H : ∀ p, p.Prime → p ∣ n.choose k → p ≤ k) :
    n ^ (k - primeCounting k) ≤ k ^ k := by
  have h1 := pow_le_pow_mul_choose hkn
  have h2 := choose_le_pow_primeCounting (B := k) hkn (by omega) H
  have h3 : n ^ (k - primeCounting k) * n ^ (primeCounting k) ≤ k ^ k * n ^ (primeCounting k) := by
    rw [← pow_add, Nat.sub_add_cancel (primeCounting_le_self k)]
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  exact Nat.le_of_mul_le_mul_right h3 (pow_pos (by omega) _)

/-- The range `k ≥ 400`, `n ≥ 5600`. -/
theorem big {n k : ℕ} (hk : 400 ≤ k) (h2 : 2 * k ≤ n) (hn : 5600 ≤ n)
    (H : ∀ p, p.Prime → p ∣ n.choose k → p ≤ k)
    (hcore : n ^ (k - primeCounting k) ≤ k ^ k) : False := by
  rcases Nat.lt_or_ge n (100 * k) with h100 | h100
  · rcases Nat.lt_or_ge n (3 * k) with h3 | h3
    · exact caseC h2 h3 (by omega) H
    · exact caseB_all (by omega) h3 h100.le H
  · have hP := three_mul_primeCounting_le k
    rcases Nat.lt_or_ge k 9000 with hk9 | hk9
    · rcases Nat.lt_or_ge k 7379 with h7 | h7
      · exact caseA_wheel_piece 400 7378 (by norm_num) (by norm_num) (by decide +kernel) hk (by omega)
          h100 hP (primeCounting_le_self k) hcore
      · exact caseA_wheel_piece 7379 9000 (by norm_num) (by norm_num) (by decide +kernel) h7 (by omega)
          h100 hP (primeCounting_le_self k) hcore
    · exact caseA_theta hk9 h100 (primeCounting_le_self k) hcore

/-- **Sylvester–Schur.** For `0 < k` and `2k ≤ n`, a prime `p > k` divides `C(n,k)`. -/
theorem sylvester_schur {n k : ℕ} (hk : 0 < k) (h2 : 2 * k ≤ n) :
    ∃ p, p.Prime ∧ k < p ∧ p ∣ n.choose k := by
  by_contra hne
  have H : ∀ p, p.Prime → p ∣ n.choose k → p ≤ k := by
    intro p hp hd
    by_contra hlt
    exact hne ⟨p, hp, by omega, hd⟩
  have hcore := caseA_core hk (by omega) H
  rcases Nat.lt_or_ge n (14 * k) with h14 | h14
  · rcases Nat.lt_or_ge n 127 with h127 | h127
    · exact hne (direct h127 hk h2 h14)
    rcases Nat.lt_or_ge n 5600 with h56 | h56
    · obtain ⟨p, hp, hp1, hp2⟩ := ladder h127 h56
      have hd : p ∣ n - (n - p) := by rw [Nat.sub_sub_self hp2]
      exact hne ⟨p, hp, by omega, dvd_choose_of_dvd_sub hp (by omega) (by omega) hd⟩
    · exact big (by omega) h2 h56 H hcore
  · rcases Nat.lt_or_ge k 400 with hk4 | hk4
    · exact caseA_small hk hk4 h14 hcore
    · exact big hk4 h2 (by omega) H hcore

/-- `erdos_683.variant.sylvester_schur`. -/
theorem erdos_683_variant : type_of% @_root_.Erdos683.erdos_683.variant.sylvester_schur := by
  intro n k ⟨hk, hkn⟩
  obtain ⟨p, hp, hkp, hd⟩ := sylvester_schur (n := n) hk (by omega)
  have hne : n.choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hmem : p ∈ (n.choose k).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hne⟩
  have : p ≤ (n.choose k).primeFactors.sup id := Finset.le_sup (f := id) hmem
  show k < _root_.Erdos683.P n k
  unfold _root_.Erdos683.P
  omega

/-- `erdos_961.sylvester_schur`. -/
theorem erdos_961_main : type_of% @_root_.Erdos961.erdos_961.sylvester_schur := by
  intro k hk m hm
  set n := m + k - 1 with hn
  obtain ⟨p, hp, hkp, hd⟩ := sylvester_schur (n := n) hk (by omega)
  have h1 : p ∣ n.descFactorial k :=
    (descFactorial_eq_factorial_mul_choose n k) ▸ Dvd.dvd.mul_left hd _
  rw [descFactorial_eq_prod_range] at h1
  obtain ⟨j, hj, hpj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h1
  have hj' := mem_range.mp hj
  refine ⟨n - j, ⟨by omega, by omega⟩, ?_⟩
  rw [Nat.mem_smoothNumbers]
  intro ⟨hne, hall⟩
  have := hall p ((Nat.mem_primeFactorsList hne).mpr ⟨hp, hpj⟩)
  omega

/-- `erdos_961.variants.well_defined`. -/
theorem erdos_961_well_defined : type_of% @_root_.Erdos961.erdos_961.variants.well_defined :=
  fun k hk => ⟨k, erdos_961_main k hk⟩

end ErdosSwarm.Erdos961
