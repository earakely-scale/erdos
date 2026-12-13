import Mathlib

/-!
# Erdős Problem 1141: Mertens' third theorem, weak form

FC's `erdos_1141.variants.mertens_third` asks for `1 / (3 log n) ≤ ∏_{p ≤ n} (1 - 1/p)` for
`n ≥ 3`. It is proved here in two ranges.

* `3 ≤ n ≤ 1024`: the kernel checker `chk` walks `n` upward, carrying `Q n = a / b` exactly in `ℕ`
  and testing `2 b ≤ 3 a ⌊log₂ n²⌋ · 0.6931471803`, which suffices since
  `log n ≥ ⌊log₂ n²⌋ log 2 / 2` and `log 2 > 0.6931471803`. The same walk certifies
  `Q 1024 ≥ 0.0806` and `S 1024 ≥ 7.7 log 2`, where `S n = ∑_{p ≤ n} log p / p`.
* `n ≥ 1024`: Mertens' first theorem in the form `S n ≤ log n + log 4` (counting multiples, plus
  Mathlib's `θ(n) ≤ n log 4`), then a discrete Abel induction (`abel`) from `N0 = 1024` gives
  `log Q x ≥ log Q 1024 - (log log x - log log 1024) - E` with
  `E = 1 + (log 4 - S 1024) / log 1024 + 1/1024 ≤ 0.43 + 1/1024`. The bound closes since
  `exp E ≤ (1 - E/4)⁻⁴ ≤ 3 · 0.0806 · 10 · 0.6931471803 ≤ 3 Q 1024 log 1024`.
-/

namespace ErdosSwarm.Erdos1141Mertens
open Finset

/-- `S n = ∑_{p ≤ n} log p / p`. -/
noncomputable def S (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, Real.log p / p

/-- The real Mertens product over the primes up to `n`, as in the FC statement. -/
noncomputable def Q (n : ℕ) : ℝ := ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

theorem primesLE_succ (n : ℕ) :
    Nat.primesLE (n + 1) =
      if (n + 1).Prime then insert (n + 1) (Nat.primesLE n) else Nat.primesLE n := by
  rw [Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_range, Finset.range_add_one,
    Finset.filter_insert]

theorem not_mem_primesLE_succ (n : ℕ) : n + 1 ∉ Nat.primesLE n := by
  simp [Nat.mem_primesLE]

theorem S_succ (n : ℕ) :
    S (n + 1) = S n + if (n + 1).Prime then Real.log (n + 1 : ℕ) / (n + 1 : ℕ) else 0 := by
  unfold S
  rw [primesLE_succ]
  split_ifs
  · rw [sum_insert (not_mem_primesLE_succ n), add_comm]
  · simp

theorem Q_succ (n : ℕ) :
    Q (n + 1) = Q n * if (n + 1).Prime then (1 - 1 / ((n + 1 : ℕ) : ℝ)) else 1 := by
  unfold Q
  rw [← Nat.primesLE_eq_filter_range, ← Nat.primesLE_eq_filter_range, primesLE_succ]
  split_ifs
  · rw [prod_insert (not_mem_primesLE_succ n), mul_comm]
  · simp

theorem Q_pos (n : ℕ) : 0 < Q n := by
  unfold Q
  apply prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  linarith

/-- Mertens' first theorem, upper half: `∑_{p ≤ n} log p / p ≤ log n + log 4`. -/
theorem S_le (n : ℕ) (hn : 0 < n) : S n ≤ Real.log n + Real.log 4 := by
  have hcount : ∑ p ∈ Nat.primesLE n, (↑(n / p) : ℝ) * Real.log p =
      ∑ k ∈ Ioc 0 n, ∑ p ∈ Nat.primesLE n with p ∣ k, Real.log p := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [← sum_filter]
    simp [Nat.Ioc_filter_dvd_card_eq_div]
  have hlog {k : ℕ} (hk : k ∈ Ioc 0 n) :
      ∑ p ∈ Nat.primesLE n with p ∣ k, Real.log p ≤ Real.log n := by
    have hk0 := (mem_Ioc.mp hk).1
    let t := (Nat.primesLE n).filter (· ∣ k)
    have ht : t ⊆ k.primeFactors := by
      intro p hp
      obtain ⟨hp, hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hp).2, hd, hk0.ne'⟩
    have hd := (prod_dvd_prod_of_subset t k.primeFactors id ht).trans k.prod_primeFactors_dvd
    have hpos : 0 < ∏ p ∈ t, p :=
      prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (ht hp)).pos
    have hlt := (Nat.le_of_dvd hk0 hd).trans (mem_Ioc.mp hk).2
    have h := Real.log_le_log (by exact_mod_cast hpos : (0 : ℝ) < (∏ p ∈ t, p : ℕ))
      (by exact_mod_cast hlt : (∏ p ∈ t, p : ℕ) ≤ (n : ℝ))
    rwa [Nat.cast_prod, Real.log_prod fun p hp => Nat.cast_ne_zero.mpr
      (Nat.prime_of_mem_primeFactors (ht hp)).ne_zero] at h
  have htotal : ∑ p ∈ Nat.primesLE n, (↑(n / p) : ℝ) * Real.log p ≤ n * Real.log n := by
    rw [hcount]
    simpa using sum_le_sum (s := Ioc 0 n) (fun k hk => hlog hk)
  have htheta : ∑ p ∈ Nat.primesLE n, Real.log p ≤ Real.log 4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : (n : ℝ) * S n ≤
      ∑ p ∈ Nat.primesLE n, ((↑(n / p) : ℝ) * Real.log p + Real.log p) := by
    unfold S
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hp' := (Nat.mem_primesLE.mp hp).2
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have hfl : (n : ℝ) / p ≤ (↑(n / p) : ℝ) + 1 := by
      rw [div_le_iff₀ hpos]
      have h1 := Nat.lt_div_mul_add (a := n) hp'.pos
      have h2 : (n : ℝ) < (n / p : ℕ) * p + p := by exact_mod_cast h1
      nlinarith
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp'.one_le)
    calc (n : ℝ) * (Real.log p / p) = (n / p) * Real.log p := by ring
      _ ≤ ((↑(n / p) : ℝ) + 1) * Real.log p := mul_le_mul_of_nonneg_right hfl hl
      _ = _ := by ring
  rw [sum_add_distrib] at key
  have : (n : ℝ) * S n ≤ n * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left this hn'

/-- Discrete Abel summation from `N0`, with `S k - S N0 ≤ log k + C` as the input bound. -/
theorem abel (N0 : ℕ) (hN0 : 2 ≤ N0) (C : ℝ)
    (hA : ∀ k, N0 ≤ k → S k - S N0 ≤ Real.log k + C) :
    ∀ x, N0 ≤ x →
      Real.log (Q N0) - Real.log (Q x) - (S x - S N0) / Real.log x ≤
        (Real.log (Real.log x) - C / Real.log x) -
          (Real.log (Real.log N0) - C / Real.log N0) + (1 / (N0 : ℝ) - 1 / x) := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hN0.trans hx
    have hxpos : (0 : ℝ) < x := by linarith
    have hcast : ((x + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := by push_cast; ring
    have ha : 0 < Real.log x := Real.log_pos (by linarith)
    have hab : Real.log x < Real.log ((x + 1 : ℕ) : ℝ) :=
      Real.log_lt_log hxpos (by rw [hcast]; linarith)
    have hb : 0 < Real.log ((x + 1 : ℕ) : ℝ) := ha.trans hab
    set a := Real.log x with ha_def
    set b := Real.log ((x + 1 : ℕ) : ℝ) with hb_def
    set D := S x - S N0 with hD
    have h1 : 1 - a / b ≤ Real.log b - Real.log a := by
      have := Real.log_le_sub_one_of_pos (div_pos ha hb)
      rw [Real.log_div ha.ne' hb.ne'] at this
      linarith
    have hdiff : 0 ≤ 1 / a - 1 / b := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab.le
    have h2 : D * (1 / a - 1 / b) ≤ (a + C) * (1 / a - 1 / b) :=
      mul_le_mul_of_nonneg_right (hA x hx) hdiff
    have e2 : (a + C) * (1 / a - 1 / b) = 1 - a / b + C / a - C / b := by
      field_simp
      ring
    have e3 : D / b = D / a - D * (1 / a - 1 / b) := by
      field_simp
      ring
    have hrec : 1 / ((x + 1 : ℕ) : ℝ) ≤ 1 / (x : ℝ) :=
      one_div_le_one_div_of_le hxpos (by rw [hcast]; linarith)
    by_cases hp : (x + 1).Prime
    · have hQ : Q (x + 1) = Q x * (1 - 1 / ((x + 1 : ℕ) : ℝ)) := by
        rw [Q_succ, if_pos hp]
      have hS : S (x + 1) = S x + b / ((x + 1 : ℕ) : ℝ) := by
        rw [S_succ, if_pos hp]
      have hfac : 1 - 1 / ((x + 1 : ℕ) : ℝ) = x / ((x + 1 : ℕ) : ℝ) := by
        rw [hcast]; field_simp; ring
      have hlogfac : Real.log (1 - 1 / ((x + 1 : ℕ) : ℝ)) = a - b := by
        rw [hfac, Real.log_div hxpos.ne' (by rw [hcast]; linarith)]
      have hu : b - a ≤ 1 / (x : ℝ) := by
        have := Real.log_le_sub_one_of_pos
          (div_pos (by rw [hcast]; linarith : (0 : ℝ) < ((x + 1 : ℕ) : ℝ)) hxpos)
        rw [Real.log_div (by rw [hcast]; linarith) hxpos.ne'] at this
        have e : ((x + 1 : ℕ) : ℝ) / x - 1 = 1 / x := by rw [hcast]; field_simp; ring
        linarith
      have e4 : (S (x + 1) - S N0) / b = D / b + 1 / ((x + 1 : ℕ) : ℝ) := by
        rw [hS, hD]; field_simp; ring
      have hQpos := Q_pos x
      have hfacpos : 0 < 1 - 1 / ((x + 1 : ℕ) : ℝ) := by rw [hfac]; positivity
      rw [hQ, Real.log_mul hQpos.ne' hfacpos.ne', hlogfac, e4]
      linarith
    · have hQ : Q (x + 1) = Q x := by rw [Q_succ, if_neg hp, mul_one]
      have hS : S (x + 1) = S x := by rw [S_succ, if_neg hp, add_zero]
      rw [hQ, hS, ← hD]
      linarith

/-- The tail bound in closed form. -/
theorem Q_lower (N0 : ℕ) (hN0 : 2 ≤ N0) (x : ℕ) (hx : N0 ≤ x) :
    Real.log (Q N0) - (Real.log (Real.log x) - Real.log (Real.log N0)) -
      (1 + (Real.log 4 - S N0) / Real.log N0 + 1 / N0) ≤ Real.log (Q x) := by
  have hA : ∀ k, N0 ≤ k → S k - S N0 ≤ Real.log k + (Real.log 4 - S N0) := by
    intro k hk
    have := S_le k (by omega)
    linarith
  have h := abel N0 hN0 _ hA x hx
  have ha : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hD : (S x - S N0) / Real.log x ≤ 1 + (Real.log 4 - S N0) / Real.log x := by
    rw [div_le_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne', one_mul]
    linarith [hA x hx]
  have hx' : (0 : ℝ) < 1 / x := by
    have : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    positivity
  linarith


/-! ### The finite range `3 ≤ n ≤ 1024` -/

/-- Trial-division primality test, cheap for the kernel. -/
def pB (n : ℕ) : Bool := 2 ≤ n && (List.range n).all fun m => m < 2 || n % m != 0

theorem pB_iff (n : ℕ) : pB n = true ↔ n.Prime := by
  rw [Nat.prime_def_lt']
  simp only [pB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hmn => ?_⟩
    rcases h m hmn with h' | h'
    · omega
    · exact h'
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hmn => ?_⟩
    by_cases hm : m < 2
    · exact Or.inl hm
    · exact Or.inr (h m (by omega) hmn)

/-- `good n a b` certifies `1 / (3 log n) ≤ a / b`, via `log n ≥ ⌊log₂ n²⌋ log 2 / 2`. -/
def good (n a b : ℕ) : Bool := 2 * b * 10 ^ 10 ≤ 3 * a * Nat.log2 (n * n) * 6931471803

/-- Walk from `n` for `f` steps, carrying `Q n = a / b` and `S n ≥ (c / d) log 2`. -/
def chk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, a, b, c, d => 806 * b ≤ 10000 * a && 77 * d ≤ 10 * c
  | f + 1, n, a, b, c, d =>
    if pB (n + 1) then
      good (n + 1) (a * n) (b * (n + 1)) &&
        chk f (n + 1) (a * n) (b * (n + 1)) (c * (2 * (n + 1)) + Nat.log2 ((n + 1) * (n + 1)) * d)
          (d * (2 * (n + 1)))
    else good (n + 1) a b && chk f (n + 1) a b c d

theorem log_ge (m : ℕ) (hm : 0 < m) :
    (Nat.log2 (m * m) : ℝ) * Real.log 2 / 2 ≤ Real.log m := by
  have h := Nat.log2_self_le (n := m * m) (by positivity)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h' : ((2 : ℝ)) ^ Nat.log2 (m * m) ≤ (m : ℝ) * m := by exact_mod_cast h
  have := Real.log_le_log (by positivity) h'
  rw [Real.log_pow, Real.log_mul hm'.ne' hm'.ne'] at this
  linarith

theorem good_sound (m a b : ℕ) (hm : 3 ≤ m) (hb : 0 < b) (hg : good m a b = true) :
    1 / (3 * Real.log m) ≤ (a : ℝ) / b := by
  simp only [good, decide_eq_true_eq] at hg
  have hg' : (2 : ℝ) * b * 10 ^ 10 ≤ 3 * a * (Nat.log2 (m * m) : ℝ) * 6931471803 := by
    exact_mod_cast hg
  have hl := log_ge m (by omega)
  have h2 := Real.log_two_gt_d9
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hlogm : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have ha : (0 : ℝ) ≤ a := by positivity
  have hL : (0 : ℝ) ≤ Nat.log2 (m * m) := by positivity
  rw [div_le_div_iff₀ (by positivity) hb', one_mul]
  have : (Nat.log2 (m * m) : ℝ) * (6931471803 / 10 ^ 10) ≤ Nat.log2 (m * m) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by norm_num at h2 ⊢; linarith) hL
  nlinarith [mul_le_mul_of_nonneg_left hl ha]

theorem S_nonneg (n : ℕ) : 0 ≤ S n := by
  unfold S
  apply sum_nonneg
  intro p hp
  have hp' := (Nat.mem_primesLE.mp hp).2
  have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp'.one_le)
  positivity

theorem chk_sound : ∀ f n a b c d, chk f n a b c d = true → 0 < b → 0 < d →
    Q n = (a : ℝ) / b → (c : ℝ) / d * Real.log 2 ≤ S n →
    (∀ m, n < m → m ≤ n + f → 3 ≤ m → 1 / (3 * Real.log m) ≤ Q m) ∧
      (806 / 10000 : ℝ) ≤ Q (n + f) ∧ 77 / 10 * Real.log 2 ≤ S (n + f) := by
  intro f
  induction f with
  | zero =>
    intro n a b c d h hb hd hQ hS
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨fun m h1 h2 _ => by omega, ?_, ?_⟩
    · rw [add_zero, hQ, le_div_iff₀ (by exact_mod_cast hb)]
      have : (806 : ℝ) * b ≤ 10000 * a := by exact_mod_cast h.1
      linarith
    · rw [add_zero]
      refine le_trans ?_ hS
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have : (77 : ℝ) * d ≤ 10 * c := by exact_mod_cast h.2
      have : (77 / 10 : ℝ) ≤ c / d := by rw [le_div_iff₀ hd']; linarith
      exact mul_le_mul_of_nonneg_right this (Real.log_nonneg (by norm_num))
  | succ f ih =>
    intro n a b c d h hb hd hQ hS
    have hn1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    simp only [chk] at h
    split_ifs at h with hp
    · rw [Bool.and_eq_true] at h
      have hp' := (pB_iff _).mp hp
      have hQ' : Q (n + 1) = ((a * n : ℕ) : ℝ) / ((b * (n + 1) : ℕ) : ℝ) := by
        rw [Q_succ, if_pos hp', hQ, hn1]
        push_cast
        field_simp
        ring
      have hS' : ((c * (2 * (n + 1)) + Nat.log2 ((n + 1) * (n + 1)) * d : ℕ) : ℝ) /
          ((d * (2 * (n + 1)) : ℕ) : ℝ) * Real.log 2 ≤ S (n + 1) := by
        rw [S_succ, if_pos hp']
        have hl := log_ge (n + 1) (by omega)
        have e : ((c * (2 * (n + 1)) + Nat.log2 ((n + 1) * (n + 1)) * d : ℕ) : ℝ) /
            ((d * (2 * (n + 1)) : ℕ) : ℝ) * Real.log 2 =
            (c : ℝ) / d * Real.log 2 +
              (Nat.log2 ((n + 1) * (n + 1)) : ℝ) * Real.log 2 / 2 / ((n + 1 : ℕ) : ℝ) := by
          rw [hn1]; push_cast; field_simp
        rw [e]
        have := div_le_div_of_nonneg_right hl (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
        linarith
      obtain ⟨h1, h2, h3⟩ := ih _ _ _ _ _ h.2 (by positivity) (by positivity) hQ' hS'
      refine ⟨fun m hm1 hm2 hm3 => ?_, by rwa [Nat.add_right_comm] at h2,
        by rwa [Nat.add_right_comm] at h3⟩
      rcases Nat.lt_or_ge (n + 1) m with hlt | hge
      · exact h1 m hlt (by omega) hm3
      · obtain rfl : m = n + 1 := by omega
        rw [hQ']
        exact good_sound _ _ _ hm3 (by positivity) h.1
    · rw [Bool.and_eq_true] at h
      have hp' : ¬ (n + 1).Prime := fun h' => hp ((pB_iff _).mpr h')
      have hQ' : Q (n + 1) = (a : ℝ) / b := by rw [Q_succ, if_neg hp', mul_one, hQ]
      have hS' : (c : ℝ) / d * Real.log 2 ≤ S (n + 1) := by
        rw [S_succ, if_neg hp', add_zero]; exact hS
      obtain ⟨h1, h2, h3⟩ := ih _ _ _ _ _ h.2 hb hd hQ' hS'
      refine ⟨fun m hm1 hm2 hm3 => ?_, by rwa [Nat.add_right_comm] at h2,
        by rwa [Nat.add_right_comm] at h3⟩
      rcases Nat.lt_or_ge (n + 1) m with hlt | hge
      · exact h1 m hlt (by omega) hm3
      · obtain rfl : m = n + 1 := by omega
        rw [hQ']
        exact good_sound _ _ _ hm3 hb h.1

theorem chk_run : chk 1022 2 1 2 1 2 = true := by decide +kernel

theorem Q_two : Q 2 = 1 / 2 := by
  unfold Q
  rw [show (Finset.range (2 + 1)).filter Nat.Prime = {2} by decide]
  norm_num

theorem S_two : S 2 = Real.log 2 / 2 := by
  unfold S
  rw [show Nat.primesLE 2 = {2} by decide]
  norm_num

theorem small :
    (∀ m : ℕ, 2 < m → m ≤ 1024 → 3 ≤ m → 1 / (3 * Real.log m) ≤ Q m) ∧
      (806 / 10000 : ℝ) ≤ Q 1024 ∧ 77 / 10 * Real.log 2 ≤ S 1024 :=
  chk_sound 1022 2 1 2 1 2 chk_run (by norm_num) (by norm_num) (by rw [Q_two]; norm_num)
    (by rw [S_two]; norm_num; linarith)

/-! ### The tail `n ≥ 1024` -/

theorem large (x : ℕ) (hx : 1024 ≤ x) : 1 / (3 * Real.log x) ≤ Q x := by
  obtain ⟨-, hQ0, hS0⟩ := small
  have h := Q_lower 1024 (by norm_num) x hx
  have hl2 := Real.log_two_gt_d9
  have hl2pos : 0 < Real.log 2 := by linarith
  have hlogN : Real.log ((1024 : ℕ) : ℝ) = 10 * Real.log 2 := by
    rw [show ((1024 : ℕ) : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  set E := 1 + (Real.log 4 - S 1024) / Real.log ((1024 : ℕ) : ℝ) + 1 / ((1024 : ℕ) : ℝ) with hE
  have hE0 : E ≤ 43 / 100 + 1 / 1024 := by
    rw [hE, hlogN, hlog4]
    have : (2 * Real.log 2 - S 1024) / (10 * Real.log 2) ≤ -(57 / 100) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    push_cast
    linarith
  -- `exp E ≤ 3 · Q 1024 · log 1024`
  set E0 : ℝ := 43 / 100 + 1 / 1024
  have hexp : Real.exp E0 * (1 - E0 / 4) ^ 4 ≤ 1 := by
    have h1 : 1 - E0 / 4 ≤ Real.exp (-(E0 / 4)) := by
      have := Real.add_one_le_exp (-(E0 / 4)); linarith
    have h2 : (1 - E0 / 4) ^ 4 ≤ Real.exp (-(E0 / 4)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num [E0]) h1 4
    rw [← Real.exp_nat_mul] at h2
    have h3 : Real.exp E0 * Real.exp (↑4 * -(E0 / 4)) = 1 := by
      rw [← Real.exp_add]; norm_num
    calc Real.exp E0 * (1 - E0 / 4) ^ 4 ≤ Real.exp E0 * Real.exp (↑4 * -(E0 / 4)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = 1 := h3
  have hQpos := Q_pos 1024
  have hlogNpos : 0 < Real.log ((1024 : ℕ) : ℝ) := by rw [hlogN]; positivity
  have key : Real.exp E ≤ 3 * Q 1024 * Real.log ((1024 : ℕ) : ℝ) := by
    have hle : Real.exp E ≤ Real.exp E0 := Real.exp_le_exp.mpr hE0
    have hpow : (0 : ℝ) < (1 - E0 / 4) ^ 4 := by norm_num [E0]
    have hbig : 1 ≤ 3 * (806 / 10000) * (10 * (6931471803 / 10 ^ 10)) * (1 - E0 / 4) ^ 4 := by
      norm_num [E0]
    have : Real.exp E0 ≤ 3 * (806 / 10000) * (10 * (6931471803 / 10 ^ 10)) := by
      nlinarith [Real.exp_pos E0]
    have hl2' : (6931471803 / 10 ^ 10 : ℝ) ≤ Real.log 2 := by norm_num at hl2 ⊢; linarith
    have hm := mul_le_mul hQ0 hl2' (by norm_num) hQpos.le
    rw [hlogN]
    calc Real.exp E ≤ Real.exp E0 := hle
      _ ≤ 3 * (806 / 10000) * (10 * (6931471803 / 10 ^ 10)) := this
      _ = 30 * (806 / 10000 * (6931471803 / 10 ^ 10)) := by ring
      _ ≤ 30 * (Q 1024 * Real.log 2) := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = 3 * Q 1024 * (10 * Real.log 2) := by ring
  have hlogx : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hloglog : Real.log (Real.log ((1024 : ℕ) : ℝ)) + Real.log 3 + Real.log (Q 1024) ≥ E := by
    have := Real.log_le_log (Real.exp_pos E) key
    rw [Real.log_exp, Real.log_mul (by positivity) hlogNpos.ne',
      Real.log_mul (by norm_num) hQpos.ne'] at this
    linarith
  have hpos : 0 < 1 / (3 * Real.log x) := div_pos one_pos (by linarith)
  rw [← Real.log_le_log_iff hpos (Q_pos x), one_div, Real.log_inv,
    Real.log_mul (by norm_num) hlogx.ne']
  linarith

/-- Erdős #1141, `erdos_1141.variants.mertens_third`: `1/(3 log n) ≤ ∏_{p ≤ n} (1 - 1/p)`. -/
theorem mertens_third (n : ℕ) (hn : 3 ≤ n) :
    1 / (3 * Real.log n) ≤ ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  change 1 / (3 * Real.log n) ≤ Q n
  rcases Nat.lt_or_ge n 1024 with h | h
  · exact small.1 n (by omega) h.le hn
  · exact large n h

end ErdosSwarm.Erdos1141Mertens
