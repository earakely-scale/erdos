import FormalConjectures.ErdosProblems.«267»

/-!
# Erdős #267, ratio at least two: `∑ 1 / F(n_k)` is irrational when `n_{k+1} ≥ 2 n_k`

Formal Conjectures states `erdos_267`: if `n` is strictly increasing and `c ≤ n (k+1) / n k` for
some `c > 1`, then `∑' k, 1 / F(n k)` is irrational. We prove the case `c ≥ 2`.

* `fib_mul_goldenRatio_le`: `F(m) φ ≤ φ^m` for `m ≥ 1`.
* `goldenRatio_pow_le_fib`: `φ^m ≤ φ² F(m)` for `m ≥ 1`.
* `sum_range_le`: if `2 n_k ≤ n_{k+1}`, then `∑_{k ≤ K} n_k ≤ n_{K+1}`.
* `irrational_of_two_mul_le`: if `1 ≤ n 0` and `2 n_k ≤ n_{k+1}` for all `k`, the sum is
  irrational. If it were `p/q`, then `q · ∏_{k ≤ K} F(n_k) · ∑_{k > K} 1/F(n_k)` would be a
  positive integer for every `K`. The product is at most `φ^(∑_{k ≤ K} n_k - (K+1))` and the tail
  at most `M φ^(-n_{K+1})`, so the integer is at most `q M φ^(-(K+1))`, which is `< 1` for large
  `K`.
* `erdos_267_of_two_le`: the conclusion of `erdos_267` for every `c ≥ 2`.
* `erdos_267_of_lt_two`: the remaining case `1 < c < 2` implies `erdos_267`.
-/

namespace ErdosSwarm.Erdos267

open Filter Finset Real goldenRatio

/-- `F(m+1) φ ≤ φ^(m+1)` and `F(m+2) φ ≤ φ^(m+2)`. -/
theorem fib_mul_goldenRatio_le_aux (m : ℕ) :
    (Nat.fib (m + 1) : ℝ) * φ ≤ φ ^ (m + 1) ∧ (Nat.fib (m + 2) : ℝ) * φ ≤ φ ^ (m + 2) := by
  have h1 := one_lt_goldenRatio
  have hsq := goldenRatio_sq
  induction m with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [Nat.fib_two, hsq]
    simp
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have h : (Nat.fib (m + 1 + 2) : ℝ) = Nat.fib (m + 1) + Nat.fib (m + 2) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have e : φ ^ (m + 1 + 2) = φ ^ (m + 2) + φ ^ (m + 1) := by
      rw [pow_add, hsq]; ring
    rw [h, e, add_mul]
    linarith [ih.1, ih.2]

/-- `F(m) φ ≤ φ^m` for `m ≥ 1`. -/
theorem fib_mul_goldenRatio_le (m : ℕ) (hm : 1 ≤ m) : (Nat.fib m : ℝ) * φ ≤ φ ^ m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact (fib_mul_goldenRatio_le_aux j).1

/-- `φ^(m+1) ≤ φ² F(m+1)` and `φ^(m+2) ≤ φ² F(m+2)`. -/
theorem goldenRatio_pow_le_fib_aux (m : ℕ) :
    φ ^ (m + 1) ≤ φ ^ 2 * Nat.fib (m + 1) ∧ φ ^ (m + 2) ≤ φ ^ 2 * Nat.fib (m + 2) := by
  have h1 := one_lt_goldenRatio
  have hsq := goldenRatio_sq
  induction m with
  | zero =>
    refine ⟨?_, by simp⟩
    simp only [zero_add, pow_one, Nat.fib_one, Nat.cast_one, mul_one]
    rw [hsq]; linarith
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have h : (Nat.fib (m + 1 + 2) : ℝ) = Nat.fib (m + 1) + Nat.fib (m + 2) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have e : φ ^ (m + 1 + 2) = φ ^ (m + 2) + φ ^ (m + 1) := by
      rw [pow_add, hsq]; ring
    rw [h, e, mul_add]
    linarith [ih.1, ih.2]

/-- `φ^m ≤ φ² F(m)` for `m ≥ 1`. -/
theorem goldenRatio_pow_le_fib (m : ℕ) (hm : 1 ≤ m) : φ ^ m ≤ φ ^ 2 * Nat.fib m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact (goldenRatio_pow_le_fib_aux j).1

/-- `1 / F(m) ≤ φ² (φ⁻¹)^m` for `m ≥ 1`. -/
theorem one_div_fib_le (m : ℕ) (hm : 1 ≤ m) : (1 : ℝ) / Nat.fib m ≤ φ ^ 2 * φ⁻¹ ^ m := by
  have hF : (0 : ℝ) < Nat.fib m := by exact_mod_cast Nat.fib_pos.mpr hm
  have hp : (0 : ℝ) < φ ^ m := pow_pos goldenRatio_pos m
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hF hp]
  linarith [goldenRatio_pow_le_fib m hm]

/-- If `2 n_k ≤ n_{k+1}` for all `k`, then `∑_{k ≤ K} n_k ≤ n_{K+1}`. -/
theorem sum_range_le (n : ℕ → ℕ) (h2 : ∀ k, 2 * n k ≤ n (k + 1)) (K : ℕ) :
    ∑ k ∈ range (K + 1), n k ≤ n (K + 1) := by
  induction K with
  | zero => simp; linarith [h2 0]
  | succ K ih =>
    rw [sum_range_succ]
    linarith [h2 (K + 1)]

/-- If `1 ≤ n 0` and `2 n_k ≤ n_{k+1}` for every `k`, then `∑' k, 1 / F(n_k)` is irrational. -/
theorem irrational_of_two_mul_le (n : ℕ → ℕ) (h0 : 1 ≤ n 0) (h2 : ∀ k, 2 * n k ≤ n (k + 1)) :
    Irrational (∑' k, (1 : ℝ) / Nat.fib (n k)) := by
  have hφ0 := goldenRatio_pos
  have hφ1 := one_lt_goldenRatio
  have hpos : ∀ k, 1 ≤ n k := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => linarith [h2 k]
  have hmono : StrictMono n := strictMono_nat_of_lt_succ fun k => by linarith [h2 k, hpos k]
  set a : ℕ → ℝ := fun k => 1 / Nat.fib (n k) with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k => by simp only [ha]; positivity
  have hr : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ1
  have hr0 : 0 ≤ φ⁻¹ := inv_nonneg.mpr hφ0.le
  have hale : ∀ k, a k ≤ φ ^ 2 * φ⁻¹ ^ k := fun k =>
    (one_div_fib_le (n k) (hpos k)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr.le (hmono.id_le k)) (by positivity))
  have hsum : Summable a :=
    Summable.of_nonneg_of_le ha0 hale ((summable_geometric_of_lt_one hr0 hr).mul_left _)
  rintro ⟨r, hrS⟩
  obtain ⟨q, hqdef⟩ : ∃ q : ℕ, q = r.den := ⟨_, rfl⟩
  have hq0 : (0 : ℝ) < q := by rw [hqdef]; exact_mod_cast r.den_pos
  have hqS : (q : ℝ) * ∑' k, a k = r.num := by
    rw [← hrS, Rat.cast_def, hqdef]; field_simp
  -- the tail constant
  set M : ℝ := φ ^ 2 * (1 - φ⁻¹)⁻¹ with hM
  have key : ∀ K : ℕ, φ ^ (K + 1) ≤ q * M := by
    intro K
    obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ∏ k ∈ range (K + 1), Nat.fib (n k) := ⟨_, rfl⟩
    set T : ℝ := ∑' j, a (j + (K + 1)) with hT
    have hsplit := hsum.sum_add_tsum_nat_add (K + 1)
    -- `q P T` is an integer
    have hdiv : ∀ k ∈ range (K + 1), (P : ℝ) * a k = ((P / Nat.fib (n k) : ℕ) : ℝ) := by
      intro k hk
      have hF : (Nat.fib (n k) : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr (hpos k)).ne'
      rw [Nat.cast_div (hP ▸ dvd_prod_of_mem _ hk) hF]
      simp only [ha]; field_simp
    have hint : (q : ℝ) * P * T =
        ((P * r.num - (q * ∑ k ∈ range (K + 1), P / Nat.fib (n k) : ℕ) : ℤ) : ℝ) := by
      have hT' : T = ∑' k, a k - ∑ k ∈ range (K + 1), a k := by rw [← hsplit]; ring
      calc (q : ℝ) * P * T = P * (q * ∑' k, a k) - q * (P * ∑ k ∈ range (K + 1), a k) := by
            rw [hT']; ring
        _ = P * r.num - q * ∑ k ∈ range (K + 1), ((P / Nat.fib (n k) : ℕ) : ℝ) := by
            rw [hqS, mul_sum, sum_congr rfl hdiv]
        _ = _ := by
            simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum, Nat.cast_mul, Nat.cast_sum]
    -- `T > 0`
    have hTpos : 0 < T := by
      have hs' : Summable fun j => a (j + (K + 1)) := (summable_nat_add_iff (K + 1)).mpr hsum
      refine hs'.tsum_pos (fun j => ha0 _) 0 ?_
      simp only [ha]
      have : (0 : ℝ) < Nat.fib (n (0 + (K + 1))) := by exact_mod_cast Nat.fib_pos.mpr (hpos _)
      positivity
    have hPpos : (0 : ℝ) < P := by
      have : 0 < P := hP ▸ prod_pos fun k _ => Nat.fib_pos.mpr (hpos k)
      exact_mod_cast this
    have hone : (1 : ℝ) ≤ q * P * T := by
      have hz : (0 : ℝ) < ((P * r.num - (q * ∑ k ∈ range (K + 1), P / Nat.fib (n k) : ℕ) : ℤ) : ℝ) := by
        rw [← hint]; positivity
      rw [hint]
      exact_mod_cast (Int.cast_pos.mp hz : (0 : ℤ) < _)
    -- `P φ^(K+1) ≤ φ^(∑ n_k) ≤ φ^(n_{K+1})`
    have hPle : (P : ℝ) * φ ^ (K + 1) ≤ φ ^ n (K + 1) := by
      have h1 : (P : ℝ) * φ ^ (K + 1) = ∏ k ∈ range (K + 1), ((Nat.fib (n k) : ℝ) * φ) := by
        rw [prod_mul_distrib, prod_const, card_range, hP]; push_cast; ring
      have h2' : ∏ k ∈ range (K + 1), ((Nat.fib (n k) : ℝ) * φ) ≤
          ∏ k ∈ range (K + 1), φ ^ n k :=
        Finset.prod_le_prod (fun k _ => by positivity)
          (fun k _ => fib_mul_goldenRatio_le (n k) (hpos k))
      rw [h1]
      refine h2'.trans ?_
      rw [prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hφ1.le (sum_range_le n h2 K)
    -- `T φ^(n_{K+1}) ≤ M`
    have hTle : T * φ ^ n (K + 1) ≤ M := by
      have hb : ∀ j, a (j + (K + 1)) ≤ (φ ^ 2 * φ⁻¹ ^ n (K + 1)) * φ⁻¹ ^ j := by
        intro j
        refine (one_div_fib_le _ (hpos _)).trans ?_
        rw [mul_assoc, ← pow_add]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr.le ?_) (by positivity)
        have := hmono.add_le_nat j (K + 1)
        omega
      have hs' : Summable fun j => a (j + (K + 1)) := (summable_nat_add_iff (K + 1)).mpr hsum
      have hg := (summable_geometric_of_lt_one hr0 hr).mul_left (φ ^ 2 * φ⁻¹ ^ n (K + 1))
      have hTb : T ≤ (φ ^ 2 * φ⁻¹ ^ n (K + 1)) * (1 - φ⁻¹)⁻¹ := by
        rw [← tsum_geometric_of_lt_one hr0 hr, ← tsum_mul_left]
        exact hs'.tsum_le_tsum hb hg
      have hpp : φ⁻¹ ^ n (K + 1) * φ ^ n (K + 1) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hφ0.ne', one_pow]
      have hpos' : 0 < φ ^ n (K + 1) := by positivity
      calc T * φ ^ n (K + 1) ≤ (φ ^ 2 * φ⁻¹ ^ n (K + 1)) * (1 - φ⁻¹)⁻¹ * φ ^ n (K + 1) :=
            mul_le_mul_of_nonneg_right hTb hpos'.le
        _ = M := by
          rw [hM, mul_right_comm, mul_assoc (φ ^ 2), hpp, mul_one]
    calc φ ^ (K + 1) ≤ (q * P * T) * φ ^ (K + 1) := le_mul_of_one_le_left (by positivity) hone
      _ = q * (P * φ ^ (K + 1)) * T := by ring
      _ ≤ q * φ ^ n (K + 1) * T := by gcongr
      _ = q * (T * φ ^ n (K + 1)) := by ring
      _ ≤ q * M := by gcongr
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((q : ℝ) * M) hφ1
  have := key N
  have : φ ^ N ≤ φ ^ (N + 1) := pow_le_pow_right₀ hφ1.le (Nat.le_succ N)
  linarith

/-- The conclusion of `erdos_267` for every ratio bound `c ≥ 2`. -/
theorem erdos_267_of_two_le : ∀ᵉ (n : ℕ → ℕ) (c ≥ (2 : ℚ)), StrictMono n →
    (∀ k, c ≤ n (k+1) / n k) → Irrational (∑' k, 1 / (Nat.fib <| n k)) := by
  intro n c hc _ hratio
  have h0 : 1 ≤ n 0 := by
    by_contra h
    have hz : n 0 = 0 := by omega
    have := hratio 0
    rw [hz, Nat.cast_zero, div_zero] at this
    linarith
  have hpos : ∀ k, 1 ≤ n k := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      have hk : (0 : ℚ) < n k := by exact_mod_cast ih
      have := hratio k
      rw [le_div_iff₀ hk] at this
      have : (1 : ℚ) ≤ n (k + 1) := by
        have : (1 : ℚ) ≤ n k := by exact_mod_cast ih
        nlinarith
      exact_mod_cast this
  refine irrational_of_two_mul_le n h0 fun k => ?_
  have hk : (0 : ℚ) < n k := by exact_mod_cast hpos k
  have := hratio k
  rw [le_div_iff₀ hk] at this
  have : (2 : ℚ) * n k ≤ n (k + 1) := by nlinarith
  exact_mod_cast this

/-- The remaining case `1 < c < 2` implies Formal Conjectures' `erdos_267`. -/
theorem erdos_267_of_lt_two
    (h : ∀ᵉ (n : ℕ → ℕ) (c > (1 : ℚ)), c < 2 → StrictMono n → (∀ k, c ≤ n (k+1) / n k) →
      Irrational (∑' k, 1 / (Nat.fib <| n k))) :
    type_of% @_root_.Erdos267.erdos_267 := by
  intro n c hc hmono hratio
  rcases lt_or_ge c 2 with hc2 | hc2
  · exact h n c hc hc2 hmono hratio
  · exact erdos_267_of_two_le n c hc2 hmono hratio

end ErdosSwarm.Erdos267
