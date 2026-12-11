import FormalConjectures.ErdosProblems.«264»

/-!
# Erdős #264 `variants.example`: `2^(2^n)` is an irrationality sequence

FC `Erdos264.erdos_264.variants.example`: for every bounded integer sequence `b n` with
`2^(2^n) + b n ≠ 0`, the sum `∑ 1 / (2^(2^n) + b n)` is irrational.

Write `y n = 2^(2^n)` (so `y (n+1) = y n ^ 2`), `X n = y n + b n` with `|b n| ≤ B`,
`D N = ∏_{n ≤ N} X n` and `T N = ∑_{n > N} 1 / X n`. Suppose the sum is `p / q`.
* `I N = q · D N · T N` is an integer (`exists_int_eq`).
* `T N = 1 / X (N+1) + T (N+1)` and `D (N+1) = D N · X (N+1)` give
  `I (N+1) - I N = q · D N · ((X (N+1) - 1) · T (N+1) - 1 / X (N+1))` (`I_succ_sub`).
* With `y = y (N+1)`: `|D N| ≤ K · 2^N · y` (`D_bound`), and the bracket is `O(1/y²)`
  (`bracket_bound`), because `X (N+1) (X (N+1) - 1) - X (N+2) = (2 b (N+1) - 1) y + O(1)` and
  `T (N+2) ≤ 4 / y⁴`. So `|I (N+1) - I N| < 1` and the bracket vanishes for all large `N`.
* Two consecutive vanishing brackets force `X (N+1) (X (N+1) - 1) = X (N+2) - 1`
  (`sq_sub_eq_of_bracket`), i.e. `(2 b (N+1) - 1) y = b (N+2) - 1 - b (N+1)² + b (N+1)`.
  That is impossible once `y > B² + 2B + 1` (`sq_sub_ne`).
-/

namespace ErdosSwarm.Erdos264Example

open Finset

/-- `y n = 2^(2^n)`. -/
noncomputable def y (n : ℕ) : ℝ := (2 : ℝ) ^ (2 ^ n)

theorem y_succ (n : ℕ) : y (n + 1) = y n ^ 2 := by
  unfold y; rw [pow_succ, pow_mul]

theorem y_gt (n : ℕ) : (n : ℝ) + 1 < y n := by
  unfold y
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : 2 ^ n < 2 ^ (2 ^ n) := Nat.lt_two_pow_self
  have h3 : n + 1 < 2 ^ (2 ^ n) := by omega
  exact_mod_cast h3

theorem y_pos (n : ℕ) : 0 < y n := by unfold y; positivity

theorem y_one_le (n : ℕ) : 1 ≤ y n := by have := y_gt n; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem y_mul_two_pow_le (m k : ℕ) (hm : 2 ≤ y m) : 2 ^ k * y m ≤ y (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h2 : 2 ≤ y (m + k) := by nlinarith
    rw [← add_assoc, y_succ, pow_succ]
    nlinarith

theorem two_div_y_le (m k : ℕ) (hm : 2 ≤ y m) : 2 / y (k + m) ≤ 2 / y m * (1 / 2 : ℝ) ^ k := by
  have h := y_mul_two_pow_le m k hm
  have hy : 0 < y m := by linarith
  rw [add_comm, one_div_pow, ← div_eq_mul_one_div, div_div,
    div_le_div_iff₀ (by linarith [y_pos (m + k)]) (by positivity)]
  nlinarith

/-- For every `C`, eventually `C · 2^N < y (N+1)`. -/
theorem exists_growth (C : ℝ) : ∃ N1 : ℕ, ∀ N ≥ N1, C * 2 ^ N < y (N + 1) := by
  obtain ⟨m, hm⟩ := exists_nat_gt C
  refine ⟨m, fun N hN => ?_⟩
  have h1 : m < 2 ^ N := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) hN)
  have h1' : (m : ℝ) < 2 ^ N := by exact_mod_cast h1
  have h2 : 2 * N ≤ 2 ^ (N + 1) := by
    have : N < 2 ^ N := Nat.lt_two_pow_self
    rw [pow_succ]; omega
  have h3 : (2 : ℝ) ^ N * 2 ^ N ≤ y (N + 1) := by
    unfold y
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hp : (0 : ℝ) < 2 ^ N := by positivity
  nlinarith

section

variable (X : ℕ → ℤ) (B : ℕ)

/-- The threshold from which `y n` dominates `B`. -/
def N0 (B : ℕ) : ℕ := B ^ 2 + 2 * B + 4

theorem y_large {n : ℕ} (hn : N0 B ≤ n) : (B : ℝ) ^ 2 + 2 * B + 4 < y n := by
  have hy := y_gt n
  have hn' : ((N0 B : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  unfold N0 at hn'
  push_cast at hn'
  linarith

variable (hX : ∀ n, |(X n : ℝ) - y n| ≤ B)

include hX in
theorem X_bounds {n : ℕ} (hn : N0 B ≤ n) : y n / 2 ≤ X n ∧ (X n : ℝ) ≤ 2 * y n := by
  have hy := y_large B hn
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have := abs_le.1 (hX n)
  constructor <;> nlinarith

include hX in
theorem f_le {n : ℕ} (hn : N0 B ≤ n) : 0 < (1 : ℝ) / X n ∧ (1 : ℝ) / X n ≤ 2 / y n := by
  obtain ⟨h1, -⟩ := X_bounds X B hX hn
  have hy : 0 < y n := y_pos n
  constructor
  · apply div_pos one_pos; linarith
  · rw [div_le_div_iff₀ (by linarith) hy]; linarith

include hX in
theorem summable_f : Summable fun n => (1 : ℝ) / X n := by
  rw [← summable_nat_add_iff (N0 B)]
  have hy2 : 2 ≤ y (N0 B) := by have := y_large B (le_refl (N0 B)); nlinarith
  refine Summable.of_nonneg_of_le (f := fun k => 2 / y (N0 B) * (1 / 2 : ℝ) ^ k)
    (fun k => (f_le X B hX (n := k + N0 B) (by omega)).1.le)
    (fun k => (f_le X B hX (n := k + N0 B) (by omega)).2.trans (two_div_y_le _ k hy2))
    (summable_geometric_two.mul_left _)

/-- The tail `T M = ∑_{n > M} 1 / X n`. -/
noncomputable def T (M : ℕ) : ℝ := ∑' k, (1 : ℝ) / X (k + (M + 1))

/-- `D N = ∏_{n ≤ N} X n`. -/
def D (N : ℕ) : ℤ := ∏ n ∈ range (N + 1), X n

theorem D_succ (N : ℕ) : D X (N + 1) = D X N * X (N + 1) := prod_range_succ _ _

include hX in
theorem T_succ (M : ℕ) : T X M = 1 / X (M + 1) + T X (M + 1) := by
  unfold T
  rw [((summable_nat_add_iff (M + 1)).2 (summable_f X B hX)).tsum_eq_zero_add]
  simp only [zero_add]
  congr 1
  refine tsum_congr fun k => ?_
  congr 3
  omega

include hX in
theorem T_bounds {M : ℕ} (hM : N0 B ≤ M + 1) : 0 ≤ T X M ∧ T X M ≤ 4 / y (M + 1) := by
  have hsum : Summable fun k => (1 : ℝ) / X (k + (M + 1)) :=
    (summable_nat_add_iff (M + 1)).2 (summable_f X B hX)
  have hy2 : 2 ≤ y (M + 1) := by have := y_large B hM; nlinarith
  have hterm : ∀ k, 0 ≤ (1 : ℝ) / X (k + (M + 1)) ∧
      (1 : ℝ) / X (k + (M + 1)) ≤ 2 / y (M + 1) * (1 / 2 : ℝ) ^ k := fun k =>
    ⟨(f_le X B hX (n := k + (M + 1)) (by omega)).1.le,
      (f_le X B hX (n := k + (M + 1)) (by omega)).2.trans (two_div_y_le (M + 1) k hy2)⟩
  constructor
  · exact tsum_nonneg fun k => (hterm k).1
  · calc T X M ≤ ∑' k, 2 / y (M + 1) * (1 / 2 : ℝ) ^ k :=
          hsum.tsum_le_tsum (fun k => (hterm k).2) (summable_geometric_two.mul_left _)
      _ = 4 / y (M + 1) := by rw [tsum_mul_left, tsum_geometric_two]; ring

include hX in
theorem D_bound {N : ℕ} (hN : N0 B ≤ N) :
    |(D X N : ℝ)| ≤ |(D X (N0 B) : ℝ)| * 2 ^ N * y (N + 1) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h1 : (1 : ℝ) ≤ 2 ^ (N0 B) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ y (N0 B + 1) := y_one_le _
    have h0 : 0 ≤ |(D X (N0 B) : ℝ)| := abs_nonneg _
    have h3 : (1 : ℝ) ≤ 2 ^ (N0 B) * y (N0 B + 1) := by nlinarith
    nlinarith
  | succ N hN ih =>
    rw [D_succ, Int.cast_mul, abs_mul, y_succ (N + 1), pow_succ]
    obtain ⟨h1, h2⟩ := X_bounds X B hX (n := N + 1) (by omega)
    have hy := y_pos (N + 1)
    have hX' : |(X (N + 1) : ℝ)| ≤ 2 * y (N + 1) := by
      rw [abs_le]; constructor <;> nlinarith
    calc |(D X N : ℝ)| * |(X (N + 1) : ℝ)|
        ≤ (|(D X (N0 B) : ℝ)| * 2 ^ N * y (N + 1)) * (2 * y (N + 1)) :=
          mul_le_mul ih hX' (abs_nonneg _) (by positivity)
      _ = |(D X (N0 B) : ℝ)| * (2 ^ N * 2) * y (N + 1) ^ 2 := by ring

/-- `I N = q · D N · T N` is an integer when `q · ∑ 1 / X n = p`. -/
theorem exists_int_eq (hX0 : ∀ n, X n ≠ 0) (hs : Summable fun n => (1 : ℝ) / X n)
    (p : ℤ) (q : ℕ) (hq : (q : ℝ) * ∑' n, (1 : ℝ) / X n = p) (N : ℕ) :
    ∃ z : ℤ, (z : ℝ) = q * D X N * T X N := by
  refine ⟨p * D X N - q * ∑ n ∈ range (N + 1), ∏ m ∈ (range (N + 1)).erase n, X m, ?_⟩
  have hsplit := hs.sum_add_tsum_nat_add (N + 1)
  have hD : ∀ n ∈ range (N + 1), (∏ m ∈ (range (N + 1)).erase n, (X m : ℝ)) =
      (D X N : ℝ) * (1 / (X n : ℝ)) := by
    intro n hn
    have h := Finset.mul_prod_erase (range (N + 1)) (fun m => (X m : ℝ)) hn
    have hx : (X n : ℝ) ≠ 0 := by exact_mod_cast hX0 n
    unfold D
    push_cast
    rw [← h]
    field_simp
  have hsum : (∑ n ∈ range (N + 1), ∏ m ∈ (range (N + 1)).erase n, (X m : ℝ)) =
      (D X N : ℝ) * ∑ n ∈ range (N + 1), 1 / (X n : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hD
  have hT : ∑' i, (1 : ℝ) / X (i + (N + 1)) = T X N := rfl
  rw [← hsplit, hT] at hq
  push_cast
  rw [hsum]
  linear_combination -(D X N : ℝ) * hq

theorem I_succ_sub (hT : ∀ M, T X M = 1 / X (M + 1) + T X (M + 1)) (q : ℕ) (N : ℕ) :
    (q : ℝ) * D X (N + 1) * T X (N + 1) - q * D X N * T X N =
      q * D X N * ((X (N + 1) - 1) * T X (N + 1) - 1 / X (N + 1)) := by
  rw [D_succ, hT N]
  push_cast
  ring

include hX in
/-- The bracket `(X (N+1) - 1) T (N+1) - 1 / X (N+1)` is `O(1 / y (N+1)²)`. -/
theorem bracket_bound {N : ℕ} (hN : N0 B ≤ N) :
    |((X (N + 1) : ℝ) - 1) * T X (N + 1) - 1 / X (N + 1)| ≤
      (8 * B + 136) / y (N + 1) ^ 2 := by
  set yy := y (N + 1) with hyy
  have hy := y_large B (n := N + 1) (by omega)
  have hy0 : 0 < yy := y_pos (N + 1)
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  obtain ⟨ha1, ha2⟩ := X_bounds X B hX (n := N + 1) (by omega)
  obtain ⟨hc1, hc2⟩ := X_bounds X B hX (n := N + 2) (by omega)
  have hy2 : y (N + 2) = yy ^ 2 := y_succ (N + 1)
  have hy3 : y (N + 3) = yy ^ 4 := by rw [y_succ (N + 2), hy2]; ring
  rw [hy2] at hc1 hc2
  obtain ⟨ht0, ht1⟩ := T_bounds X B hX (M := N + 2) (by omega)
  rw [show N + 2 + 1 = N + 3 by ring, hy3] at ht1
  have hTs := T_succ X B hX (N + 1)
  set a : ℝ := (X (N + 1) : ℝ) with ha
  set c : ℝ := (X (N + 2) : ℝ) with hc
  set t : ℝ := T X (N + 2) with ht
  rw [hTs]
  have hβ := abs_le.1 (hX (N + 1))
  have hγ := abs_le.1 (hX (N + 2))
  rw [← hyy] at hβ
  rw [hy2] at hγ
  have ha0 : 0 < a := by nlinarith
  have hc0 : 0 < c := by nlinarith
  -- `E = a (a - 1) - c` is at most `(2B + 2) y`.
  have hE : |a * (a - 1) - c| ≤ (2 * B + 2) * yy := by
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - yy + B) hy0.le]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ B - (a - yy)) hy0.le,
        mul_nonneg (by linarith : (0 : ℝ) ≤ B - (a - yy)) (by linarith : (0 : ℝ) ≤ B + (a - yy))]
  have hsplit : (a - 1) * (1 / c + t) - 1 / a = (a * (a - 1) - c) / (a * c) + (a - 1) * t := by
    field_simp
    ring
  rw [hsplit]
  have hac : yy ^ 3 / 4 ≤ a * c := by nlinarith
  have h1 : |(a * (a - 1) - c) / (a * c)| ≤ (8 * B + 8) / yy ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < a * c), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have := mul_le_mul hE hac (by positivity) (by positivity)
    nlinarith
  have h2 : |(a - 1) * t| ≤ 128 / yy ^ 2 := by
    have ha1' : 0 ≤ a - 1 := by nlinarith
    rw [abs_of_nonneg (mul_nonneg ha1' ht0)]
    have : (a - 1) * t ≤ 2 * yy * (4 / yy ^ 4) := mul_le_mul (by linarith) ht1 ht0 (by positivity)
    calc (a - 1) * t ≤ 2 * yy * (4 / yy ^ 4) := this
      _ = 8 / yy ^ 3 := by field_simp; ring
      _ ≤ 128 / yy ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos hy0 2, pow_pos hy0 3]
  calc |(a * (a - 1) - c) / (a * c) + (a - 1) * t|
      ≤ |(a * (a - 1) - c) / (a * c)| + |(a - 1) * t| := abs_add_le _ _
    _ ≤ (8 * B + 8) / yy ^ 2 + 128 / yy ^ 2 := add_le_add h1 h2
    _ = (8 * B + 136) / yy ^ 2 := by ring

end

/-- Two consecutive vanishing brackets force `a (a - 1) = c - 1`, where `a = X (N+1)`,
`c = X (N+2)`, `t1 = T (N+1)` and `t2 = T (N+2)`. -/
theorem sq_sub_eq_of_bracket (a c t1 t2 : ℝ) (ha : 1 < a) (hc : 1 < c)
    (h1 : (a - 1) * t1 - 1 / a = 0) (h2 : (c - 1) * t2 - 1 / c = 0) (h3 : t1 = 1 / c + t2) :
    a * (a - 1) = c - 1 := by
  have ha0 : a ≠ 0 := by linarith
  have hc0 : c ≠ 0 := by linarith
  rw [sub_eq_zero] at h1 h2
  have e1 : a * ((a - 1) * t1) = 1 := by rw [h1]; field_simp
  have e2 : c * ((c - 1) * t2) = 1 := by rw [h2]; field_simp
  have hcc : c * (1 / c) = 1 := by field_simp
  have e3 : c * ((c - 1) * t1) = c * 1 := by
    rw [h3]
    linear_combination (c - 1) * hcc + e2
  have e3' : (c - 1) * t1 = 1 := mul_left_cancel₀ hc0 e3
  have ht1 : t1 ≠ 0 := by
    rintro rfl
    simp at e3'
  have : (a * (a - 1)) * t1 = (c - 1) * t1 := by linear_combination e1 - e3'
  exact mul_right_cancel₀ ht1 this

/-- `(Y + β)(Y + β - 1) = Y² + γ - 1` is impossible for `|β|, |γ| ≤ B < Y`: it says
`(2β - 1) Y = γ - 1 - β² + β`. -/
theorem sq_sub_ne (Y β γ : ℤ) (B : ℕ) (hβ : |β| ≤ B) (hγ : |γ| ≤ B)
    (hY : (B : ℤ) ^ 2 + 2 * B + 2 ≤ Y) :
    (Y + β) * (Y + β - 1) ≠ Y ^ 2 + γ - 1 := by
  intro h
  obtain ⟨hβ1, hβ2⟩ := abs_le.1 hβ
  obtain ⟨hγ1, hγ2⟩ := abs_le.1 hγ
  have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg B
  have hB2 : (0 : ℤ) ≤ (B : ℤ) ^ 2 := sq_nonneg _
  have hY0 : (0 : ℤ) ≤ Y := by linarith
  rcases le_or_gt β 0 with hb | hb
  · nlinarith [mul_nonneg (neg_nonneg.2 hb) (by linarith : (0 : ℤ) ≤ Y),
      mul_nonneg (neg_nonneg.2 hb) (by linarith : (0 : ℤ) ≤ β + B),
      mul_nonneg hB (by linarith : (0 : ℤ) ≤ β + B)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ β - 1) (by linarith : (0 : ℤ) ≤ Y),
      mul_nonneg (by linarith : (0 : ℤ) ≤ β - 1) (by linarith : (0 : ℤ) ≤ β)]

/-- **The general statement.** If `|X n - 2^(2^n)| ≤ B` and `X n ≠ 0` for all `n`, then
`∑ 1 / X n` is irrational. -/
theorem irrational_of_bounded (X : ℕ → ℤ) (B : ℕ) (hXZ : ∀ n, |X n - 2 ^ (2 ^ n)| ≤ (B : ℤ))
    (hX0 : ∀ n, X n ≠ 0) : Irrational (∑' n, (1 : ℝ) / X n) := by
  have hX : ∀ n, |(X n : ℝ) - y n| ≤ B := by
    intro n
    have := hXZ n
    unfold y
    exact_mod_cast this
  have hs := summable_f X B hX
  have hT := T_succ X B hX
  rintro ⟨r, hr⟩
  have hqne : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have hq : (r.den : ℝ) * ∑' n, (1 : ℝ) / X n = r.num := by
    rw [← hr, Rat.cast_def]
    field_simp
  obtain ⟨N1, hN1⟩ := exists_growth ((r.den : ℝ) * |(D X (N0 B) : ℝ)| * (8 * B + 136))
  have hvan : ∀ N, N0 B ≤ N → N1 ≤ N →
      ((X (N + 1) : ℝ) - 1) * T X (N + 1) - 1 / X (N + 1) = 0 := by
    intro N hN0 hN1'
    obtain ⟨z1, hz1⟩ := exists_int_eq X hX0 hs r.num r.den hq N
    obtain ⟨z2, hz2⟩ := exists_int_eq X hX0 hs r.num r.den hq (N + 1)
    have hdiff := I_succ_sub X hT r.den N
    have hDb := D_bound X B hX hN0
    have hbr := bracket_bound X B hX hN0
    have hg := hN1 N hN1'
    have hy0 := y_pos (N + 1)
    set br := ((X (N + 1) : ℝ) - 1) * T X (N + 1) - 1 / X (N + 1) with hbr_def
    have hlt : |((z2 - z1 : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [hz1, hz2, hdiff, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hK : 0 ≤ |(D X (N0 B) : ℝ)| := abs_nonneg _
      calc (r.den : ℝ) * |(D X N : ℝ)| * |br|
          ≤ (r.den : ℝ) * (|(D X (N0 B) : ℝ)| * 2 ^ N * y (N + 1)) *
              ((8 * B + 136) / y (N + 1) ^ 2) := by
            gcongr
        _ = ((r.den : ℝ) * |(D X (N0 B) : ℝ)| * (8 * B + 136) * 2 ^ N) / y (N + 1) := by
            field_simp
        _ < 1 := by rw [div_lt_one hy0]; exact hg
    have hz : z2 = z1 := by
      have : |z2 - z1| < 1 := by exact_mod_cast hlt
      rw [abs_lt] at this
      omega
    have h0 : (r.den : ℝ) * D X N * br = 0 := by
      rw [← hdiff, ← hz1, ← hz2, hz, sub_self]
    have hD0 : (D X N : ℝ) ≠ 0 := by
      unfold D
      push_cast
      exact prod_ne_zero_iff.2 fun n _ => by exact_mod_cast hX0 n
    rcases mul_eq_zero.1 h0 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hqne
      · exact absurd h hD0
    · exact h
  set N := max (N0 B) N1 with hN
  have hv1 := hvan N (le_max_left _ _) (le_max_right _ _)
  have hv2 := hvan (N + 1) (by omega) (by omega)
  have hT1 := hT (N + 1)
  obtain ⟨ha1, -⟩ := X_bounds X B hX (n := N + 1) (by omega)
  obtain ⟨hc1, -⟩ := X_bounds X B hX (n := N + 1 + 1) (by omega)
  have hya := y_large B (n := N + 1) (by omega)
  have hyc := y_large B (n := N + 1 + 1) (by omega)
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have heq := sq_sub_eq_of_bracket (X (N + 1)) (X (N + 1 + 1)) (T X (N + 1)) (T X (N + 1 + 1))
    (by nlinarith) (by nlinarith) hv1 hv2 hT1
  have heqZ : X (N + 1) * (X (N + 1) - 1) = X (N + 1 + 1) - 1 := by exact_mod_cast heq
  set Y : ℤ := 2 ^ (2 ^ (N + 1)) with hYdef
  have hY2 : (2 : ℤ) ^ (2 ^ (N + 1 + 1)) = Y ^ 2 := by rw [hYdef, pow_succ 2 (N + 1), pow_mul]
  have hYge : (B : ℤ) ^ 2 + 2 * B + 2 ≤ Y := by
    have h : ((B : ℝ) ^ 2 + 2 * B + 4) < (2 : ℝ) ^ (2 ^ (N + 1)) := hya
    have h' : ((B : ℤ) ^ 2 + 2 * B + 4) < 2 ^ (2 ^ (N + 1)) := by exact_mod_cast h
    omega
  have hβ := hXZ (N + 1)
  have hγ := hXZ (N + 1 + 1)
  rw [hY2] at hγ
  apply sq_sub_ne Y (X (N + 1) - Y) (X (N + 1 + 1) - Y ^ 2) B hβ hγ hYge
  rw [show Y + (X (N + 1) - Y) = X (N + 1) by ring,
    show Y ^ 2 + (X (N + 1 + 1) - Y ^ 2) = X (N + 1 + 1) by ring]
  exact heqZ

/-- FC `Erdos264.erdos_264.variants.example`: `2^(2^n)` is an irrationality sequence. -/
theorem variants_example : type_of% @_root_.Erdos264.erdos_264.variants.example := by
  intro b hbu hbl h0 _
  obtain ⟨U, hU⟩ := hbu
  obtain ⟨L, hL⟩ := hbl
  have hM : 0 ≤ max |U| |L| := le_max_of_le_left (abs_nonneg U)
  have hb : ∀ n, |b n| ≤ (((max |U| |L|).toNat : ℕ) : ℤ) := by
    intro n
    have h1 : b n ≤ U := hU ⟨n, rfl⟩
    have h2 : L ≤ b n := hL ⟨n, rfl⟩
    rw [Int.toNat_of_nonneg hM, abs_le]
    constructor
    · have := neg_abs_le L; have := le_max_right |U| |L|; linarith
    · have := le_abs_self U; have := le_max_left |U| |L|; linarith
  have key := irrational_of_bounded (fun n => ((2 ^ (2 ^ n) : ℕ) : ℤ) + b n) _
    (fun n => by
      have : ((2 ^ (2 ^ n) : ℕ) : ℤ) + b n - 2 ^ (2 ^ n) = b n := by push_cast; ring
      rw [this]
      exact hb n)
    (fun n h => h0 ⟨n, h⟩)
  convert key using 3 with n
  push_cast
  rfl

end ErdosSwarm.Erdos264Example
