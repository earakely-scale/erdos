import FormalConjectures.ErdosProblems.«886»

/-!
# Erdős #886 `variants.rosenfeld_bound`: at most `1 + C²` divisors in `[√n, √n + C n^(1/4)]`

FC `Erdos886.erdos_886.variants.rosenfeld_bound` (Erdős–Rosenfeld 1997) states that for every
`C > 0` and all large `n`, the number of divisors `d` of `n` with
`n^(1/2) ≤ d ≤ n^(1/2) + C n^(1/4)` is at most `1 + C²`. The bound holds for every `n`.

Write `r = n^(1/2)`, `q = n^(1/4)` (so `q² = r` and `r² = n`). For a divisor `d` of `n` in the
window, the integer `k(d) = d + n / d` satisfies

* `d · (d + n/d − 2r) = (d − r)²`, so `2r ≤ k(d)`;
* `(d − r)² ≤ (C q)² = C² r ≤ C² d`, so `k(d) ≤ 2r + C²`.

The map `k` is strictly increasing on divisors `d` with `n ≤ d²` (`add_div_lt_add_div`): if
`a < b` and `b + n/b ≤ a + n/a`, then `0 ≥ b (b + n/b) − b (a + n/a) = (b − a)(b − n/a) > 0`,
because `n/a ≤ a < b`. So the window's divisors inject into the naturals in
`[⌈2r⌉, ⌊2r + C²⌋]`, of which there are at most `1 + C²`.
-/

namespace ErdosSwarm.Erdos886

open Finset

/-- `d ↦ d + n / d` is strictly increasing on divisors `d` of `n` with `n ≤ d²`: if `a < b` both
divide `n` and `n ≤ a * a`, then `a + n / a < b + n / b`. -/
theorem add_div_lt_add_div {n a b : ℕ} (ha : a ∣ n) (hb : b ∣ n) (hab : a < b)
    (han : n ≤ a * a) : a + n / a < b + n / b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · have hn : n = 0 := by simpa using han
    subst hn
    simpa using hab
  have hb0 : 0 < b := ha0.trans hab
  obtain ⟨e, he⟩ := ha
  obtain ⟨g, hg⟩ := hb
  have h1 : n / a = e := by rw [he, Nat.mul_div_cancel_left _ ha0]
  have h2 : n / b = g := by rw [hg, Nat.mul_div_cancel_left _ hb0]
  rw [h1, h2]
  have hea : e ≤ a := Nat.le_of_mul_le_mul_left (he ▸ han) ha0
  have heb : e < b := lt_of_le_of_lt hea hab
  by_contra hcon'
  have hcon := not_lt.1 hcon'
  have hbg : b * g = a * e := hg.symm.trans he
  have key : b * (b + g) ≤ b * (a + e) := Nat.mul_le_mul_left b hcon
  zify at hab heb key hbg
  nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 heb)]

/-- The window's divisors satisfy `n ≤ d²`, and `d + n / d` lies in `[2r, 2r + C²]`, where
`r = n^(1/2)`. -/
theorem window_bounds {n d : ℕ} {C : ℝ} (hd : d ∣ n) (hn : n ≠ 0)
    (h1 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ))
    (h2 : (d : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) + C * (n : ℝ) ^ (1 / 4 : ℝ)) :
    n ≤ d * d ∧ 2 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((d + n / d : ℕ) : ℝ) ∧
      ((d + n / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) + C ^ 2 := by
  set r : ℝ := (n : ℝ) ^ (1 / 2 : ℝ) with hr_def
  set q : ℝ := (n : ℝ) ^ (1 / 4 : ℝ) with hq_def
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hrr : r ^ 2 = n := by
    rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hqq : q ^ 2 = r := by
    rw [hq_def, hr_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hn (Nat.eq_zero_of_zero_dvd hd)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have hcast : ((d + n / d : ℕ) : ℝ) = d + (n : ℝ) / d := by
    rw [Nat.cast_add, Nat.cast_div hd (by exact_mod_cast hd0)]
  set e : ℝ := (n : ℝ) / d with he_def
  have he : (d : ℝ) * e = n := by rw [he_def]; field_simp
  have hid : (d : ℝ) * (d + e - 2 * r) = (d - r) ^ 2 := by linear_combination he - hrr
  refine ⟨?_, ?_, ?_⟩
  · have : (n : ℝ) ≤ (d : ℝ) * d := by nlinarith
    exact_mod_cast this
  · rw [hcast]
    have h0 : 0 ≤ (d : ℝ) * (d + e - 2 * r) := hid ▸ sq_nonneg _
    have := (mul_nonneg_iff_of_pos_left hdpos).1 h0
    linarith
  · rw [hcast]
    have hsq : (d - r) ^ 2 ≤ (C * q) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hC2 : (C * q) ^ 2 = C ^ 2 * r := by rw [mul_pow, hqq]
    have hrd : C ^ 2 * r ≤ C ^ 2 * d := mul_le_mul_of_nonneg_left h1 (sq_nonneg C)
    have : (d : ℝ) * (d + e - 2 * r) ≤ (d : ℝ) * C ^ 2 := by nlinarith
    have := le_of_mul_le_mul_left this hdpos
    linarith

/-- For every real `C` and every `n`, at most `1 + C²` divisors of `n` lie in
`[n^(1/2), n^(1/2) + C n^(1/4)]`. -/
theorem card_window_le (n : ℕ) (C : ℝ) :
    (((Nat.divisors n).filter (fun (d : ℕ) =>
      (n : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ∧
        (d : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) + C * (n : ℝ) ^ (1 / 4 : ℝ))).card : ℝ) ≤ 1 + C ^ 2 := by
  set S := (Nat.divisors n).filter (fun (d : ℕ) =>
      (n : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ∧
        (d : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) + C * (n : ℝ) ^ (1 / 4 : ℝ)) with hS
  set r : ℝ := (n : ℝ) ^ (1 / 2 : ℝ) with hr_def
  have hr0 : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hmem : ∀ d ∈ S, d ∣ n ∧ n ≠ 0 ∧ n ≤ d * d ∧ 2 * r ≤ ((d + n / d : ℕ) : ℝ) ∧
      ((d + n / d : ℕ) : ℝ) ≤ 2 * r + C ^ 2 := by
    intro d hdS
    rw [hS, Finset.mem_filter, Nat.mem_divisors] at hdS
    obtain ⟨⟨hd, hn⟩, h1, h2⟩ := hdS
    exact ⟨hd, hn, window_bounds hd hn h1 h2⟩
  have hinj : Set.InjOn (fun d : ℕ => d + n / d) (S : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨ha1, -, ha3, -⟩ := hmem a ha
    obtain ⟨hb1, -, hb3, -⟩ := hmem b hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (add_div_lt_add_div ha1 hb1 h ha3).ne hab
    · exact (add_div_lt_add_div hb1 ha1 h hb3).ne hab.symm
  have hsub : S.image (fun d : ℕ => d + n / d) ⊆ Finset.Icc ⌈2 * r⌉₊ ⌊2 * r + C ^ 2⌋₊ := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨d, hdS, rfl⟩ := hk
    obtain ⟨-, -, -, hlo, hhi⟩ := hmem d hdS
    rw [Finset.mem_Icc]
    exact ⟨Nat.ceil_le.2 hlo, Nat.le_floor hhi⟩
  have hcard : S.card ≤ ⌊2 * r + C ^ 2⌋₊ + 1 - ⌈2 * r⌉₊ := by
    rw [← Finset.card_image_of_injOn hinj, ← Nat.card_Icc]
    exact Finset.card_le_card hsub
  have hfl : (⌊2 * r + C ^ 2⌋₊ : ℝ) ≤ 2 * r + C ^ 2 := Nat.floor_le (by positivity)
  have hce : 2 * r ≤ (⌈2 * r⌉₊ : ℝ) := Nat.le_ceil _
  calc (S.card : ℝ) ≤ ((⌊2 * r + C ^ 2⌋₊ + 1 - ⌈2 * r⌉₊ : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 1 + C ^ 2 := by
      rcases le_or_gt ⌈2 * r⌉₊ (⌊2 * r + C ^ 2⌋₊ + 1) with h | h
      · rw [Nat.cast_sub h]
        push_cast
        linarith
      · rw [Nat.sub_eq_zero_of_le h.le]
        push_cast
        positivity

/-- **Erdős #886, `variants.rosenfeld_bound`** (Erdős–Rosenfeld). For every `C > 0` and all
large `n` (in fact every `n`), at most `1 + C²` divisors of `n` lie in
`[n^(1/2), n^(1/2) + C n^(1/4)]`. -/
theorem rosenfeld_bound : type_of% @_root_.Erdos886.erdos_886.variants.rosenfeld_bound :=
  fun C _ => Filter.Eventually.of_forall fun n => card_window_le n C

end ErdosSwarm.Erdos886
