import Mathlib
import FormalConjectures.ErdosProblems.«350»

/-!
# Erdős #350: distinct subset sums force `∑ 1 / a < 2` (Ryavec) and `∑ (1 / a) ^ s < 1 / (1 - 2 ^ (-s))`

FC `Erdos350.erdos_350`: if all subsets of a finite `A ⊆ ℕ` have distinct sums, then
`∑ n ∈ A, 1 / n < 2`. FC `Erdos350.erdos_350.variants.strengthening` (Hanson–Steele–Stenger):
for `s > 0`, `∑ n ∈ A, (1 / n) ^ s < 1 / (1 - 2 ^ (-s))`.

* The `2 ^ #A` subset sums are distinct naturals in `[0, ∑ A]`, so `2 ^ #A ≤ ∑ A + 1`; the same
  holds for every subset of `A`. Also `0 ∉ A`, since `{0}` and `∅` have the same sum.
* Ryavec's Abel summation, phrased as an induction that adds a new maximum `m` to `s`. With
  `n = #A` and `B = ∑ A - (2 ^ n - 1) ≥ 0`, every weight `0 ≤ w` with `w * x * 2 ^ n ≤ 2` on `A`
  satisfies `∑ a ∈ A, 1 / a + B * w ≤ 2 - 2 / 2 ^ n`. In the step, apply the hypothesis for `s`
  at the weight `2 / (m * 2 ^ #s)`, which is allowed since every `x ∈ s` is below `m`.
  `w = 0` gives `∑ a ∈ A, 1 / a ≤ 2 - 2 / 2 ^ #A < 2`.
* The same induction for any `f` with an antitone slope bound `g` (`f x + g x * (x - y) ≤ f y`):
  `∑ a ∈ A, f a + B * w ≤ ∑ i < #A, f (2 ^ i)` for `w ≤ g` on `A` (`sum_add_le_of_tangent`). For
  `f x = (1 / x) ^ s` and `g x = s * (1 / x) ^ (s + 1)` the tangent bound is Bernoulli's
  inequality with exponent `s + 1`, and `∑ i < n, (2 ^ (-s)) ^ i < 1 / (1 - 2 ^ (-s))`.
-/

open Finset

namespace ErdosSwarm.Erdos350

/-- Subsets inherit distinct subset sums. -/
theorem decidableDistinctSubsetSums_mono {A B : Finset ℕ} (h : B ⊆ A)
    (hA : A.DecidableDistinctSubsetSums) : B.DecidableDistinctSubsetSums :=
  fun X hX Y hY hne => hA X (hX.trans h) Y (hY.trans h) hne

/-- `0 ∉ A`: otherwise `{0}` and `∅` have the same sum. -/
theorem zero_not_mem {A : Finset ℕ} (hA : A.DecidableDistinctSubsetSums) : 0 ∉ A := by
  intro h0
  have := hA {0} (by simpa using h0) ∅ (empty_subset _) (by simp)
  simp at this

/-- The `2 ^ #A` subset sums are distinct and lie in `[0, ∑ A]`. -/
theorem two_pow_card_le {A : Finset ℕ} (hA : A.DecidableDistinctSubsetSums) :
    2 ^ #A ≤ A.sum id + 1 := by
  have h : #A.powerset ≤ #(range (A.sum id + 1)) := by
    apply card_le_card_of_injOn (fun X => X.sum id)
    · intro X hX
      have hX' : X ⊆ A := mem_powerset.1 (mem_coe.1 hX)
      exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (sum_le_sum_of_subset hX')))
    · intro X hX Y hY hXY
      by_contra hne
      exact hA X (mem_powerset.1 (mem_coe.1 hX)) Y (mem_powerset.1 (mem_coe.1 hY)) hne hXY
  simpa using h

/-- The real form of `two_pow_card_le`. -/
theorem two_pow_card_sub_one_le {A : Finset ℕ} (hA : A.DecidableDistinctSubsetSums) :
    (2 : ℝ) ^ #A - 1 ≤ ∑ a ∈ A, (a : ℝ) := by
  have h := two_pow_card_le hA
  have h' : ((2 ^ #A : ℕ) : ℝ) ≤ ((A.sum id + 1 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  simp only [id] at h'
  linarith

/-- Ryavec's Abel summation as an induction on the maximum: for every weight `0 ≤ w` with
`w * x * 2 ^ #A ≤ 2` on `A`, `∑ 1 / a + (∑ a - (2 ^ #A - 1)) * w ≤ 2 - 2 / 2 ^ #A`. -/
theorem sum_inv_add_le (A : Finset ℕ) (hA : A.DecidableDistinctSubsetSums) (w : ℝ)
    (hw0 : 0 ≤ w) (hw : ∀ x ∈ A, w * x * 2 ^ #A ≤ 2) :
    ∑ a ∈ A, (1 / a : ℝ) + ((∑ a ∈ A, (a : ℝ)) - (2 ^ #A - 1)) * w ≤ 2 - 2 / 2 ^ #A := by
  induction A using Finset.induction_on_max generalizing w with
  | empty => simp
  | insert m s hlt ih =>
    have hms : m ∉ s := fun h => lt_irrefl m (hlt m h)
    have hs : s.DecidableDistinctSubsetSums :=
      decidableDistinctSubsetSums_mono (subset_insert m s) hA
    have hm0 : 0 < m :=
      Nat.pos_of_ne_zero fun h => zero_not_mem hA (h ▸ mem_insert_self m s)
    have hB := two_pow_card_sub_one_le hA
    have hB' := two_pow_card_sub_one_le hs
    rw [card_insert_of_notMem hms, sum_insert hms] at hB
    have hwm := hw m (mem_insert_self m s)
    rw [card_insert_of_notMem hms] at hwm ⊢
    rw [sum_insert hms, sum_insert hms]
    set c : ℝ := 2 ^ #s with hc_def
    have hc : 0 < c := by positivity
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
    set u : ℝ := 1 / (m * c) with hu_def
    have hu0 : 0 < u := by positivity
    have hum : u * m * c = 1 := by
      rw [hu_def]; field_simp
    have ih' := ih hs (2 * u) (by positivity) (by
      intro x hx
      have hx' : (x : ℝ) ≤ m := by exact_mod_cast (hlt x hx).le
      have : 2 * u * x * c ≤ 2 * u * m * c := by
        have := mul_le_mul_of_nonneg_left hx' (by positivity : (0 : ℝ) ≤ 2 * u)
        nlinarith
      nlinarith)
    have h2 : (2 : ℝ) ^ (#s + 1) = 2 * c := by rw [pow_succ, hc_def]; ring
    rw [h2] at hB hwm ⊢
    have h1m : (1 / (m : ℝ)) = c * u := by
      rw [hu_def]; field_simp
    have h2c : (2 : ℝ) / (2 * c) = m * u := by
      rw [hu_def]; field_simp
    have h2c' : (2 : ℝ) / c = 2 * (m * u) := by
      rw [hu_def]; field_simp
    rw [h1m, h2c]
    rw [h2c'] at ih'
    have hwu : w ≤ u := by
      have : w * m * c ≤ u * m * c := by nlinarith
      have hmc : 0 < (m : ℝ) * c := by positivity
      nlinarith
    set S := ∑ a ∈ s, (1 / a : ℝ)
    set T := ∑ a ∈ s, (a : ℝ)
    nlinarith [mul_nonneg (sub_nonneg.2 hB) (sub_nonneg.2 hwu),
      mul_nonneg (sub_nonneg.2 hB') hu0.le]

/-- FC `erdos_350` (Ryavec). -/
theorem erdos_350 (A : Finset ℕ) (hA : A.DecidableDistinctSubsetSums) :
    ∑ n ∈ A, (1 / n : ℝ) < 2 := by
  have h := sum_inv_add_le A hA 0 le_rfl (by intro x _; simp)
  simp only [mul_zero, add_zero] at h
  have : (0 : ℝ) < 2 / 2 ^ #A := by positivity
  linarith

/-- Tomić–Weyl form of the same induction: for `f` with an antitone slope bound `g ≥ 0`
(`f x + g x * (x - y) ≤ f y` for `x, y > 0`), every weight `0 ≤ w ≤ g` on `A` satisfies
`∑ f a + (∑ a - (2 ^ #A - 1)) * w ≤ ∑ i < #A, f (2 ^ i)`. -/
theorem sum_add_le_of_tangent (f g : ℝ → ℝ) (hg : ∀ x y, 0 < x → x ≤ y → g y ≤ g x)
    (htan : ∀ x y, 0 < x → 0 < y → f x + g x * (x - y) ≤ f y)
    (A : Finset ℕ) (hA : A.DecidableDistinctSubsetSums) (w : ℝ) (hw : ∀ x ∈ A, w ≤ g x) :
    ∑ a ∈ A, f a + ((∑ a ∈ A, (a : ℝ)) - (2 ^ #A - 1)) * w ≤
      ∑ i ∈ range #A, f (2 ^ i) := by
  induction A using Finset.induction_on_max generalizing w with
  | empty => simp
  | insert m s hlt ih =>
    have hms : m ∉ s := fun h => lt_irrefl m (hlt m h)
    have hs : s.DecidableDistinctSubsetSums :=
      decidableDistinctSubsetSums_mono (subset_insert m s) hA
    have hm0 : 0 < m :=
      Nat.pos_of_ne_zero fun h => zero_not_mem hA (h ▸ mem_insert_self m s)
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
    have hB := two_pow_card_sub_one_le hA
    rw [card_insert_of_notMem hms, sum_insert hms] at hB
    have hwm := hw m (mem_insert_self m s)
    have ih' := ih hs (g m) (by
      intro x hx
      have hx0 : 0 < x := Nat.pos_of_ne_zero fun h => zero_not_mem hs (h ▸ hx)
      exact hg x m (by exact_mod_cast hx0) (by exact_mod_cast (hlt x hx).le))
    have ht := htan m (2 ^ #s) hmR (by positivity)
    rw [card_insert_of_notMem hms, sum_insert hms, sum_insert hms, sum_range_succ]
    have h2 : (2 : ℝ) ^ (#s + 1) = 2 * 2 ^ #s := by rw [pow_succ]; ring
    rw [h2] at hB ⊢
    have hD : (w - g m) * ((m + ∑ a ∈ s, (a : ℝ)) - (2 * 2 ^ #s - 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    nlinarith

/-- The tangent line of `x ↦ (1 / x) ^ s` at `x` lies below it (Bernoulli). -/
theorem rpow_tangent {s x y : ℝ} (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) :
    (1 / x) ^ s + s * (1 / x) ^ (s + 1) * (x - y) ≤ (1 / y) ^ s := by
  have hb := one_add_mul_self_le_rpow_one_add (s := x / y - 1)
    (by have : 0 ≤ x / y := by positivity
        linarith) (p := s + 1) (by linarith)
  rw [add_sub_cancel] at hb
  have hxy : (x / y) ^ (s + 1) * (1 / x) ^ (s + 1) = (1 / y) ^ (s + 1) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  have hy1 : (1 / y) ^ (s + 1) = (1 / y) ^ s * (1 / y) := Real.rpow_add_one (by positivity) s
  have hx1 : (1 / x) ^ (s + 1) = (1 / x) ^ s * (1 / x) := Real.rpow_add_one (by positivity) s
  have key := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ (1 / x) ^ (s + 1) * y)
  have eR : (x / y) ^ (s + 1) * ((1 / x) ^ (s + 1) * y) = (1 / y) ^ s := by
    rw [← mul_assoc, hxy, hy1]; field_simp
  have eL : (1 + (s + 1) * (x / y - 1)) * ((1 / x) ^ (s + 1) * y) =
      (1 / x) ^ s + s * (1 / x) ^ (s + 1) * (x - y) := by
    rw [hx1]
    set X := (1 / x) ^ s
    field_simp; ring
  linarith

/-- FC `erdos_350.variants.strengthening` (Hanson–Steele–Stenger). -/
theorem erdos_350_strengthening (A : Finset ℕ) (hA : A.DecidableDistinctSubsetSums)
    (s : ℝ) (hs : 0 < s) : ∑ n ∈ A, (1 / n : ℝ) ^ s < 1 / (1 - 2 ^ (-s)) := by
  have h := sum_add_le_of_tangent (fun x => (1 / x) ^ s) (fun x => s * (1 / x) ^ (s + 1))
    (by
      intro x y hx hxy
      have : 1 / y ≤ 1 / x := one_div_le_one_div_of_le hx hxy
      have := Real.rpow_le_rpow (by have : 0 < y := hx.trans_le hxy; positivity) this
        (by linarith : (0 : ℝ) ≤ s + 1)
      exact mul_le_mul_of_nonneg_left this hs.le)
    (fun x y hx hy => rpow_tangent hs hx hy) A hA 0 (by
      intro x hx
      have hx0 : 0 < x := Nat.pos_of_ne_zero fun h => zero_not_mem hA (h ▸ hx)
      have : (0 : ℝ) < x := by exact_mod_cast hx0
      positivity)
  simp only [mul_zero, add_zero] at h
  set r : ℝ := (1 / 2) ^ s with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs
  have hpow : ∀ i : ℕ, (1 / (2 : ℝ) ^ i) ^ s = r ^ i := by
    intro i
    calc (1 / (2 : ℝ) ^ i) ^ s = ((1 / 2 : ℝ) ^ (i : ℝ)) ^ s := by
          rw [Real.rpow_natCast, one_div_pow]
      _ = (1 / 2 : ℝ) ^ ((i : ℝ) * s) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = (1 / 2 : ℝ) ^ (s * (i : ℝ)) := by rw [mul_comm]
      _ = ((1 / 2 : ℝ) ^ s) ^ (i : ℝ) := Real.rpow_mul (by norm_num) _ _
      _ = r ^ i := by rw [Real.rpow_natCast]
  simp only [hpow] at h
  have h2 : (2 : ℝ) ^ (-s) = r := by
    rw [Real.rpow_neg (by norm_num), hr, Real.div_rpow (by norm_num) (by norm_num),
      Real.one_rpow, one_div]
  rw [h2]
  have hg : ∑ i ∈ range #A, r ^ i = (1 - r ^ #A) / (1 - r) := by
    rw [geom_sum_eq hr1.ne, div_eq_div_iff (sub_ne_zero.2 hr1.ne) (sub_ne_zero.2 hr1.ne')]
    ring
  rw [hg] at h
  have hrn : 0 < r ^ #A := by positivity
  have h1r : 0 < 1 - r := by linarith
  calc ∑ n ∈ A, (1 / n : ℝ) ^ s ≤ (1 - r ^ #A) / (1 - r) := h
    _ < 1 / (1 - r) := by gcongr; linarith

end ErdosSwarm.Erdos350
