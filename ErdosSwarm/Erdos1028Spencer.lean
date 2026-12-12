import Mathlib
import ErdosSwarm.Erdos1028Lower

/-!
# Erdős #1028: the Erdős–Spencer lower bound `n^{3/2} ≪ H n`

FC `Erdos1028.erdos_1028.variants.erdos_spencer` states `(fun n => n^{3/2}) ≪ H`, where `H n` is
the least `K` such that some `±1` colouring `f` keeps every imbalance
`|∑_{x<y ∈ X} f x y|` of a set `X ⊆ {1, …, n}` at most `K`.

Fix such a colouring and such a `K`. Split `{1, …, n}` into `L = {1, …, m}` and
`R = {m+1, …, n}` with `m = ⌊n/2⌋`.

* **Bipartite sums are small.** For `A ⊆ L` and `B ⊆ R` every element of `A` lies below every
  element of `B`, so `s(A ∪ B) = s A + s B + e(A, B)` with `e(A, B) = ∑_{a ∈ A} ∑_{b ∈ B} f a b`
  (`pairSum_union`). Hence `|e(A, B)| ≤ 3K`.
* **Signs.** For a sign vector `σ` on `L` (encoded by `T ⊆ L`) put
  `S_j(σ) = ∑_{i ∈ L} f i j · σ_i`. Choosing `τ_j = sign S_j` and splitting `L` and `R` by sign,
  `∑_{j ∈ R} |S_j(σ)|` is a signed sum of four `e(A, B)`, so it is at most `12K`
  (`sum_abs_linSum_le`).
* **Moments.** Over all `2^m` sign vectors, `∑_σ S² = m·2^m` and `∑_σ S⁴ = (3m² − 2m)·2^m`
  (`sum_linSum_sq`, `sum_linSum_pow_four`).
* **Pointwise inequality.** `3t²x² ≤ 2t³|x| + x⁴`, since the difference is
  `|x|(|x| − t)²(|x| + 2t)`. With `t = 2√m` this gives `9√m·2^m ≤ 16 ∑_σ |S_j(σ)|`
  (`sqrt_mul_two_pow_le`), so some `σ` has `9 |R| √m ≤ 16 ∑_j |S_j(σ)| ≤ 192 K`.

With `|R| ≥ n/2` and `m ≥ n/4` this is `n^{3/2} ≤ 86 · H n` for every `n ≥ 2` (`rpow_le_H`).
-/

namespace ErdosSwarm.Erdos1028

open Finset Filter _root_.Erdos1028

/-- The sign `+1` on `T` and `-1` off `T`. -/
def sgn (T : Finset ℕ) (i : ℕ) : ℤ := if i ∈ T then 1 else -1

/-- The signed sum `∑_{i ∈ s} w i · σ_i`, where `σ = sgn T`. -/
def linSum (w : ℕ → ℤ) (s T : Finset ℕ) : ℤ := ∑ i ∈ s, w i * sgn T i

theorem linSum_insert_of_notMem (w : ℕ → ℤ) {a : ℕ} {s : Finset ℕ} (ha : a ∉ s) (T : Finset ℕ) :
    linSum w s (insert a T) = linSum w s T := by
  unfold linSum
  refine sum_congr rfl fun i hi => ?_
  have hia : i ≠ a := fun h => ha (h ▸ hi)
  simp [sgn, mem_insert, hia]

/-- Inserting a new point `a` into `s` doubles the sign vectors: `σ_a = -1` or `σ_a = +1`. -/
theorem sum_powerset_insert_linSum (w : ℕ → ℤ) {a : ℕ} {s : Finset ℕ} (ha : a ∉ s)
    (g : ℤ → ℤ) :
    ∑ T ∈ (insert a s).powerset, g (linSum w (insert a s) T) =
      ∑ T ∈ s.powerset, (g (linSum w s T - w a) + g (linSum w s T + w a)) := by
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  refine sum_congr rfl fun T hT => ?_
  have haT : a ∉ T := fun h => ha (mem_powerset.1 hT h)
  have h1 : linSum w (insert a s) T = w a * (-1) + linSum w s T := by
    unfold linSum
    rw [sum_insert ha]
    simp [sgn, haT]
  have h2 : linSum w (insert a s) (insert a T) = w a * 1 + linSum w s T := by
    rw [show linSum w (insert a s) (insert a T) =
        w a * sgn (insert a T) a + linSum w s (insert a T) from sum_insert ha,
      linSum_insert_of_notMem w ha]
    simp [sgn]
  rw [h1, h2]
  congr 2 <;> ring

/-- Second moment: `∑_σ (∑ w_i σ_i)² = |s| · 2^{|s|}` for `±1` weights. -/
theorem sum_linSum_sq (w : ℕ → ℤ) (hw : ∀ i, w i ^ 2 = 1) (s : Finset ℕ) :
    ∑ T ∈ s.powerset, linSum w s T ^ 2 = s.card * 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [linSum]
  | insert a s ha ih =>
    rw [sum_powerset_insert_linSum w ha (fun x => x ^ 2), card_insert_of_notMem ha]
    have h : ∀ T ∈ s.powerset, (linSum w s T - w a) ^ 2 + (linSum w s T + w a) ^ 2 =
        2 * linSum w s T ^ 2 + 2 := by
      intro T _
      linear_combination 2 * hw a
    rw [sum_congr rfl h, sum_add_distrib, ← mul_sum, ih, sum_const, card_powerset]
    simp only [nsmul_eq_mul]
    push_cast
    ring

/-- Fourth moment: `∑_σ (∑ w_i σ_i)⁴ = (3|s|² − 2|s|) · 2^{|s|}` for `±1` weights. -/
theorem sum_linSum_pow_four (w : ℕ → ℤ) (hw : ∀ i, w i ^ 2 = 1) (s : Finset ℕ) :
    ∑ T ∈ s.powerset, linSum w s T ^ 4 = (3 * s.card ^ 2 - 2 * s.card) * 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [linSum]
  | insert a s ha ih =>
    rw [sum_powerset_insert_linSum w ha (fun x => x ^ 4), card_insert_of_notMem ha]
    have h : ∀ T ∈ s.powerset, (linSum w s T - w a) ^ 4 + (linSum w s T + w a) ^ 4 =
        2 * linSum w s T ^ 4 + 12 * linSum w s T ^ 2 + 2 := by
      intro T _
      linear_combination (12 * linSum w s T ^ 2 + 2 * (w a ^ 2 + 1)) * hw a
    rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ih,
      sum_linSum_sq w hw, sum_const, card_powerset]
    simp only [nsmul_eq_mul]
    push_cast
    ring

/-- The pointwise inequality `3t²x² ≤ 2t³|x| + x⁴` for `t ≥ 0`. -/
theorem three_mul_sq_le (t x : ℝ) (ht : 0 ≤ t) :
    3 * t ^ 2 * x ^ 2 ≤ 2 * t ^ 3 * |x| + x ^ 4 := by
  have hu := abs_nonneg x
  have h2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have h4 : x ^ 4 = |x| ^ 4 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, h2]; ring
  rw [h2, h4]
  have hp : 0 ≤ |x| * (|x| - t) ^ 2 * (|x| + 2 * t) :=
    mul_nonneg (mul_nonneg hu (sq_nonneg _)) (by linarith)
  have he : 2 * t ^ 3 * |x| + |x| ^ 4 - 3 * t ^ 2 * |x| ^ 2 =
      |x| * (|x| - t) ^ 2 * (|x| + 2 * t) := by ring
  linarith

/-- First absolute moment: `9 √|s| · 2^{|s|} ≤ 16 ∑_σ |∑ w_i σ_i|` for `±1` weights. -/
theorem sqrt_mul_two_pow_le (w : ℕ → ℤ) (hw : ∀ i, w i ^ 2 = 1) (s : Finset ℕ) :
    9 * √(s.card : ℝ) * 2 ^ s.card ≤ 16 * ∑ T ∈ s.powerset, |(linSum w s T : ℝ)| := by
  set m : ℝ := (s.card : ℝ)
  set r : ℝ := √m
  set A : ℝ := ∑ T ∈ s.powerset, |(linSum w s T : ℝ)|
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = m := Real.sq_sqrt (by positivity)
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  have h2 : ∑ T ∈ s.powerset, (linSum w s T : ℝ) ^ 2 = m * 2 ^ s.card := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (sum_linSum_sq w hw s)
    push_cast at this
    exact this
  have h4 : ∑ T ∈ s.powerset, (linSum w s T : ℝ) ^ 4 = (3 * m ^ 2 - 2 * m) * 2 ^ s.card := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (sum_linSum_pow_four w hw s)
    push_cast at this
    exact this
  have hpt : ∀ T ∈ s.powerset, 3 * (2 * r) ^ 2 * (linSum w s T : ℝ) ^ 2 ≤
      2 * (2 * r) ^ 3 * |(linSum w s T : ℝ)| + (linSum w s T : ℝ) ^ 4 :=
    fun T _ => three_mul_sq_le _ _ (by linarith)
  have hsum := sum_le_sum hpt
  rw [← mul_sum, sum_add_distrib, ← mul_sum, h2, h4] at hsum
  have hP : (0 : ℝ) < 2 ^ s.card := by positivity
  have hm0 : 0 ≤ m := by positivity
  -- `hsum : 12 r² · m 2^k ≤ 16 r³ A + (3m² − 2m) 2^k` with `m = r²`.
  have key : r ^ 3 * (9 * r * 2 ^ s.card - 16 * A) ≤ 0 := by
    rw [← hrr] at hsum
    nlinarith [mul_nonneg (mul_nonneg hr0 hr0) hP.le]
  rcases hr0.eq_or_lt with h | h
  · rw [← h]; linarith
  · have h3 : 0 < r ^ 3 := by positivity
    have := nonpos_of_mul_nonpos_right (by linarith [key] : r ^ 3 * (9 * r * 2 ^ s.card - 16 * A) ≤ 0) h3
    linarith

variable (f : ℕ → ℕ → ℤ)

/-- If all of `A` lies below all of `B`, then `s(A ∪ B) = s A + s B + e(A, B)`. -/
theorem pairSum_union (A B : Finset ℕ) (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    pairSum f (A ∪ B) = pairSum f A + pairSum f B + ∑ a ∈ A, ∑ b ∈ B, f a b := by
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro a ha hb
    exact lt_irrefl a (hAB a ha a hb)
  unfold pairSum
  rw [sum_union hdisj]
  have hA : ∀ x ∈ A, ∑ y ∈ (A ∪ B).filter (fun y => x < y), f x y =
      ∑ y ∈ A.filter (fun y => x < y), f x y + ∑ b ∈ B, f x b := by
    intro x hx
    rw [filter_union, sum_union (disjoint_filter_filter hdisj),
      filter_true_of_mem (fun b hb => hAB x hx b hb)]
  have hB : ∀ x ∈ B, ∑ y ∈ (A ∪ B).filter (fun y => x < y), f x y =
      ∑ y ∈ B.filter (fun y => x < y), f x y := by
    intro x hx
    rw [filter_union, filter_false_of_mem (fun a ha h => lt_asymm h (hAB a ha x hx)),
      empty_union]
  rw [sum_congr rfl hA, sum_congr rfl hB, sum_add_distrib]
  ring

/-- A bipartite sum between `A ⊆ {1, …, m}` and `B ⊆ {m+1, …, n}` is at most `3K` in size. -/
theorem abs_cross_le {n m K : ℕ} (hmn : m ≤ n) (hK : ∀ X ⊆ Icc 1 n, imbalance f X ≤ (K : ℤ))
    {A B : Finset ℕ} (hA : A ⊆ Icc 1 m) (hB : B ⊆ Icc (m + 1) n) :
    |∑ a ∈ A, ∑ b ∈ B, f a b| ≤ 3 * K := by
  have hAB : ∀ a ∈ A, ∀ b ∈ B, a < b := by
    intro a ha b hb
    have := mem_Icc.1 (hA ha)
    have := mem_Icc.1 (hB hb)
    omega
  have hAn : A ⊆ Icc 1 n := fun a ha => by
    have := mem_Icc.1 (hA ha)
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have hBn : B ⊆ Icc 1 n := fun b hb => by
    have := mem_Icc.1 (hB hb)
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have h1 : |pairSum f (A ∪ B)| ≤ K := hK _ (union_subset hAn hBn)
  have h2 : |pairSum f A| ≤ K := hK _ hAn
  have h3 : |pairSum f B| ≤ K := hK _ hBn
  rw [pairSum_union f A B hAB] at h1
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The same bound with the two sums swapped. -/
theorem abs_cross_le' {n m K : ℕ} (hmn : m ≤ n) (hK : ∀ X ⊆ Icc 1 n, imbalance f X ≤ (K : ℤ))
    {A B : Finset ℕ} (hA : A ⊆ Icc 1 m) (hB : B ⊆ Icc (m + 1) n) :
    |∑ b ∈ B, ∑ a ∈ A, f a b| ≤ 3 * K := by
  rw [sum_comm]
  exact abs_cross_le f hmn hK hA hB

omit f in
/-- Splitting a signed sum by the sign: `∑ σ_i g_i = ∑_{σ_i = 1} g_i − ∑_{σ_i = -1} g_i`. -/
theorem sum_sgn_mul (s T : Finset ℕ) (g : ℕ → ℤ) :
    ∑ i ∈ s, sgn T i * g i = ∑ i ∈ s.filter (· ∈ T), g i - ∑ i ∈ s.filter (· ∉ T), g i := by
  rw [← sum_filter_add_sum_filter_not s (· ∈ T) (fun i => sgn T i * g i)]
  have h1 : ∑ i ∈ s.filter (· ∈ T), sgn T i * g i = ∑ i ∈ s.filter (· ∈ T), g i :=
    sum_congr rfl fun i hi => by simp [sgn, (mem_filter.1 hi).2]
  have h2 : ∑ i ∈ s.filter (· ∉ T), sgn T i * g i = -∑ i ∈ s.filter (· ∉ T), g i := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by simp [sgn, (mem_filter.1 hi).2]
  rw [h1, h2]
  ring

/-- For every sign vector `σ = sgn T` on `{1, …, m}`, `∑_{j ∈ {m+1, …, n}} |S_j(σ)| ≤ 12K`. -/
theorem sum_abs_linSum_le {n m K : ℕ} (hmn : m ≤ n)
    (hK : ∀ X ⊆ Icc 1 n, imbalance f X ≤ (K : ℤ)) (T : Finset ℕ) :
    ∑ j ∈ Icc (m + 1) n, |linSum (fun i => f i j) (Icc 1 m) T| ≤ 12 * K := by
  set S : ℕ → ℤ := fun j => linSum (fun i => f i j) (Icc 1 m) T with hS
  set U := (Icc (m + 1) n).filter (fun j => 0 ≤ S j)
  have habs : ∀ j ∈ Icc (m + 1) n, |S j| = sgn U j * S j := by
    intro j hj
    by_cases h : 0 ≤ S j
    · rw [abs_of_nonneg h, sgn, if_pos (mem_filter.2 ⟨hj, h⟩), one_mul]
    · have hjU : j ∉ U := fun hm => h (mem_filter.1 hm).2
      rw [abs_of_neg (not_le.1 h), sgn, if_neg hjU, neg_one_mul]
  have hSj : ∀ j, S j = ∑ i ∈ (Icc 1 m).filter (· ∈ T), f i j -
      ∑ i ∈ (Icc 1 m).filter (· ∉ T), f i j := by
    intro j
    rw [← sum_sgn_mul]
    simp only [hS, linSum, mul_comm]
  have hsum : ∑ j ∈ Icc (m + 1) n, |S j| =
      ((∑ j ∈ (Icc (m + 1) n).filter (· ∈ U), ∑ i ∈ (Icc 1 m).filter (· ∈ T), f i j) -
        ∑ j ∈ (Icc (m + 1) n).filter (· ∈ U), ∑ i ∈ (Icc 1 m).filter (· ∉ T), f i j) -
      ((∑ j ∈ (Icc (m + 1) n).filter (· ∉ U), ∑ i ∈ (Icc 1 m).filter (· ∈ T), f i j) -
        ∑ j ∈ (Icc (m + 1) n).filter (· ∉ U), ∑ i ∈ (Icc 1 m).filter (· ∉ T), f i j) := by
    rw [sum_congr rfl habs, sum_sgn_mul, sum_congr rfl (fun j _ => hSj j),
      sum_congr rfl (fun j _ => hSj j), sum_sub_distrib, sum_sub_distrib]
  have hL1 : (Icc 1 m).filter (· ∈ T) ⊆ Icc 1 m := filter_subset _ _
  have hL2 : (Icc 1 m).filter (· ∉ T) ⊆ Icc 1 m := filter_subset _ _
  have hR1 : (Icc (m + 1) n).filter (· ∈ U) ⊆ Icc (m + 1) n := filter_subset _ _
  have hR2 : (Icc (m + 1) n).filter (· ∉ U) ⊆ Icc (m + 1) n := filter_subset _ _
  have e1 := abs_le.1 (abs_cross_le' f hmn hK hL1 hR1)
  have e2 := abs_le.1 (abs_cross_le' f hmn hK hL2 hR1)
  have e3 := abs_le.1 (abs_cross_le' f hmn hK hL1 hR2)
  have e4 := abs_le.1 (abs_cross_le' f hmn hK hL2 hR2)
  change ∑ j ∈ Icc (m + 1) n, |S j| ≤ 12 * K
  rw [hsum]
  linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

/-- Averaging over the `2^m` sign vectors: `9 |R| √m ≤ 192 K` with `m = ⌊n/2⌋` and
`|R| = n − m`. -/
theorem nine_mul_le (n K : ℕ) (hf : ∀ x y, f x y = 1 ∨ f x y = -1)
    (hK : ∀ X ⊆ Icc 1 n, imbalance f X ≤ (K : ℤ)) :
    9 * ((n - n / 2 : ℕ) : ℝ) * √((n / 2 : ℕ) : ℝ) ≤ 192 * K := by
  set m := n / 2
  have hmn : m ≤ n := Nat.div_le_self n 2
  have hL : (Icc 1 m).card = m := by simp
  have hR : (Icc (m + 1) n).card = n - m := by simp
  have hj : ∀ j ∈ Icc (m + 1) n, 9 * √(m : ℝ) * 2 ^ m ≤
      16 * ∑ T ∈ (Icc 1 m).powerset, |(linSum (fun i => f i j) (Icc 1 m) T : ℝ)| := by
    intro j _
    have hw : ∀ i, (fun i => f i j) i ^ 2 = 1 := fun i => by rcases hf i j with h | h <;> simp [h]
    have := sqrt_mul_two_pow_le (fun i => f i j) hw (Icc 1 m)
    rwa [hL] at this
  have htot := sum_le_sum hj
  rw [sum_const, hR, ← mul_sum, sum_comm] at htot
  have hT : ∀ T ∈ (Icc 1 m).powerset,
      ∑ j ∈ Icc (m + 1) n, |(linSum (fun i => f i j) (Icc 1 m) T : ℝ)| ≤ 12 * K := by
    intro T _
    have := sum_abs_linSum_le f hmn hK T
    exact_mod_cast this
  have h2 := sum_le_sum hT
  rw [sum_const, card_powerset, hL] at h2
  simp only [nsmul_eq_mul] at htot h2
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  push_cast at htot h2
  have key : (9 * ((n - m : ℕ) : ℝ) * √(m : ℝ)) * 2 ^ m ≤ (192 * K) * 2 ^ m := by
    nlinarith
  exact le_of_mul_le_mul_right key hP

/-- `n^{3/2} ≤ 86 · H n` for every `n ≥ 2`. -/
theorem rpow_le_H {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) ^ (3 / 2 : ℝ) ≤ 86 * (H n : ℝ) := by
  obtain ⟨f, hf, hK⟩ : H n ∈ {m : ℕ | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ)} := Nat.sInf_mem (nonempty_H_set n)
  have hb := nine_mul_le f n (H n) hf hK
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = n * √(n : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have h1 : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - n / 2))
  have h4 : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * (n / 2))
  have hs : √(n : ℝ) ≤ 2 * √((n / 2 : ℕ) : ℝ) := by
    calc √(n : ℝ) ≤ √(4 * ((n / 2 : ℕ) : ℝ)) := Real.sqrt_le_sqrt h4
      _ = 2 * √((n / 2 : ℕ) : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  have hprod := mul_le_mul h1 hs (Real.sqrt_nonneg _) (by positivity)
  have hH : (0 : ℝ) ≤ H n := by positivity
  rw [hpow]
  nlinarith

/-- FC `Erdos1028.erdos_1028.variants.erdos_spencer`: `n^{3/2} ≪ H n`. -/
theorem erdos_spencer : type_of% @_root_.Erdos1028.erdos_1028.variants.erdos_spencer := by
  refine Asymptotics.IsBigO.of_bound 86 ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact rpow_le_H hn

end ErdosSwarm.Erdos1028
