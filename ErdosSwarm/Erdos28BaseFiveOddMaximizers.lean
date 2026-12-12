import ErdosSwarm.Erdos28BaseFiveMaximum

/-!
# All odd-width targets with the most base-five representations (Erdős #28)

Let `R n = sumRep (digitFamily 5 {0, 1, 3}) n` and `e i = 7 * (25^i - 1) / 8`. The accepted
module `Erdos28BaseFiveMaximum` shows that the largest value of `R` below `5^(2j+3)` is
`14 * 6^j`. Here we find every target that attains it. For `n < 5^(2j+3)`,
`R n = 14 * 6^j` holds exactly when `n = e i + 106 * 25^i + 125 * 25^i * e (j - i)` for some
`i ≤ j`. Read from the least significant digit, these are the base-five words
`(14)^i 114 (14)^(j-i)`. So there are exactly `j + 1` of them, for example `106` below `5^3`
and `2671`, `2731` below `5^5`. This formalizes the classification proved on paper in the
accepted task t-f43e164a20 (`experiments/erdos28/base_five_maximizers/README.md`).

The proof follows the paper's equality recurrence with the carry column
`baseFivePair k n = (a, c)`. At every width the column lies below the Pareto frontier
(`evenFrontier`, `oddFrontier`, the bounds of the accepted module). Appending one high digit
keeps the column at a frontier point only in the cases below, and each case is a linear
identity in `n`:
* width `2j`: `(a, c) = (6^j, 0)` iff `8n + 7 = 7 * 25^j` (the word `(14)^j`);
* width `2j+1`: `(a, c) = (2 * 6^j, 6^j)` iff `8n + 7 = 15 * 25^j` (the word `(14)^j 1`);
* width `2j+1`: `3a + c = 7 * 6^j` iff `8n + 20 * 25^i + 7 = 35 * 25^j` for some `i ≤ j`;
* width `2j+3`: `(a, c) = (14 * 6^j, 0)` iff `8n + 20 * 25^i + 7 = 35 * 25^(j+1)` for some
  `i ≤ j`, which is the last case followed by the high digits `1` and `4`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- The frontier at width `2j`, in units `s = 6^j`: `(1, 0)`, `(5/6, 1/3)`, `(7/9, 7/18)`. -/
private def evenFrontier (s : ℕ) (p : ℕ × ℕ) : Prop :=
  (p.1 ≤ s ∧ p.2 = 0) ∨ (6 * p.1 ≤ 5 * s ∧ 3 * p.2 ≤ s) ∨
    (9 * p.1 ≤ 7 * s ∧ 18 * p.2 ≤ 7 * s)

/-- The frontier at width `2j+1`, in units `s = 6^j`: `(7/3, 0)` and `(2, 1)`. -/
private def oddFrontier (s : ℕ) (p : ℕ × ℕ) : Prop :=
  (3 * p.1 ≤ 7 * s ∧ p.2 = 0) ∨ (p.1 ≤ 2 * s ∧ p.2 ≤ s)

private theorem evenFrontier_step {s : ℕ} (p : ℕ × ℕ) (hp : evenFrontier s p) (r : ℕ)
    (hr : r < 5) : oddFrontier s (baseFiveStep r p) := by
  obtain ⟨a, b⟩ := p
  interval_cases r <;> simp only [evenFrontier, oddFrontier, baseFiveStep, and_true] at * <;>
    omega

private theorem oddFrontier_step {s : ℕ} (p : ℕ × ℕ) (hp : oddFrontier s p) (r : ℕ)
    (hr : r < 5) : evenFrontier (s * 6) (baseFiveStep r p) := by
  obtain ⟨a, b⟩ := p
  interval_cases r <;> simp only [evenFrontier, oddFrontier, baseFiveStep, and_true] at * <;>
    omega

/-- Split a target below `5^(k+1)` into its low part and its high digit. -/
private theorem pair_split {k n : ℕ} (hn : n < 5 ^ (k + 1)) :
    ∃ m r, m < 5 ^ k ∧ r < 5 ∧ n = m + 5 ^ k * r ∧
      baseFivePair (k + 1) n = baseFiveStep r (baseFivePair k m) := by
  have hpow : 0 < 5 ^ k := by positivity
  have hlow := Nat.mod_lt n hpow
  have hdigit : n / 5 ^ k < 5 := (Nat.div_lt_iff_lt_mul hpow).2 (by
    simpa [pow_succ'] using hn)
  have hpair := baseFivePair_succ hlow hdigit
  rw [Nat.mod_add_div] at hpair
  exact ⟨_, _, hlow, hdigit, (Nat.mod_add_div n (5 ^ k)).symm, hpair⟩

private theorem frontier_succ {k : ℕ} {P Q : ℕ × ℕ → Prop}
    (lower : ∀ n < 5 ^ k, P (baseFivePair k n))
    (step : ∀ p, P p → ∀ r < 5, Q (baseFiveStep r p)) :
    ∀ n < 5 ^ (k + 1), Q (baseFivePair (k + 1) n) := by
  intro n hn
  obtain ⟨m, r, hm, hr, -, hpair⟩ := pair_split hn
  rw [hpair]
  exact step _ (lower m hm) r hr

private theorem even_frontier (j : ℕ) :
    ∀ n < 5 ^ (2 * j), evenFrontier (6 ^ j) (baseFivePair (2 * j) n) := by
  induction j with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by simpa using hn
    simp [baseFivePair_zero, evenFrontier]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, pow_succ 6]
    exact frontier_succ (frontier_succ ih evenFrontier_step) oddFrontier_step

private theorem odd_frontier (j : ℕ) :
    ∀ n < 5 ^ (2 * j + 1), oddFrontier (6 ^ j) (baseFivePair (2 * j + 1) n) :=
  frontier_succ (even_frontier j) evenFrontier_step

/-- At width `2j+1` the column `(2 * 6^j, 6^j)` belongs to the word `(14)^j 1` alone. -/
private theorem odd_point_of_even {j : ℕ}
    (even : ∀ n < 5 ^ (2 * j),
      (baseFivePair (2 * j) n = (6 ^ j, 0) ↔ 8 * n + 7 = 7 * 25 ^ j)) :
    ∀ m < 5 ^ (2 * j + 1),
      (baseFivePair (2 * j + 1) m = (2 * 6 ^ j, 6 ^ j) ↔ 8 * m + 7 = 15 * 25 ^ j) := by
  intro m hm
  obtain ⟨m₀, r, hm₀, hr, rfl, hpair⟩ := pair_split hm
  rw [hpair]
  have hb := even_frontier j m₀ hm₀
  have he := even m₀ hm₀
  have h25 : 5 ^ (2 * j) = 25 ^ j := by rw [pow_mul]; norm_num
  have hs : 0 < 6 ^ j := by positivity
  have ht : 0 < 25 ^ j := by positivity
  generalize baseFivePair (2 * j) m₀ = p at hb he ⊢
  obtain ⟨a, c⟩ := p
  simp only [evenFrontier, Prod.mk.injEq] at hb he
  by_cases hq : 8 * m₀ + 7 = 7 * 25 ^ j
  · have he' := he.2 hq
    clear he
    interval_cases r <;> simp only [baseFiveStep, Prod.mk.injEq] <;> omega
  · have he' : ¬(a = 6 ^ j ∧ c = 0) := fun h => hq (he.1 h)
    clear he
    interval_cases r <;> simp only [baseFiveStep, Prod.mk.injEq] <;> omega

/-- At width `2j` the column `(6^j, 0)` belongs to the word `(14)^j` alone. -/
private theorem even_point (j : ℕ) :
    ∀ n < 5 ^ (2 * j), (baseFivePair (2 * j) n = (6 ^ j, 0) ↔ 8 * n + 7 = 7 * 25 ^ j) := by
  induction j with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by simpa using hn
    simp [baseFivePair_zero]
  | succ j ih =>
    have hodd := odd_point_of_even ih
    intro n hn
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega] at hn ⊢
    obtain ⟨m, r, hm, hr, rfl, hpair⟩ := pair_split hn
    rw [hpair]
    have hb := odd_frontier j m hm
    have he := hodd m hm
    have h25 : 5 ^ (2 * j + 1) = 5 * 25 ^ j := by rw [pow_succ, pow_mul]; norm_num; ring
    have h6 : 6 ^ (j + 1) = 6 ^ j * 6 := pow_succ 6 j
    have h25' : 25 ^ (j + 1) = 25 ^ j * 25 := pow_succ 25 j
    have hs : 0 < 6 ^ j := by positivity
    have ht : 0 < 25 ^ j := by positivity
    generalize baseFivePair (2 * j + 1) m = p at hb he ⊢
    obtain ⟨a, c⟩ := p
    simp only [oddFrontier, Prod.mk.injEq] at hb he
    by_cases hq : 8 * m + 7 = 15 * 25 ^ j
    · have he' := he.2 hq
      clear he
      interval_cases r <;> simp only [baseFiveStep, Prod.mk.injEq, and_true] <;> omega
    · have he' : ¬(a = 2 * 6 ^ j ∧ c = 6 ^ j) := fun h => hq (he.1 h)
      clear he
      interval_cases r <;> simp only [baseFiveStep, Prod.mk.injEq, and_true] <;> omega

private theorem exists_le_succ_iff {P : ℕ → Prop} {j : ℕ} :
    (∃ i ≤ j + 1, P i) ↔ P (j + 1) ∨ ∃ i ≤ j, P i := by
  constructor
  · rintro ⟨i, hi, h⟩
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · exact Or.inr ⟨i, Nat.lt_succ_iff.mp hi, h⟩
    · exact Or.inl h
  · rintro (h | ⟨i, hi, h⟩)
    · exact ⟨j + 1, le_rfl, h⟩
    · exact ⟨i, Nat.le_succ_of_le hi, h⟩

/-- Appending the high digits `1` and `4` to the words with `3a + c = 7 * 6^j` at width `2j+1`
gives exactly the maximizers at width `2j+3`. -/
private theorem odd_max_of_three {j : ℕ}
    (three : ∀ m < 5 ^ (2 * j + 1),
      (3 * (baseFivePair (2 * j + 1) m).1 + (baseFivePair (2 * j + 1) m).2 = 7 * 6 ^ j ↔
        ∃ i ≤ j, 8 * m + 20 * 25 ^ i + 7 = 35 * 25 ^ j)) :
    ∀ n < 5 ^ (2 * j + 3), (baseFivePair (2 * j + 3) n = (14 * 6 ^ j, 0) ↔
      ∃ i ≤ j, 8 * n + 20 * 25 ^ i + 7 = 35 * 25 ^ (j + 1)) := by
  intro n hn
  obtain ⟨n₁, r₂, hn₁, hr₂, rfl, hpair₂⟩ := pair_split (k := 2 * j + 2) hn
  obtain ⟨m, r₁, hm, hr₁, rfl, hpair₁⟩ := pair_split (k := 2 * j + 1) hn₁
  rw [hpair₂, hpair₁]
  have hb := odd_frontier j m hm
  have he := three m hm
  have h1 : 5 ^ (2 * j + 1) = 5 * 25 ^ j := by rw [pow_succ, pow_mul]; norm_num; ring
  have h2 : 5 ^ (2 * j + 2) = 25 * 25 ^ j := by rw [pow_add, pow_mul]; norm_num; ring
  have h25 : 25 ^ (j + 1) = 25 ^ j * 25 := pow_succ 25 j
  have hs : 0 < 6 ^ j := by positivity
  have ht : 0 < 25 ^ j := by positivity
  generalize baseFivePair (2 * j + 1) m = p at hb he ⊢
  obtain ⟨a, c⟩ := p
  simp only [oddFrontier] at hb he
  constructor
  · intro h
    have key : r₁ = 1 ∧ r₂ = 4 ∧ 3 * a + c = 7 * 6 ^ j := by
      clear * - h hb hs hr₁ hr₂
      interval_cases r₁ <;> interval_cases r₂ <;>
        simp only [baseFiveStep, Prod.mk.injEq, and_true] at h <;> omega
    obtain ⟨rfl, rfl, h3⟩ := key
    obtain ⟨i, hi, hm'⟩ := he.1 h3
    clear he
    exact ⟨i, hi, by omega⟩
  · rintro ⟨i, hi, h⟩
    have hi1 : 0 < 25 ^ i := by positivity
    have hij : 25 ^ i ≤ 25 ^ j := Nat.pow_le_pow_right (by norm_num) hi
    have key : r₁ = 1 ∧ r₂ = 4 := by
      clear * - h hm hi1 hij h1 h2 h25 ht hr₁ hr₂
      interval_cases r₁ <;> interval_cases r₂ <;> omega
    obtain ⟨rfl, rfl⟩ := key
    have h3 := he.2 ⟨i, hi, by clear he; omega⟩
    clear he
    simp only [baseFiveStep, Prod.mk.injEq, and_true]
    omega

/-- At width `2j+1` the columns with `3a + c = 7 * 6^j` are the column of `(14)^j 1` and, for
`j ≥ 1`, the maximal columns `(14 * 6^(j-1), 0)`. -/
private theorem three_point (j : ℕ) : ∀ m < 5 ^ (2 * j + 1),
    (3 * (baseFivePair (2 * j + 1) m).1 + (baseFivePair (2 * j + 1) m).2 = 7 * 6 ^ j ↔
      ∃ i ≤ j, 8 * m + 20 * 25 ^ i + 7 = 35 * 25 ^ j) := by
  induction j with
  | zero =>
    intro m hm
    have hb := odd_frontier 0 m hm
    have he := odd_point_of_even (even_point 0) m hm
    generalize baseFivePair (2 * 0 + 1) m = p at hb he ⊢
    obtain ⟨a, c⟩ := p
    simp only [oddFrontier, Prod.mk.injEq, pow_zero] at hb he ⊢
    constructor
    · intro h
      exact ⟨0, le_rfl, by simp only [pow_zero]; omega⟩
    · rintro ⟨i, hi, h⟩
      obtain rfl : i = 0 := by omega
      simp only [pow_zero] at h
      omega
  | succ j ih =>
    have hmax := odd_max_of_three ih
    intro m hm
    have hw : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
    have hb := odd_frontier (j + 1) m hm
    have he := odd_point_of_even (even_point (j + 1)) m hm
    rw [hw] at hm hb he ⊢
    have ho := hmax m hm
    rw [exists_le_succ_iff]
    have h6 : 6 ^ (j + 1) = 6 ^ j * 6 := pow_succ 6 j
    have hs : 0 < 6 ^ j := by positivity
    generalize baseFivePair (2 * j + 3) m = p at hb he ho ⊢
    obtain ⟨a, c⟩ := p
    simp only [oddFrontier, Prod.mk.injEq] at hb he ho ⊢
    constructor
    · intro h
      rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · exact Or.inr (ho.1 ⟨by clear he ho; omega, hb2⟩)
      · have := he.1 ⟨by clear he ho; omega, by clear he ho; omega⟩
        left
        clear he ho
        omega
    · rintro (h | h)
      · have := he.2 (by clear he ho; omega)
        clear he ho
        omega
      · have := ho.2 h
        clear he ho
        omega

private theorem odd_max_point (j : ℕ) : ∀ n < 5 ^ (2 * j + 3),
    (baseFivePair (2 * j + 3) n = (14 * 6 ^ j, 0) ↔
      ∃ i ≤ j, 8 * n + 20 * 25 ^ i + 7 = 35 * 25 ^ (j + 1)) :=
  odd_max_of_three (three_point j)

/-- The odd-width maximizers in closed form: below `5^(2j+3)`, `R n = 14 * 6^j` exactly when
`8n + 20 * 25^i + 7 = 35 * 25^(j+1)` for some `i ≤ j`. -/
theorem sumRep_baseFive_eq_odd_max_iff_closed (j n : ℕ) (hn : n < 5 ^ (2 * j + 3)) :
    sumRep (digitFamily 5 {0, 1, 3}) n = 14 * 6 ^ j ↔
      ∃ i ≤ j, 8 * n + 20 * 25 ^ i + 7 = 35 * 25 ^ (j + 1) := by
  have count : sumRep (digitFamily 5 {0, 1, 3}) n = (baseFivePair (2 * j + 3) n).1 :=
    sumRep_digitFamily_eq_block_of_lt (by decide) (by decide) hn
  have hw : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
  have hb := odd_frontier (j + 1) n (by rwa [hw])
  rw [hw] at hb
  rw [count, ← odd_max_point j n hn]
  have h6 : 6 ^ (j + 1) = 6 ^ j * 6 := pow_succ 6 j
  have hs : 0 < 6 ^ j := by positivity
  generalize baseFivePair (2 * j + 3) n = p at hb ⊢
  obtain ⟨a, c⟩ := p
  simp only [oddFrontier, Prod.mk.injEq] at hb ⊢
  omega

private theorem eight_mul_e (t : ℕ) : 8 * (7 * (25 ^ t - 1) / 8) + 7 = 7 * 25 ^ t := by
  have hmod : 25 ^ t % 8 = 1 := by rw [Nat.pow_mod]; norm_num
  have hpos : 0 < 25 ^ t := by positivity
  omega

/-- The integer of the word `(14)^i 114 (14)^(j-i)`, read from the least significant digit. -/
private def oddWord (i j : ℕ) : ℕ :=
  7 * (25 ^ i - 1) / 8 + 106 * 25 ^ i + 125 * 25 ^ i * (7 * (25 ^ (j - i) - 1) / 8)

private theorem eight_mul_oddWord {i j : ℕ} (hi : i ≤ j) :
    8 * oddWord i j + 20 * 25 ^ i + 7 = 35 * 25 ^ (j + 1) := by
  have h1 := eight_mul_e i
  have h2 := eight_mul_e (j - i)
  have hpow : 25 ^ i * 25 ^ (j - i) = 25 ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  unfold oddWord
  generalize 7 * (25 ^ (j - i) - 1) / 8 = E at h2 ⊢
  have h3 : 8 * (25 ^ i * E) + 7 * 25 ^ i = 7 * 25 ^ j := by
    calc 8 * (25 ^ i * E) + 7 * 25 ^ i = 25 ^ i * (8 * E + 7) := by ring
      _ = 25 ^ i * (7 * 25 ^ (j - i)) := by rw [h2]
      _ = 7 * 25 ^ j := by rw [← hpow]; ring
  rw [pow_succ, mul_assoc 125]
  generalize 25 ^ i * E = P at h3 ⊢
  omega

/-- **All odd-width maximizers.** For `n < 5^(2j+3)`, the target `n` has the largest number
`14 * 6^j` of ordered representations by base-five numbers with digits `0, 1, 3` exactly when
`n = e i + 106 * 25^i + 125 * 25^i * e (j - i)` for some `i ≤ j`, where
`e i = 7 * (25^i - 1) / 8`. -/
theorem sumRep_baseFive_eq_odd_max_iff (j n : ℕ) (hn : n < 5 ^ (2 * j + 3)) :
    sumRep (digitFamily 5 {0, 1, 3}) n = 14 * 6 ^ j ↔
      ∃ i ≤ j, n = 7 * (25 ^ i - 1) / 8 + 106 * 25 ^ i +
        125 * 25 ^ i * (7 * (25 ^ (j - i) - 1) / 8) := by
  rw [sumRep_baseFive_eq_odd_max_iff_closed j n hn]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  have h := eight_mul_oddWord hi
  unfold oddWord at h
  generalize 7 * (25 ^ i - 1) / 8 + 106 * 25 ^ i +
    125 * 25 ^ i * (7 * (25 ^ (j - i) - 1) / 8) = x at h ⊢
  omega

/-- There are exactly `j + 1` targets below `5^(2j+3)` with `R n = 14 * 6^j`. -/
theorem card_filter_sumRep_baseFive_eq_odd_max (j : ℕ) :
    ((range (5 ^ (2 * j + 3))).filter
      (fun n => sumRep (digitFamily 5 {0, 1, 3}) n = 14 * 6 ^ j)).card = j + 1 := by
  have h5 : 5 ^ (2 * j + 3) = 5 * 25 ^ (j + 1) := by
    rw [show 2 * j + 3 = 2 * (j + 1) + 1 by omega, pow_succ, pow_mul]; norm_num; ring
  have hset : (range (5 ^ (2 * j + 3))).filter
      (fun n => sumRep (digitFamily 5 {0, 1, 3}) n = 14 * 6 ^ j) =
      (range (j + 1)).image (fun i => oddWord i j) := by
    ext n
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hn, h⟩
      obtain ⟨i, hi, rfl⟩ := (sumRep_baseFive_eq_odd_max_iff j n hn).1 h
      exact ⟨i, Nat.lt_succ_of_le hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have hi' := Nat.le_of_lt_succ hi
      have hw := eight_mul_oddWord hi'
      have hlt : oddWord i j < 5 ^ (2 * j + 3) := by omega
      exact ⟨hlt, (sumRep_baseFive_eq_odd_max_iff j _ hlt).2 ⟨i, hi', rfl⟩⟩
  rw [hset, card_image_of_injOn, card_range]
  intro i₁ hi₁ i₂ hi₂ h
  have e₁ := eight_mul_oddWord (Nat.le_of_lt_succ (mem_range.1 (mem_coe.1 hi₁)))
  have e₂ := eight_mul_oddWord (Nat.le_of_lt_succ (mem_range.1 (mem_coe.1 hi₂)))
  simp only at h
  rw [h] at e₁
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 25) (show 25 ^ i₁ = 25 ^ i₂ by omega)

end ErdosSwarm.Erdos28Windows
