import FormalConjectures.ErdosProblems.«1»

/-!
# Erdős Problem 1: the Erdős–Moser lower bound `N ≥ (1/4 - o(1)) 2^n / √n`

Formal Conjectures states `Erdos1.erdos_1.variants.lb`. We prove it with `o = 0`, by the
second-moment argument made exact.

Let `A ⊆ {1, …, N}` be sum-distinct with `|A| = n` and `T = ∑ A`. Over the `2^n` subsets `S ⊆ A`,
the integers `x_S = 2 ∑ S - T` satisfy the variance identity
`∑_S x_S ^ 2 = 2^n ∑_{a ∈ A} a ^ 2 ≤ 2^n n N ^ 2` (`sum_powerset_sq`).
The `x_S` are `2^n` distinct integers. Any `m` distinct integers satisfy
`∑_{j < m} j ^ 2 ≤ 4 ∑ x ^ 2` (`sum_range_sq_le`), and `6 ∑_{j < m} j ^ 2 = (m - 1) m (2m - 1)`.
With `m = 2^n ≥ 8` this gives `4^n ≤ 16 n N ^ 2` (`four_pow_le`). For `n ≤ 2` the same bound
follows from `N ≥ 1`. So `2^n / (4 √n) ≤ N`.
-/

namespace ErdosSwarm.Erdos1Lb

open Finset

/-- The variance identity: `∑_{S ⊆ A} (2 ∑ S - ∑ A)^2 = 2^|A| ∑_{a ∈ A} a^2`. -/
theorem sum_powerset_sq (A : Finset ℕ) :
    ∑ S ∈ A.powerset, (2 * ((S.sum id : ℕ) : ℤ) - ((A.sum id : ℕ) : ℤ)) ^ 2
      = 2 ^ A.card * ∑ a ∈ A, ((a : ℕ) : ℤ) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha]
    have h0 : ∀ t ∈ s.powerset,
        (2 * ((t.sum id : ℕ) : ℤ) - (((insert a s).sum id : ℕ) : ℤ)) ^ 2
          = (2 * ((t.sum id : ℕ) : ℤ) - ((s.sum id : ℕ) : ℤ) - a) ^ 2 := by
      intro t _
      rw [Finset.sum_insert ha]
      push_cast
      simp only [id_eq]
      ring
    have h1 : ∀ t ∈ s.powerset,
        (2 * (((insert a t).sum id : ℕ) : ℤ) - (((insert a s).sum id : ℕ) : ℤ)) ^ 2
          = (2 * ((t.sum id : ℕ) : ℤ) - ((s.sum id : ℕ) : ℤ) + a) ^ 2 := by
      intro t ht
      have hat : a ∉ t := fun h => ha (Finset.mem_powerset.1 ht h)
      rw [Finset.sum_insert hat, Finset.sum_insert ha]
      push_cast
      simp only [id_eq]
      ring
    rw [Finset.sum_congr rfl h0, Finset.sum_congr rfl h1, ← Finset.sum_add_distrib]
    have h2 : ∀ t ∈ s.powerset,
        (2 * ((t.sum id : ℕ) : ℤ) - ((s.sum id : ℕ) : ℤ) - a) ^ 2
          + (2 * ((t.sum id : ℕ) : ℤ) - ((s.sum id : ℕ) : ℤ) + a) ^ 2
          = 2 * (2 * ((t.sum id : ℕ) : ℤ) - ((s.sum id : ℕ) : ℤ)) ^ 2 + 2 * (a : ℤ) ^ 2 := by
      intro t _
      ring
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      Finset.card_powerset, Finset.sum_insert ha]
    simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

/-- `m` distinct integers have `∑_{j < m} j^2 ≤ 4 ∑ x^2`. -/
theorem sum_range_sq_le (X : Finset ℤ) :
    ∑ j ∈ range X.card, ((j : ℕ) : ℤ) ^ 2 ≤ 4 * ∑ x ∈ X, x ^ 2 := by
  induction h : X.card generalizing X with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ m ih =>
    obtain ⟨x0, hx0, hmax⟩ :=
      X.exists_max_image (fun x => |x|) (Finset.card_pos.1 (by omega))
    have hsub : X ⊆ Finset.Icc (-|x0|) |x0| := fun x hx =>
      Finset.mem_Icc.2 (abs_le.1 (hmax x hx))
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Icc, h] at hcard
    have hx0n : 0 ≤ |x0| := abs_nonneg x0
    have hm : (m : ℤ) ≤ 2 * |x0| := by omega
    have herase : (X.erase x0).card = m := by
      rw [Finset.card_erase_of_mem hx0]
      omega
    have hih := ih (X.erase x0) herase
    rw [← Finset.add_sum_erase X _ hx0, Finset.sum_range_succ]
    have hsq : ((m : ℕ) : ℤ) ^ 2 ≤ 4 * x0 ^ 2 := by
      have h4 : (2 * |x0|) ^ 2 = 4 * x0 ^ 2 := by rw [mul_pow, sq_abs]; ring
      rw [← h4]
      exact pow_le_pow_left₀ (by positivity) hm 2
    linarith

/-- `6 ∑_{j < m} j^2 = (m - 1) m (2m - 1)`. -/
theorem six_sum_range_sq (m : ℕ) :
    6 * ∑ j ∈ range m, ((j : ℕ) : ℤ) ^ 2 = ((m : ℤ) - 1) * m * (2 * m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- The exact second-moment bound: a nonempty sum-distinct `A ⊆ {1, …, N}` has
`4 ^ |A| ≤ 16 |A| N ^ 2`. -/
theorem four_pow_le {N : ℕ} {A : Finset ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hA : A.Nonempty) : (4 : ℤ) ^ A.card ≤ 16 * A.card * (N : ℤ) ^ 2 := by
  classical
  obtain ⟨hsub, hinj⟩ := h
  have hN1 : 1 ≤ N := by
    obtain ⟨a, ha⟩ := hA
    have := Finset.mem_Icc.1 (hsub ha)
    omega
  set n := A.card with hn
  have hn1 : 1 ≤ n := Finset.card_pos.2 hA
  -- the `2^n` distinct integers `x_S = 2 ∑ S - ∑ A`
  set f : Finset ℕ → ℤ := fun S => 2 * ((S.sum id : ℕ) : ℤ) - ((A.sum id : ℕ) : ℤ) with hf
  have hinjOn : Set.InjOn f A.powerset := by
    intro S hS T hT hST
    have hsum : S.sum id = T.sum id := by
      simp only [hf] at hST
      omega
    have := @hinj ⟨S, hS⟩ ⟨T, hT⟩ hsum
    exact congrArg Subtype.val this
  set X := A.powerset.image f with hX
  have hXcard : X.card = 2 ^ n := by
    rw [hX, Finset.card_image_of_injOn hinjOn, Finset.card_powerset]
  have hXsum : ∑ x ∈ X, x ^ 2 = 2 ^ n * ∑ a ∈ A, ((a : ℕ) : ℤ) ^ 2 := by
    rw [hX, Finset.sum_image hinjOn]
    exact sum_powerset_sq A
  have hsqA : ∑ a ∈ A, ((a : ℕ) : ℤ) ^ 2 ≤ n * (N : ℤ) ^ 2 := by
    calc ∑ a ∈ A, ((a : ℕ) : ℤ) ^ 2 ≤ ∑ _a ∈ A, (N : ℤ) ^ 2 := by
          apply Finset.sum_le_sum
          intro a ha
          have := Finset.mem_Icc.1 (hsub ha)
          have h0 : (0 : ℤ) ≤ a := by positivity
          have h1 : (a : ℤ) ≤ N := by exact_mod_cast this.2
          exact pow_le_pow_left₀ h0 h1 2
      _ = n * (N : ℤ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hkey := sum_range_sq_le X
  rw [hXcard, hXsum] at hkey
  have h6 := six_sum_range_sq (2 ^ n)
  set m : ℤ := ((2 ^ n : ℕ) : ℤ) with hm
  have hm4 : (4 : ℤ) ^ n = m ^ 2 := by
    rw [hm]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hmpos : 0 < m := by rw [hm]; positivity
  have hmn : ((2 : ℤ) ^ n) = m := by rw [hm]; push_cast; rfl
  rw [hmn] at hkey
  rw [hm4]
  have hN : (1 : ℤ) ≤ N := by exact_mod_cast hN1
  have hn1' : (1 : ℤ) ≤ n := by exact_mod_cast hn1
  -- `(m - 1)(2m - 1) ≤ 24 n N^2`
  have hA2 : (m - 1) * (2 * m - 1) ≤ 24 * n * (N : ℤ) ^ 2 := by
    have h' : (m - 1) * m * (2 * m - 1) ≤ 24 * m * (n * (N : ℤ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hsqA (le_of_lt hmpos)
      nlinarith
    have h'' : m * ((m - 1) * (2 * m - 1)) ≤ m * (24 * n * (N : ℤ) ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_left h'' hmpos
  rcases Nat.lt_or_ge n 3 with hsmall | hbig
  · -- `n ≤ 2`: `m ≤ 4`, and `16 n N^2 ≥ 16`
    have hm4' : m ≤ 4 := by
      rw [← hmn]
      have : (2 : ℤ) ^ n ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    nlinarith
  · -- `n ≥ 3`: `m ≥ 8`, so `3 m^2 ≤ 2 (m - 1)(2m - 1)`
    have hm8 : 8 ≤ m := by
      rw [← hmn]
      have : (2 : ℤ) ^ 3 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hbig
      simpa using this
    nlinarith

/-- FC `Erdos1.erdos_1.variants.lb`, with `o = 0`. -/
theorem lb : ∃ (o : ℕ → ℝ) (_ : o =o[Filter.atTop] (1 : ℕ → ℝ)),
    ∀ (N : ℕ) (A : Finset ℕ) (_ : Erdos1.IsSumDistinctSet A N),
      (1 / 4 - o A.card) * 2 ^ A.card / (A.card : ℝ).sqrt ≤ N := by
  refine ⟨0, Asymptotics.isLittleO_zero _ _, fun N A h => ?_⟩
  rcases A.eq_empty_or_nonempty with hA | hA
  · simp [hA]
  have hkey := four_pow_le h hA
  set n := A.card
  have hn : (0 : ℝ) < n := by exact_mod_cast Finset.card_pos.2 hA
  have hs : 0 < (n : ℝ).sqrt := Real.sqrt_pos.2 hn
  have hss : (n : ℝ).sqrt ^ 2 = n := Real.sq_sqrt hn.le
  have hkeyR : ((2 : ℝ) ^ n) ^ 2 ≤ (4 * (N : ℝ) * (n : ℝ).sqrt) ^ 2 := by
    have : ((4 : ℤ) ^ n : ℤ) ≤ 16 * n * (N : ℤ) ^ 2 := hkey
    have hR : (4 : ℝ) ^ n ≤ 16 * n * (N : ℝ) ^ 2 := by exact_mod_cast this
    calc ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ 16 * n * (N : ℝ) ^ 2 := hR
      _ = (4 * (N : ℝ) * (n : ℝ).sqrt) ^ 2 := by rw [mul_pow, mul_pow, hss]; ring
  have hle : (2 : ℝ) ^ n ≤ 4 * (N : ℝ) * (n : ℝ).sqrt :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hkeyR
  simp only [Pi.zero_apply, sub_zero]
  rw [div_le_iff₀ hs]
  linarith

end ErdosSwarm.Erdos1Lb
