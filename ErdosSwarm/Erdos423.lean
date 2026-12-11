import FormalConjectures.ErdosProblems.«423»

/-!
# Erdős #423: the Hofstadter sequence misses infinitely many integers

FC's `Erdos423.erdos_423.variants.infinite_complement` and `Erdos423.erdos_423.variants.unbounded`
(`research solved`, Bolan and Tang) say that the Hofstadter sequence `1, 2, 3, 5, 6, 8, 10, …`
(`a k` is the least integer `> a (k - 1)` that is a sum of at least two consecutive earlier terms)
omits infinitely many positive integers, equivalently that `a n - n → ∞`.

Proof. Suppose the complement of the range were finite, bounded by `M`. Put `K = M + a 0 + 1`.
For `k ≥ K` the value `a k + 1 > M` is taken, so `a (k + 1) = a k + 1` (`step_of_bdd`): from `K`
on the sequence runs through consecutive integers. Let `A = a K`, `B = ∑_{l < K} a l`, and pick
`v` so large that `P = 2^(v+2)` exceeds `4A² + 8B`. Then `m = 2^(2v+1)` is a term `a k` with
`k ≥ 3`, so `m = a i + ⋯ + a j` with `1 ≤ i < j < k`.

* If `K ≤ i`, the block is a run of `j - i + 1 ≥ 2` consecutive positive integers `c, …`, and
  `2m = L·(2c + L - 1)` has the odd factor `2c + L - 1 ≥ 3` or `L`
  (`sum_range_add_ne_two_pow`), impossible for a power of `2`.
* If `i < K` and `j < K`, then `m ≤ B`, too small.
* If `i < K ≤ j`, write `m = S + ∑_{x < X} (A + x)` with `S ≤ B` and `X = j + 1 - K ≥ 1`. Then
  `8m = P²` and `Y = 2X + 2A - 1` satisfy `Y² - P² = (2A - 1)² - 8S`. As `Y` is odd and `P` even,
  `Y ≠ P`, so `|Y² - P²| ≥ Y + P > P > 4A² + 8B ≥ |(2A - 1)² - 8S|`, a contradiction.

FC's proven API `IsHofstadterSeq.unbounded_of_infinite_compl` then gives `variants.unbounded`.
-/

namespace ErdosSwarm.Erdos423

open _root_.Erdos423 Filter

/-- Gauss's sum for a run of consecutive integers, without subtraction:
`2·∑_{x < X} (A + x) + X = X·(2A + X)`. -/
theorem sum_range_add_mul_two (A X : ℕ) :
    (∑ x ∈ Finset.range X, (A + x)) * 2 + X = X * (2 * A + X) := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

/-- A run of at least two consecutive positive integers never sums to a power of `2`. -/
theorem sum_range_add_ne_two_pow (c L t : ℕ) (hc : 1 ≤ c) (hL : 2 ≤ L) :
    ∑ x ∈ Finset.range L, (c + x) ≠ 2 ^ t := by
  intro h
  have key := sum_range_add_mul_two c L
  rw [h] at key
  have e1 : L * (2 * c + L - 1) = L * (2 * c + L) - L := Nat.mul_sub_one _ _
  have hpow : L * (2 * c + L - 1) = 2 ^ (t + 1) := by
    rw [e1, pow_succ]
    omega
  have hdL : L ∣ 2 ^ (t + 1) := Dvd.intro _ hpow
  have hdM : (2 * c + L - 1) ∣ 2 ^ (t + 1) := Dvd.intro_left _ hpow
  obtain ⟨α, -, hLα⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdL
  obtain ⟨β, -, hMβ⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdM
  have hα : α ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hLα
    omega
  have hβ : β ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hMβ
    omega
  have h2L : 2 ∣ L := by
    rw [hLα]
    exact dvd_pow_self 2 hα
  have h2M : 2 ∣ 2 * c + L - 1 := by
    rw [hMβ]
    exact dvd_pow_self 2 hβ
  omega

/-- The integer core of the mixed case: if `Y = 2X + 2A - 1` and `P = 2^(v+2)` satisfy
`Y² - P² = (2A - 1)² - 8S` with `S ≤ B`, then `P ≤ 4A² + 8B`. -/
theorem le_of_sq_sub_sq (A B S X v : ℕ) (hA : 1 ≤ A) (hX : 1 ≤ X) (hS : S ≤ B)
    (h : ((2 * X + 2 * A - 1 : ℤ)) ^ 2 - ((2 : ℤ) ^ (v + 2)) ^ 2 =
      (2 * A - 1 : ℤ) ^ 2 - 8 * S) :
    (2 : ℤ) ^ (v + 2) ≤ 4 * A ^ 2 + 8 * B := by
  set P : ℤ := (2 : ℤ) ^ (v + 2) with hP
  set Y : ℤ := 2 * X + 2 * A - 1 with hY
  have hP4 : P = 4 * 2 ^ v := by rw [hP, pow_add]; ring
  have hPpos : 0 < P := by positivity
  have hAz : (1 : ℤ) ≤ A := by exact_mod_cast hA
  have hXz : (1 : ℤ) ≤ X := by exact_mod_cast hX
  have hSz : (S : ℤ) ≤ B := by exact_mod_cast hS
  have hS0 : (0 : ℤ) ≤ S := by positivity
  have hYpos : 0 < Y := by rw [hY]; linarith
  have hne : Y ≠ P := by
    rw [hP4, hY]
    omega
  by_contra! hlt
  rcases lt_or_gt_of_ne hne with hYP | hYP
  · have h1 : (P - Y) * (P + Y) ≥ P + Y := by nlinarith
    nlinarith
  · have h1 : (Y - P) * (Y + P) ≥ Y + P := by nlinarith
    nlinarith

/-- If the complement of the range is bounded by `M`, then from `K = M + a 0 + 1` on the
sequence runs through consecutive integers. -/
theorem step_of_bdd {a : ℕ → ℕ} (ha : IsHofstadterSeq a) {M : ℕ}
    (hval : ∀ m, M < m → m ∈ Set.range a) (k : ℕ) (hk : M + a 0 + 1 ≤ k) :
    a (k + 1) = a k + 1 := by
  have hk1 : 1 ≤ k := by omega
  have hak := ha.le_apply k hk1
  obtain ⟨k', hk'⟩ := hval (a k + 1) (by omega)
  have hk'0 : k' ≠ 0 := by
    rintro rfl
    omega
  have hlt : k < k' := (ha.lt_iff_lt hk1 (by omega)).1 (by omega)
  have hle : a (k + 1) ≤ a k' := by
    rcases eq_or_lt_of_le (show k + 1 ≤ k' by omega) with h | h
    · rw [h]
    · exact ((ha.lt_iff_lt (by omega) (by omega)).2 h).le
  have hgt : a k < a (k + 1) := (ha.lt_iff_lt hk1 (by omega)).2 (by omega)
  omega

/-- Iterating `step_of_bdd`: `a (i + x) = a i + x` for `i ≥ K`. -/
theorem run_of_bdd {a : ℕ → ℕ} (ha : IsHofstadterSeq a) {M : ℕ}
    (hval : ∀ m, M < m → m ∈ Set.range a) (i x : ℕ) (hi : M + a 0 + 1 ≤ i) :
    a (i + x) = a i + x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [← add_assoc, step_of_bdd ha hval (i + x) (by omega), ih]
    omega

/-- Erdős #423, `variants.infinite_complement` (Bolan–Tang): the Hofstadter sequence omits
infinitely many integers. -/
theorem infinite_complement :
    type_of% @_root_.Erdos423.erdos_423.variants.infinite_complement := by
  intro a ha
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have hval : ∀ m, M < m → m ∈ Set.range a := by
    intro m hm
    by_contra hnot
    have := hM (show m ∈ (Set.range a)ᶜ from hnot)
    omega
  set K := M + a 0 + 1 with hK
  set A := a K with hA
  set B := ∑ l ∈ Finset.range K, a l with hB
  have hA1 : 1 ≤ A := by
    have := ha.le_apply K (by omega)
    omega
  set v := 4 * A ^ 2 + 8 * B + M + a 0 + 1 with hv
  set m := 2 ^ (2 * v + 1) with hm
  have hvlt : v < 2 ^ v := Nat.lt_two_pow_self
  have hv2 : 2 ^ v ≤ 2 ^ (v + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hvm : 2 ^ v ≤ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : 4 * A ^ 2 + 8 * B < 2 ^ (v + 2) := by omega
  have hmM : M < m := by omega
  have hm0 : a 0 < m := by omega
  have hmB : B < m := by omega
  have hm8 : 2 ^ 3 ≤ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm2 : 2 < m := by norm_num at hm8; omega
  obtain ⟨k, hk⟩ := hval m hmM
  have hk3 : 3 ≤ k := by
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k
      · omega
      · rw [ha.1] at hk
        omega
      · rw [ha.2.1] at hk
        omega
    · exact h
  obtain ⟨⟨i, j, hi, hij, hjk, hsum⟩, -, -⟩ := ha.2.2 k hk3
  rw [hk] at hsum
  have hIcc : ∀ p q : ℕ, Finset.Icc p q = Finset.Ico p (q + 1) := fun p q => rfl
  rcases Nat.lt_or_ge i K with hiK | hiK
  · rcases Nat.lt_or_ge j K with hjK | hjK
    · -- the whole block lies below `K`
      have hsub : Finset.Icc i j ⊆ Finset.range K := by
        intro l hl
        rw [Finset.mem_Icc] at hl
        rw [Finset.mem_range]
        omega
      have := Finset.sum_le_sum_of_subset (f := a) hsub
      omega
    · -- the block starts below `K` and ends at or after `K`
      rw [hIcc, ← Finset.sum_Ico_consecutive a (show i ≤ K by omega)
        (show K ≤ j + 1 by omega)] at hsum
      set S := ∑ l ∈ Finset.Ico i K, a l with hS
      have hSB : S ≤ B := by
        rw [hS, hB, Finset.range_eq_Ico]
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (by omega) le_rfl)
      set X := j + 1 - K with hX
      have hX1 : 1 ≤ X := by omega
      have hrun : ∑ l ∈ Finset.Ico K (j + 1), a l = ∑ x ∈ Finset.range X, (A + x) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun x _ => ?_
        exact run_of_bdd ha hval K x le_rfl
      rw [hrun] at hsum
      have hgauss := sum_range_add_mul_two A X
      set T := ∑ x ∈ Finset.range X, (A + x) with hT
      have h8 : m * 8 = (2 ^ (v + 2)) ^ 2 := by rw [hm]; ring
      have hz : ((2 * X + 2 * A - 1 : ℤ)) ^ 2 - ((2 : ℤ) ^ (v + 2)) ^ 2 =
          (2 * A - 1 : ℤ) ^ 2 - 8 * S := by
        have h8z : (m : ℤ) * 8 = ((2 : ℤ) ^ (v + 2)) ^ 2 := by exact_mod_cast h8
        have hsumz : (m : ℤ) = S + T := by exact_mod_cast hsum
        have hgz : (T : ℤ) * 2 + X = X * (2 * A + X) := by exact_mod_cast hgauss
        rw [← h8z, hsumz]
        linear_combination (-4 : ℤ) * hgz
      have := le_of_sq_sub_sq A B S X v hA1 hX1 hSB hz
      have hPz : ((4 * A ^ 2 + 8 * B : ℕ) : ℤ) < (2 : ℤ) ^ (v + 2) := by exact_mod_cast hP
      push_cast at hPz
      linarith
  · -- the block is a run of consecutive integers
    have hrun : ∑ l ∈ Finset.Icc i j, a l = ∑ x ∈ Finset.range (j + 1 - i), (a i + x) := by
      rw [hIcc, Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun x _ => run_of_bdd ha hval i x hiK
    rw [hrun] at hsum
    have hai : 1 ≤ a i := le_trans hi (ha.le_apply i hi)
    exact sum_range_add_ne_two_pow (a i) (j + 1 - i) (2 * v + 1) hai (by omega) hsum.symm

/-- Erdős #423, `variants.unbounded` (Bolan–Tang): `a n - n → ∞`, from `infinite_complement`
and FC's proven `IsHofstadterSeq.unbounded_of_infinite_compl`. -/
theorem unbounded : type_of% @_root_.Erdos423.erdos_423.variants.unbounded :=
  fun a ha => ha.unbounded_of_infinite_compl (infinite_complement a ha)

end ErdosSwarm.Erdos423
