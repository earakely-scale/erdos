import ErdosSwarm.Erdos349Binary

/-!
# Erdős Problem 349: elementary good and bad pairs

FC's `Erdos349.IsGoodPair t α` says that the integers `⌊t α^n⌋`, `n ≥ 0`, are additively
complete: every sufficiently large integer is a sum of distinct terms. FC states eight
elementary facts without proof. The binary expansion `exists_finsetSum_two_pow` is already proved
in `ErdosSwarm.Erdos349Binary` (`exists_sum_two_pow`); this file proves the other seven.

* `one_two_isGoodPair`, `dyadic_two_isGoodPair`: the range contains every power of two, and
  every `k ≥ 0` is a sum of distinct powers of two.
* `alpha_le_one_not_isGoodPair`: for `0 < α ≤ 1` all terms lie in `[0, ⌊t⌋]`, so the subset
  sums are bounded.
* `int_coeff_ge_two_not_isGoodPair`: for integers `t ≥ 2` and `α`, every term `t α^n` is a
  multiple of `t`, and so is every subset sum; `t |K| + 1` is not.
* `three_halves_two_not_isGoodPair`: the terms are `1` and `3 · 2^m`, so every subset sum is
  `0` or `1` mod `3`; `3 |K| + 2` is not.
* `alpha_gt_two_not_isGoodPair`: for `α > 2` the sum `S_n` of the first `n` terms is at most
  `t (α^n - 1) / (α - 1)`, while the `n`th term exceeds `t α^n - 1`. Their gap
  `≥ t α^n (α - 2) / (α - 1) - 1` tends to infinity. A subset sum `m` with `S_n < m < a_n` could
  only use terms below `a_n`, which come from indices `< n` and sum to at most `S_n`.
* `integer_isGoodPair_iff`: for integers `t, α ≥ 1`, the pair is good iff `(t, α) = (1, 2)`,
  assembled from the cases above.
-/

open Finset Filter

namespace ErdosSwarm.Erdos349

/-- The range of `n ↦ ⌊t α^n⌋`, whose completeness is `Erdos349.IsGoodPair t α`. -/
local notation "seq" t:max α:max => Set.range (fun n : ℕ => ⌊(t : ℝ) * (α : ℝ) ^ n⌋)

/-- A set of integers containing every power of two has every `k ≥ 0` as a subset sum. -/
lemma mem_subsetSums_of_two_pow {A : Set ℤ} (hA : ∀ m : ℕ, (2 : ℤ) ^ m ∈ A) {k : ℤ}
    (hk : 0 ≤ k) : k ∈ subsetSums A := by
  obtain ⟨E, hE⟩ := exists_sum_two_pow k.toNat
  refine ⟨E.image (fun i : ℕ => (2 : ℤ) ^ i), ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact hA i
  · have hinj : Set.InjOn (fun i : ℕ => (2 : ℤ) ^ i) E := fun i _ j _ h => by
      have h' : (2 : ℕ) ^ i = 2 ^ j := by exact_mod_cast (show (2 : ℤ) ^ i = 2 ^ j from h)
      exact Nat.pow_right_injective (le_refl 2) h'
    rw [Finset.sum_image hinj, ← Int.toNat_of_nonneg hk, hE]
    push_cast
    rfl

/-- A set of integers containing every power of two is additively complete. -/
lemma isAddComplete_of_two_pow {A : Set ℤ} (hA : ∀ m : ℕ, (2 : ℤ) ^ m ∈ A) :
    IsAddComplete A :=
  Filter.eventually_atTop.2 ⟨0, fun _ hk => mem_subsetSums_of_two_pow hA hk⟩

/-- A set of integers with arbitrarily large non-sums is not additively complete. -/
lemma not_isAddComplete_of_forall {A : Set ℤ} (h : ∀ K : ℤ, ∃ k ≥ K, k ∉ subsetSums A) :
    ¬ IsAddComplete A := by
  intro hA
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hA
  obtain ⟨k, hk, hk'⟩ := h K
  exact hk' (hK k hk)

/-- FC `Erdos349.one_two_isGoodPair`: the powers of two are complete. -/
theorem one_two_isGoodPair : _root_.Erdos349.IsGoodPair 1 2 :=
  isAddComplete_of_two_pow fun m => ⟨m, by
    show ⌊(1 : ℝ) * 2 ^ m⌋ = 2 ^ m
    rw [one_mul, show (2 : ℝ) ^ m = ((2 ^ m : ℤ) : ℝ) by push_cast; rfl, Int.floor_intCast]⟩

/-- FC `Erdos349.dyadic_two_isGoodPair`: `⌊2^(m+k) / 2^k⌋ = 2^m`, so the range contains every
power of two. -/
theorem dyadic_two_isGoodPair (k : ℕ) : _root_.Erdos349.IsGoodPair (1 / 2 ^ k) 2 :=
  isAddComplete_of_two_pow fun m => ⟨m + k, by
    show ⌊1 / 2 ^ k * (2 : ℝ) ^ (m + k)⌋ = 2 ^ m
    rw [show 1 / 2 ^ k * (2 : ℝ) ^ (m + k) = ((2 ^ m : ℤ) : ℝ) by
      push_cast; rw [pow_add]; field_simp, Int.floor_intCast]⟩

/-- FC `Erdos349.alpha_le_one_not_isGoodPair`: for `0 < α ≤ 1` the terms lie in `[0, ⌊t⌋]`. -/
theorem alpha_le_one_not_isGoodPair (t α : ℝ) (ht : 0 < t) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ¬ _root_.Erdos349.IsGoodPair t α := by
  set F : Finset ℤ := Finset.Icc 0 ⌊t⌋
  have hsub : (seq t α) ⊆ (F : Set ℤ) := by
    rintro x ⟨n, rfl⟩
    simp only [F, Finset.coe_Icc, Set.mem_Icc]
    exact ⟨Int.floor_nonneg.2 (by positivity),
      Int.floor_mono (mul_le_of_le_one_right ht.le (pow_le_one₀ hα0.le hα1))⟩
  have hbound : ∀ k ∈ subsetSums (seq t α), k ≤ ∑ x ∈ F, x := by
    rintro k ⟨B, hB, rfl⟩
    have hBF : B ⊆ F := Finset.coe_subset.1 (hB.trans hsub)
    exact Finset.sum_le_sum_of_subset_of_nonneg hBF fun x hx _ => (Finset.mem_Icc.1 hx).1
  refine not_isAddComplete_of_forall fun K => ⟨max K (∑ x ∈ F, x + 1), le_max_left _ _, ?_⟩
  intro hk
  have := hbound _ hk
  have := le_max_right K (∑ x ∈ F, x + 1)
  omega

/-- FC `Erdos349.int_coeff_ge_two_not_isGoodPair`: every subset sum is a multiple of `t`. -/
theorem int_coeff_ge_two_not_isGoodPair (t : ℤ) (ht : 2 ≤ t) (α : ℤ) :
    ¬ _root_.Erdos349.IsGoodPair (t : ℝ) (α : ℝ) := by
  have hdvd : ∀ x ∈ seq (t : ℝ) (α : ℝ), t ∣ x := by
    rintro x ⟨n, rfl⟩
    refine ⟨α ^ n, ?_⟩
    show ⌊(t : ℝ) * (α : ℝ) ^ n⌋ = t * α ^ n
    rw [show (t : ℝ) * (α : ℝ) ^ n = ((t * α ^ n : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
  refine not_isAddComplete_of_forall fun K => ⟨t * |K| + 1, ?_, ?_⟩
  · nlinarith [abs_nonneg K, le_abs_self K]
  · rintro ⟨B, hB, hsum⟩
    have h1 : t ∣ t * |K| + 1 := hsum ▸ Finset.dvd_sum fun x hx => hdvd x (hB hx)
    have h2 : t ∣ 1 := (Int.dvd_add_right (dvd_mul_right t |K|)).1 h1
    have := Int.le_of_dvd one_pos h2
    omega

/-- The terms of `⌊(3/2) 2^n⌋` are `1` (at `n = 0`) and `3 · 2^m` (at `n = m + 1`). -/
lemma three_halves_term (n : ℕ) :
    ⌊(3 / 2 : ℝ) * 2 ^ n⌋ = 1 ∨ 3 ∣ ⌊(3 / 2 : ℝ) * 2 ^ n⌋ := by
  rcases n with _ | m
  · left
    norm_num [Int.floor_eq_iff]
  · right
    refine ⟨2 ^ m, ?_⟩
    rw [show (3 / 2 : ℝ) * 2 ^ (m + 1) = ((3 * 2 ^ m : ℤ) : ℝ) by push_cast; ring,
      Int.floor_intCast]

/-- FC `Erdos349.three_halves_two_not_isGoodPair`: every subset sum is `0` or `1` mod `3`. -/
theorem three_halves_two_not_isGoodPair : ¬ _root_.Erdos349.IsGoodPair (3 / 2) 2 := by
  have key : ∀ B : Finset ℤ, (B : Set ℤ) ⊆ Set.range (fun n : ℕ => ⌊(3 / 2 : ℝ) * 2 ^ n⌋) →
      3 ∣ ∑ x ∈ B, x ∨ 3 ∣ ∑ x ∈ B, x - 1 := by
    intro B hB
    have hd : ∀ x ∈ B.erase 1, (3 : ℤ) ∣ x := by
      intro x hx
      obtain ⟨n, hn⟩ := hB (Finset.mem_of_mem_erase hx)
      rcases three_halves_term n with h | h
      · exact absurd (hn ▸ h) (Finset.ne_of_mem_erase hx)
      · exact hn ▸ h
    have h3 := Finset.dvd_sum hd
    by_cases h1 : (1 : ℤ) ∈ B
    · right
      rw [← Finset.add_sum_erase B _ h1]
      simpa using h3
    · left
      rwa [Finset.erase_eq_of_notMem h1] at h3
  refine not_isAddComplete_of_forall fun K => ⟨3 * |K| + 2, ?_, ?_⟩
  · have := le_abs_self K
    have := abs_nonneg K
    omega
  · rintro ⟨B, hB, hsum⟩
    rcases key B hB with h | h <;> rw [← hsum] at h <;> omega

/-- FC `Erdos349.alpha_gt_two_not_isGoodPair`: for `α > 2` the gap between the `n`th term and
the sum of the earlier terms tends to infinity, and no integer in that gap is a subset sum. -/
theorem alpha_gt_two_not_isGoodPair (t α : ℝ) (ht : 0 < t) (hα : 2 < α) :
    ¬ _root_.Erdos349.IsGoodPair t α := by
  set a : ℕ → ℤ := fun n => ⌊t * α ^ n⌋ with ha
  have hα1 : (1 : ℝ) < α := by linarith
  have a_nonneg : ∀ n, 0 ≤ a n := fun n => Int.floor_nonneg.2 (by positivity)
  have a_mono : ∀ {n i : ℕ}, n ≤ i → a n ≤ a i := fun h =>
    Int.floor_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hα1.le h) ht.le)
  refine not_isAddComplete_of_forall fun K => ?_
  -- choose `n` with `t α^n (α - 2) / (α - 1) ≥ K.toNat + 2`
  have hlim := tendsto_pow_atTop_atTop_of_one_lt hα1
  obtain ⟨n, hn⟩ := (hlim.eventually_ge_atTop
    (((K.toNat : ℝ) + 2) * (α - 1) / (t * (α - 2)))).exists
  set S : ℤ := ∑ i ∈ Finset.range n, a i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => a_nonneg i
  -- the real bounds
  have hSreal : (S : ℝ) ≤ t * (α ^ n - 1) / (α - 1) := by
    have h1 : (S : ℝ) ≤ ∑ i ∈ Finset.range n, t * α ^ i := by
      rw [hS]; push_cast
      exact Finset.sum_le_sum fun i _ => Int.floor_le _
    rw [← Finset.mul_sum, geom_sum_eq hα1.ne'] at h1
    rw [mul_div_assoc]; exact h1
  have han : t * α ^ n - 1 < (a n : ℝ) := Int.sub_one_lt_floor _
  have hgap : (S : ℝ) + 1 + K.toNat < a n := by
    have hα2 : 0 < α - 2 := by linarith
    have hα1' : 0 < α - 1 := by linarith
    have hc : ((K.toNat : ℝ) + 2) * (α - 1) ≤ t * (α - 2) * α ^ n := by
      rw [div_le_iff₀ (by positivity)] at hn; linarith
    have hS' : (S : ℝ) * (α - 1) ≤ t * (α ^ n - 1) := by
      rwa [le_div_iff₀ hα1'] at hSreal
    nlinarith
  have hgapZ : S + 1 + K.toNat < a n := by exact_mod_cast hgap
  refine ⟨S + 1 + K.toNat, by have := Int.self_le_toNat K; omega, ?_⟩
  rintro ⟨B, hB, hm⟩
  have hBnn : ∀ y ∈ B, 0 ≤ y := fun y hy => by
    obtain ⟨j, hj⟩ := hB hy
    exact hj ▸ a_nonneg j
  have hB' : B ⊆ (Finset.range n).image a := by
    intro x hx
    obtain ⟨i, hi⟩ := hB hx
    have hle : x ≤ S + 1 + K.toNat := hm ▸ Finset.single_le_sum hBnn hx
    rw [Finset.mem_image]
    refine ⟨i, Finset.mem_range.2 ?_, hi⟩
    by_contra hni
    have := a_mono (not_lt.1 hni)
    change a i = x at hi
    omega
  have h1 : ∑ x ∈ B, x ≤ ∑ x ∈ (Finset.range n).image a, x :=
    Finset.sum_le_sum_of_subset_of_nonneg hB' fun y hy _ => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact a_nonneg j
  have h2 : ∑ x ∈ (Finset.range n).image a, x ≤ S :=
    Finset.sum_image_le_of_nonneg fun u hu => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
      exact a_nonneg j
  omega

/-- FC `Erdos349.integer_isGoodPair_iff`: for integers `t, α ≥ 1`, `(t, α)` is good iff it is
`(1, 2)`. -/
theorem integer_isGoodPair_iff (t α : ℤ) (ht : 1 ≤ t) (hα : 1 ≤ α) :
    _root_.Erdos349.IsGoodPair (t : ℝ) (α : ℝ) ↔ t = 1 ∧ α = 2 := by
  constructor
  · intro h
    by_contra hne
    rcases (show t = 1 ∨ 2 ≤ t by omega) with rfl | ht2
    · have hα2 : α ≠ 2 := fun h' => hne ⟨rfl, h'⟩
      rcases (show α = 1 ∨ 3 ≤ α by omega) with rfl | hα3
      · exact alpha_le_one_not_isGoodPair _ _ (by norm_num) (by norm_num) (by norm_num) h
      · exact alpha_gt_two_not_isGoodPair _ _ (by norm_num)
          (by exact_mod_cast (show (2 : ℤ) < α by omega)) h
    · exact int_coeff_ge_two_not_isGoodPair t ht2 α h
  · rintro ⟨rfl, rfl⟩
    exact_mod_cast one_two_isGoodPair

end ErdosSwarm.Erdos349
