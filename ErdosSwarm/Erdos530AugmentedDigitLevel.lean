import ErdosSwarm.Erdos530BoxOccupancy
import ErdosSwarm.Erdos530DigitLevel

/-!
# Sidon subsets of augmented digit levels for Erdős problem 530

A largest squared-norm level of the base-16 digit box contains a Sidon subset
of size greater than `(11/20) √N` for all sufficiently large dimensions.
Here `N` counts the level together with the two progressions at scale `4 ^ r`.
The dimension threshold works for every choice among tied levels.
-/

namespace ErdosSwarm.Erdos530DigitLevel

open Filter Finset

/-- The interval from zero to `H` and its multiples by `H` share the two
endpoints of the interval, so together they have exactly `2 * H` points. -/
theorem card_digit_progressions {H : ℕ} (hH : 0 < H) :
    (range (H + 1) ∪ (range (H + 1)).image (H * ·)).card = 2 * H := by
  have hinter : range (H + 1) ∩ (range (H + 1)).image (H * ·) = (range 2).image (H * ·) := by
    ext x
    simp only [mem_inter, mem_range, mem_image]
    constructor
    · rintro ⟨hx, j, _, rfl⟩
      have hj : j ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using Nat.le_of_lt_succ hx) hH
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have hx : H * j ≤ H := by simpa using Nat.mul_le_mul_left H (show j ≤ 1 by omega)
      exact ⟨by omega, j, by omega, rfl⟩
  have hc := card_union_add_card_inter (range (H + 1)) ((range (H + 1)).image (H * ·))
  rw [hinter, card_image_of_injective _ (mul_right_injective₀ hH.ne'),
    card_image_of_injective _ (mul_right_injective₀ hH.ne'), card_range, card_range] at hc
  omega

private theorem pow_eight_le_of_max {r t : ℕ}
    (hmax : ∀ s, (digitLevel r s).card ≤ (digitLevel r t).card) :
    8 ^ r ≤ (49 * r + 1) * (digitLevel r t).card := by
  obtain ⟨s, _, _, hs⟩ := exists_max_digitLevel r
  exact hs.trans (Nat.mul_le_mul_left _ (hmax s))

/-- The relative increase from adjoining the progressions, uniform over all largest levels. -/
theorem card_ratio_augmentedDigitLevel_of_max {r t : ℕ}
    (hmax : ∀ s, (digitLevel r s).card ≤ (digitLevel r t).card) :
    1 ≤ ((augmentedDigitLevel r t).card : ℝ) / (digitLevel r t).card ∧
      ((augmentedDigitLevel r t).card : ℝ) / (digitLevel r t).card ≤
        1 + 2 * (49 * (r : ℝ) + 1) / 2 ^ r := by
  have hmean := pow_eight_le_of_max hmax
  have hn : 0 < (digitLevel r t).card := Nat.pos_of_ne_zero fun hz => by simp [hz] at hmean
  have hn' : (0 : ℝ) < (digitLevel r t).card := by exact_mod_cast hn
  have hsub : digitLevel r t ⊆ augmentedDigitLevel r t :=
    fun _ ha => mem_union_left _ (mem_union_left _ ha)
  refine ⟨(one_le_div hn').2 (by exact_mod_cast card_le_card hsub), (div_le_iff₀ hn').2 ?_⟩
  have hcard : (augmentedDigitLevel r t).card ≤ (digitLevel r t).card + 2 * 4 ^ r := by
    unfold augmentedDigitLevel
    rw [union_assoc]
    exact (card_union_le _ _).trans_eq (by rw [card_digit_progressions (by positivity)])
  have hcross : (4 : ℝ) ^ r * 2 ^ r ≤ (49 * (r : ℝ) + 1) * (digitLevel r t).card := by
    rw [← mul_pow]
    exact_mod_cast hmean
  calc
    ((augmentedDigitLevel r t).card : ℝ) ≤ (digitLevel r t).card + 2 * (4 : ℝ) ^ r := by
      exact_mod_cast hcard
    _ ≤ _ := by
      rw [add_mul, one_mul, add_le_add_iff_left, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [hcross]

/-- From dimension 19 onward the added fraction is at most `1/256`. -/
private theorem level_overhead_le {r : ℕ} (hr : 19 ≤ r) : 512 * (49 * r + 1) ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih => rw [pow_succ]; omega

/-- Every largest digit level contains a Sidon subset exceeding `(11/20) √N`,
where `N` is the cardinality after adjoining both progressions. -/
theorem eventually_exists_sidon_subset_of_max_digitLevel :
    ∀ᶠ r : ℕ in atTop, ∀ t : ℕ, (∀ s, (digitLevel r s).card ≤ (digitLevel r t).card) →
      ∃ S ⊆ digitLevel r t, IsSidon (S : Set ℕ) ∧
        (11 / 20 : ℝ) * Real.sqrt (augmentedDigitLevel r t).card < S.card := by
  obtain ⟨n₀, h₀⟩ := Erdos530BoxOccupancy.exists_threshold_sidon_subset_of_eight_digit_level.{0}
  filter_upwards [eventually_ge_atTop 19,
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ))).eventually_ge_atTop n₀]
    with r hr hn₀
  intro t hmax
  let n := (digitLevel r t).card
  let N := (augmentedDigitLevel r t).card
  have hsmall := level_overhead_le hr
  have hsize : 4 ^ r ≤ n := by
    refine Nat.le_of_mul_le_mul_left (c := 2 ^ r) ?_ (by positivity)
    calc
      2 ^ r * 4 ^ r = 8 ^ r := by norm_num [← mul_pow]
      _ ≤ (49 * r + 1) * n := pow_eight_le_of_max hmax
      _ ≤ 2 ^ r * n := Nat.mul_le_mul_right _ (by omega)
  have repr (a : digitLevel r t) : ∃ x ∈ Behrend.sphere r 8 t, Behrend.map 16 x = a.val :=
    mem_image.mp a.property
  choose digits hsphere hencode using repr
  obtain ⟨hinj, hdigit, hsums⟩ := digit_model_of_encoding digits
    (fun a => Behrend.sphere_subset_box (hsphere a)) hencode
  obtain ⟨S, hSB, hS, hbound⟩ :=
    h₀ n (hn₀.trans hsize) (digitLevel r t) rfl _ hinj hdigit hsums (t := (t : ℤ)) (by
      intro a
      exact_mod_cast (mem_filter.mp (hsphere a)).2)
  have hn : (0 : ℝ) < n := by exact_mod_cast (pow_pos (by decide : 0 < (4 : ℕ)) r).trans_le hsize
  have herror : 2 * (49 * (r : ℝ) + 1) / 2 ^ r ≤ 1 / 256 := by
    apply (div_le_iff₀ (by positivity)).2
    have h : (512 : ℝ) * (49 * r + 1) ≤ 2 ^ r := by exact_mod_cast hsmall
    linarith only [h]
  have hN : (N : ℝ) ≤ (257 / 256) * n := (div_le_iff₀ hn).mp
    ((card_ratio_augmentedDigitLevel_of_max hmax).2.trans (by linarith only [herror]))
  refine ⟨S, hSB, hS, lt_of_lt_of_le ?_ hbound⟩
  change (11 / 20 : ℝ) * Real.sqrt N < (6671 / 12105 : ℝ) * Real.sqrt n
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt hn.le]
  calc
    _ ≤ (11 / 20 : ℝ) ^ 2 * (257 / 256 * n) := mul_le_mul_of_nonneg_left hN (sq_nonneg _)
    _ < _ := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right (by norm_num) hn

end ErdosSwarm.Erdos530DigitLevel
