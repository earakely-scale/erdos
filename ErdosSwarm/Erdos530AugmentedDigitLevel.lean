import ErdosSwarm.Erdos530BoxOccupancy
import ErdosSwarm.Erdos530DigitLevel
import ErdosSwarm.Erdos530PrimeWindowOccupancy

/-!
# Sidon subsets of augmented digit levels for Erdős problem 530

A largest squared-norm level of the base-16 digit box contains a Sidon subset
of size greater than `(63/100) √N` for all sufficiently large dimensions.
Here `N` counts the level together with the two progressions at scale `4 ^ r`.
The dimension threshold works for every choice among tied levels. This is
Theorem 2 of `experiments/erdos530/lower-middle-energy2/box-occupancy/POISSON.md`.
The triple-span bound also gives the coefficient `11/20`.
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

private theorem card_bounds_of_max {r t : ℕ} (hr : 19 ≤ r)
    (hmax : ∀ s, (digitLevel r s).card ≤ (digitLevel r t).card) :
    4 ^ r ≤ (digitLevel r t).card ∧
      ((augmentedDigitLevel r t).card : ℝ) ≤ 257 / 256 * (digitLevel r t).card := by
  have hsmall := level_overhead_le hr
  have hsize : 4 ^ r ≤ (digitLevel r t).card := by
    refine Nat.le_of_mul_le_mul_left (c := 2 ^ r) ?_ (by positivity)
    calc
      2 ^ r * 4 ^ r = 8 ^ r := by norm_num [← mul_pow]
      _ ≤ (49 * r + 1) * _ := pow_eight_le_of_max hmax
      _ ≤ 2 ^ r * _ := Nat.mul_le_mul_right _ (by omega)
  have hn : (0 : ℝ) < (digitLevel r t).card := by
    exact_mod_cast (pow_pos (by decide : 0 < (4 : ℕ)) r).trans_le hsize
  have herror : 2 * (49 * (r : ℝ) + 1) / 2 ^ r ≤ 1 / 256 := by
    apply (div_le_iff₀ (by positivity)).2
    have h : (512 : ℝ) * (49 * r + 1) ≤ 2 ^ r := by exact_mod_cast hsmall
    linarith only [h]
  exact ⟨hsize, (div_le_iff₀ hn).mp
    ((card_ratio_augmentedDigitLevel_of_max hmax).2.trans (by linarith only [herror]))⟩

private theorem sqrt_lt_of_augmentation {n N : ℕ} {a b : ℝ} (hn : 0 < n)
    (hN : (N : ℝ) ≤ 257 / 256 * n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hgap : a ^ 2 * (257 / 256) < b ^ 2) : a * Real.sqrt N < b * Real.sqrt n := by
  apply (sq_lt_sq₀ (mul_nonneg ha (Real.sqrt_nonneg _)) (mul_nonneg hb (Real.sqrt_nonneg _))).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt (Nat.cast_nonneg n)]
  calc
    a ^ 2 * N ≤ a ^ 2 * (257 / 256 * n) := mul_le_mul_of_nonneg_left hN (sq_nonneg _)
    _ < b ^ 2 * n := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right hgap (by exact_mod_cast hn)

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
  obtain ⟨hsize, hN⟩ := card_bounds_of_max hr hmax
  have repr (a : digitLevel r t) : ∃ x ∈ Behrend.sphere r 8 t, Behrend.map 16 x = a.val :=
    mem_image.mp a.property
  choose digits hsphere hencode using repr
  obtain ⟨hinj, hdigit, hsums⟩ := digit_model_of_encoding digits
    (fun a => Behrend.sphere_subset_box (hsphere a)) hencode
  obtain ⟨S, hSB, hS, hbound⟩ :=
    h₀ _ (hn₀.trans hsize) (digitLevel r t) rfl _ hinj hdigit hsums (t := (t : ℤ)) (by
      intro a
      exact_mod_cast (mem_filter.mp (hsphere a)).2)
  have hn := (pow_pos (by decide : 0 < (4 : ℕ)) r).trans_le hsize
  exact ⟨S, hSB, hS,
    (sqrt_lt_of_augmentation hn hN (by norm_num) (by norm_num) (by norm_num)).trans_le hbound⟩

open Erdos530DigitTuple Erdos530PrimeWindowOccupancy

/-- Pull a parabola translate back to the digit vectors and encode the resulting
Sidon set in base 16. Every two-digit sum is below 16 in every coordinate. -/
private theorem exists_sidon_subset_of_level_projection {r t p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (L : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p) :
    ∃ S ⊆ digitLevel r t, IsSidon (S : Set ℕ) ∧
      (((levelRows r t).image (modRow p)).image L).card ≤ p * S.card := by
  classical
  let g (v : Fin r → ℕ) := L (fun i => (v i : ZMod p))
  obtain ⟨T, hT, hsid, hcard⟩ := Erdos530PrimeField.exists_sidon_subset_of_plane_map_zmod hp
    (Behrend.sphere r 8 t) g (by
      intro a _ b _ c _ d _ h
      dsimp only [g]
      rw [← map_add, ← map_add]
      apply congrArg L
      funext i
      simpa only [Pi.add_apply, Nat.cast_add] using
        congrArg (Nat.cast (R := ZMod p)) (congrFun h i))
  have himage : ((levelRows r t).image (modRow p)).image L ⊆ (Behrend.sphere r 8 t).image g := by
    rw [image_image]
    intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨fun i => (v i).val, mem_filter.mpr
      ⟨Behrend.mem_box.mpr fun i => (v i).isLt, (mem_filter.mp hv).2⟩, rfl⟩
  have hbox {v} (hv : v ∈ T) := Behrend.sphere_subset_box (hT hv)
  refine ⟨T.image (Behrend.map 16), image_subset_image hT, ?_, ?_⟩
  · simp only [IsSidon, mem_coe, mem_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩ heq
    have h := digit_sums_eq (hbox ha) (hbox hb) (hbox hc) (hbox hd) heq
    rcases hsid a ha c hc b hb d hd h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [card_image_of_injOn (Behrend.map_injOn.mono fun v hv i =>
      (Behrend.mem_box.mp (hbox hv) i).trans (by decide : 8 < 16))]
    exact (card_le_card himage).trans hcard

/-- Theorem 2 of `POISSON.md`. One dimension threshold works for every largest
level. The Sidon subset lies in that level, and the size bound counts both
progressions adjoined at scale `4 ^ r`. -/
theorem eventually_exists_sidon_subset_of_max_digitLevel_63_div_100 :
    ∀ᶠ r : ℕ in atTop, ∀ t : ℕ, (∀ s, (digitLevel r s).card ≤ (digitLevel r t).card) →
      ∃ S ⊆ digitLevel r t, IsSidon (S : Set ℕ) ∧
        (63 / 100 : ℝ) * Real.sqrt (augmentedDigitLevel r t).card < S.card := by
  obtain ⟨n₀, hprime⟩ := eventually_atTop.mp (eventually_exists_prime_in_window 49)
  filter_upwards [eventually_ge_atTop 19,
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ))).eventually_ge_atTop n₀,
    eventually_exists_large_image] with r hr hn₀ hproj
  intro t hmax
  obtain ⟨hsize, hN⟩ := card_bounds_of_max hr hmax
  obtain ⟨p, hp, hcut, hlo, hhi⟩ := hprime _ (hn₀.trans hsize)
  let : Fact p.Prime := ⟨hp⟩
  have hdense := pow_eight_le_of_max hmax
  rw [← card_levelRows r t] at hdense hlo hhi
  obtain ⟨L, hL⟩ := hproj p (levelRows r t) hdense hlo hhi
  rw [card_levelRows] at hL
  obtain ⟨S, hS, hsid, hcard⟩ := exists_sidon_subset_of_level_projection (t := t) (by omega) L
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlevel : (253 / 400 : ℝ) * Real.sqrt (digitLevel r t).card < S.card := by
    apply (mul_lt_mul_iff_right₀ hp').mp
    calc
      _ = (253 / 400 : ℝ) * p * Real.sqrt (digitLevel r t).card := by ring
      _ < _ := hL
      _ ≤ _ := by exact_mod_cast hcard
  have hn := (pow_pos (by decide : 0 < (4 : ℕ)) r).trans_le hsize
  exact ⟨S, hS, hsid,
    (sqrt_lt_of_augmentation hn hN (by norm_num) (by norm_num) (by norm_num)).trans hlevel⟩

end ErdosSwarm.Erdos530DigitLevel
