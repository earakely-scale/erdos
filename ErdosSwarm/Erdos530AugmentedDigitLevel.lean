import ErdosSwarm.Erdos530BoxOccupancy
import ErdosSwarm.Erdos530DigitLevel
import ErdosSwarm.Erdos530ParabolaConcentration
import ErdosSwarm.Erdos530PrimeWindowOccupancy

/-!
# Sidon subsets of augmented digit levels for Erdős problem 530

A largest squared-norm level of the base-16 digit box contains a Sidon subset
of size greater than `(63/100) √N` for all sufficiently large dimensions.
Here `N` counts the level together with the two progressions at scale `4 ^ r`.
The dimension threshold works for every choice among tied levels. This is
Theorem 2 of `experiments/erdos530/lower-middle-energy2/box-occupancy/POISSON.md`.
Uniform sampling of the plane map, slope and intercept attains the same strict
bound with probability tending to one. The triple-span bound also gives the
coefficient `11/20`.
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

open Erdos530ParabolaConcentration Erdos530ParabolaSlice

/-- Read the base-16 digits of an integer, reduce them modulo the prime and
apply the sampled linear map. -/
def projectLevelDigits {r p : ℕ} [Fact p.Prime]
    (L : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p) (n : ℕ) : ZMod p × ZMod p :=
  L fun i => ((n / 16 ^ (i : ℕ) % 16 : ℕ) : ZMod p)

private theorem digit_at_encoding {r : ℕ} (v : Fin r → ℕ) (hv : ∀ i, v i < 16) (i : Fin r) :
    Behrend.map 16 v / 16 ^ (i : ℕ) % 16 = v i := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, Behrend.map_mod, Nat.mod_eq_of_lt (hv 0)]
    · have hdiv : Behrend.map 16 v / 16 = Behrend.map 16 (v ∘ Fin.succ) := by
        rw [Behrend.map_succ', Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (hv 0),
          Nat.zero_add]
      rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      exact ih (v ∘ Fin.succ) (fun j => hv j.succ) j

private theorem projectLevelDigits_encode {r p : ℕ} [Fact p.Prime]
    (L : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p) {v : Fin r → ℕ}
    (hv : v ∈ Behrend.box r 8) :
    projectLevelDigits L (Behrend.map 16 v) = L (fun i => (v i : ZMod p)) := by
  unfold projectLevelDigits
  apply congrArg L
  funext i
  rw [digit_at_encoding v (fun j => (Behrend.mem_box.mp hv j).trans (by decide)) i]

/-- Every sample in odd characteristic has Sidon representatives in the
integer level, with a bijection onto precisely the slice of that sample. -/
theorem exists_sidon_representatives_digitLevel {r t p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (u : ParabolaSample r p) :
    ∃ S ⊆ digitLevel r t, IsSidon (S : Set ℕ) ∧
      Set.BijOn (projectLevelDigits u.1) (S : Set ℕ) (projectedSlice (levelRows r t) u) ∧
      S.card = (projectedSlice (levelRows r t) u).card := by
  let g := projectLevelDigits u.1
  have hg {v : Fin r → ℕ} (hv : v ∈ Behrend.sphere r 8 t) :
      g (Behrend.map 16 v) = u.1 (fun i => (v i : ZMod p)) :=
    projectLevelDigits_encode u.1 (Behrend.sphere_subset_box hv)
  have himage : (digitLevel r t).image g = ((levelRows r t).image (modRow p)).image u.1 := by
    rw [digitLevel, image_image, image_image]
    ext y
    constructor
    · rintro hy
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      let row (i) : Fin 8 := ⟨v i, Behrend.mem_box.mp (Behrend.sphere_subset_box hv) i⟩
      exact mem_image.mpr ⟨row, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩, (hg hv).symm⟩
    · rintro hy
      obtain ⟨row, hrow, rfl⟩ := mem_image.mp hy
      have hv : (fun i => (row i).val) ∈ Behrend.sphere r 8 t := mem_filter.mpr
        ⟨Behrend.mem_box.mpr fun i => (row i).isLt, (mem_filter.mp hrow).2⟩
      exact mem_image.mpr ⟨_, hv, hg hv⟩
  have hadd : ∀ a ∈ digitLevel r t, ∀ b ∈ digitLevel r t, ∀ c ∈ digitLevel r t,
      ∀ d ∈ digitLevel r t, a + b = c + d → g a + g b = g c + g d := by
    intro a ha b hb c hc d hd heq
    simp only [digitLevel, mem_image] at ha hb hc hd
    obtain ⟨v, hv, rfl⟩ := ha
    obtain ⟨w, hw, rfl⟩ := hb
    obtain ⟨x, hx, rfl⟩ := hc
    obtain ⟨y, hy, rfl⟩ := hd
    have h := digit_sums_eq (Behrend.sphere_subset_box hv) (Behrend.sphere_subset_box hw)
      (Behrend.sphere_subset_box hx) (Behrend.sphere_subset_box hy) heq
    rw [hg hv, hg hw, hg hx, hg hy, ← map_add, ← map_add]
    apply congrArg u.1
    funext i
    simpa only [Pi.add_apply, Nat.cast_add] using congrArg (Nat.cast (R := ZMod p)) (congrFun h i)
  obtain ⟨S, hS, hsid, himg, hinj, hcard⟩ :=
    exists_sidon_representatives_parabolaSlice (Erdos530PrimeField.two_ne_zero_zmod hp)
      (digitLevel r t) g hadd u.2
  rw [himage] at himg hcard
  refine ⟨S, hS, hsid, ?_, hcard⟩
  have himg' : S.image g = projectedSlice (levelRows r t) u := himg
  rw [← himg', coe_image]
  exact hinj.bijOn_image

/-- Samples whose particular parabola slice has a Sidon lift exceeding
`(63/100) √N`, with `N` counting the augmented level. -/
noncomputable def successfulLevelSamples (r t p : ℕ) [Fact p.Prime]
    [Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)] : Finset (ParabolaSample r p) := by
  classical
  exact univ.filter fun u => ∃ S ⊆ digitLevel r t, IsSidon (S : Set ℕ) ∧
    Set.BijOn (projectLevelDigits u.1) (S : Set ℕ) (projectedSlice (levelRows r t) u) ∧
    (63 / 100 : ℝ) * Real.sqrt (augmentedDigitLevel r t).card < S.card

private theorem large_slice_of_close {n p H : ℕ} {M a : ℝ} (hp : 0 < (p : ℝ))
    (hhi : (p : ℝ) ≤ 15 / 16 * Real.sqrt n) (hmean : (253 / 400 : ℝ) * p * Real.sqrt n < M)
    (hM : |M / (p : ℝ) ^ 2 - a| < 1 / 2000) (hH : |(H : ℝ) / p - a| < 1 / 2000) :
    (1263 / 2000 : ℝ) * Real.sqrt n < H := by
  have hlower : 253 / 400 * Real.sqrt n < M / p :=
    (lt_div_iff₀ hp).2 (by linarith only [hmean])
  have herr : M / (p : ℝ) ^ 2 - 1 / 1000 < (H : ℝ) / p := by
    linarith only [(abs_lt.mp hM).2, (abs_lt.mp hH).1]
  have hshift := mul_lt_mul_of_pos_right herr hp
  rw [sub_mul, show M / (p : ℝ) ^ 2 * p = M / p by field_simp, div_mul_cancel₀ _ hp.ne'] at hshift
  linarith only [hlower, hshift, hhi, Real.sqrt_nonneg (n : ℝ)]

/-- With probability tending to one, the sampled slice lifts bijectively to
a Sidon subset of size strictly greater than `(63/100) √N`. One dimension
threshold works for all maximizing levels and all primes in the closed window. -/
theorem eventually_fraction_successfulLevelSamples_gt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ t : ℕ, (∀ s, (digitLevel r s).card ≤ (digitLevel r t).card) →
      ∀ (p : ℕ) [Fact p.Prime] [Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)],
      (17 / 20 : ℝ) * Real.sqrt (digitLevel r t).card ≤ p →
      (p : ℝ) ≤ 15 / 16 * Real.sqrt (digitLevel r t).card →
        1 - ε < ((successfulLevelSamples r t p).card : ℝ) / Fintype.card (ParabolaSample r p) := by
  classical
  have hB : (0 : ℝ) < 2 := by norm_num
  have hδ : (0 : ℝ) < 1 / 2000 := by norm_num
  filter_upwards [eventually_ge_atTop 19, Erdos530DigitMoments.eventually_lt_prime 2 hB,
    eventually_lt_meanImageSize, Erdos530PoissonOccupancy.eventually_meanImageSize_div_close hB hδ,
    eventually_sliceFraction_concentration hB hε hδ] with r hr hprime hmean happrox hconc
  intro t hmax p hp maps hlo hhi
  let X := levelRows r t
  have hcard : X.card = (digitLevel r t).card := card_levelRows r t
  have hdense := pow_eight_le_of_max hmax
  rw [← hcard] at hdense hlo hhi
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hρ : (X.card : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hp')).2
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hlo 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    linarith only [hsq, Nat.cast_nonneg (α := ℝ) X.card]
  have hodd : p ≠ 2 := (hprime p X hdense hρ).ne'
  obtain ⟨hsize, hN⟩ := card_bounds_of_max hr hmax
  rw [← hcard] at hsize hN
  have hn := (pow_pos (by decide : 0 < (4 : ℕ)) r).trans_le hsize
  have hgap : (63 / 100 : ℝ) * Real.sqrt (augmentedDigitLevel r t).card <
      (1263 / 2000 : ℝ) * Real.sqrt X.card :=
    sqrt_lt_of_augmentation hn hN (by norm_num) (by norm_num) (by norm_num)
  let a := 1 - Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2))
  let bad := univ.filter fun u : ParabolaSample r p => 1 / 2000 ≤ |sliceFraction X u - a|
  let good := successfulLevelSamples r t p
  have hbad : (bad.card : ℝ) / Fintype.card (ParabolaSample r p) < ε := (hconc p X hdense hρ).2
  have hcover : goodᶜ ⊆ bad := by
    intro u hu
    by_contra h
    have hclose : |sliceFraction X u - a| < 1 / 2000 := by simpa [bad] using h
    have hlarge := large_slice_of_close hp' hhi (hmean p X hdense hlo hhi)
      (happrox p X hdense hρ) (H := (projectedSlice X u).card) hclose
    obtain ⟨S, hS, hsid, hbij, hc⟩ := exists_sidon_representatives_digitLevel (t := t) hodd u
    apply (mem_compl.mp hu)
    exact mem_filter.mpr ⟨mem_univ _, S, hS, hsid, hbij, by rw [hc]; exact hgap.trans hlarge⟩
  have htotal : (0 : ℝ) < Fintype.card (ParabolaSample r p) := by exact_mod_cast Fintype.card_pos
  have hcount : Fintype.card (ParabolaSample r p) ≤ good.card + bad.card :=
    (card_add_card_compl good).symm.le.trans (Nat.add_le_add_left (card_le_card hcover) _)
  apply (lt_div_iff₀ htotal).2
  have hcount' : (Fintype.card (ParabolaSample r p) : ℝ) ≤ good.card + (bad.card : ℝ) := by
    exact_mod_cast hcount
  change (1 - ε) * Fintype.card (ParabolaSample r p) < (good.card : ℝ)
  linarith only [hcount', (div_lt_iff₀ htotal).mp hbad]

end ErdosSwarm.Erdos530DigitLevel
