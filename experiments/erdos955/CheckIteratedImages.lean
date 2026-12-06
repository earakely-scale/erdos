import ErdosSwarm

/-! # Root checks for iterated aliquot images in even gcd classes -/

namespace CheckIteratedImages

open ErdosSwarm.Erdos955
open Erdos955 (s)

example {M d : ℕ} (hM : 0 < M) (hdM : d ∣ M) (he : Even d) (hs : 0 < s d) (A : Set ℕ) :
    ({y : ℕ | M.gcd y = d} ∩ s '' A).upperDensity ≤
      (d : ℝ) / s d * ({y : ℕ | M.gcd y = d} ∩ A).upperDensity :=
  upperDensity_gcdClass_image_s_le hM hdM he hs A

example {M d : ℕ} (hM : 0 < M) (hdM : d ∣ M) (he : Even d) (hs : 0 < s d) (k : ℕ) :
    ({y : ℕ | M.gcd y = d} ∩ Set.range (s^[k])).upperDensity ≤
      ((M / d).totient : ℝ) / M * ((d : ℝ) / s d) ^ k :=
  upperDensity_gcdClass_range_iterate_s_le hM hdM he hs k

example {M d : ℕ} (hM : 0 < M) (hdM : d ∣ M) (he : Even d) (hs : 0 < s d) :
    ({y : ℕ | M.gcd y = d} ∩ Set.range (s^[0])).upperDensity ≤ ((M / d).totient : ℝ) / M := by
  simpa only [pow_zero, mul_one] using upperDensity_gcdClass_range_iterate_s_le hM hdM he hs 0

example : ({y : ℕ | (12 : ℕ).gcd y = 12} ∩ Set.range (s^[2])).upperDensity ≤ 3 / 64 := by
  convert upperDensity_gcdClass_range_iterate_s_le (M := 12) (d := 12) (by decide) (by decide)
    (by decide) (by rw [Erdos955.s_twelve]; decide) 2 using 1
  norm_num [Erdos955.s_twelve]

#print axioms card_gcdClass_image_s_lt_le
#print axioms upperDensity_gcdClass_image_s_le
#print axioms upperDensity_gcdClass_range_iterate_s_le

end CheckIteratedImages
