import ErdosSwarm.Erdos91Frequency
import ErdosSwarm.Erdos955AliquotTwoSquares

/-!
# Almost every size admits non-similar planar distinct-distance minimizers

Squared distances on a square grid are sums of two squares. The periodic sieve at
primes congruent to three modulo four gives these integers natural density zero.
The grid therefore proves that the minimum distance count is sublinear. The
plateau count from `Erdos91Frequency` bounds the number of sizes with a unique
minimizer by that same minimum, up to a fixed initial interval.

The square-grid construction occurs in P. Erdős, *On sets of distances of n
points*, Amer. Math. Monthly 53 (1946), 248–250.
-/

namespace ErdosSwarm.Erdos91

open EuclideanGeometry Filter Finset
open _root_.Erdos91 (UniqueMinimizer)
open scoped Topology

/-- Natural numbers representable as the sum of two squares, including zero. -/
def sumsOfTwoSquares : Set ℕ := {m | ∃ a b : ℕ, m = a ^ 2 + b ^ 2}

/-- A prime congruent to three modulo four cannot divide a sum of two squares
to exponent one. The periodic covers for this condition have arbitrarily small density. -/
theorem hasDensity_zero_sumsOfTwoSquares : sumsOfTwoSquares.HasDensity 0 := by
  have h := Erdos955.hasBuckDensityZero_no_prime_divides_once_in_residueClass
    (by decide : 0 < 4) ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide))
  apply Erdos955.HasBuckDensityZero.hasDensity_zero (h.mono ?_)
  intro m hm p hp hpm
  exact Erdos955.prime_sq_dvd_of_dvd_sum_two_squares hp.1
    ((ZMod.natCast_eq_natCast_iff' p 3 4).mp hp.2) hm hpm

private noncomputable def squareSite : (ℕ × ℕ) ↪ ℝ² where
  toFun p := !₂[(p.1 : ℝ), (p.2 : ℝ)]
  inj' := by
    intro p q h
    apply Prod.ext
    · have hx : (p.1 : ℝ) = q.1 := congrArg (fun v : ℝ² => v 0) h
      exact_mod_cast hx
    · have hy : (p.2 : ℝ) = q.2 := congrArg (fun v : ℝ² => v 1) h
      exact_mod_cast hy

private lemma cast_dist_sq (a b : ℕ) :
    ((Nat.dist a b : ℕ) : ℝ) ^ 2 = ((a : ℝ) - b) ^ 2 := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]

/-- The square grid with coordinates from zero through `t` only uses distances
whose squares are representable integers between one and `2t²`. -/
theorem minimalDistinctDistances_square_grid_le (t : ℕ) :
    minimalDistinctDistances ℝ² ((t + 1) ^ 2) ≤
      (sumsOfTwoSquares ∩ Set.Icc 1 (2 * t ^ 2)).ncard := by
  classical
  let grid := ((range (t + 1)) ×ˢ (range (t + 1))).map squareSite
  have hc : grid.card = (t + 1) ^ 2 := by simp [grid, sq]
  let S := sumsOfTwoSquares ∩ Set.Icc 1 (2 * t ^ 2)
  have hS : S.Finite := (Set.finite_Icc _ _).inter_of_right _
  have hsub : (distanceSet grid : Set ℝ) ⊆ (fun m : ℕ => Real.sqrt m) '' S := by
    intro d hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hd
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hxy
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hy
    simp only [mem_product, mem_range] at hp hq
    let a := Nat.dist p.1 q.1
    let b := Nat.dist p.2 q.2
    have ha : a ≤ t := by dsimp [a, Nat.dist]; omega
    have hb : b ≤ t := by dsimp [b, Nat.dist]; omega
    have hdist : Real.sqrt (↑(a ^ 2 + b ^ 2 : ℕ) : ℝ) = dist (squareSite p) (squareSite q) := by
      apply (Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg _) dist_nonneg).2
      dsimp only [a, b]
      rw [dist_sq_eq, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, cast_dist_sq, cast_dist_sq]
      rfl
    have hpos : 0 < a ^ 2 + b ^ 2 := by
      by_contra! hz
      have hzero : dist (squareSite p) (squareSite q) = 0 := by
        simpa [Nat.eq_zero_of_le_zero hz] using hdist.symm
      exact hne (dist_eq_zero.mp hzero)
    refine ⟨a ^ 2 + b ^ 2, ⟨⟨a, b, rfl⟩, hpos, ?_⟩, hdist⟩
    calc
      _ ≤ t ^ 2 + t ^ 2 := by gcongr
      _ = _ := by ring
  calc
    minimalDistinctDistances ℝ² ((t + 1) ^ 2) ≤ distinctDistances grid :=
      Nat.sInf_le ⟨grid, hc, rfl⟩
    _ = (distanceSet grid : Set ℝ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ ((fun m : ℕ => Real.sqrt m) '' S).ncard := Set.ncard_le_ncard hsub (hS.image _)
    _ ≤ _ := Set.ncard_image_le hS

/-- For every size, the planar minimum is bounded by the number of sums of two
squares strictly below twice the size. -/
theorem minimalDistinctDistances_le_sumsOfTwoSquares (n : ℕ) :
    minimalDistinctDistances ℝ² n ≤ (sumsOfTwoSquares ∩ Set.Iio (2 * n)).ncard := by
  cases n with
  | zero => exact Nat.sInf_le ⟨∅, by simp, by simp [distinctDistances, distanceSet]⟩
  | succ n =>
    calc
      _ ≤ minimalDistinctDistances ℝ² ((n.sqrt + 1) ^ 2) :=
        minimalDistinctDistances_mono (Nat.lt_succ_sqrt' n)
      _ ≤ _ := minimalDistinctDistances_square_grid_le _
      _ ≤ _ := by
        apply Set.ncard_le_ncard (Set.inter_subset_inter_right _ ?_)
          ((Set.finite_Iio _).inter_of_right _)
        intro m hm
        have := Nat.sqrt_le' n
        change m < 2 * (n + 1)
        have := hm.2
        omega

/-- The planar distinct-distance minimum divided by the number of points tends to zero. -/
theorem tendsto_minimalDistinctDistances_div :
    Tendsto (fun n : ℕ => (minimalDistinctDistances ℝ² n : ℝ) / n) atTop (𝓝 0) := by
  have hd := hasDensity_zero_sumsOfTwoSquares.comp
    (show Tendsto (fun n : ℕ => 2 * n) atTop atTop from
      tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id)
  have hu : Tendsto (fun n : ℕ => 2 * sumsOfTwoSquares.partialDensity Set.univ (2 * n))
      atTop (𝓝 0) := by simpa using hd.const_mul 2
  apply tendsto_const_nhds.squeeze hu (fun n => by positivity)
  intro n
  change (minimalDistinctDistances ℝ² n : ℝ) / n ≤
    2 * sumsOfTwoSquares.partialDensity Set.univ (2 * n)
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat,
    Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ ((sumsOfTwoSquares ∩ Set.Iio (2 * n)).ncard : ℝ) / n :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (minimalDistinctDistances_le_sumsOfTwoSquares n))
        (Nat.cast_nonneg n)
    _ = _ := by rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The sizes with a unique planar distinct-distance minimizer up to similarity
have natural density zero. -/
theorem hasDensity_zero_uniqueMinimizer : {n : ℕ | UniqueMinimizer n}.HasDensity 0 := by
  classical
  let T : Set ℕ := {n | 97 ≤ n ∧ UniqueMinimizer n}
  have hT : T.HasDensity 0 := by
    apply tendsto_const_nhds.squeeze tendsto_minimalDistinctDistances_div (fun n => by positivity)
    intro n
    change T.partialDensity Set.univ n ≤ (minimalDistinctDistances ℝ² n : ℝ) / n
    rw [Erdos955.partialDensity_eq_filter]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    apply Nat.cast_le.mpr
    cases n with
    | zero => simp
    | succ n =>
      have heq : (range (n + 1)).filter (· ∈ T) = (Icc 97 n).filter UniqueMinimizer := by
        ext m
        simp [T, and_assoc, and_left_comm]
      rw [heq]
      exact card_uniqueMinimizer_le_minimalDistinctDistances n
  apply Erdos955.hasDensity_of_agree_off hT (Nat.hasDensity_zero_of_finite (Set.finite_Iio 97))
  intro n hn
  have hn' : 97 ≤ n := le_of_not_gt hn
  simp [T, hn']

/-- For a density-one set of sizes, there are two non-similar optimal planar sets. -/
theorem hasDensity_one_not_uniqueMinimizer : {n : ℕ | ¬UniqueMinimizer n}.HasDensity 1 := by
  apply Erdos955.hasDensity_of_agree_off Set.HasDensity.univ hasDensity_zero_uniqueMinimizer
  intro n hn
  simpa using hn

end ErdosSwarm.Erdos91
