import ErdosSwarm.Erdos955AliquotItineraries
import ErdosSwarm.Erdos955OrbitVisits
import ErdosSwarm.Erdos955SmoothNumbers

/-!
# Square divisors along finite aliquot orbits

For every fixed horizon, the starting values that lose any square divisor by
that time have natural density zero. All square divisors with bounded positive
base divide a single squared factorial, so the alternating residue theorem
controls them simultaneously. For `Y > 0`, the upper density of starts with a
square divisor of base greater than `Y` is at most `1 / Y`.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical

/-- For all positive bases up to `Y`, square divisibility agrees with the
starting value through time `k`, outside a set of upper Buck density zero. -/
theorem hasBuckDensityZero_bounded_square_divisor_disagreement (Y k : ℕ) :
    HasBuckDensityZero {n : ℕ | ∃ j ≤ k, ∃ d : ℕ, 0 < d ∧ d ≤ Y ∧
      ¬ (d ^ 2 ∣ n ↔ d ^ 2 ∣ s^[j] n)} := by
  apply (hasBuckDensityZero_aliquot_orbit_exceptions (pow_pos (Nat.factorial_pos Y) 2) k).mono
  rintro n ⟨j, hj, d, hd, hle, hchange⟩
  refine ⟨j, hj, fun hres => hchange ?_⟩
  have hdiv : d ^ 2 ∣ Y.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hd hle) 2
  have heq := congrArg (ZMod.castHom hdiv (ZMod (d ^ 2))) hres
  simp only [map_natCast, map_mul, map_pow, map_neg, map_one] at heq
  have hu : IsUnit ((-1 : ZMod (d ^ 2)) ^ j) := (isUnit_one.neg).pow j
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, heq, hu.mul_right_eq_zero]

/-- The upper natural density of integers divisible by a square with base
strictly above `Y > 0` is at most `1 / Y`. The set includes zero. -/
theorem upperDensity_large_square_divisors_le {Y : ℕ} (hY : 0 < Y) :
    {n : ℕ | ∃ d > Y, d ^ 2 ∣ n}.upperDensity ≤ 1 / (Y : ℝ) := by
  let A := {n : ℕ | 0 < n ∧ ∃ d > Y, d ^ 2 ∣ n}
  have hA : A.upperDensity ≤ 1 / (Y : ℝ) := by
    apply limsup_le_of_le (u := A.partialDensity Set.univ)
      (isCoboundedUnder_le_of_le atTop (x := 0) fun _ => by positivity)
    filter_upwards [eventually_ge_atTop Y] with X hYX
    have hsub : (range X).filter (· ∈ A) ⊆ largeSquareInputs X Y := by
      intro n hn
      obtain ⟨hnX, hn0, hd⟩ := mem_filter.mp hn
      exact mem_largeSquareInputs.mpr ⟨mem_Ioc.mpr ⟨hn0, (mem_range.mp hnX).le⟩, hd⟩
    rw [partialDensity_eq_filter]
    apply (div_le_iff₀ (Nat.cast_pos.mpr (hY.trans_le hYX) : (0 : ℝ) < X)).mpr
    calc
      _ ≤ ((largeSquareInputs X Y).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ X / (Y : ℝ) := card_largeSquareInputs_le hY hYX
      _ = 1 / (Y : ℝ) * X := by ring
  have hzero : ({0} : Set ℕ).upperDensity = 0 :=
    (Nat.hasDensity_zero_of_finite (Set.finite_singleton 0)).limsup_eq
  have hcover : {n : ℕ | ∃ d > Y, d ^ 2 ∣ n} ⊆ {0} ∪ A := by
    intro n hn
    exact (Nat.eq_zero_or_pos n).imp id (fun h => ⟨h, hn⟩)
  exact (upperDensity_le_add_of_subset_union hcover).trans (by simpa only [hzero, zero_add] using hA)

/-- For any fixed horizon, almost every start retains every one of its square
divisors at each iterate through that horizon. -/
theorem hasDensity_zero_aliquot_square_divisor_loss (k : ℕ) :
    {n : ℕ | ∃ j ≤ k, ∃ d : ℕ, d ^ 2 ∣ n ∧ ¬ d ^ 2 ∣ s^[j] n}.HasDensity 0 := by
  let L := {n : ℕ | ∃ j ≤ k, ∃ d : ℕ, d ^ 2 ∣ n ∧ ¬ d ^ 2 ∣ s^[j] n}
  change L.HasDensity 0
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
  intro ε hε
  obtain ⟨Y, hY, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hε)).exists
  let E := {n : ℕ | ∃ j ≤ k, ∃ d : ℕ, 0 < d ∧ d ≤ Y ∧ ¬ (d ^ 2 ∣ n ↔ d ^ 2 ∣ s^[j] n)}
  have hE : E.upperDensity = 0 :=
    (hasBuckDensityZero_bounded_square_divisor_disagreement Y k).hasDensity_zero.limsup_eq
  have hcover : L ⊆ E ∪ {n : ℕ | ∃ d > Y, d ^ 2 ∣ n} := by
    rintro n ⟨j, hj, d, hstart, hlost⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hn : n = 0 := by simpa using hstart
      rw [hn, Function.iterate_fixed (show s 0 = 0 by decide) j] at hlost
      exact (hlost (dvd_zero _)).elim
    rcases le_or_gt d Y with hle | hgt
    · exact Or.inl ⟨j, hj, d, hd, hle, fun he => hlost (he.mp hstart)⟩
    · exact Or.inr ⟨d, hgt, hstart⟩
  apply eventually_lt_of_limsup_lt (u := L.partialDensity Set.univ) _
    (isBoundedUnder_of ⟨1, L.partialDensity_le_one Set.univ⟩)
  calc
    L.upperDensity ≤ E.upperDensity + {n : ℕ | ∃ d > Y, d ^ 2 ∣ n}.upperDensity :=
      upperDensity_le_add_of_subset_union hcover
    _ ≤ 1 / (Y : ℝ) := by simpa only [hE, zero_add] using upperDensity_large_square_divisors_le hY
    _ < ε := hsmall

/-- Nonsquarefree starts that reach a squarefree value within any fixed
time have natural density zero. -/
theorem hasDensity_zero_aliquot_squarefree_visit_of_not_squarefree (k : ℕ) :
    {n : ℕ | ¬ Squarefree n ∧ ∃ j ≤ k, Squarefree (s^[j] n)}.HasDensity 0 := by
  refine tendsto_const_nhds.squeeze (hasDensity_zero_aliquot_square_divisor_loss k)
    (fun _ => by positivity) (partialDensity_mono_nat ?_)
  rintro n ⟨hn, j, hj, hs⟩
  rw [Nat.squarefree_iff_prime_squarefree] at hn
  push Not at hn
  obtain ⟨p, hp, hpn⟩ := hn
  exact ⟨j, hj, p, by simpa only [pow_two] using hpn,
    by simpa only [pow_two] using Nat.squarefree_iff_prime_squarefree.mp hs p hp⟩

end ErdosSwarm.Erdos955
