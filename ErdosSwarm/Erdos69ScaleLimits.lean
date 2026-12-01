import ErdosSwarm.Erdos69Scales
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Reciprocal mass and vanishing errors at the chosen scales

The available prime mass grows like the moment order. The mass above the
prime cutoff grows only linearly in the number of pattern blocks.
-/

namespace ErdosSwarm.Erdos69

open Filter Finset
open scoped Topology

theorem patternScale_tendsto : Tendsto (fun m ↦ (patternScale m : ℝ)) atTop atTop := by
  simpa [patternScale] using (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 64))

theorem momentOrder_tendsto : Tendsto (fun m ↦ (momentOrder m : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun m ↦ by exact_mod_cast patternScale_le_momentOrder m) patternScale_tendsto

private theorem two_le_log_arg {n : ℕ} (hn : 1 < n) : Real.log 2 ≤ Real.log (n : ℝ) :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hn)

theorem reciprocalMass_scales :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      (∑ p ∈ Nat.primesLE (primeCutoff m), (p : ℝ)⁻¹) ≤ a * (momentOrder m : ℝ) ∧
      b * (momentOrder m : ℝ) ≤
        ∑ p ∈ (Ioc (collisionCutoff m) (primeCutoff m)).filter Nat.Prime, (p : ℝ)⁻¹ ∧
      (∑ p ∈ (Ioc (primeCutoff m) (progressionLength m)).filter Nat.Prime, (p : ℝ)⁻¹) + 3 ≤
        c * ((m : ℝ) + 1) := by
  obtain ⟨N, hN, C, c₀, hC, hc₀, _, hrec⟩ := exists_primeReciprocal_bounds
  let l := Real.log (2 : ℝ)
  have hl : 0 < l := by positivity
  let K := (∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹) +
    C * |Real.log l - Real.log (Real.log N)| + C / l
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let a := C * l + K
  let b := c₀ * l / 4
  let c := C * (Real.log 4 + 18 * l) + C / l + 3
  refine ⟨a, b, c, by dsimp [a]; positivity, by dsimp [b]; positivity,
    by dsimp [c]; positivity, ?_⟩
  have hN' : ∀ᶠ m : ℕ in atTop, (N : ℝ) ≤ (patternScale m : ℝ) :=
    patternScale_tendsto.eventually_ge_atTop _
  have hF : ∀ᶠ m : ℕ in atTop, (C / l) / b ≤ (momentOrder m : ℝ) :=
    momentOrder_tendsto.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (1 : ℕ), hN', hF] with m hm hmN hmF
  have hm0 : 0 < m := hm
  have hS : (2 : ℝ) ≤ patternScale m := by
    have : 64 ≤ patternScale m := by
      unfold patternScale
      nth_rw 1 [← pow_one (64 : ℕ)]
      exact Nat.pow_le_pow_right (by decide) hm
    exact (by norm_num : (2 : ℝ) ≤ 64).trans (by exact_mod_cast this)
  have hF' : (1 : ℝ) ≤ momentOrder m := by exact_mod_cast momentOrder_pos m
  have hN'' : N ≤ patternScale m := by exact_mod_cast hmN
  have hNY := hN''.trans (patternScale_le_primeCutoff m)
  have hNZ := hN''.trans (patternScale_le_collisionCutoff m)
  obtain ⟨_, _, hZ, hZY, hYM, _⟩ := patternScales_order hm0
  have hY := hZ.trans_le hZY
  have hM := hY.trans_le hYM
  have hdiv (n : ℕ) (hn : 1 < n) : C / Real.log (n : ℝ) ≤ C / l :=
    div_le_div_of_nonneg_left hC.le hl (two_le_log_arg hn)
  refine ⟨?_, ?_, ?_⟩
  · have hset : Nat.primesLE (primeCutoff m) =
        Nat.primesLE N ∪ (Ioc N (primeCutoff m)).filter Nat.Prime := by
      ext p
      simp only [mem_union, Nat.mem_primesLE, mem_filter, mem_Ioc]
      by_cases hp : p.Prime <;> simp [hp] <;> omega
    have hdj : Disjoint (Nat.primesLE N) ((Ioc N (primeCutoff m)).filter Nat.Prime) := by
      rw [disjoint_left]
      intro p hp hp'
      exact (not_le_of_gt (mem_Ioc.mp (mem_filter.mp hp').1).1) (Nat.mem_primesLE.mp hp).1
    rw [hset, sum_union hdj]
    have hu := (hrec N (primeCutoff m) le_rfl hNY).2
    rw [log_log_primeCutoff] at hu
    dsimp [a, K, l] at *
    nlinarith only [hu, hdiv (primeCutoff m) hY,
      mul_le_mul_of_nonneg_left (le_abs_self (Real.log (Real.log 2) - Real.log (Real.log N))) hC.le,
      mul_le_mul_of_nonneg_left hF' hK]
  · have hlow := (hrec (collisionCutoff m) (primeCutoff m) hNZ hZY).1
    rw [log_log_primeCutoff, log_log_collisionCutoff] at hlow
    have hsq : 2 * (patternScale m : ℝ) ^ 2 ≤ momentOrder m := by
      simp only [momentOrder, Nat.cast_pow]
      nlinarith [mul_nonneg (sub_nonneg.mpr hS) (sq_nonneg (patternScale m : ℝ))]
    have h1 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ c₀ * l by positivity)
    have h2 := (div_le_iff₀ (show 0 < b by dsimp [b]; positivity)).mp hmF
    dsimp [b, l] at *
    nlinarith only [hlow, h1, h2, hdiv (collisionCutoff m) hZ]
  · have hu := (hrec (primeCutoff m) (progressionLength m) hNY hYM).2
    rw [log_log_length_sub] at hu
    dsimp [c, l] at *
    have h0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    nlinarith only [hu, hdiv (progressionLength m) hM,
      mul_nonneg h0 (show 0 ≤ C * Real.log 4 + C / Real.log 2 + 3 by positivity),
      show 0 ≤ C * (18 * Real.log 2) by positivity]

theorem patternWeight_rate (q : ℕ) :
    Tendsto (fun m : ℕ ↦ 2 * Real.pi * q * (9 / 16 : ℝ) ^ m) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (9 / 16 : ℝ))
    (by norm_num : (9 / 16 : ℝ) < 1)).const_mul (2 * Real.pi * q)

theorem patternWeight_linear_rate (q : ℕ) :
    Tendsto (fun m : ℕ ↦ 2 * Real.pi * q * (9 / 16 : ℝ) ^ m * ((m : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (9 / 16 : ℝ)) (by norm_num)).summable.tendsto_atTop_zero
  have h' := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (9 / 16 : ℝ))
    (by norm_num : (9 / 16 : ℝ) < 1)
  have hh := (h.add h').const_mul (2 * Real.pi * (q : ℝ))
  convert hh using 1
  · funext m
    ring
  · simp

end ErdosSwarm.Erdos69
