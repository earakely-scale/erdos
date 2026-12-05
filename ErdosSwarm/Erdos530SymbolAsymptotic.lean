import ErdosSwarm.Erdos530SymbolSpace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Asymptotic Sidon bounds from modular classes

Section 4 of `experiments/erdos530/lower-middle-energy/NOTES.md` applies the modular
separation criterion of the October 2026 sidon-palomar report (Proposition 7.2) to a
restriction of a finite real set. If the input has size `N`, the odd prime satisfies
`p / √N → t > 0`, and the restriction retains at least `(ρ - o(1)) N` distinct symbols,
inequality (8) gives every coefficient below `ρ/t - ρ²/(2t³)` for the size of a Sidon
subset on the scale `√N`. The two prime scales in §4 give its optimized and fixed-scale gains.
The structural implication from popular differences to a fixed gain remains open.
-/

namespace ErdosSwarm.Erdos530SymbolAsymptotic

open Filter Erdos530SymbolSpace
open scoped Topology

private theorem tendsto_capped_density {N d : ℕ → ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hN : Tendsto N atTop atTop)
    (hd : ∀ r < ρ, ∀ᶠ n in atTop, r ≤ (d n : ℝ) / N n) :
    Tendsto (fun n => ((min (d n) ⌊ρ * N n⌋₊ : ℕ) : ℝ) / N n) atTop (𝓝 ρ) := by
  have hfloor : Tendsto (fun n => (⌊ρ * N n⌋₊ : ℝ) / N n) atTop (𝓝 ρ) :=
    (tendsto_nat_floor_mul_div_atTop hρ).comp (tendsto_natCast_atTop_atTop.comp hN)
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨s, hrs, hsρ⟩ := exists_between hr
    filter_upwards [hd s hsρ, hfloor.eventually_const_lt hr] with n hdn hfn
    rw [Nat.cast_min, ← min_div_div_right (Nat.cast_nonneg _)]
    exact lt_min (hrs.trans_le hdn) hfn
  · intro r hr
    filter_upwards [hfloor.eventually_lt_const hr] with n hfn
    rw [Nat.cast_min, ← min_div_div_right (Nat.cast_nonneg _)]
    exact (min_le_right _ _).trans_lt hfn

private theorem scaled_coefficient_le {N p h : ℕ} (hN : 0 < N) (hp : 0 < p) :
    ((h : ℝ) / N / (p / Real.sqrt N) -
        ((h : ℝ) / N) ^ 2 / (2 * ((p : ℝ) / Real.sqrt N) ^ 3)) * Real.sqrt N ≤
      ((h : ℝ) - (h.choose 2 : ℝ) / (p : ℝ) ^ 2) / p := by
  set s := Real.sqrt N
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hs2 : s ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hchoose : (h.choose 2 : ℝ) ≤ (h : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  calc
    _ = ((h : ℝ) - ((h : ℝ) ^ 2 / 2) / (p : ℝ) ^ 2) / p := by
      rw [← hs2]
      field_simp
    _ ≤ _ := by gcongr

variable {A B : ℕ → Finset ℝ} {p : ℕ → ℕ} [∀ n, Fact (p n).Prime]
  (hBA : ∀ n, B n ⊆ A n) (hodd : ∀ n, p n ≠ 2)
  (hN : Tendsto (fun n => (A n).card) atTop atTop)

include hBA hodd hN in
/-- The asymptotic form of (8) for a prime sequence of any positive limiting scale `t`.
The density hypothesis allows the fraction of distinct symbols to oscillate above `ρ`. -/
theorem eventually_exists_sidon_of_class_density {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : 0 < t)
    (hp : Tendsto (fun n => (p n : ℝ) / Real.sqrt (A n).card) atTop (𝓝 t))
    (hd : ∀ r < ρ, ∀ᶠ n in atTop, r ≤ (classCount (ZMod (p n)) (B n) : ℝ) / (A n).card)
    (c : ℝ) (hc : c < ρ / t - ρ ^ 2 / (2 * t ^ 3)) :
    ∀ᶠ n in atTop, ∃ S ⊆ A n, IsSidon (S : Set ℝ) ∧ c * Real.sqrt (A n).card ≤ S.card := by
  let h (n : ℕ) := min (classCount (ZMod (p n)) (B n)) ⌊ρ * (A n).card⌋₊
  have hh : Tendsto (fun n => (h n : ℝ) / (A n).card) atTop (𝓝 ρ) :=
    tendsto_capped_density hρ hN hd
  have hlim := (hh.div hp ht.ne').sub
    ((hh.pow 2).div (tendsto_const_nhds.mul (hp.pow 3)) (by positivity : (2 : ℝ) * t ^ 3 ≠ 0))
  filter_upwards [hlim.eventually_const_lt hc, hN.eventually_gt_atTop 0] with n hn hNn
  obtain ⟨S, hSA, hS, hcard⟩ := exists_sidon_subset_real_of_classCount (hodd n)
    (A n) (B n) (hBA n) (h n) (min_le_left _ _)
  refine ⟨S, hSA, hS, ?_⟩
  exact (mul_le_mul_of_nonneg_right hn.le (Real.sqrt_nonneg _)).trans
    ((scaled_coefficient_le hNn (Fact.out : (p n).Prime).pos).trans hcard)

private theorem coefficient_at_optimum {ρ : ℝ} (hρ : 0 < ρ) :
    ρ / Real.sqrt (3 * ρ / 2) - ρ ^ 2 / (2 * Real.sqrt (3 * ρ / 2) ^ 3) =
      2 / (3 * Real.sqrt 3) * Real.sqrt (2 * ρ) := by
  set t := Real.sqrt (3 * ρ / 2)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t ^ 2 = 3 * ρ / 2 := Real.sq_sqrt (by positivity)
  have hz : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hz2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hprod : Real.sqrt 3 * Real.sqrt (2 * ρ) = 2 * t := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    change Real.sqrt (3 * (2 * ρ)) = 2 * Real.sqrt (3 * ρ / 2)
    rw [show 3 * (2 * ρ) = 4 * (3 * ρ / 2) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  calc
    ρ / t - ρ ^ 2 / (2 * t ^ 3) = 4 / 9 * t := by
      rw [show ρ = (2 / 3) * t ^ 2 by linarith only [ht2]]
      field_simp
      ring
    _ = _ := by
      field_simp
      linear_combination 6 * Real.sqrt 3 * (-hprod) + 6 * Real.sqrt (2 * ρ) * hz2

include hBA hodd hN in
/-- At `p / √N → √(3ρ/2)`, a restriction retaining `(ρ - o(1)) N` symbols gives every
coefficient below `(2/(3√3))√(2ρ)`, which exceeds the universal coefficient for `ρ > 1/2`. -/
theorem eventually_exists_sidon_at_optimal_scale {ρ : ℝ} (hρ : 0 < ρ)
    (hp : Tendsto (fun n => (p n : ℝ) / Real.sqrt (A n).card) atTop (𝓝 (Real.sqrt (3 * ρ / 2))))
    (hd : ∀ r < ρ, ∀ᶠ n in atTop, r ≤ (classCount (ZMod (p n)) (B n) : ℝ) / (A n).card)
    (c : ℝ) (hc : c < 2 / (3 * Real.sqrt 3) * Real.sqrt (2 * ρ)) :
    ∀ᶠ n in atTop, ∃ S ⊆ A n, IsSidon (S : Set ℝ) ∧ c * Real.sqrt (A n).card ≤ S.card := by
  apply eventually_exists_sidon_of_class_density hBA hodd hN hρ.le (Real.sqrt_pos.mpr (by positivity))
    hp hd c
  rwa [coefficient_at_optimum hρ]

private theorem coefficient_at_fixed_scale (ε : ℝ) :
    (1/2 + ε) / Real.sqrt (3/4) - (1/2 + ε) ^ 2 / (2 * Real.sqrt (3/4) ^ 3) =
      2 / (3 * Real.sqrt 3) * (1 + ε - 2 * ε ^ 2) := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), show Real.sqrt 4 = 2 by norm_num]
  have hz := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  field_simp
  ring_nf
  norm_num [hz]
  ring

include hBA hodd hN in
/-- At the single scale `p / √N → √(3/4)`, a class density of at least
`1/2 + ε - o(1)` gives every coefficient below `(2/(3√3))(1+ε-2ε²)`. -/
theorem eventually_exists_sidon_at_fixed_scale {ε : ℝ} (hε : 0 < ε)
    (hp : Tendsto (fun n => (p n : ℝ) / Real.sqrt (A n).card) atTop (𝓝 (Real.sqrt (3 / 4))))
    (hd : ∀ r < 1/2 + ε, ∀ᶠ n in atTop,
      r ≤ (classCount (ZMod (p n)) (B n) : ℝ) / (A n).card)
    (c : ℝ) (hc : c < 2 / (3 * Real.sqrt 3) * (1 + ε - 2 * ε ^ 2)) :
    ∀ᶠ n in atTop, ∃ S ⊆ A n, IsSidon (S : Set ℝ) ∧ c * Real.sqrt (A n).card ≤ S.card := by
  apply eventually_exists_sidon_of_class_density hBA hodd hN (by positivity : 0 ≤ 1/2 + ε)
    (Real.sqrt_pos.mpr (by norm_num)) hp hd c
  rwa [coefficient_at_fixed_scale]

/-- The fixed-scale coefficient is at most the optimized one in the two conditional class-density bounds. -/
theorem fixed_scale_le_optimal_scale (ε : ℝ) :
    2 / (3 * Real.sqrt 3) * (1 + ε - 2 * ε ^ 2) ≤
      2 / (3 * Real.sqrt 3) * Real.sqrt (2 * (1 / 2 + ε)) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_or_gt (1 + ε - 2 * ε ^ 2) 0 with h | h
  · exact h.trans (Real.sqrt_nonneg _)
  · apply Real.le_sqrt_of_sq_le
    have hfactor : 0 ≤ 3 + 4 * ε - 4 * ε ^ 2 := by
      nlinarith only [h, sq_nonneg (1 + 2 * ε)]
    calc
      _ = 2 * (1 / 2 + ε) - ε ^ 2 * (3 + 4 * ε - 4 * ε ^ 2) := by ring
      _ ≤ _ := sub_le_self _ (mul_nonneg (sq_nonneg ε) hfactor)

/-- The fixed-scale gain is strict on `(0, 1/2)`, conditional on the class density in the open structural implication. -/
theorem universal_lt_fixed_scale {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    2 / (3 * Real.sqrt 3) < 2 / (3 * Real.sqrt 3) * (1 + ε - 2 * ε ^ 2) := by
  have hgain : 1 < 1 + ε - 2 * ε ^ 2 := by
    nlinarith only [mul_pos h0 (show 0 < 1 - 2 * ε by linarith)]
  simpa only [mul_one] using
    mul_lt_mul_of_pos_left hgain (by positivity : (0 : ℝ) < 2 / (3 * Real.sqrt 3))

end ErdosSwarm.Erdos530SymbolAsymptotic
