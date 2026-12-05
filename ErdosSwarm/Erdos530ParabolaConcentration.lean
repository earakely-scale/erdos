import ErdosSwarm.Erdos530ParabolaSlice
import ErdosSwarm.Erdos530ProjectionConcentration
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Concentration of a random parabola slice of a projected digit sample

Choose a linear map to the prime-field plane, a slope and an intercept, all
uniformly and independently. If `H` counts the hits, then conditional on the
map, `H / p` has variance at most `1 / (4 * p)`. Its conditional mean is the
occupied fraction, whose concentration is already known.
-/

namespace ErdosSwarm.Erdos530ParabolaConcentration

open Filter Finset Erdos530DigitMoments Erdos530DigitTuple Erdos530ParabolaSlice
  Erdos530ProjectionConcentration
open scoped BigOperators

/-- A sample consists of an arbitrary plane map and the slope and intercept. -/
abbrev ParabolaSample (r p : ℕ) [Fact p.Prime] :=
  ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p) × (ZMod p × ZMod p)

/-- The points of the actual projected image lying on the sampled parabola. -/
def projectedSlice {r p : ℕ} [Fact p.Prime] (X : Finset (Fin r → Fin 8))
    (u : ParabolaSample r p) : Finset (ZMod p × ZMod p) :=
  graphSlice ((X.image (modRow p)).image u.1) (fun x => x ^ 2) u.2

/-- The slice size normalized by the number of abscissas in the plane. -/
noncomputable def sliceFraction {r p : ℕ} [Fact p.Prime] (X : Finset (Fin r → Fin 8))
    (u : ParabolaSample r p) : ℝ :=
  ((projectedSlice X u).card : ℝ) / p

private theorem conditional_mean_sq_le {p : ℕ} [hp : Fact p.Prime]
    (I : Finset (ZMod p × ZMod p)) (a : ℝ) :
    (𝔼 s, (((graphSlice I (fun x => x ^ 2) s).card : ℝ) / p - a) ^ 2) ≤
      1 / (4 * p) + ((I.card : ℝ) / (p : ℝ) ^ 2 - a) ^ 2 := by
  let H (s : ZMod p × ZMod p) : ℝ := (graphSlice I (fun x => x ^ 2) s).card
  let μ := (I.card : ℝ) / p
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hmean : (𝔼 s, H s) = μ := by
    simpa only [H, μ, ZMod.card] using expect_card_graphSlice I (fun x => x ^ 2)
  have hzero : (𝔼 s, (H s - μ)) = 0 := by
    rw [expect_sub_distrib, Fintype.expect_const, hmean, sub_self]
  have hvar : (𝔼 s, (H s - μ) ^ 2) ≤ (p : ℝ) / 4 := by
    simpa only [H, μ, ZMod.card] using variance_card_graphSlice_le I (fun x => x ^ 2)
  let d := (I.card : ℝ) / (p : ℝ) ^ 2 - a
  have hsplit (s) : (H s / p - a) ^ 2 = (H s - μ) ^ 2 / (p : ℝ) ^ 2 +
      (2 * d / p) * (H s - μ) + d ^ 2 := by
    dsimp only [d, μ]
    field_simp
    ring
  change (𝔼 s, (H s / p - a) ^ 2) ≤ 1 / (4 * p) + d ^ 2
  simp_rw [hsplit]
  rw [expect_add_distrib, expect_add_distrib, ← expect_div, ← mul_expect,
    Fintype.expect_const, hzero, mul_zero, add_zero]
  apply add_le_add_left
  calc
    _ ≤ ((p : ℝ) / 4) / (p : ℝ) ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = 1 / (4 * p) := by field_simp

/-- For every center, averaging over all triples costs at most `1 / (4 * p)`
in mean square beyond the error of the occupied fraction. -/
theorem mean_sq_sliceFraction_le {r p : ℕ} [Fact p.Prime]
    [Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)]
    (X : Finset (Fin r → Fin 8)) (a : ℝ) :
    (𝔼 u : ParabolaSample r p, (sliceFraction X u - a) ^ 2) ≤ 1 / (4 * p) +
      𝔼 L : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p,
        ((((X.image (modRow p)).image L).card : ℝ) / (p : ℝ) ^ 2 - a) ^ 2 := by
  rw [← univ_product_univ, expect_product, ← Fintype.expect_const (1 / (4 * p) : ℝ)
    (ι := (Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p), ← expect_add_distrib]
  apply expect_le_expect
  intro L _
  exact conditional_mean_sq_le ((X.image (modRow p)).image L) a

/-- One dimension threshold makes both errors small for every dense digit
sample and every prime with bounded density ratio. The denominator counts
all linear maps, including zero and maps of deficient rank. -/
theorem eventually_sliceFraction_concentration {B ε δ : ℝ} (hB : 0 < B) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime]
      [Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ B →
        let a := 1 - Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2))
        let f := fun u : ParabolaSample r p => sliceFraction X u - a
        (𝔼 u, f u ^ 2) < ε ∧
          ((univ.filter fun u => δ ≤ |f u|).card : ℝ) / Fintype.card (ParabolaSample r p) < ε := by
  let η := min ε (δ ^ 2 * ε)
  have hδ₂ := sq_pos_of_pos hδ
  have hη : 0 < η := lt_min hε (mul_pos hδ₂ hε)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * η))
  filter_upwards [eventually_lt_prime k hB, eventually_mean_sq_emptyFraction_sub_exp_lt hB
    (half_pos hη)] with r hprime herr p hp maps X hX hρ
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hlarge := hk.trans (show (k : ℝ) < p by exact_mod_cast hprime p X hX hρ)
  have hcost : 1 / (4 * (p : ℝ)) < η / 2 := by
    apply (div_lt_iff₀ (by positivity)).2
    linarith only [(div_lt_iff₀ (show 0 < 2 * η by positivity)).mp hlarge]
  let e := Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2))
  let f := fun u : ParabolaSample r p => sliceFraction X u - (1 - e)
  have hflip (L : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p) :
      ((((X.image (modRow p)).image L).card : ℝ) / (p : ℝ) ^ 2 - (1 - e)) ^ 2 =
        (emptyFraction p X L - e) ^ 2 := by unfold emptyFraction; ring
  have hbound := mean_sq_sliceFraction_le (p := p) X (1 - e)
  simp_rw [hflip] at hbound
  have hsq : (𝔼 u, f u ^ 2) < η :=
    hbound.trans_lt ((add_lt_add hcost (herr p X hX hρ)).trans_eq (add_halves η))
  refine ⟨hsq.trans_le (min_le_left ..), ?_⟩
  apply (mul_lt_mul_iff_right₀ hδ₂).mp
  exact (sq_mul_fraction_abs_ge_le_expect_sq f hδ.le).trans_lt (hsq.trans_le (min_le_right ..))

end ErdosSwarm.Erdos530ParabolaConcentration
