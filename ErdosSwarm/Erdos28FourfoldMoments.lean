import ErdosSwarm.Erdos28DigitalBasis
import ErdosSwarm.Erdos28FourfoldMass
import ErdosSwarm.Erdos955

/-!
# Moments of ordered representation counts in a cofinite additive basis

Write `r(s) = sumRep A s` and let `Q(X)` sum `r(s)^2` over `s < X` with at least
four representations. A dense mesh endpoint gives an eventual lower bound for
`Q(X)/X` at every level below `1/12`. A uniform bound on `r` turns this into a
lower density for the fourfold sums. If those sums have density zero, the cubic
means diverge. The digital basis realizes this last case.

The general Erdős–Turán conjecture would require unbounded representation
counts for every cofinite additive basis.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise Topology

/-- One of the three mesh endpoints forces mass below `X` for any monotone
weight satisfying the finite prefix collision bound. -/
theorem eventually_cutoff_le_of_prefix_sq_bound (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {mass : ℕ → ℕ} (hmono : Monotone mass)
    (hbound : ∀ N, 2 * (prefixCount A N) ^ 2 ≤
      4 * (N - 1) + 6 * prefixCount A N + mass (2 * N)) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) ≤ 12 * (mass X : ℝ) + 108 * Real.sqrt X + 5 := by
  have hdiv := Nat.tendsto_div_const_atTop (by decide : 6 ≠ 0)
  filter_upwards [hdiv.eventually (eventually_exists_three_halves_prefixCount A hA),
    hdiv.eventually (eventually_ge_atTop 1)] with X hj hpos
  obtain ⟨j, hj₁, hj₃, hdense⟩ := hj
  let N := j * (X / 6)
  have hlo : X / 6 ≤ N := Nat.le_mul_of_pos_left _ hj₁
  have hhi : N ≤ 3 * (X / 6) := Nat.mul_le_mul_right _ hj₃
  have hcut : 2 * N ≤ X := by omega
  have hmass := half_sub_sqrt_le_of_prefix_sq_bound (hpos.trans hlo) hdense.le (hbound N)
  have htransfer : (mass (2 * N) : ℝ) ≤ mass X := by exact_mod_cast hmono hcut
  have hsqrt : Real.sqrt N ≤ Real.sqrt X := Real.sqrt_le_sqrt
    (Nat.cast_le.mpr (show N ≤ X by omega))
  have hround : (X : ℝ) ≤ 6 * (N : ℝ) + 5 := by
    exact_mod_cast (show X ≤ 6 * N + 5 by omega)
  linarith only [hmass, htransfer, hsqrt, hround]

/-- After division by the cutoff, the square-root and rounding errors vanish. -/
theorem eventually_le_mass_div_of_cutoff_bound {mass : ℕ → ℕ}
    (hbound : ∀ᶠ X : ℕ in atTop, (X : ℝ) ≤ 12 * (mass X : ℝ) + 108 * Real.sqrt X + 5)
    {c : ℝ} (hc : c < 1 / 12) :
    ∀ᶠ X : ℕ in atTop, c ≤ (mass X : ℝ) / X := by
  have hsqrt : Tendsto (fun X : ℕ => 1 / Real.sqrt X) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 1
  have herr : Tendsto (fun X : ℕ => (108 * Real.sqrt X + 5) / X) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, Real.sqrt_div_self', mul_zero, zero_add] using
      (hsqrt.const_mul 108).add (tendsto_const_div_atTop_nhds_zero_nat 5)
  filter_upwards [hbound, eventually_gt_atTop 0,
    herr.eventually_lt_const (show 0 < 1 - 12 * c by linarith)] with X hmass hX herrX
  have hpos : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  apply (le_div_iff₀ hpos).mpr
  linarith only [hmass, (div_lt_iff₀ hpos).mp herrX]

/-- A square-root error suffices for the fourfold square mass at every
sufficiently large cutoff of a cofinite basis. -/
theorem eventually_le_fourfoldSquareMass (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) ≤
      12 * (fourfoldSquareMass A X : ℝ) + 108 * Real.sqrt X + 5 :=
  eventually_cutoff_le_of_prefix_sq_bound A hA (fourfoldSquareMass_mono A)
    (two_mul_prefixCount_sq_le_fourfold_square_mass A)

/-- Every constant below `1/12` eventually bounds the normalized fourfold
square mass from below. -/
theorem eventually_le_fourfoldSquareMass_div (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {c : ℝ} (hc : c < 1 / 12) :
    ∀ᶠ X : ℕ in atTop, c ≤ (fourfoldSquareMass A X : ℝ) / X :=
  eventually_le_mass_div_of_cutoff_bound (eventually_le_fourfoldSquareMass A hA) hc

/-- Under the positive representation cap `M`, fourfold sums have lower
natural density at least `1/(12 M²)`. -/
theorem one_div_twelve_mul_sq_le_lowerDensity_four_le_sumRep (A : Set ℕ)
    (hA : (A + A)ᶜ.Finite) {M : ℕ} (hM : 0 < M) (hcap : ∀ s, sumRep A s ≤ M) :
    1 / (12 * (M : ℝ) ^ 2) ≤ {s : ℕ | 4 ≤ sumRep A s}.lowerDensity := by
  classical
  let H := {s : ℕ | 4 ≤ sumRep A s}
  have hMpos : 0 < (M : ℝ) ^ 2 := by positivity
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (H.partialDensity_le_one Set.univ)) ?_
  have hc' : c * (M : ℝ) ^ 2 < 1 / 12 := (lt_div_iff₀ hMpos).mp (by rwa [div_div])
  filter_upwards [eventually_le_fourfoldSquareMass_div A hA hc'] with X hmass
  apply le_of_mul_le_mul_right _ hMpos
  refine hmass.trans ?_
  rw [Erdos955.partialDensity_eq_filter, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  have hbound : fourfoldSquareMass A X ≤ ((range X).filter (· ∈ H)).card * M ^ 2 := by
    calc
      _ ≤ ∑ _s ∈ (range X).filter (· ∈ H), M ^ 2 :=
        sum_le_sum fun s _ => Nat.pow_le_pow_left (hcap s) 2
      _ = _ := by simp
  exact_mod_cast hbound

/-- At a fixed threshold `K`, the smaller counts contribute at most `K³`
per fourfold sum, and the larger counts are controlled by the cubic sum. -/
private theorem mul_fourfoldSquareMass_le (A : Set ℕ) (X K : ℕ) :
    K * fourfoldSquareMass A X ≤
      K ^ 3 * ((range X).filter (fun s => 4 ≤ sumRep A s)).card +
        ∑ s ∈ range X, sumRep A s ^ 3 := by
  let H := (range X).filter (fun s => 4 ≤ sumRep A s)
  have hterm (r : ℕ) : K * r ^ 2 ≤ K ^ 3 + r ^ 3 := by
    rw [pow_succ' K 2, pow_succ' r 2]
    rcases le_total r K with h | h
    · exact (Nat.mul_le_mul_left K (Nat.pow_le_pow_left h 2)).trans (Nat.le_add_right ..)
    · exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_left ..)
  calc
    K * fourfoldSquareMass A X = ∑ s ∈ H, K * sumRep A s ^ 2 := by rw [← mul_sum]; rfl
    _ ≤ ∑ s ∈ H, (K ^ 3 + sumRep A s ^ 3) := sum_le_sum fun s _ => hterm _
    _ = K ^ 3 * H.card + ∑ s ∈ H, sumRep A s ^ 3 := by simp [sum_add_distrib, Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset _ _)) _

/-- If the fourfold sums of a cofinite basis have density zero, the normalized
third moments of its ordered representation counts tend to infinity. -/
theorem tendsto_cubic_mean_of_fourfold_density_zero (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    (hzero : {s : ℕ | 4 ≤ sumRep A s}.HasDensity 0) :
    Tendsto (fun X : ℕ => ((∑ s ∈ range X, sumRep A s ^ 3 : ℕ) : ℝ) / X) atTop atTop := by
  classical
  let H := {s : ℕ | 4 ≤ sumRep A s}
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (24 * (b + 1))
  have hsparse : Tendsto (fun X => (K : ℝ) ^ 3 * H.partialDensity Set.univ X) atTop (𝓝 0) := by
    simpa only [mul_zero] using hzero.const_mul ((K : ℝ) ^ 3)
  filter_upwards [eventually_le_fourfoldSquareMass_div A hA (c := 1 / 24) (by norm_num),
    hsparse.eventually_lt_const zero_lt_one] with X hmass hsmall
  have hsplit : (K : ℝ) * ((fourfoldSquareMass A X : ℝ) / X) ≤
      (K : ℝ) ^ 3 * H.partialDensity Set.univ X +
        ((∑ s ∈ range X, sumRep A s ^ 3 : ℕ) : ℝ) / X := by
    rw [Erdos955.partialDensity_eq_filter, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
    exact_mod_cast mul_fourfoldSquareMass_le A X K
  linarith only [hK, mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg K), hsplit, hsmall]

/-- The digital basis has divergent cubic means along all natural cutoffs. -/
theorem tendsto_cubic_mean_digitalBasis :
    Tendsto (fun X : ℕ => ((∑ s ∈ range X, sumRep digitalBasis s ^ 3 : ℕ) : ℝ) / X)
      atTop atTop := by
  classical
  let E := {s : ℕ | sumRep digitalBasis s = 2}
  have hrest : Tendsto (fun X : ℕ => Set.univ.partialDensity Set.univ X -
      E.partialDensity Set.univ X) atTop (𝓝 0) := by
    simpa only [sub_self] using
      Set.HasDensity.univ_nat_hasDensity_one.sub hasDensity_one_sumRep_digitalBasis_eq_two
  apply tendsto_cubic_mean_of_fourfold_density_zero digitalBasis (by simp [digitalBasis_add_self])
  apply tendsto_const_nhds.squeeze hrest (fun _ => by positivity)
  intro X
  rw [le_sub_iff_add_le]
  simp only [Erdos955.partialDensity_eq_filter, Set.mem_univ, filter_true, ← add_div, ← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  apply Nat.cast_le.mpr
  rw [add_comm, ← card_filter_add_card_filter_not (s := range X) (· ∈ E)]
  apply Nat.add_le_add_left
  apply card_le_card
  exact monotone_filter_right _ fun s _ (hs : 4 ≤ sumRep digitalBasis s)
    (he : sumRep digitalBasis s = 2) => by omega

end ErdosSwarm.Erdos28
