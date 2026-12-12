import ErdosSwarm.Erdos28StrictAlphabetSize
import ErdosSwarm.Erdos28CarryVariance

/-!
# An explicit alphabet-size deficit for covering digit alphabets (Erdős #28)

Let `D ⊆ range q` cover every digit by ordinary sums and be proper. Each carry mixture
`Mθ` of the cyclic pair counts takes values in `[1, |D|]`: the first digit of a pair
determines the second modulo `q`. Its mean is `μ = |D|² / q`. The logarithm lies below
its tangent at `μ` by at least `(x - μ)² / (2 |D|²)` on `(0, |D|]`. The variance bound
`(q - 1)/(4q) ≤ ∑ (Mθ r - μ)²` of `Erdos28CarryVariance` then gives the deficit
`δ = (q - 1)/(8 q² |D|²)` below `2 log |D| - log q` in the mean log mixture, per digit in
`digitBlockLogMean`, and after division by `log q` in the typical exponent
`digitLogExponent q D`.

These are results about covering digit alphabets; they make the strict bound
`digitLogExponent_lt_card` explicit and do not settle Erdős #28.
-/

namespace ErdosSwarm.Erdos28Windows

open Finset

variable {q : ℕ} {D : Finset ℕ}

/-- A cyclic residue class contains at most `|D|` ordered digit pairs: the first digit
determines the second. -/
theorem card_digitResiduePairs_le (hD : D ⊆ range q) (r : ℕ) :
    (digitResiduePairs q D r).card ≤ D.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · intro p hp p' hp' hfst
    have hp := mem_filter.mp hp
    have hp' := mem_filter.mp hp'
    have hb := mem_range.mp (hD (mem_product.mp hp.1).2)
    have hb' := mem_range.mp (hD (mem_product.mp hp'.1).2)
    have hmod : (p.1 + p.2) % q = (p.1 + p'.2) % q := by
      rw [hp.2, ← hp'.2, ← hfst]
    have h2 : p.2 = p'.2 := by
      have := Nat.ModEq.add_left_cancel' p.1 hmod
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at this
    exact Prod.ext hfst h2

/-- Every carry mixture is at most the alphabet size. -/
theorem digitResidueMixture_le_card (hD : D ⊆ range q) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (r : ℕ) : digitResidueMixture q D θ r ≤ D.card := by
  have h₁ : ((digitResiduePairs q D r).card : ℝ) ≤ D.card := by
    exact_mod_cast card_digitResiduePairs_le hD r
  have h₂ : ((digitResiduePairs q D ((r + q - 1) % q)).card : ℝ) ≤ D.card := by
    exact_mod_cast card_digitResiduePairs_le hD _
  have := add_le_add (mul_le_mul_of_nonneg_left h₁ hθ.1)
    (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hθ.2))
  unfold digitResidueMixture
  linarith

/-- The logarithm lies below its tangent at `μ` by at least `(x - μ)² / (2K²)`
on `(0, K]`, since its second derivative is at most `-1/K²` there. -/
theorem log_le_tangent_sub_sq {x μ K : ℝ} (hx : 0 < x) (hxK : x ≤ K) (hμ : 0 < μ)
    (hμK : μ ≤ K) :
    Real.log x ≤ Real.log μ + (x - μ) / μ - (x - μ) ^ 2 / (2 * K ^ 2) := by
  have hK : 0 < K := hμ.trans_le hμK
  let g : ℝ → ℝ := fun t => Real.log t - (t - μ) / μ + (t - μ) ^ 2 / (2 * K ^ 2)
  have hderiv (t : ℝ) (ht : 0 < t) :
      HasDerivAt g ((μ - t) * (K ^ 2 - t * μ) / (t * μ * K ^ 2)) t := by
    have h1 := Real.hasDerivAt_log ht.ne'
    have h2 := ((hasDerivAt_id t).sub_const μ).div_const μ
    have h3 := (((hasDerivAt_id t).sub_const μ).pow 2).div_const (2 * K ^ 2)
    refine ((h1.sub h2).add h3).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    field_simp
    ring
  have hcont {s : Set ℝ} (hs : s ⊆ Set.Ioi 0) : ContinuousOn g s := fun t ht =>
    (hderiv t (hs ht)).continuousAt.continuousWithinAt
  have hdiff {s : Set ℝ} (hs : s ⊆ Set.Ioi 0) : DifferentiableOn ℝ g s := fun t ht =>
    (hderiv t (hs ht)).differentiableAt.differentiableWithinAt
  suffices g x ≤ g μ by
    simp only [g, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero] at this
    linarith
  rcases le_total x μ with hxμ | hμx
  · have hsub : Set.Icc x μ ⊆ Set.Ioi 0 := fun t ht => hx.trans_le ht.1
    have hmono : MonotoneOn g (Set.Icc x μ) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x μ) (hcont hsub)
        (hdiff (interior_subset.trans hsub))
      intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := hx.trans ht.1
      rw [(hderiv t ht0).deriv]
      apply div_nonneg (mul_nonneg (by linarith [ht.2]) _) (by positivity)
      nlinarith [ht.2]
    exact hmono ⟨le_rfl, hxμ⟩ ⟨hxμ, le_rfl⟩ hxμ
  · have hsub : Set.Icc μ x ⊆ Set.Ioi 0 := fun t ht => hμ.trans_le ht.1
    have hanti : AntitoneOn g (Set.Icc μ x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc μ x) (hcont hsub)
        (hdiff (interior_subset.trans hsub))
      intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := hμ.trans ht.1
      rw [(hderiv t ht0).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.1])
      nlinarith [ht.2]
    exact hanti ⟨le_rfl, hμx⟩ ⟨hμx, le_rfl⟩ hμx

/-- A variance lower bound `(q - 1)/(4q)` about the mean turns into the explicit
log deficit, via the tangent bound on `[1, |D|]`. -/
theorem digitResidueMixture_log_mean_le_of_variance (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hvar : ((q : ℝ) - 1) / (4 * q) ≤
      ∑ r ∈ range q, (digitResidueMixture q D θ r - (D.card : ℝ) ^ 2 / q) ^ 2) :
    (∑ r ∈ range q, Real.log (digitResidueMixture q D θ r)) / q ≤
      2 * Real.log D.card - Real.log q - ((q : ℝ) - 1) / (8 * q ^ 2 * D.card ^ 2) := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  obtain ⟨a, ha, -, -, -⟩ := hcover 0 hq0
  set K : ℝ := ((D.card : ℕ) : ℝ) with hKdef
  have hK : 0 < K := Nat.cast_pos.mpr (card_pos.mpr ⟨a, ha⟩)
  have hKq : K ≤ q := by
    have := card_le_card hD
    rw [card_range] at this
    rw [hKdef]
    exact_mod_cast this
  set μ : ℝ := K ^ 2 / q with hμdef
  have hμ : 0 < μ := by positivity
  have hμK : μ ≤ K := by
    rw [hμdef, div_le_iff₀ hqR, pow_two]
    exact mul_le_mul_of_nonneg_left hKq hK.le
  set M := digitResidueMixture q D θ
  set V := ∑ r ∈ range q, (M r - μ) ^ 2 with hVdef
  have hpoint (r : ℕ) (hr : r ∈ range q) :
      Real.log (M r) ≤ Real.log μ + (M r - μ) / μ - (M r - μ) ^ 2 / (2 * K ^ 2) :=
    log_le_tangent_sub_sq (digitResidueMixture_pos hq0 hcover hθ (mem_range.mp hr))
      (digitResidueMixture_le_card hD hθ r) hμ hμK
  have hsum : ∑ r ∈ range q, M r = K ^ 2 := sum_digitResidueMixture hq0 D θ
  have hS : ∑ r ∈ range q, Real.log (M r) ≤ q * Real.log μ - V / (2 * K ^ 2) := by
    calc
      _ ≤ ∑ r ∈ range q, (Real.log μ + (M r - μ) / μ - (M r - μ) ^ 2 / (2 * K ^ 2)) :=
        sum_le_sum hpoint
      _ = q * Real.log μ + (∑ r ∈ range q, M r - q * μ) / μ - V / (2 * K ^ 2) := by
        rw [sum_sub_distrib, sum_add_distrib, ← sum_div, ← sum_div, sum_sub_distrib, hVdef]
        simp [sum_const, card_range]
      _ = _ := by
        rw [hsum, hμdef, mul_div_cancel₀ _ hqR.ne', sub_self, zero_div, add_zero]
  have hlogμ : Real.log μ = 2 * Real.log K - Real.log q := by
    rw [hμdef, Real.log_div (by positivity) hqR.ne', Real.log_pow, Nat.cast_ofNat]
  have hV : ((q : ℝ) - 1) / (8 * q * K ^ 2) ≤ V / (2 * K ^ 2) := by
    calc
      _ = ((q : ℝ) - 1) / (4 * q) / (2 * K ^ 2) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right hvar (by positivity)
  rw [div_le_iff₀ hqR]
  calc
    _ ≤ q * Real.log μ - V / (2 * K ^ 2) := hS
    _ ≤ q * Real.log μ - ((q : ℝ) - 1) / (8 * q * K ^ 2) := by linarith
    _ = _ := by
      rw [hlogμ]
      field_simp

/-- **Covering digit alphabets.** For a proper alphabet covering every digit by ordinary
sums, every carry mixture has mean log at most `2 log |D| - log q - (q - 1)/(8 q² |D|²)`. -/
theorem digitResidueMixture_log_mean_le_deficit (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (hproper : D ≠ range q) :
    ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (∑ r ∈ range q, Real.log (digitResidueMixture q D θ r)) / q ≤
        2 * Real.log D.card - Real.log q - ((q : ℝ) - 1) / (8 * q ^ 2 * D.card ^ 2) := by
  have hq0 : 0 < q := by omega
  obtain ⟨a, ha, b, _, hab⟩ := hcover 0 hq0
  have h0 : 0 ∈ D := (show a = 0 by omega) ▸ ha
  obtain ⟨c, hc, d, hd, hcd⟩ := hcover 1 hq
  have h1 : 1 ∈ D := by
    rcases (show c = 1 ∨ d = 1 by omega) with he | he
    · exact he ▸ hc
    · exact he ▸ hd
  intro θ hθ
  exact digitResidueMixture_log_mean_le_of_variance hq hD hcover hθ
    (digitResidueMixture_variance_lower hq hD h0 h1 hproper θ _)

/-- **Covering digit alphabets.** The explicit deficit holds per digit at every block length. -/
theorem digitBlockLogMean_le_deficit (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (hproper : D ≠ range q) (k : ℕ) :
    digitBlockLogMean q D k ≤ (k : ℝ) *
      (2 * Real.log D.card - Real.log q - ((q : ℝ) - 1) / (8 * q ^ 2 * D.card ^ 2)) :=
  digitBlockLogMean_le_of_mixture (by omega) hD hcover
    (digitResidueMixture_log_mean_le_deficit hq hD hcover hproper) k

/-- **Covering digit alphabets.** The typical exponent is below the alphabet-size bound by
at least `(q - 1)/(8 q² |D|² log q)`. -/
theorem digitLogExponent_le_deficit (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (hproper : D ≠ range q) :
    digitLogExponent q D ≤
      (2 * Real.log D.card - Real.log q - ((q : ℝ) - 1) / (8 * q ^ 2 * D.card ^ 2)) /
        Real.log q := by
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  apply le_of_tendsto (tendsto_digitBlockLogMean_div hq hD hcover)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
  change digitBlockLogMean q D k / ((k : ℝ) * Real.log q) ≤ _
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ hlog.le
  exact (div_le_iff₀ (Nat.cast_pos.mpr hk : 0 < (k : ℝ))).mpr
    ((digitBlockLogMean_le_deficit hq hD hcover hproper k).trans_eq (mul_comm _ _))

end ErdosSwarm.Erdos28Windows
