import ErdosSwarm.Erdos28MomentComparison
import ErdosSwarm.Erdos28OneThirdExcess

/-!
# Square mass at large representation counts in Erdős problem 28

The first moment determines the unweighted excess above two after accounting
for missing sums and singleton representations. Below a threshold `R`, the
weighted excess is at most `R` times the unweighted excess.

Suppose `A + A` is cofinite and its first representation mean `u(X)` tends to
two along a sequence of cutoffs. Counts at or above `R` contribute at least
`(1/3 - o(1)) X` to the sum of squares whenever `R (u(X) - 2) → 0` and
`R / √X → 0` along that sequence. Every fixed threshold satisfies both limits.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Classical Pointwise Topology

/-- Sum of squared representation counts at targets below `X` with at least `R` representations. -/
noncomputable def representationSquareTail (A : Set ℕ) (X R : ℕ) : ℕ :=
  ∑ s ∈ (range X).filter (fun s => R ≤ sumRep A s), sumRep A s ^ 2

/-- The tail at four counts the square mass on the fourfold sums. -/
theorem representationSquareTail_four (A : Set ℕ) (X : ℕ) :
    representationSquareTail A X 4 = fourfoldSquareMass A X := rfl

/-- The exact first-moment balance charges two for a missing sum and one for a singleton. -/
theorem sumRep_excess_balance (A : Set ℕ) (X : ℕ) :
    2 * X + (∑ s ∈ range X, (sumRep A s - 2)) =
      (∑ s ∈ range X, sumRep A s) + 2 * ((range X).filter (fun s => sumRep A s = 0)).card +
        ((range X).filter (fun s => sumRep A s = 1)).card := by
  have point (r : ℕ) :
      2 + (r - 2) = r + (if r = 0 then 2 else 0) + (if r = 1 then 1 else 0) := by
    split_ifs <;> omega
  simpa only [sum_add_distrib, ← sum_filter, sum_const, card_range, smul_eq_mul, mul_one,
    Nat.mul_comm _ 2] using sum_congr (s₁ := range X) rfl (fun s _ => point (sumRep A s))

/-- The weighted excess at counts below `R` is at most `R` times the unweighted excess. -/
theorem excessMass_le_squareTail_add_first (A : Set ℕ) (X R : ℕ) :
    representationExcessMass A X + 2 * R * X ≤ representationSquareTail A X R +
      R * ((∑ s ∈ range X, sumRep A s) + 2 * ((range X).filter (fun s => sumRep A s = 0)).card +
        ((range X).filter (fun s => sumRep A s = 1)).card) := by
  have point (r : ℕ) : r * (r - 2) ≤ (if R ≤ r then r ^ 2 else 0) + R * (r - 2) := by
    by_cases h : R ≤ r
    · rw [if_pos h, sq]
      exact (Nat.mul_le_mul_left r (Nat.sub_le r 2)).trans (Nat.le_add_right ..)
    · rw [if_neg h, zero_add]
      exact Nat.mul_le_mul_right _ (le_of_not_ge h)
  have hsum : representationExcessMass A X ≤ representationSquareTail A X R +
      R * (∑ s ∈ range X, (sumRep A s - 2)) := by
    simpa only [representationExcessMass, representationSquareTail, sum_add_distrib,
      ← sum_filter, ← mul_sum] using sum_le_sum (s := range X) (fun s _ => point (sumRep A s))
  rw [← sumRep_excess_balance]
  calc
    _ ≤ (representationSquareTail A X R + R * (∑ s ∈ range X, (sumRep A s - 2))) +
        2 * R * X := Nat.add_le_add_right hsum _
    _ = _ := by ring

/-- For every sufficiently large cutoff the same first-moment comparison bounds
the square tail simultaneously at all thresholds. -/
theorem eventually_one_third_le_squareTail_add_first_mean (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∀ᶠ X : ℕ in atTop, ∀ R : ℕ, let M := ∑ s ∈ range X, sumRep A s
      (1 / 3 : ℝ) ≤ (representationSquareTail A X R : ℝ) / X +
        R * ((M : ℝ) / X - 2 + (2 * ((A + A)ᶜ.ncard : ℝ) + Real.sqrt M) / X) := by
  filter_upwards [eventually_one_third_le_excessMass_div A hA, eventually_gt_atTop 0] with X hE hX
  intro R
  let M := ∑ s ∈ range X, sumRep A s
  let Z := ((range X).filter (fun s => sumRep A s = 0)).card
  let U := ((range X).filter (fun s => sumRep A s = 1)).card
  have hZ : Z ≤ (A + A)ᶜ.ncard := by
    rw [Set.ncard_eq_toFinset_card _ hA]
    exact card_le_card fun s hs => hA.mem_toFinset.mpr
      ((sumRep_eq_zero_iff_not_mem_add A s).mp (mem_filter.mp hs).2)
  have hU : U ≤ ((range X).filter (fun s => Odd (sumRep A s))).card := by
    exact card_le_card (monotone_filter_right _ fun s _ hs => hs ▸ odd_one)
  have hUsq : U ^ 2 ≤ M := (Nat.pow_le_pow_left hU 2).trans (sq_card_odd_sumRep_le_sum A X)
  have hUroot : (U : ℝ) ≤ Real.sqrt M := Real.le_sqrt_of_sq_le (by exact_mod_cast hUsq)
  have hcorr : (M : ℝ) + 2 * Z + U ≤ M + 2 * ((A + A)ᶜ.ncard : ℝ) + Real.sqrt M := by
    gcongr
  have hfinite : (representationExcessMass A X : ℝ) + 2 * (R : ℝ) * X ≤
      representationSquareTail A X R + R * ((M : ℝ) + 2 * Z + U) := by
    exact_mod_cast excessMass_le_squareTail_add_first A X R
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  apply hE.trans
  change (representationExcessMass A X : ℝ) / X ≤ (representationSquareTail A X R : ℝ) / X +
    R * ((M : ℝ) / X - 2 + (2 * ((A + A)ᶜ.ncard : ℝ) + Real.sqrt M) / X)
  field_simp [hx]
  linarith only [hfinite, mul_le_mul_of_nonneg_left hcorr (Nat.cast_nonneg R)]

/-- Along cutoffs where the first mean tends to two, the square tail divided
by the cutoff eventually exceeds every level below one third. -/
theorem eventually_le_squareTail_div_of_first_mean_tendsto_two (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {X R : ℕ → ℕ} (hX : Tendsto X atTop atTop)
    (hmean : Tendsto (fun j => ((∑ s ∈ range (X j), sumRep A s : ℕ) : ℝ) / X j) atTop (𝓝 2))
    (hgap : Tendsto (fun j => (R j : ℝ) *
      (((∑ s ∈ range (X j), sumRep A s : ℕ) : ℝ) / X j - 2)) atTop (𝓝 0))
    (hscale : Tendsto (fun j => (R j : ℝ) / Real.sqrt (X j)) atTop (𝓝 0))
    {c : ℝ} (hc : c < 1 / 3) :
    ∀ᶠ j in atTop, c ≤ (representationSquareTail A (X j) (R j) : ℝ) / X j := by
  let M (j : ℕ) := ∑ s ∈ range (X j), sumRep A s
  let H : ℝ := (A + A)ᶜ.ncard
  have hroot : Tendsto (fun j => Real.sqrt (X j)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hX)
  have hholes := hroot.const_div_atTop (2 * H)
  have herr : Tendsto (fun j => (R j : ℝ) * ((M j : ℝ) / X j - 2) +
      ((R j : ℝ) / Real.sqrt (X j)) * (2 * H / Real.sqrt (X j) + Real.sqrt ((M j : ℝ) / X j)))
      atTop (𝓝 0) := by
    simpa only [M, zero_add, zero_mul, add_zero] using hgap.add (hscale.mul (hholes.add hmean.sqrt))
  filter_upwards [hX.eventually (eventually_one_third_le_squareTail_add_first_mean A hA),
    herr.eventually_lt_const (sub_pos.mpr hc)] with j h he
  have hsplit : (R j : ℝ) * ((M j : ℝ) / X j - 2 + (2 * H + Real.sqrt (M j)) / X j) =
      R j * ((M j : ℝ) / X j - 2) +
        ((R j : ℝ) / Real.sqrt (X j)) * (2 * H / Real.sqrt (X j) + Real.sqrt ((M j : ℝ) / X j)) := by
    rw [Real.sqrt_div (Nat.cast_nonneg _), ← add_div, div_mul_div_comm, ← sq,
      Real.sq_sqrt (Nat.cast_nonneg _), mul_add, mul_div_assoc]
  have htail := h (R j)
  change (1 / 3 : ℝ) ≤ (representationSquareTail A (X j) (R j) : ℝ) / X j +
    R j * ((M j : ℝ) / X j - 2 + (2 * H + Real.sqrt (M j)) / X j) at htail
  rw [hsplit] at htail
  linarith only [htail, he]

/-- In particular, the lower square mass persists above every fixed threshold. -/
theorem eventually_le_fixed_squareTail_div_of_first_mean_tendsto_two
    (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {X : ℕ → ℕ} (hX : Tendsto X atTop atTop)
    (hmean : Tendsto (fun j => ((∑ s ∈ range (X j), sumRep A s : ℕ) : ℝ) / X j) atTop (𝓝 2))
    (R : ℕ) {c : ℝ} (hc : c < 1 / 3) :
    ∀ᶠ j in atTop, c ≤ (representationSquareTail A (X j) R : ℝ) / X j := by
  apply eventually_le_squareTail_div_of_first_mean_tendsto_two A hA hX hmean (R := fun _ => R) _ _ hc
  · simpa only [sub_self, mul_zero] using (hmean.sub_const 2).const_mul (R : ℝ)
  · exact (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hX)).const_div_atTop _

end ErdosSwarm.Erdos28
