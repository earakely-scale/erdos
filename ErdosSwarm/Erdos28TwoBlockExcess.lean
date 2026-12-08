import ErdosSwarm.Erdos28RepresentationExcess

/-!
# Two prefix counts and weighted representation excess for Erdős problem 28

Write `P(n)` for the strict prefix count, `R(n)` for the total number of
ordered representations of sums below `n`, and `E(n)` for their weighted
excess over two. A pair with sum below `2m` has at least one summand below
`m`. Completing the square in the resulting bound for `R(2m)` gives the
weights `√3 - 1` and `2(√3 - 1)` on the two squared prefix counts.

The finite collision bound controls both squares by the excess below `4m`.
For a cofinite additive basis the resulting lower bound on the limiting
inferior of `E(X)/X` is `2√3/3 - 1`.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise Topology

private theorem prefixCount_le_double (A : Set ℕ) (m : ℕ) :
    prefixCount A m ≤ prefixCount A (2 * m) :=
  Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Set.Iio_subset_Iio (by omega)))
    ((Set.finite_Iio _).subset Set.inter_subset_right)

/-- The two blocks exclude all pairs from the upper block and count the
pairs from the lower block once. Both cutoffs are strict. -/
theorem sum_sumRep_two_mul_add_prefix_sq_le (A : Set ℕ) (m : ℕ) :
    (∑ s ∈ range (2 * m), sumRep A s) + prefixCount A m ^ 2 ≤
      2 * prefixCount A m * prefixCount A (2 * m) := by
  have h : (∑ s ∈ range (2 * m), sumRep A s) ≤ prefixCount A m * prefixCount A (2 * m) +
      (prefixCount A (2 * m) - prefixCount A m) * prefixCount A m := by
    simpa [sum_range_succ] using sum_sumRep_le_mesh A 2 m
  have hxy := Nat.sub_add_cancel (prefixCount_le_double A m)
  nlinarith only [h, congrArg (prefixCount A m * ·) hxy]

private theorem sqrt_three_sub_one_pos : 0 < Real.sqrt 3 - 1 :=
  sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num))

private theorem two_block_quadratic (x y : ℝ) :
    2 * (2 * x * y - x ^ 2) ≤ (Real.sqrt 3 - 1) * (x ^ 2 + 2 * y ^ 2) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  calc
    _ ≤ 2 * (2 * x * y - x ^ 2) +
        (Real.sqrt 3 - 1) / 2 * ((Real.sqrt 3 + 1) * x - 2 * y) ^ 2 :=
      le_add_of_nonneg_right (mul_nonneg (by linarith only [sqrt_three_sub_one_pos]) (sq_nonneg _))
    _ = _ := by linear_combination ((Real.sqrt 3 + 1) / 2 * x ^ 2 - 2 * x * y) * hs

/-- A weighted sum of the two squared prefix counts bounds the ordered
representations below the second cutoff. -/
theorem two_mul_sum_sumRep_le_two_block_squares (A : Set ℕ) (m : ℕ) :
    2 * ((∑ s ∈ range (2 * m), sumRep A s : ℕ) : ℝ) ≤
      (Real.sqrt 3 - 1) * ((prefixCount A m : ℝ) ^ 2 + 2 * (prefixCount A (2 * m) : ℝ) ^ 2) := by
  have hpairs : ((∑ s ∈ range (2 * m), sumRep A s : ℕ) : ℝ) + (prefixCount A m : ℝ) ^ 2 ≤
      2 * (prefixCount A m : ℝ) * prefixCount A (2 * m) := by
    exact_mod_cast sum_sumRep_two_mul_add_prefix_sq_le A m
  linarith only [hpairs, two_block_quadratic (prefixCount A m) (prefixCount A (2 * m))]

private theorem prefix_energy_le (A : Set ℕ) {n X : ℕ} (hn : 2 * n ≤ X) :
    2 * (prefixCount A n : ℝ) ^ 2 ≤
      4 * (n : ℝ) + 3 * prefixCount A n + representationExcessMass A X := by
  have h := two_mul_prefixCount_sq_le_representationExcessMass A n
  have hmono := representationExcessMass_mono A hn
  exact_mod_cast (show 2 * prefixCount A n ^ 2 ≤
    4 * n + 3 * prefixCount A n + representationExcessMass A X by omega)

private theorem two_block_energy (A : Set ℕ) {m X : ℕ} (hm : 4 * m ≤ X) :
    4 * ((∑ s ∈ range (2 * m), sumRep A s : ℕ) : ℝ) ≤ (Real.sqrt 3 - 1) *
      (20 * (m : ℝ) + 9 * prefixCount A (2 * m) + 3 * representationExcessMass A X) := by
  have h₁ := prefix_energy_le A (n := m) (X := X) (by omega)
  have h₂ := prefix_energy_le A (n := 2 * m) (X := X) (by omega)
  push_cast at h₂
  have hxy : (prefixCount A m : ℝ) ≤ prefixCount A (2 * m) := by
    exact_mod_cast prefixCount_le_double A m
  calc
    _ ≤ (Real.sqrt 3 - 1) *
        (2 * ((prefixCount A m : ℝ) ^ 2 + 2 * (prefixCount A (2 * m) : ℝ) ^ 2)) := by
      linarith only [two_mul_sum_sumRep_le_two_block_squares A m]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h₁, h₂, hxy]) sqrt_three_sub_one_pos.le

/-- Along cutoffs with small excess, the finite energy estimate makes the
prefix term sublinear. This also absorbs the diagonal error for a cofinite basis. -/
private theorem eventually_le_excess_of_two_block_lower (A : Set ℕ) {d c K : ℝ}
    (hgap : 5 * (Real.sqrt 3 - 1) + 3 * (Real.sqrt 3 - 1) * c < 2 * d)
    (hlower : ∀ᶠ m : ℕ in atTop, 2 * d * m ≤
      ((∑ s ∈ range (2 * m), sumRep A s : ℕ) : ℝ) + prefixCount A (2 * m) + K) :
    ∀ᶠ X : ℕ in atTop, c ≤ (representationExcessMass A X : ℝ) / X := by
  rcases le_or_gt c 0 with hc | hc
  · exact Eventually.of_forall fun X => hc.trans (by positivity)
  let a := Real.sqrt 3 - 1
  let C := 2 * d - 5 * a
  have ha : 0 < a := sqrt_three_sub_one_pos
  have hmargin : 0 < C - 3 * a * c := by linarith only [hgap]
  have hC : 0 ≤ C := (by positivity : 0 ≤ 3 * a * c).trans (by linarith only [hmargin])
  let B := (4 + 9 * a) * Real.sqrt (5 + c)
  have hsqrt : Tendsto (fun X : ℕ => 1 / Real.sqrt X) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 1
  have herr : Tendsto (fun X : ℕ => (B * Real.sqrt X + (4 * K + 3 * C)) / X) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, Real.sqrt_div_self', mul_zero, zero_add] using
      (hsqrt.const_mul B).add (tendsto_const_div_atTop_nhds_zero_nat (4 * K + 3 * C))
  have hdiv := Nat.tendsto_div_const_atTop (by decide : 4 ≠ 0)
  filter_upwards [hdiv.eventually hlower, herr.eventually_lt_const hmargin,
    eventually_ge_atTop 1] with X hmean herror hX
  have hXone : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < X := by positivity
  by_contra! hsmall
  have hmass := (div_lt_iff₀ hXpos).mp hsmall
  let m := X / 4
  have hcut : 4 * m ≤ X := Nat.mul_div_le X 4
  have hround : (X : ℝ) ≤ 4 * (m : ℝ) + 3 := by
    exact_mod_cast (show X ≤ 4 * m + 3 by dsimp [m]; omega)
  have hcut' : 4 * (m : ℝ) ≤ X := by exact_mod_cast hcut
  let P : ℝ := prefixCount A (2 * m)
  have henergy := prefix_energy_le A (n := 2 * m) (X := X) (by omega)
  push_cast at henergy
  have hP : P ≤ Real.sqrt (5 + c) * Real.sqrt X := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 5 + c)]
    apply Real.le_sqrt_of_sq_le
    change 2 * P ^ 2 ≤ 4 * (2 * (m : ℝ)) + 3 * P + representationExcessMass A X at henergy
    nlinarith only [henergy, hcut', hmass, hXone, sq_nonneg (P - 3 / 2)]
  have hpairs := two_block_energy A hcut
  change 4 * _ ≤ a * (20 * (m : ℝ) + 9 * P + 3 * representationExcessMass A X) at hpairs
  change 2 * d * (m : ℝ) ≤ _ + P + K at hmean
  have hmain : C * (X : ℝ) ≤ 3 * a * (representationExcessMass A X : ℝ) +
      (4 + 9 * a) * P + (4 * K + 3 * C) := by
    have hround' := mul_le_mul_of_nonneg_left hround hC
    dsimp only [C] at hround' ⊢
    linarith only [hround', hmean, hpairs]
  have hP' := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 4 + 9 * a)
  have hmass' := mul_lt_mul_of_pos_left hmass (by positivity : 0 < 3 * a)
  dsimp only [B] at herror
  linarith only [hmain, hP', hmass', (div_lt_iff₀ hXpos).mp herror]

/-- For an arbitrary set, every eventual lower first mean yields an eventual
lower bound for the normalized excess at all strict cutoffs. -/
theorem eventually_le_excessMass_div_of_sumRep_mean (A : Set ℕ) {b : ℝ}
    (hmean : ∀ d : ℝ, d < b → ∀ᶠ X : ℕ in atTop,
      d ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X)
    {c : ℝ} (hc : c < (2 * b - 5 * (Real.sqrt 3 - 1)) / (3 * (Real.sqrt 3 - 1))) :
    ∀ᶠ X : ℕ in atTop, c ≤ (representationExcessMass A X : ℝ) / X := by
  have hgap := (lt_div_iff₀ (mul_pos (by norm_num) sqrt_three_sub_one_pos)).mp hc
  obtain ⟨d, hd, hdb⟩ := exists_between
    (show (5 * (Real.sqrt 3 - 1) + 3 * (Real.sqrt 3 - 1) * c) / 2 < b by linarith only [hgap])
  apply eventually_le_excess_of_two_block_lower A (d := d) (K := 0) (by linarith only [hd])
  have hdouble : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m (by decide : 0 < 2)) tendsto_id
  filter_upwards [hdouble.eventually (hmean d hdb), eventually_gt_atTop 0] with m h hm
  have hpos : (0 : ℝ) < (2 * m : ℕ) := by positivity
  have h' := (le_div_iff₀ hpos).mp h
  rw [Nat.cast_mul, Nat.cast_ofNat] at h'
  linarith only [h', Nat.cast_nonneg (α := ℝ) (prefixCount A (2 * m))]

/-- For every cofinite additive basis the normalized weighted excess
eventually exceeds every level below `2√3/3 - 1`. -/
theorem eventually_le_excessMass_div_of_cofinite (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {c : ℝ} (hc : c < 2 * Real.sqrt 3 / 3 - 1) :
    ∀ᶠ X : ℕ in atTop, c ≤ (representationExcessMass A X : ℝ) / X := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply eventually_le_excess_of_two_block_lower A (d := 2) (K := 2 * ((A + A)ᶜ.ncard : ℝ))
  · nlinarith only [mul_lt_mul_of_pos_left hc sqrt_three_sub_one_pos, hs]
  refine Eventually.of_forall fun m => ?_
  have h := ordered_pair_cover_with_excess A hA (2 * m)
  exact_mod_cast (show 2 * 2 * m ≤ (∑ s ∈ range (2 * m), sumRep A s) +
    prefixCount A (2 * m) + 2 * (A + A)ᶜ.ncard by omega)

end ErdosSwarm.Erdos28
