import ErdosSwarm.Erdos28RepresentationExcess

/-!
# A shifted mesh for the representation excess in Erdős problem 28

Let `P(n)` count the members of `A` below `n`, and let `E(X)` sum
`r(s) * (r(s) - 2)` over `s < X`, with natural subtraction. If
`E(X) ≤ cX`, the finite collision estimate bounds each `P(jm)` by
`√(qm) √(2j/q + c)` up to a constant when `m = ⌊X/(2q)⌋`.
The count at the left endpoint is exactly zero. The staircase on these
endpoints gives an upper bound on the representation mean below `qm`.

For a cofinite basis this mean, with the diagonal and finite-exception
corrections, is at least two. Twenty blocks then give `E(X)/X ≥ 3/10`
at every sufficiently large cutoff.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise Topology

/-- Shifted square-root envelope on a mesh with `q` blocks. The empty
prefix contributes zero, including when the shift is positive. -/
noncomputable def excessMeshProfile (q : ℕ) (c : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else Real.sqrt (2 * (j : ℝ) / q + c)

/-- Normalized staircase area for the shifted mesh. -/
noncomputable def excessMeshCoeff (q : ℕ) (c : ℝ) : ℝ :=
  prefixMeshSum q (excessMeshProfile q c)

@[simp] theorem excessMeshProfile_zero (q : ℕ) (c : ℝ) : excessMeshProfile q c 0 = 0 := by
  simp [excessMeshProfile]

theorem excessMeshProfile_nonneg (q : ℕ) (c : ℝ) (j : ℕ) : 0 ≤ excessMeshProfile q c j := by
  unfold excessMeshProfile
  split <;> positivity

theorem excessMeshProfile_mono (q : ℕ) (c : ℝ) : Monotone (excessMeshProfile q c) := by
  intro i j hij
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [excessMeshProfile_zero]
    exact excessMeshProfile_nonneg q c j
  · simp only [excessMeshProfile, if_neg hi.ne', if_neg (hi.trans_le hij).ne']
    gcongr

/-- At zero shift the staircase is twice the normalized quarter-circle mesh. -/
theorem excessMeshCoeff_zero_shift (q : ℕ) : excessMeshCoeff q 0 = 2 / q * meshCoeff q := by
  have h (j : ℕ) : excessMeshProfile q 0 j = Real.sqrt (2 / q) * Real.sqrt j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [excessMeshProfile, if_neg hj.ne', add_zero, ← Real.sqrt_mul (by positivity)]
      congr 1
      ring
  unfold excessMeshCoeff prefixMeshSum meshCoeff
  simp_rw [h]
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Nat.cast_add_one]
  conv_rhs => rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / q)]
  ring

/-- Add the rounding allowance only at the nonempty endpoints. -/
private noncomputable def raisedProfile (f : ℕ → ℝ) (s D : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else s * f j + D

private theorem raised_mono {f : ℕ → ℝ} (hf : Monotone f) (hf₀ : f 0 = 0)
    {s D : ℝ} (hs : 0 ≤ s) (hD : 0 ≤ D) : Monotone (raisedProfile f s D) := by
  intro i j hij
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · by_cases hj : j = 0
    · subst j
      rfl
    · simpa [raisedProfile, hj] using
        add_nonneg (mul_nonneg hs (hf₀.ge.trans (hf (Nat.zero_le j)))) hD
  · simp only [raisedProfile, if_neg hi.ne', if_neg (hi.trans_le hij).ne']
    exact add_le_add (mul_le_mul_of_nonneg_left (hf hij) hs) le_rfl

/-- The constant allowance adds one strip on each axis and one corner square. -/
private theorem meshSum_raised {q : ℕ} (hq : 0 < q) (f : ℕ → ℝ) (hf₀ : f 0 = 0)
    (s D : ℝ) : prefixMeshSum q (raisedProfile f s D) =
      s ^ 2 * prefixMeshSum q f + 2 * s * D * f q + D ^ 2 := by
  have hterm (j : ℕ) (hj : j ∈ range q) :
      (raisedProfile f s D (j + 1) - raisedProfile f s D j) * raisedProfile f s D (q - j) =
        s ^ 2 * ((f (j + 1) - f j) * f (q - j)) +
        (s * D) * (f (j + 1) - f j) + (if j = 0 then D * (s * f q + D) else 0) := by
    have hjq : q - j ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (mem_range.mp hj))
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [raisedProfile, hq.ne', hf₀]
      ring
    · simp only [raisedProfile, if_neg (Nat.succ_ne_zero j), if_neg hjpos.ne', if_neg hjq,
        add_zero]
      ring
  unfold prefixMeshSum
  rw [sum_congr rfl hterm]
  simp only [sum_add_distrib, ← mul_sum, sum_range_sub, hf₀, sub_zero, sum_ite_eq', mem_range,
    if_pos hq]
  ring

private theorem prefix_le_raised_of_excess (A : Set ℕ) {q X : ℕ} (hq : 0 < q)
    {c : ℝ} (hc : 0 ≤ c) (hsmall : (representationExcessMass A X : ℝ) ≤ c * X)
    (j : ℕ) (hj : j ≤ q) :
    let m := X / (2 * q)
    (prefixCount A (j * m) : ℝ) ≤ raisedProfile (excessMeshProfile q c)
      (Real.sqrt (q * m : ℕ)) (1 + Real.sqrt (1 + c * q)) j := by
  dsimp only
  let m := X / (2 * q)
  let N := q * m
  change (prefixCount A (j * m) : ℝ) ≤ raisedProfile _ (Real.sqrt N) _ j
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp [raisedProfile]
  rw [raisedProfile, if_neg hjpos.ne']
  have hdiv : 2 * q * m ≤ X := Nat.mul_div_le X (2 * q)
  have hcut : 2 * (j * m) ≤ X := by
    calc
      _ ≤ 2 * (q * m) := by gcongr
      _ = 2 * q * m := by ring
      _ ≤ X := hdiv
  have hround : (X : ℝ) ≤ 2 * (N : ℝ) + 2 * (q : ℝ) := by
    have hx := Nat.lt_mul_div_succ X (by positivity : 0 < 2 * q)
    exact_mod_cast (show X ≤ 2 * N + 2 * q by
      dsimp only [N, m]
      nlinarith only [hx])
  let p : ℝ := prefixCount A (j * m)
  have henergy : 2 * p ^ 2 ≤ 4 * ((j * m : ℕ) : ℝ) + 3 * p + representationExcessMass A X := by
    have h := two_mul_prefixCount_sq_le_representationExcessMass A (j * m)
    have hmono := representationExcessMass_mono A hcut
    dsimp only [p]
    exact_mod_cast (show 2 * prefixCount A (j * m) ^ 2 ≤
      4 * (j * m) + 3 * prefixCount A (j * m) + representationExcessMass A X by omega)
  let u := Real.sqrt N * excessMeshProfile q c j
  let v := Real.sqrt (1 + c * q)
  have hu : 0 ≤ u := mul_nonneg (Real.sqrt_nonneg _) (excessMeshProfile_nonneg _ _ _)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hu₂ : u ^ 2 = 2 * ((j * m : ℕ) : ℝ) + c * N := by
    dsimp only [u, excessMeshProfile]
    rw [if_neg hjpos.ne', mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    dsimp only [N]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr hq.ne']
  have hv₂ : v ^ 2 = 1 + c * q := Real.sq_sqrt (by positivity)
  change p ≤ u + (1 + v)
  by_contra! hlarge
  have hsquare := mul_self_lt_mul_self (add_nonneg hu hv) (show u + v < p - 1 by linarith)
  have hp : 0 ≤ p := Nat.cast_nonneg _
  nlinarith only [henergy, hsmall, mul_le_mul_of_nonneg_left hround hc, hu₂, hv₂, hsquare,
    mul_nonneg hu hv, hp]

private theorem eventually_le_excess_of_mesh_lower (A : Set ℕ) {q : ℕ} (hq : 0 < q)
    {b c : ℝ} (hc : 0 ≤ c) (hcoeff : excessMeshCoeff q c < b) (K : ℝ)
    (hlower : ∀ᶠ n : ℕ in atTop, b * n ≤ ((∑ s ∈ range n, sumRep A s : ℕ) : ℝ) +
      prefixCount A n + K) :
    ∀ᶠ X : ℕ in atTop, c ≤ (representationExcessMass A X : ℝ) / X := by
  let f := excessMeshProfile q c
  let D := 1 + Real.sqrt (1 + c * q)
  let B := (2 * D + 1) * f q
  have hlim : Tendsto (fun n : ℕ => 1 / Real.sqrt n) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 1
  let C := D ^ 2 + D + K
  have herr : Tendsto (fun n : ℕ => (B * Real.sqrt n + C) / n) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, Real.sqrt_div_self', mul_zero, zero_add] using
      (hlim.const_mul B).add (tendsto_const_div_atTop_nhds_zero_nat C)
  have hN : Tendsto (fun X : ℕ => q * (X / (2 * q))) atTop atTop :=
    (tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hq) tendsto_id).comp
      (Nat.tendsto_div_const_atTop (by positivity : 2 * q ≠ 0))
  filter_upwards [hN.eventually hlower, hN.eventually (herr.eventually_lt_const (sub_pos.mpr hcoeff)),
    hN.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with X hlow herror hNpos hX
  by_contra! hsmall
  let m := X / (2 * q)
  let N := q * m
  let s := Real.sqrt N
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hz : f 0 = 0 := excessMeshProfile_zero q c
  have hcap (j : ℕ) (hj : j ≤ q) : (prefixCount A (j * m) : ℝ) ≤ raisedProfile f s D j :=
    prefix_le_raised_of_excess A hq hc ((div_lt_iff₀ (Nat.cast_pos.mpr hX)).mp hsmall).le j hj
  have hupper := sum_sumRep_le_prefixMeshSum A q m (raised_mono (excessMeshProfile_mono q c) hz hs hD)
    (by simp [raisedProfile]) hcap
  rw [meshSum_raised hq f hz, show s ^ 2 = N by exact Real.sq_sqrt (Nat.cast_nonneg N)] at hupper
  have hp := hcap q le_rfl
  rw [raisedProfile, if_neg hq.ne'] at hp
  change (B * s + (D ^ 2 + D + K)) / (N : ℝ) < b - excessMeshCoeff q c at herror
  have herror' := (div_lt_iff₀ (Nat.cast_pos.mpr hNpos)).mp herror
  change ((∑ i ∈ range N, sumRep A i : ℕ) : ℝ) ≤
    (N : ℝ) * excessMeshCoeff q c + 2 * s * D * f q + D ^ 2 at hupper
  change (prefixCount A N : ℝ) ≤ s * f q + D at hp
  change b * (N : ℝ) ≤ ((∑ i ∈ range N, sumRep A i : ℕ) : ℝ) + prefixCount A N + K at hlow
  dsimp only [B] at herror'
  linarith only [hlow, hupper, hp, herror']

/-- A lower first mean above the shifted staircase coefficient forces a lower
bound on the weighted excess at every sufficiently large cutoff. -/
theorem eventually_le_excessMass_div_of_mesh_mean (A : Set ℕ) {q : ℕ} (hq : 0 < q)
    {b c : ℝ} (hc : 0 ≤ c) (hcoeff : excessMeshCoeff q c < b)
    (hmean : ∀ d : ℝ, d < b → ∀ᶠ n : ℕ in atTop,
      d ≤ ((∑ s ∈ range n, sumRep A s : ℕ) : ℝ) / n) :
    ∀ᶠ X : ℕ in atTop, c ≤ (representationExcessMass A X : ℝ) / X := by
  obtain ⟨d, hkd, hdb⟩ := exists_between hcoeff
  apply eventually_le_excess_of_mesh_lower A hq hc hkd 0
  filter_upwards [hmean d hdb, eventually_gt_atTop 0] with n hn hnpos
  linarith only [(le_div_iff₀ (Nat.cast_pos.mpr hnpos)).mp hn, Nat.cast_nonneg (α := ℝ) (prefixCount A n)]

/-- A cofinite additive basis satisfies the excess bound for every shifted
staircase of area strictly below two. -/
theorem eventually_le_excessMass_div_of_mesh (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 ≤ c) (hcoeff : excessMeshCoeff q c < 2) :
    ∀ᶠ X : ℕ in atTop, c ≤ (representationExcessMass A X : ℝ) / X := by
  apply eventually_le_excess_of_mesh_lower A hq hc hcoeff (2 * ((A + A)ᶜ.ncard : ℝ))
  refine Eventually.of_forall fun n => ?_
  have h := ordered_pair_cover_with_excess A hA n
  exact_mod_cast (show 2 * n ≤ (∑ s ∈ range n, sumRep A s) +
    prefixCount A n + 2 * (A + A)ᶜ.ncard by omega)

/-- The integer ceiling of a thousand times the shifted twenty-block envelope. -/
private def upperNumerator (j : ℕ) : ℕ :=
  if j = 0 then 0 else (100000 * (j + 3) - 1).sqrt + 1

private theorem upperNumerator_mono : Monotone upperNumerator := by
  intro i j hij
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [upperNumerator]
  · simp only [upperNumerator, if_neg hi.ne', if_neg (hi.trans_le hij).ne']
    gcongr

/-- Rational upper endpoints certify the strict margin on twenty blocks. -/
theorem excessMeshCoeff_twenty_le : excessMeshCoeff 20 (3 / 10) ≤ 1994589 / 1000000 := by
  let u := fun j => (upperNumerator j : ℝ) / 1000
  have hu : Monotone u := by
    intro i j h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (upperNumerator_mono h)) (by norm_num)
  have hu₀ : u 0 = 0 := by simp [u, upperNumerator]
  have squares : ∀ i : Fin 21, i.val = 0 ∨ 100000 * (i.val + 3) ≤ upperNumerator i ^ 2 := by
    decide +kernel
  have hcap (j : ℕ) (hj : j ≤ 20) : excessMeshProfile 20 (3 / 10) j ≤ u j := by
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp [excessMeshProfile_zero, hu₀]
    rw [excessMeshProfile, if_neg hpos.ne']
    apply Real.sqrt_le_iff.mpr
    refine ⟨by dsimp [u]; positivity, ?_⟩
    have h : (100000 : ℝ) * (j + 3) ≤ (upperNumerator j : ℝ) ^ 2 := by
      exact_mod_cast (squares ⟨j, by omega⟩).resolve_left hpos.ne'
    dsimp only [u]
    linarith only [h]
  have hsum : ∑ j ∈ range 20,
      (upperNumerator (j + 1) - upperNumerator j) * upperNumerator (20 - j) = 1994589 := by
    decide +kernel
  calc
    _ ≤ prefixMeshSum 20 u :=
      prefixMeshSum_mono (excessMeshProfile_mono _ _) hu ((excessMeshProfile_zero _ _).trans hu₀.symm) hu₀.ge hcap
    _ = _ := by
      unfold prefixMeshSum
      dsimp only [u]
      have hc := congrArg (fun n : ℕ => (n : ℝ)) hsum
      push_cast [Nat.cast_sub (upperNumerator_mono (Nat.le_succ _))] at hc
      conv_rhs => rw [← hc, div_eq_mul_inv, Finset.sum_mul]
      apply sum_congr rfl
      intro j _
      ring

/-- For every cofinite additive basis, normalized weighted representation
excess is at least three tenths at every sufficiently large cutoff. -/
theorem eventually_three_tenths_le_excessMass_div (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∀ᶠ X : ℕ in atTop, 3 / 10 ≤ (representationExcessMass A X : ℝ) / X :=
  eventually_le_excessMass_div_of_mesh A hA (by decide : 0 < 20) (by norm_num)
    (excessMeshCoeff_twenty_le.trans_lt (by norm_num))

end ErdosSwarm.Erdos28
