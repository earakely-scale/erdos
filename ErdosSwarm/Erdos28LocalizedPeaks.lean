import ErdosSwarm.Erdos28SquareTail

/-!
# Locating large representation counts in Erdős problem 28

If a target has `r` ordered representations, crossing the coordinates of
two of them in increasing order gives `r.choose 2` distinct ordered pairs
whose sums lie strictly below the target.

Write `M(X)` for the first representation total below `X`. When
`M(X) ≤ 2X + K√X`, the excess above two is at most
`(K + √2 + o(1))√X`. At a shorter cutoff near `bX`, the weighted excess
is at least `(b/3 - o(1))X`. A large representation count must occur there.
The crossing inequality bounds how early that target can occur.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Classical Pointwise Topology

local notation "M(" A "," X ")" => (∑ t ∈ range X, sumRep A t : ℕ)
local notation "E(" A "," X ")" => (∑ t ∈ range X, (sumRep A t - 2) : ℕ)

/-- Crossing two distinct representations of `s` gives an ordered
representation of a strictly smaller target. -/
theorem choose_sumRep_two_le_sum_lt (A : Set ℕ) (s : ℕ) :
    (sumRep A s).choose 2 ≤ M(A,s) := by
  let R (n : ℕ) := (antidiagonal n).filter (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ A)
  let T := (range (s + 1)).filter (fun x => x ∈ A ∧ s - x ∈ A)
  have memT {x : ℕ} : x ∈ T ↔ x ≤ s ∧ x ∈ A ∧ s - x ∈ A := by simp [T]
  have memR {n x y : ℕ} : (x, y) ∈ R n ↔ x + y = n ∧ x ∈ A ∧ y ∈ A := by simp [R]
  have hrep (n : ℕ) : sumRep A n = (R n).card := sumRep_def ..
  have hcard : (R s).card = T.card := by
    apply card_bij' (fun p _ => p.1) (fun x _ => (x, s - x))
    · rintro ⟨x, y⟩ hp
      obtain ⟨hs, hx, hy⟩ := memR.mp hp
      exact memT.mpr ⟨by omega, hx, by rwa [show s - x = y by omega]⟩
    · intro x hx
      obtain ⟨hxs, hxA, hyA⟩ := memT.mp hx
      exact memR.mpr ⟨by omega, hxA, hyA⟩
    · rintro ⟨x, y⟩ hp
      have hs := (memR.mp hp).1
      exact Prod.ext rfl (by dsimp; omega)
    · intros
      rfl
  let P := (T ×ˢ T).filter (fun p : ℕ × ℕ => p.1 < p.2)
  have memP {x y : ℕ} : (x, y) ∈ P ↔ x ∈ T ∧ y ∈ T ∧ x < y := by simp [P, and_assoc]
  calc
    (sumRep A s).choose 2 = P.card := by
      rw [hrep, hcard, ← card_product_filter_lt]
    _ ≤ ((range s).sigma R).card := by
      apply card_le_card_of_injOn (fun p : ℕ × ℕ =>
        (⟨p.1 + (s - p.2), (p.1, s - p.2)⟩ : Σ _ : ℕ, ℕ × ℕ))
      · rintro ⟨x, y⟩ hp
        obtain ⟨hx, hy, hxy⟩ := memP.mp hp
        obtain ⟨hys, _, hyA⟩ := memT.mp hy
        exact mem_sigma.mpr ⟨mem_range.mpr (by dsimp; omega),
          memR.mpr ⟨rfl, (memT.mp hx).2.1, hyA⟩⟩
      · rintro ⟨x, y⟩ hp ⟨z, w⟩ hq heq
        have hys := (memT.mp (memP.mp hp).2.1).1
        have hws := (memT.mp (memP.mp hq).2.1).1
        have h := congrArg (fun u : Σ _ : ℕ, ℕ × ℕ => u.2) heq
        change (x, s - y) = (z, s - w) at h
        obtain ⟨hx, hy⟩ := Prod.mk.inj h
        exact Prod.ext hx (by dsimp; omega)
    _ = M(A,s) := by simp only [card_sigma, hrep]

private theorem sq_sumRep_le_of_lt {A : Set ℕ} {s X : ℕ} (hs : s < X) :
    sumRep A s ^ 2 ≤ 4 * s + 3 * E(A,X) + 2 := by
  have hmono : E(A,s) ≤ E(A,X) := sum_le_sum_of_subset_of_nonneg
    (range_mono hs.le) (fun _ _ _ => Nat.zero_le _)
  have hsum : M(A,s) ≤ 2 * s + E(A,s) := calc
    M(A,s) ≤ ∑ t ∈ range s, (2 + (sumRep A t - 2)) := sum_le_sum fun _ _ => by omega
    _ = _ := by simp [sum_add_distrib, Nat.mul_comm]
  have hpoint : sumRep A s - 2 ≤ E(A,X) := single_le_sum
    (f := fun t => sumRep A t - 2) (fun _ _ => Nat.zero_le _) (mem_range.mpr hs)
  have hchoose := choose_sumRep_two_le_sum_lt A s
  rw [← twice_choose_two_add]
  omega

-- Singleton targets inject into the odd-count targets. Their number squared
-- is bounded by the first moment at the same cutoff.
private theorem excess_le_of_first_le (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {K : ℝ} (hK : 0 ≤ K) {X : ℕ} (hM : (M(A,X) : ℝ) ≤ 2 * X + K * Real.sqrt X) :
    (E(A,X) : ℝ) ≤ (K + Real.sqrt 2) * Real.sqrt X + (2 * ((A + A)ᶜ.ncard : ℝ) + K) := by
  let Z := ((range X).filter (fun t => sumRep A t = 0)).card
  let U := ((range X).filter (fun t => sumRep A t = 1)).card
  have hZ : (Z : ℝ) ≤ ((A + A)ᶜ.ncard : ℝ) := by
    apply Nat.cast_le.mpr
    rw [Set.ncard_eq_toFinset_card _ hA]
    exact card_le_card fun t ht => hA.mem_toFinset.mpr
      ((sumRep_eq_zero_iff_not_mem_add A t).mp (mem_filter.mp ht).2)
  have hUodd : U ≤ ((range X).filter (fun t => Odd (sumRep A t))).card :=
    card_le_card (monotone_filter_right _ fun t _ ht => ht ▸ odd_one)
  have hU2 : (U : ℝ) ^ 2 ≤ M(A,X) := by
    exact_mod_cast (Nat.pow_le_pow_left hUodd 2).trans (sq_card_odd_sumRep_le_sum A X)
  have hU : (U : ℝ) ≤ Real.sqrt 2 * Real.sqrt X + K := by
    apply (sq_le_sq₀ (Nat.cast_nonneg U) (by positivity)).mp
    refine (hU2.trans hM).trans ?_
    rw [add_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (Nat.cast_nonneg X)]
    have h₂ : 1 ≤ Real.sqrt 2 := by norm_num
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h₂) (Real.sqrt_nonneg X)) hK,
      mul_nonneg (Real.sqrt_nonneg X) hK, sq_nonneg K]
  have hbalance : 2 * (X : ℝ) + E(A,X) = M(A,X) + 2 * (Z : ℝ) + U := by
    exact_mod_cast sumRep_excess_balance A X
  linarith only [hbalance, hZ, hU, hM]

private theorem eventually_linear_sqrt_lt {u v : ℝ} (huv : u < v) (C D : ℝ) :
    ∀ᶠ X : ℕ in atTop, u * X + C * Real.sqrt X + D < v * X := by
  have hroot : Tendsto (fun X : ℕ => Real.sqrt X) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun X : ℕ => u + C / Real.sqrt X + D / X) atTop (𝓝 u) := by
    simpa only [add_zero] using ((hroot.const_div_atTop C).const_add u).add
      (tendsto_const_div_atTop_nhds_zero_nat D)
  filter_upwards [hlim.eventually_lt_const huv, eventually_gt_atTop 0] with X hx hX
  have hpos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  apply (div_lt_iff₀ hpos).mp
  simpa only [add_div, mul_div_assoc, div_self hpos.ne', mul_one, Real.sqrt_div_self',
    mul_one_div] using hx

/-- At every sufficiently large cutoff with first moment at most `2X + K√X`,
there is a target between `aX` and `bX` with more than `d√X` representations. -/
theorem eventually_exists_large_sumRep_in_interval (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {K a b d : ℝ} (hK : 0 ≤ K) (_ha : 0 ≤ a) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hd : 0 < d) (hleft : 4 * a < d ^ 2) (hright : 3 * d * (K + Real.sqrt 2) < b) :
    ∀ᶠ X : ℕ in atTop, (M(A,X) : ℝ) ≤ 2 * X + K * Real.sqrt X →
      ∃ s : ℕ, a * X < s ∧ (s : ℝ) < b * X ∧ d * Real.sqrt X < sumRep A s := by
  let C := K + Real.sqrt 2
  let D := 2 * ((A + A)ᶜ.ncard : ℝ) + K
  let Y (X : ℕ) := ⌊b * X⌋₊
  have hY : Tendsto Y atTop atTop := tendsto_nat_floor_mul_atTop b hb
  filter_upwards [hY.eventually (eventually_one_third_le_excessMass_div A hA),
    hY.eventually (eventually_gt_atTop 0), eventually_linear_sqrt_lt hright (3 * d * D) 1,
    eventually_linear_sqrt_lt hleft (3 * C) (3 * D + 2)] with X hmass hpos hlate hearly
  intro hM
  have hYX : (Y X : ℝ) ≤ b * X := Nat.floor_le (mul_nonneg hb.le (Nat.cast_nonneg X))
  have hYX' : Y X ≤ X := Nat.cast_le.mp (hYX.trans (mul_le_of_le_one_left (Nat.cast_nonneg X) hb₁))
  have hfloor : b * X < (Y X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hweight : (Y X : ℝ) ≤ 3 * (representationExcessMass A (Y X) : ℝ) := by
    linarith only [(le_div_iff₀ (Nat.cast_pos.mpr hpos : (0 : ℝ) < Y X)).mp hmass]
  have hE : (E(A,X) : ℝ) ≤ C * Real.sqrt X + D := excess_le_of_first_le A hA hK hM
  have hpeak : ∃ s ∈ range (Y X), d * Real.sqrt X < (sumRep A s : ℝ) := by
    by_contra! hcap
    have hmono : E(A,Y X) ≤ E(A,X) := sum_le_sum_of_subset_of_nonneg
      (range_mono hYX') (fun _ _ _ => Nat.zero_le _)
    have hupper : (representationExcessMass A (Y X) : ℝ) ≤
        d * C * X + d * D * Real.sqrt X := calc
      _ = ∑ s ∈ range (Y X), (sumRep A s : ℝ) * ((sumRep A s - 2 : ℕ) : ℝ) := by
        simp only [representationExcessMass, Nat.cast_sum, Nat.cast_mul]
      _ ≤ ∑ s ∈ range (Y X), d * Real.sqrt X * ((sumRep A s - 2 : ℕ) : ℝ) :=
        sum_le_sum fun s hs => mul_le_mul_of_nonneg_right (hcap s hs) (Nat.cast_nonneg _)
      _ = d * Real.sqrt X * (E(A,Y X) : ℝ) := by rw [← mul_sum, Nat.cast_sum]
      _ ≤ d * Real.sqrt X * (C * Real.sqrt X + D) := mul_le_mul_of_nonneg_left
        ((Nat.cast_le.mpr hmono).trans hE) (by positivity)
      _ = d * C * Real.sqrt X ^ 2 + d * D * Real.sqrt X := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg X)]
    change 3 * d * C * X + 3 * d * D * Real.sqrt X + 1 < b * X at hlate
    linarith only [hupper, hweight, hfloor, hlate]
  obtain ⟨s, hs, hr⟩ := hpeak
  have hsY := mem_range.mp hs
  refine ⟨s, ?_, (Nat.cast_lt.mpr hsY).trans_le hYX, hr⟩
  have hsq : d ^ 2 * X < (sumRep A s : ℝ) ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg X)] using
      (sq_lt_sq₀ (show 0 ≤ d * Real.sqrt X by positivity) (Nat.cast_nonneg _)).mpr hr
  have hbound : (sumRep A s : ℝ) ^ 2 ≤ 4 * (s : ℝ) + 3 * (E(A,X) : ℝ) + 2 := by
    exact_mod_cast sq_sumRep_le_of_lt (A := A) (hsY.trans_le hYX')
  by_contra! hsmall
  linarith only [hbound, hsq, hsmall, hE, hearly]

end ErdosSwarm.Erdos28
