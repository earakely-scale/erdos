import ErdosSwarm.Erdos28MultiscaleMass
import ErdosSwarm.Erdos28SidonPrefixes
import ErdosSwarm.Erdos955

/-!
# Fourfold sums when the sumset has positive lower density

Write `P(N)` for the number of elements of `A` below `N`, and `Q(X)` for
the sum of the squared ordered representation counts at sums below `X` with
at least four representations. A lower density above `d` gives
`d N ≤ P(N)²` at every sufficiently large cutoff. Summing this over four-adic
scales and comparing with the finite collision estimates forces `Q(X)` to grow
at least linearly. A uniform cap on representation counts then gives positive
lower density for the fourfold sums themselves.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise

/-- Each mixed sum below the cutoff has a witness in the product of the two prefixes. -/
theorem prefixCount_add_le_mul (A B : Set ℕ) (N : ℕ) :
    prefixCount (A + B) N ≤ prefixCount A N * prefixCount B N := by
  let S := (A ∩ Set.Iio N) ×ˢ (B ∩ Set.Iio N)
  have hfin (C : Set ℕ) : (C ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
  have hS : S.Finite := (hfin A).prod (hfin B)
  have hcover : (A + B) ∩ Set.Iio N ⊆ (fun p : ℕ × ℕ => p.1 + p.2) '' S := by
    rintro _ ⟨⟨a, ha, b, hb, rfl⟩, h⟩
    exact ⟨(a, b), ⟨⟨ha, (Nat.le_add_right a b).trans_lt h⟩,
      ⟨hb, (Nat.le_add_left b a).trans_lt h⟩⟩, rfl⟩
  unfold prefixCount
  rw [← Set.ncard_prod]
  exact (Set.ncard_le_ncard hcover (hS.image _)).trans (Set.ncard_image_le hS)

/-- A strict lower bound on lower density bounds every sufficiently long prefix. -/
theorem eventually_mul_le_prefixCount_of_lt_lowerDensity (B : Set ℕ) {d : ℝ}
    (hd : d < B.lowerDensity) :
    ∀ᶠ N : ℕ in atTop, d * N ≤ (prefixCount B N : ℝ) := by
  have hden := eventually_lt_of_lt_liminf (u := B.partialDensity Set.univ) hd
    (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)
  filter_upwards [hden, eventually_gt_atTop 0] with N hdN hN
  have hratio : d < (prefixCount B N : ℝ) / N := by
    simpa [Set.partialDensity, prefixCount] using hdN
  exact ((lt_div_iff₀ (Nat.cast_pos.mpr hN)).mp hratio).le

private theorem eventually_le_four_adic_sum {f : ℕ → ℝ} {d : ℝ}
    (h : ∀ᶠ N : ℕ in atTop, d * N ≤ f N) (m : ℕ) :
    ∀ᶠ L : ℕ in atTop, ((m : ℝ) + 1) * d * L ≤
      ∑ j ∈ range (m + 1), f (4 ^ j * L) / 4 ^ j := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N] with L hL
  calc
    _ = ∑ _j ∈ range (m + 1), d * L := by simp [mul_assoc]
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      have hLn : L ≤ 4 ^ j * L := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
      apply (le_div_iff₀ (by positivity)).mpr
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, mul_comm,
        mul_left_comm] using hN _ (hL.trans hLn)

/-- A strict lower bound for the lower density of a set contributes at least
`d * L` at each of the four-adic scales once the initial cutoff is large enough. -/
theorem eventually_le_sum_four_adic_prefixCount (B : Set ℕ) {d : ℝ}
    (hd : d < B.lowerDensity) (m : ℕ) :
    ∀ᶠ L : ℕ in atTop, ((m : ℝ) + 1) * d * L ≤
      ∑ j ∈ range (m + 1), (prefixCount B (4 ^ j * L) : ℝ) / 4 ^ j :=
  eventually_le_four_adic_sum (eventually_mul_le_prefixCount_of_lt_lowerDensity B hd) m

/-- At the cutoffs `2·4^m·L`, low square mass would force the last prefix
count to grow both linearly and at most as the square root of `L`. -/
private theorem eventually_grid_le_fourfoldSquareMass (A : Set ℕ) {d : ℝ}
    (hd : ∀ᶠ N : ℕ in atTop, d * N ≤ (prefixCount A N : ℝ) ^ 2)
    (m : ℕ) (hm : 10 < ((m : ℝ) + 1) * d) :
    ∀ᶠ L : ℕ in atTop, L ≤ fourfoldSquareMass A (2 * (4 ^ m * L)) := by
  let ε := ((m : ℝ) + 1) * d - 10
  let C := 4 * (4 : ℝ) ^ m + 10
  have hε : 0 < ε := sub_pos.mpr hm
  obtain ⟨B, hB⟩ := exists_nat_gt (144 * C / ε ^ 2)
  filter_upwards [eventually_le_four_adic_sum hd m, eventually_ge_atTop B,
    eventually_ge_atTop 1] with L hdense hLB hL
  by_contra! hsmall
  let N := 4 ^ m * L
  let P : ℝ := prefixCount A N
  have hsmall' : (fourfoldSquareMass A (2 * N) : ℝ) < L := by exact_mod_cast hsmall
  have hlinear : ε * L ≤ 12 * P := by
    have hscale : ((m : ℝ) + 1) * d * L ≤
        12 * P + 8 * ((L - 1 : ℕ) : ℝ) + 2 * (fourfoldSquareMass A (2 * N) : ℝ) :=
      hdense.trans (sum_sq_prefixCount_four_adic_le_fourfoldSquareMass A L m)
    have hpred : ((L - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
    dsimp only [ε]
    linarith only [hscale, hsmall', hpred]
  have hcollision : 2 * P ^ 2 ≤ 4 * (N : ℝ) + 6 * P + (fourfoldSquareMass A (2 * N) : ℝ) := by
    have h := two_mul_prefixCount_sq_le_fourfold_square_mass A N
    dsimp only [P]
    exact_mod_cast (show 2 * (prefixCount A N) ^ 2 ≤
      4 * N + 6 * prefixCount A N + fourfoldSquareMass A (2 * N) by omega)
  have hLone : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hquad : P ^ 2 ≤ C * L := by
    have hN : (N : ℝ) = 4 ^ m * (L : ℝ) := by simp [N]
    dsimp only [C]
    nlinarith only [hcollision, hN, hsmall', sq_nonneg (P - 3), hLone]
  have hlarge : 144 * C < (L : ℝ) * ε ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hε)).mp (hB.trans_le (Nat.cast_le.mpr hLB))
  have hLpos : (0 : ℝ) < L := zero_lt_one.trans_le hLone
  nlinarith only [pow_le_pow_left₀ (mul_nonneg hε.le hLpos.le) hlinear 2, hquad,
    mul_lt_mul_of_pos_right hlarge hLpos]

/-- A linear lower bound for the squared prefix counts forces at least
`X/(4·4^m)` fourfold square mass once `(m+1)d > 10`. -/
theorem eventually_le_fourfoldSquareMass_of_prefixCount_sq (A : Set ℕ) {d : ℝ}
    (hd : ∀ᶠ N : ℕ in atTop, d * N ≤ (prefixCount A N : ℝ) ^ 2)
    (m : ℕ) (hm : 10 < ((m : ℝ) + 1) * d) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) / (4 * 4 ^ m) ≤ (fourfoldSquareMass A X : ℝ) := by
  let D := 2 * 4 ^ m
  have hD : 0 < D := by dsimp [D]; positivity
  have hdiv := Nat.tendsto_div_const_atTop hD.ne'
  filter_upwards [hdiv.eventually (eventually_grid_le_fourfoldSquareMass A hd m hm),
    hdiv.eventually (eventually_ge_atTop 1)] with X hmass hpos
  let L := X / D
  have hcut : 2 * (4 ^ m * L) ≤ X := by simpa only [D, mul_assoc] using Nat.mul_div_le X D
  have hround : X ≤ 4 * 4 ^ m * L := calc
    X ≤ D * (L + 1) := (Nat.lt_mul_div_succ X hD).le
    _ ≤ D * (L + L) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hpos L)
    _ = 4 * 4 ^ m * L := by dsimp only [D]; ring
  apply (div_le_iff₀' (by positivity)).mpr
  exact_mod_cast hround.trans
    (Nat.mul_le_mul_left _ (hmass.trans (fourfoldSquareMass_mono A hcut)))

/-- At every sufficiently large cutoff the fourfold square mass is at least
`X/(4·4^m)` if the sumset has lower density above `d` and `(m+1)d > 10`. -/
theorem eventually_le_fourfoldSquareMass_of_lt_lowerDensity (A : Set ℕ) {d : ℝ}
    (hd : d < (A + A).lowerDensity) (m : ℕ) (hm : 10 < ((m : ℝ) + 1) * d) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) / (4 * 4 ^ m) ≤ (fourfoldSquareMass A X : ℝ) := by
  apply eventually_le_fourfoldSquareMass_of_prefixCount_sq A _ m hm
  filter_upwards [eventually_mul_le_prefixCount_of_lt_lowerDensity (A + A) hd] with n h
  apply h.trans
  rw [sq]
  exact_mod_cast prefixCount_add_le_mul A A n

/-- With representation counts bounded by `M`, fourfold sums occupy at least
`1/(4·4^m·M²)` of the naturals in lower density. -/
theorem one_div_le_lowerDensity_four_le_sumRep_of_lt_lowerDensity (A : Set ℕ) {d : ℝ}
    (hd : d < (A + A).lowerDensity) (m : ℕ) (hm : 10 < ((m : ℝ) + 1) * d)
    {M : ℕ} (hM : 1 ≤ M) (hcap : ∀ s, sumRep A s ≤ M) :
    1 / (4 * 4 ^ m * (M : ℝ) ^ 2) ≤ {s : ℕ | 4 ≤ sumRep A s}.lowerDensity := by
  classical
  let H := {s : ℕ | 4 ≤ sumRep A s}
  have hMpos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (H.partialDensity_le_one Set.univ)) ?_
  filter_upwards [eventually_le_fourfoldSquareMass_of_lt_lowerDensity A hd m hm,
    eventually_gt_atTop 0] with X hmass hX
  rw [Erdos955.partialDensity_eq_filter]
  apply (div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hX)).mpr
  have hcount : fourfoldSquareMass A X ≤ ((range X).filter (· ∈ H)).card * M ^ 2 :=
    sum_le_card_nsmul _ _ _ fun s _ => Nat.pow_le_pow_left (hcap s) 2
  have hreal : (fourfoldSquareMass A X : ℝ) ≤
      (((range X).filter (· ∈ H)).card : ℝ) * (M : ℝ) ^ 2 := by exact_mod_cast hcount
  have hbound := (div_le_iff₀ (by positivity)).mp hmass
  nlinarith only [hbound, mul_le_mul_of_nonneg_right hreal (by positivity : 0 ≤ 4 * (4 : ℝ) ^ m)]

/-- Any sumset of positive lower density with bounded ordered representation
counts has a positive lower density of sums admitting four representations. -/
theorem lowerDensity_four_le_sumRep_pos_of_pos_lowerDensity (A : Set ℕ)
    (hA : 0 < (A + A).lowerDensity) {M : ℕ} (hcap : ∀ s, sumRep A s ≤ M) :
    0 < {s : ℕ | 4 ≤ sumRep A s}.lowerDensity := by
  obtain ⟨d, hd, hdA⟩ := exists_between hA
  obtain ⟨m, hm⟩ := exists_nat_gt (10 / d)
  have hmd : 10 < ((m : ℝ) + 1) * d := by linarith only [(div_lt_iff₀ hd).mp hm, hd]
  exact lt_of_lt_of_le (by positivity)
    (one_div_le_lowerDensity_four_le_sumRep_of_lt_lowerDensity A hdA m hmd
      (le_max_left 1 M) fun s => (hcap s).trans (le_max_right 1 M))

end ErdosSwarm.Erdos28
