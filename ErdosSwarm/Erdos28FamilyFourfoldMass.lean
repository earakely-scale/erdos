import ErdosSwarm.Erdos28FourfoldDensity
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Fourfold representation mass within a finite family

Every sum below a cutoff comes from an unordered pair of elements in the
union's prefix. Cauchy–Schwarz bounds the square of that prefix count using
the individual classes, so the four-adic estimate for each class applies.
A sum with `k ≥ 4` ordered representations inside a class contributes `k²`
to that class's fourfold square mass. Positive lower density of the sumset
forces the total of these masses to grow at least linearly.
-/

namespace ErdosSwarm.Erdos28

open Filter Finset
open scoped Pointwise

private theorem prefixCount_iUnion_le {r : ℕ} (C : Fin r → Set ℕ) (N : ℕ) :
    prefixCount (⋃ i, C i) N ≤ ∑ i, prefixCount (C i) N := by
  simpa only [prefixCount, Set.iUnion_inter] using
    Set.ncard_iUnion_le_of_fintype (fun i => C i ∩ Set.Iio N)

-- Count unordered pairs once, including the diagonal. Each element of the
-- union can occur in several classes in the upper bound.
private theorem two_mul_sumset_prefix_le {r : ℕ} (C : Fin r → Set ℕ) (N : ℕ) :
    2 * (prefixCount ((⋃ i, C i) + (⋃ i, C i)) N : ℝ) ≤
      (r : ℝ) * ∑ i, (prefixCount (C i) N : ℝ) ^ 2 + ∑ i, (prefixCount (C i) N : ℝ) := by
  let P := prefixCount (⋃ i, C i) N
  have hpairs := prefixCount_add_self_le_choose (⋃ i, C i) N
  have hchoose : (prefixCount ((⋃ i, C i) + (⋃ i, C i)) N : ℝ) ≤
      ((P + 1).choose 2 : ℝ) := by exact_mod_cast hpairs
  rw [Nat.cast_choose_two, Nat.cast_add_one, add_sub_cancel_right] at hchoose
  have hP : (P : ℝ) ≤ ∑ i, (prefixCount (C i) N : ℝ) := by
    exact_mod_cast prefixCount_iUnion_le C N
  have hcs : (∑ i, (prefixCount (C i) N : ℝ)) ^ 2 ≤
      (r : ℝ) * ∑ i, (prefixCount (C i) N : ℝ) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => (prefixCount (C i) N : ℝ))
  nlinarith only [hchoose, (pow_le_pow_left₀ (Nat.cast_nonneg P) hP 2).trans hcs, hP]

/-- The four-adic sumset counts are bounded by the total prefix count at the
last scale, the number of available short differences, and the fourfold
square masses within the individual classes. The classes may overlap. -/
theorem two_mul_sum_four_adic_sumset_prefix_le_family_mass {r : ℕ}
    (C : Fin r → Set ℕ) (L m : ℕ) :
    2 * (∑ j ∈ range (m + 1),
      (prefixCount ((⋃ i, C i) + (⋃ i, C i)) (4 ^ j * L) : ℝ) / 4 ^ j) ≤
      (12 * (r : ℝ) + m + 1) * (∑ i, (prefixCount (C i) (4 ^ m * L) : ℝ)) +
        8 * (r : ℝ) ^ 2 * ((L - 1 : ℕ) : ℝ) +
        2 * r * ∑ i, (fourfoldSquareMass (C i) (2 * (4 ^ m * L)) : ℝ) := by
  let P (i : Fin r) (j : ℕ) : ℝ := prefixCount (C i) (4 ^ j * L)
  let Q (i : Fin r) : ℝ := fourfoldSquareMass (C i) (2 * (4 ^ m * L))
  let S j : ℝ := prefixCount ((⋃ i, C i) + (⋃ i, C i)) (4 ^ j * L)
  have hscale j (hj : j ∈ range (m + 1)) :
      2 * (S j / 4 ^ j) ≤ (r : ℝ) * (∑ i, P i j ^ 2 / 4 ^ j) + ∑ i, P i m := by
    have hcut := Nat.mul_le_mul_right L
      (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_of_lt_succ (mem_range.mp hj)))
    have hcounts : ∑ i, P i j ≤ ∑ i, P i m := by
      apply sum_le_sum
      intro i _
      dsimp only [P, prefixCount]
      exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right (C i) (Set.Iio_subset_Iio hcut))
        ((Set.finite_Iio _).subset Set.inter_subset_right)
    have hlinear : (∑ i, P i j) / 4 ^ j ≤ ∑ i, P i m :=
      (div_le_self (sum_nonneg fun i _ => Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))).trans hcounts
    calc
      _ = 2 * S j / 4 ^ j := by ring
      _ ≤ ((r : ℝ) * ∑ i, P i j ^ 2 + ∑ i, P i j) / 4 ^ j :=
        div_le_div_of_nonneg_right (two_mul_sumset_prefix_le C _) (by positivity)
      _ ≤ _ := by rw [add_div, mul_div_assoc, sum_div]; exact add_le_add_right hlinear _
  have hsingle : ∑ i, ∑ j ∈ range (m + 1), P i j ^ 2 / 4 ^ j ≤
      12 * (∑ i, P i m) + 8 * r * ((L - 1 : ℕ) : ℝ) + 2 * ∑ i, Q i := by
    have h := sum_le_sum (s := (univ : Finset (Fin r))) fun i _ =>
      sum_sq_prefixCount_four_adic_le_fourfoldSquareMass (C i) L m
    change (∑ i, ∑ j ∈ range (m + 1), P i j ^ 2 / 4 ^ j) ≤
      ∑ i, (12 * P i m + 8 * ((L - 1 : ℕ) : ℝ) + 2 * Q i) at h
    simpa only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc, mul_left_comm] using h
  have h := sum_le_sum hscale
  rw [← mul_sum] at h
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one] at h
  rw [sum_comm] at hsingle
  change 2 * (∑ j ∈ range (m + 1), S j / 4 ^ j) ≤
    (12 * (r : ℝ) + m + 1) * (∑ i, P i m) + 8 * (r : ℝ) ^ 2 * ((L - 1 : ℕ) : ℝ) +
      2 * r * ∑ i, Q i
  linarith only [h, mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg r)]

/-- The total count in a family of prefixes has a quadratic bound from the
fourfold masses at twice the cutoff. -/
theorem sq_sum_prefixCount_le_family_fourfoldSquareMass {r : ℕ} (C : Fin r → Set ℕ) (X : ℕ) :
    (∑ i, (prefixCount (C i) X : ℝ)) ^ 2 ≤
      (r : ℝ) * (4 * r * X + 9 * r + ∑ i, (fourfoldSquareMass (C i) (2 * X) : ℝ)) := by
  have hsingle (i : Fin r) : (prefixCount (C i) X : ℝ) ^ 2 ≤
      4 * X + 9 + (fourfoldSquareMass (C i) (2 * X) : ℝ) := by
    have h := two_mul_prefixCount_sq_le_fourfold_square_mass (C i) X
    have hr : 2 * (prefixCount (C i) X : ℝ) ^ 2 ≤
        4 * X + 6 * (prefixCount (C i) X : ℝ) + fourfoldSquareMass (C i) (2 * X) := by
      exact_mod_cast (show 2 * (prefixCount (C i) X) ^ 2 ≤
        4 * X + 6 * prefixCount (C i) X + fourfoldSquareMass (C i) (2 * X) by omega)
    nlinarith only [hr, sq_nonneg ((prefixCount (C i) X : ℝ) - 3)]
  calc
    _ ≤ (r : ℝ) * ∑ i, (prefixCount (C i) X : ℝ) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => (prefixCount (C i) X : ℝ))
    _ ≤ (r : ℝ) * ∑ i : Fin r, (4 * X + 9 + (fourfoldSquareMass (C i) (2 * X) : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hsingle i) (Nat.cast_nonneg r)
    _ = _ := by simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

-- A linear error in a prefix count with p² ≤ K L is negligible compared to L.
private theorem eventually_linear_error_lt {ε : ℝ} (hε : 0 < ε) (a b K : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ p : ℝ, p ^ 2 ≤ K * L → a * p + b < ε * L := by
  obtain ⟨B, hB⟩ := exists_nat_gt ((2 * a ^ 2 * K + 2 * b ^ 2) / ε ^ 2)
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop 1] with L hLB hL
  have hLone : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := zero_lt_one.trans_le hLone
  have hlarge := (div_lt_iff₀ (sq_pos_of_pos hε)).mp (hB.trans_le (Nat.cast_le.mpr hLB))
  intro p hp
  by_contra! h
  have hsq : (a * p + b) ^ 2 ≤ (2 * a ^ 2 * K + 2 * b ^ 2) * L := calc
    _ ≤ 2 * a ^ 2 * p ^ 2 + 2 * b ^ 2 := by nlinarith only [sq_nonneg (a * p - b)]
    _ ≤ 2 * a ^ 2 * (K * L) + 2 * b ^ 2 * L := add_le_add
      (mul_le_mul_of_nonneg_left hp (by positivity)) (le_mul_of_one_le_right (by positivity) hLone)
    _ = _ := by ring
  nlinarith only [pow_le_pow_left₀ (mul_nonneg hε.le hLpos.le) h 2, hsq,
    mul_lt_mul_of_pos_right hlarge hLpos]

/-- Below every sufficiently large cutoff the total monochromatic fourfold
square mass is at least `c` times the cutoff. The hypothesis on the lower
density of the union's sumset and the number of classes gives the coefficient. -/
theorem eventually_le_family_fourfoldSquareMass_div {r : ℕ} (C : Fin r → Set ℕ) {d c : ℝ}
    (hd : d < ((⋃ i, C i) + (⋃ i, C i)).lowerDensity) (m : ℕ) (hc : 0 ≤ c)
    (hgap : 2 * (r : ℝ) * 4 ^ m * c + 4 * (r : ℝ) ^ 2 < ((m : ℝ) + 1) * d) :
    ∀ᶠ Y : ℕ in atTop, c ≤ (∑ i, (fourfoldSquareMass (C i) Y : ℝ)) / Y := by
  let D := 2 * 4 ^ m
  let a : ℝ := 12 * r + m + 1
  let b : ℝ := (D : ℝ) * c
  let ε : ℝ := 2 * (((m : ℝ) + 1) * d - (4 * (r : ℝ) ^ 2 + r * b))
  let K : ℝ := r * (4 * r * (4 : ℝ) ^ m + 9 * r + 2 * b)
  let Q (n : ℕ) : ℝ := ∑ i, (fourfoldSquareMass (C i) n : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) hc
  have hε : 0 < ε := by dsimp [ε, b, D]; push_cast; linarith only [hgap]
  have hdiv := Nat.tendsto_div_const_atTop hD.ne'
  filter_upwards [hdiv.eventually (eventually_le_sum_four_adic_prefixCount _ hd m),
    hdiv.eventually (eventually_linear_error_lt hε a (2 * r * b) K),
    hdiv.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with Y hdense herr hL hY
  let L := Y / D
  let X := 4 ^ m * L
  let P : ℝ := ∑ i, (prefixCount (C i) X : ℝ)
  have hcut : 2 * X ≤ Y := by simpa only [X, L, D, mul_assoc] using Nat.mul_div_le Y D
  have hround : (Y : ℝ) ≤ (D : ℝ) * ((L : ℝ) + 1) := by exact_mod_cast (Nat.lt_mul_div_succ Y hD).le
  have hLone : (1 : ℝ) ≤ L := by exact_mod_cast hL
  by_contra! hsmall
  -- Pass from Y to the largest whole grid below it. Rounding costs at most one block.
  have hmass : Q (2 * X) ≤ b * ((L : ℝ) + 1) := calc
    _ ≤ Q Y := sum_le_sum fun i _ => by exact_mod_cast fourfoldSquareMass_mono (C i) hcut
    _ ≤ c * Y := ((div_lt_iff₀ (Nat.cast_pos.mpr hY)).mp hsmall).le
    _ ≤ c * ((D : ℝ) * ((L : ℝ) + 1)) := mul_le_mul_of_nonneg_left hround hc
    _ = _ := by dsimp only [b]; ring
  have hscale := (mul_le_mul_of_nonneg_left hdense (by norm_num : (0 : ℝ) ≤ 2)).trans
    (two_mul_sum_four_adic_sumset_prefix_le_family_mass C L m)
  change 2 * (((m : ℝ) + 1) * d * L) ≤
    a * P + 8 * (r : ℝ) ^ 2 * ((L - 1 : ℕ) : ℝ) + 2 * r * Q (2 * X) at hscale
  have hpred : ((L - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
  -- The density bound forces the total prefix count P to grow linearly in L.
  have hlinear : ε * L ≤ a * P + 2 * r * b := by
    dsimp only [ε]
    linarith only [hscale, mul_le_mul_of_nonneg_left hpred (by positivity : 0 ≤ 8 * (r : ℝ) ^ 2),
      mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 2 * (r : ℝ))]
  have hmass' : Q (2 * X) ≤ 2 * b * L := by
    linarith only [hmass, le_mul_of_one_le_right hb hLone]
  -- The same small mass bounds the square of P by a constant times L.
  have hquad : P ^ 2 ≤ K * L := calc
    _ ≤ (r : ℝ) * (4 * r * X + 9 * r + Q (2 * X)) :=
      sq_sum_prefixCount_le_family_fourfoldSquareMass C X
    _ ≤ (r : ℝ) * (4 * r * X + 9 * r * L + 2 * b * L) := by
      have hconst : 9 * (r : ℝ) ≤ 9 * r * L := le_mul_of_one_le_right (by positivity) hLone
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hconst _) hmass') (Nat.cast_nonneg r)
    _ = _ := by simp only [K, X, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  exact (herr P hquad).not_ge hlinear

end ErdosSwarm.Erdos28
