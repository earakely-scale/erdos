import ErdosSwarm.Erdos530DigitRank

/-!
# Fixed-order collision moments of dense eight-digit samples

For a sample of size `n` and a plane of size `q = p²`, the normalized
mean number of colliding unordered `j`-subsets approaches `(n/q)^j / j!`
uniformly while `n/q` stays bounded. This is the fixed-order estimate
of §2 of `experiments/erdos530/lower-middle-energy2/box-occupancy/POISSON.md`.
-/

namespace ErdosSwarm.Erdos530DigitMoments

open Finset Filter Erdos530DigitTuple Erdos530DigitRank Erdos530ProjectionMoments
  Erdos530RankMoments

/-- Among the tuples of length `k + 1` from `n` points, repeated pairs
account for at most `(k + 1).choose 2 * n ^ k` tuples. -/
theorem pow_succ_le_descFactorial_add (n k : ℕ) :
    n ^ (k + 1) ≤ n.descFactorial (k + 1) + (k + 1).choose 2 * n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := Nat.mul_le_mul_right (n.descFactorial (k + 1))
      (show n ≤ n - (k + 1) + (k + 1) by omega)
    have h₂ := Nat.mul_le_mul_left (k + 1) (n.descFactorial_le_pow (k + 1))
    have h₃ := Nat.mul_le_mul_left n ih
    rw [Nat.descFactorial_succ n (k + 1), Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
    simp only [pow_succ] at h₂ h₃ ⊢
    nlinarith only [h₁, h₂, h₃]

/-- Error from giving each unordered subset the full-rank weight.
The inequality also applies when `j > n`. -/
theorem choose_div_pow_error (n j : ℕ) (hj : 0 < j) {q : ℝ} (hq : 0 < q) :
    |(n.choose j : ℝ) / q ^ j - ((n : ℝ) / q) ^ j / j.factorial| ≤
      ((j.choose 2 : ℝ) / j.factorial) * ((n : ℝ) / q) ^ (j - 1) / q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let f : ℝ := (k + 1).factorial
  have hf : 0 < f := by dsimp [f]; positivity
  have hlow : f * (n.choose (k + 1) : ℝ) ≤ (n : ℝ) ^ (k + 1) := by
    dsimp [f]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n (k + 1)) ▸
      n.descFactorial_le_pow (k + 1)
  have hhigh : (n : ℝ) ^ (k + 1) ≤
      f * (n.choose (k + 1) : ℝ) + ((k + 1).choose 2 : ℝ) * (n : ℝ) ^ k := by
    dsimp [f]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n (k + 1)) ▸
      pow_succ_le_descFactorial_add n k
  change |(n.choose (k + 1) : ℝ) / q ^ (k + 1) - ((n : ℝ) / q) ^ (k + 1) / f| ≤
    ((k + 1).choose 2 : ℝ) / f * ((n : ℝ) / q) ^ k / q
  have heq : (n.choose (k + 1) : ℝ) / q ^ (k + 1) - ((n : ℝ) / q) ^ (k + 1) / f =
      -(((n : ℝ) ^ (k + 1) - f * n.choose (k + 1)) / (f * q ^ (k + 1))) := by
    rw [div_pow]
    field_simp
    ring
  rw [heq, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hlow) (by positivity))]
  calc
    _ ≤ (((k + 1).choose 2 : ℝ) * (n : ℝ) ^ k) / (f * q ^ (k + 1)) :=
      div_le_div_of_nonneg_right (by linarith only [hhigh]) (by positivity)
    _ = _ := by rw [div_pow, pow_succ]; ring

/-- Reduction preserves every row of the digit box once the prime exceeds 7. -/
theorem modRow_injective {p r : ℕ} [Fact p.Prime] (hp : 7 < p) :
    Function.Injective (modRow (r := r) p) := by
  intro x y h
  funext i
  apply Fin.ext
  have hx : (x i).val < p := lt_of_lt_of_le (x i).isLt hp
  have hy : (y i).val < p := lt_of_lt_of_le (y i).isLt hp
  simpa only [modRow, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] using
    congrArg ZMod.val (congrFun h i)

private theorem eventually_large_card (M : ℝ) :
    ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, 8 ^ r ≤ (49 * r + 1) * n → M < (n : ℝ) := by
  have hpoly (r : ℕ) (hr : 4 ≤ r) : (49 * r + 1) * r ≤ 8 ^ r := by
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ r hr ih =>
      calc
        (49 * (r + 1) + 1) * (r + 1) ≤ (2 * (49 * r + 1)) * (2 * r) :=
          Nat.mul_le_mul (by omega) (by omega)
        _ ≤ 8 ^ r * 8 := by nlinarith only [ih]
        _ = _ := (pow_succ _ _).symm
  obtain ⟨N, hN⟩ := exists_nat_gt M
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 4] with r hNr hr n hn
  have hrn : r ≤ n := Nat.le_of_mul_le_mul_left ((hpoly r hr).trans hn) (by positivity)
  exact hN.trans_le (by exact_mod_cast hNr.trans hrn)

/-- A fixed density multiplier and an upper bound on `n/p²` force the plane
cardinality to grow uniformly. -/
theorem eventually_lt_plane_card_of_density_mul {C : ℕ} (hC : 0 < C) (M : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ C * (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ b →
        M < (p : ℝ) ^ 2 := by
  filter_upwards [eventually_large_card ((C : ℝ) * (b * M))] with r hr p hp X hX hρ
  have hc : 0 < (C : ℝ) := by exact_mod_cast hC
  have hsize := hr (C * X.card) (by simpa only [mul_left_comm, mul_assoc] using hX)
  rw [Nat.cast_mul] at hsize
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hn := (div_le_iff₀ (sq_pos_of_pos hp')).mp hρ
  exact (mul_lt_mul_iff_right₀ hb).mp (((mul_lt_mul_iff_right₀ hc).mp hsize).trans_le hn)

/-- The density and the upper bound on `n/p²` force the plane cardinality to grow uniformly. -/
theorem eventually_lt_plane_card (M : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ b → M < (p : ℝ) ^ 2 := by
  simpa only [one_mul] using eventually_lt_plane_card_of_density_mul Nat.zero_lt_one M hb

/-- Every fixed lower threshold on the prime eventually holds for a fixed density multiplier. -/
theorem eventually_lt_prime_of_density_mul {C : ℕ} (hC : 0 < C) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ C * (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ b → k < p := by
  filter_upwards [eventually_lt_plane_card_of_density_mul hC ((k : ℝ) ^ 2) hb] with r hr p _ X hX hρ
  by_contra! hsmall
  exact (hr p X hX hρ).not_ge (pow_le_pow_left₀ (Nat.cast_nonneg p) (by exact_mod_cast hsmall) 2)

/-- Every fixed lower threshold on the prime eventually holds uniformly under the original density. -/
theorem eventually_lt_prime (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ b → k < p := by
  simpa only [one_mul] using eventually_lt_prime_of_density_mul Nat.zero_lt_one k hb

private noncomputable local instance planeMapsFintype (r p : ℕ) [Fact p.Prime] :
    Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p) := by
  have : Finite ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p) := Module.finite_of_finite (ZMod p)
  exact Fintype.ofFinite _

/-- Mean number of colliding unordered `j`-subsets per cell, averaged over
all linear maps from the reduced sample to the prime-field plane. -/
noncomputable def normalizedMoment {r : ℕ} (p : ℕ) [Fact p.Prime]
    (X : Finset (Fin r → Fin 8)) (j : ℕ) : ℝ :=
  meanCollisions (ZMod p) (ZMod p × ZMod p) (X.image (modRow p)) j / (p : ℝ) ^ 2

/-- Expression using the mean in any enumeration of the finite type of linear maps. -/
theorem normalizedMoment_eq_meanCollisions {r p : ℕ} [Fact p.Prime]
    [maps : Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)]
    (X : Finset (Fin r → Fin 8)) (j : ℕ) :
    normalizedMoment p X j =
      meanCollisions (ZMod p) (ZMod p × ZMod p) (X.image (modRow p)) j / (p : ℝ) ^ 2 := by
  unfold normalizedMoment
  rw [Subsingleton.elim (planeMapsFintype r p) maps]

/-- Finite error bound. The first term counts tuples with a repeated pair.
Each remaining term bounds the excess collision probability at one dependent rank. -/
theorem normalizedMoment_error_le {r p j : ℕ} [Fact p.Prime] (hp : 7 < p) (hj : 0 < j)
    (X : Finset (Fin r → Fin 8)) :
    |normalizedMoment p X j - ((X.card : ℝ) / (p : ℝ) ^ 2) ^ j / j.factorial| ≤
      ((j.choose 2 : ℝ) / j.factorial) * ((X.card : ℝ) / (p : ℝ) ^ 2) ^ (j - 1) / (p : ℝ) ^ 2 +
      ∑ d ∈ range (j - 1), (rankCount (ZMod p) (X.image (modRow p)) j d : ℝ) /
        ((p : ℝ) ^ 2) ^ (d + 1) := by
  let q := (p : ℝ) ^ 2
  let A := X.image (modRow p)
  have hq : 1 ≤ q := one_le_pow₀ (by exact_mod_cast (show 1 ≤ p by omega))
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have hcard : (Fintype.card (ZMod p × ZMod p) : ℝ) = q := by simp [q, Fintype.card_prod, ZMod.card, sq]
  have hA : A.card = X.card := card_image_of_injective _ (modRow_injective hp)
  have hid := meanCollisions_div_card_eq_correction (ZMod p) (ZMod p × ZMod p) A hj
  rw [hcard, hA] at hid
  let B (d : ℕ) : ℝ := rankCount (ZMod p) A j d
  let excess (d : ℕ) := B d * (1 / q ^ (d + 1) - 1 / q ^ j)
  have hnonneg (d : ℕ) (hd : d ∈ range (j - 1)) : 0 ≤ excess d := by
    have hd' := mem_range.mp hd
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hq' _)
      (pow_le_pow_right₀ hq (by omega))))
  have hexcess : |∑ d ∈ range (j - 1), excess d| ≤ ∑ d ∈ range (j - 1), B d / q ^ (d + 1) := by
    rw [abs_of_nonneg (sum_nonneg hnonneg)]
    apply sum_le_sum
    intro d _
    calc
      excess d ≤ B d * (1 / q ^ (d + 1)) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (Nat.cast_nonneg _)
      _ = _ := by ring
  have heq : normalizedMoment p X j = (X.card.choose j : ℝ) / q ^ j + ∑ d ∈ range (j - 1), excess d := hid
  rw [heq, add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add (choose_div_pow_error X.card j hj hq') hexcess)

private theorem eventually_rank_contribution (C : ℕ) {j d : ℕ} (hd : d + 1 < j)
    {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], max 49 j < p →
      ∀ X : Finset (Fin r → Fin 8), 8 ^ r ≤ C * (49 * r + 1) * X.card →
        (X.card : ℝ) / (p : ℝ) ^ 2 ≤ b →
          (rankCount (ZMod p) (X.image (modRow p)) j d : ℝ) / ((p : ℝ) ^ 2) ^ (d + 1) ≤ δ := by
  filter_upwards [eventually_rankCount_lt_of_density_mul C j d hd (div_pos hδ (pow_pos hb (d + 1)))] with
    r hr p hp hlarge X hX hρ
  let q := (p : ℝ) ^ 2
  have hρ₀ : 0 ≤ (X.card : ℝ) / q := by dsimp [q]; positivity
  calc
    _ ≤ (δ / b ^ (d + 1) * (X.card : ℝ) ^ (d + 1)) / q ^ (d + 1) :=
      div_le_div_of_nonneg_right (hr p hlarge X hX).le (by dsimp [q]; positivity)
    _ = δ / b ^ (d + 1) * ((X.card : ℝ) / q) ^ (d + 1) := by rw [div_pow]; ring
    _ ≤ δ / b ^ (d + 1) * b ^ (d + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₀ hρ _) (by positivity)
    _ = δ := div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')

/-- Uniform fixed-order collision moments under a fixed multiplier in the density hypothesis. -/
theorem eventually_normalizedMoment_close_of_density_mul {C j : ℕ} (hC : 0 < C) (hj : 0 < j)
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ C * (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ b →
        |normalizedMoment p X j - ((X.card : ℝ) / (p : ℝ) ^ 2) ^ j / j.factorial| < ε := by
  let δ := ε / ((j : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let coeff := ((j.choose 2 : ℝ) / j.factorial) * b ^ (j - 1)
  have hstrata := (eventually_all_finset (range (j - 1))).2
    (fun d hd => eventually_rank_contribution C (show d + 1 < j by have := mem_range.mp hd; omega) hb hδ)
  filter_upwards [eventually_lt_prime_of_density_mul hC (max 49 j) hb,
    eventually_lt_plane_card_of_density_mul hC (coeff / δ) hb, hstrata] with r hprime hcells hr p hp X hX hρ
  let q := (p : ℝ) ^ 2
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hq : 0 < q := sq_pos_of_pos hp'
  have hlarge := hprime p X hX hρ
  have hmain : ((j.choose 2 : ℝ) / j.factorial) * ((X.card : ℝ) / q) ^ (j - 1) / q < δ := by
    calc
      _ ≤ coeff / q := by dsimp [coeff]; gcongr
      _ < δ := (div_lt_iff₀ hq).mpr (by
        have h := (div_lt_iff₀ hδ).mp (hcells p X hX hρ)
        simpa only [mul_comm] using h)
  have hsum : (∑ d ∈ range (j - 1), (rankCount (ZMod p) (X.image (modRow p)) j d : ℝ) /
      q ^ (d + 1)) ≤ (j : ℝ) * δ := calc
    _ ≤ ∑ _d ∈ range (j - 1), δ := sum_le_sum fun d hd => hr d hd p hlarge X hX hρ
    _ = ((j - 1 : ℕ) : ℝ) * δ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) hδ.le
  calc
    _ ≤ _ := normalizedMoment_error_le (by omega) hj X
    _ < δ + (j : ℝ) * δ := add_lt_add_of_lt_of_le hmain hsum
    _ = ε := by dsimp [δ]; field_simp; ring

/-- For each fixed positive order, the dimension threshold is simultaneous for every
prime and every sufficiently dense sample with bounded ratio of points to plane cells. -/
theorem eventually_normalizedMoment_close {j : ℕ} (hj : 0 < j) {b ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ b →
        |normalizedMoment p X j - ((X.card : ℝ) / (p : ℝ) ^ 2) ^ j / j.factorial| < ε := by
  simpa only [one_mul] using eventually_normalizedMoment_close_of_density_mul Nat.zero_lt_one hj hb hε

end ErdosSwarm.Erdos530DigitMoments
