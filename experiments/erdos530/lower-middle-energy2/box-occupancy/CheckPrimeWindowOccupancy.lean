import ErdosSwarm

/-! # Uniformity and prime existence for the sixth-order image bound -/

namespace CheckPrimeWindowOccupancy

open Filter Finset ErdosSwarm.Erdos530DigitTuple ErdosSwarm.Erdos530Bonferroni
  ErdosSwarm.Erdos530PrimeWindowOccupancy

private noncomputable local instance (r p : ℕ) [Fact p.Prime] :
    Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p) := FunLike.fintype _

-- One threshold works for the mean and the witness, for all samples and primes.
example : ∃ R : ℕ, ∀ r ≥ R, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
    8 ^ r ≤ (49 * r + 1) * X.card →
    (17 / 20 : ℝ) * Real.sqrt X.card ≤ p → (p : ℝ) ≤ 15 / 16 * Real.sqrt X.card →
    (253 / 400 : ℝ) * p * Real.sqrt X.card <
        meanImageSize (ZMod p) (ZMod p × ZMod p) (X.image (modRow p)) ∧
      ∃ L : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p,
        (253 / 400 : ℝ) * p * Real.sqrt X.card < ((X.image (modRow p)).image L).card := by
  apply eventually_atTop.1
  filter_upwards [eventually_lt_meanImageSize, eventually_exists_large_image]
    with r hm hL p _ X hX hlo hhi
  exact ⟨hm p X hX hlo hhi, hL p X hX hlo hhi⟩

-- For every sufficiently large full box, a prime above 49 lies in the window
-- and an actual plane map at that prime meets the strict bound.
example : ∀ᶠ r : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ 49 < p ∧
    (17 / 20 : ℝ) * Real.sqrt (8 ^ r : ℕ) ≤ p ∧ (p : ℝ) ≤ 15 / 16 * Real.sqrt (8 ^ r : ℕ) ∧
    ∃ L : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p,
      (253 / 400 : ℝ) * p * Real.sqrt (8 ^ r : ℕ) <
        (((univ : Finset (Fin r → Fin 8)).image (modRow p)).image L).card := by
  have hgrow := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (8 : ℕ))
  filter_upwards [hgrow.eventually (eventually_exists_prime_in_window 49),
    eventually_exists_large_image] with r ⟨p, hp, hcut, hlo, hhi⟩ hr
  let : Fact p.Prime := ⟨hp⟩
  let X : Finset (Fin r → Fin 8) := univ
  have hcard : X.card = 8 ^ r := by simp [X]
  have hd : 8 ^ r ≤ (49 * r + 1) * X.card := by
    rw [hcard]
    exact Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨L, hL⟩ := hr p X hd (by simpa only [hcard] using hlo) (by simpa only [hcard] using hhi)
  exact ⟨p, hp, hcut, hlo, hhi, L, by simpa only [hcard] using hL⟩

private def sample : Finset (Fin 3 → Fin 8) := univ.filter fun x => x 1 < 6 ∧ x 2 < 3

private def sampleMap : (Fin 3 → ZMod 11) →ₗ[ZMod 11] ZMod 11 × ZMod 11 :=
  let coord (i : Fin 3) : (Fin 3 → ZMod 11) →ₗ[ZMod 11] ZMod 11 := LinearMap.proj i
  (coord 0 + coord 2).prod (coord 1 + (5 : ZMod 11) • coord 2)

-- Direct verification at r = 3. The map (i,j,k) ↦ (i+k,j+5k) reaches 100 cells.
private theorem sample_counts :
    sample.card = 144 ∧ ((sample.image (modRow 11)).image sampleMap).card = 100 := by
  decide +kernel

example : (17 / 20 : ℝ) * Real.sqrt sample.card ≤ 11 ∧
    (11 : ℝ) ≤ 15 / 16 * Real.sqrt sample.card ∧
    (253 / 400 : ℝ) * 11 * Real.sqrt sample.card = 8349 / 100 ∧
    (8349 / 100 : ℝ) < ((sample.image (modRow 11)).image sampleMap).card := by
  rw [sample_counts.1, sample_counts.2]
  norm_num

end CheckPrimeWindowOccupancy
