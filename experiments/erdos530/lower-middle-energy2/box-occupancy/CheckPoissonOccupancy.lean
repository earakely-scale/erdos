import ErdosSwarm

/-! # The uniform estimate and sequence limit in Theorem 1 of POISSON.md -/

namespace CheckPoissonOccupancy

open Finset Filter ErdosSwarm.Erdos530Bonferroni ErdosSwarm.Erdos530DigitTuple
  ErdosSwarm.Erdos530PoissonOccupancy
open scoped Topology

private noncomputable local instance (r p : ℕ) [Fact p.Prime] :
    Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p) := FunLike.fintype _

-- The threshold precedes both the prime and the choice of sample.
example {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ∈ Set.Icc a b →
        |meanImageSize (ZMod p) (ZMod p × ZMod p) (X.image (modRow p)) / (p : ℝ) ^ 2 -
          (1 - Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2)))| < ε := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_meanImageSize_div_close (ha.trans_le hab) hε)
  exact ⟨R, fun r hr p _ X hX hρ => hR r hr p X hX hρ.2⟩

-- No monotonicity of the dimensions or primes is needed.
example {r p : ℕ → ℕ} [∀ i, Fact (p i).Prime] (X : (i : ℕ) → Finset (Fin (r i) → Fin 8))
    {z : ℝ} (hr : Tendsto r atTop atTop)
    (hX : ∀ᶠ i in atTop, 8 ^ r i ≤ (49 * r i + 1) * (X i).card)
    (hρ : Tendsto (fun i => ((X i).card : ℝ) / (p i : ℝ) ^ 2) atTop (𝓝 z)) :
    Tendsto (fun i => meanImageSize (ZMod (p i)) (ZMod (p i) × ZMod (p i))
      ((X i).image (modRow (p i))) / (p i : ℝ) ^ 2) atTop (𝓝 (1 - Real.exp (-z))) :=
  tendsto_meanImageSize_div X hr hX hρ

private abbrev dim (k : ℕ) := 2 * (k + 1)

-- In dimension 2(k+1), Bertrand gives 4·8^k < p ≤ 8^(k+1),
-- so the box contains a dense sample of exactly p² rows.
private theorem exists_unit_sample (k : ℕ) :
    ∃ (p : ℕ) (X : Finset (Fin (dim k) → Fin 8)),
      p.Prime ∧ X.card = p ^ 2 ∧ 8 ^ dim k ≤ (49 * dim k + 1) * X.card := by
  let t : ℕ := 4 * 8 ^ k
  obtain ⟨p, hp, htp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul t (by dsimp [t]; positivity)
  have hsize : 8 ^ dim k = (2 * t) ^ 2 := by
    rw [dim, Nat.mul_comm 2 (k + 1), pow_mul, pow_succ 8 k]
    dsimp [t]
    ring
  have hcard : p ^ 2 ≤ (univ : Finset (Fin (dim k) → Fin 8)).card := by
    simpa [Fintype.card_fun, hsize] using (Nat.pow_le_pow_left hp2 2)
  obtain ⟨X, -, hX⟩ := exists_subset_card_eq hcard
  refine ⟨p, X, hp, hX, ?_⟩
  rw [hsize, hX]
  calc
    (2 * t) ^ 2 = 4 * t ^ 2 := by ring
    _ ≤ 4 * p ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htp.le 2)
    _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [dim]; omega)

-- A sequence with ratio identically one and limiting occupied fraction 1 - e⁻¹.
example : ∃ (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime) (X : (k : ℕ) → Finset (Fin (dim k) → Fin 8)),
    letI : ∀ k, Fact (p k).Prime := fun k => ⟨hp k⟩
    (∀ k, (X k).card = (p k) ^ 2) ∧ (∀ k, 8 ^ dim k ≤ (49 * dim k + 1) * (X k).card) ∧
      Tendsto (fun k => meanImageSize (ZMod (p k)) (ZMod (p k) × ZMod (p k))
        ((X k).image (modRow (p k))) / (p k : ℝ) ^ 2) atTop (𝓝 (1 - Real.exp (-1))) := by
  choose p X hp hX hd using exists_unit_sample
  let : ∀ k, Fact (p k).Prime := fun k => ⟨hp k⟩
  refine ⟨p, hp, X, hX, hd, ?_⟩
  have hdim : Tendsto dim atTop atTop :=
    tendsto_atTop_mono (fun k => (show k ≤ dim k by dsimp [dim]; omega)) tendsto_id
  apply tendsto_meanImageSize_div X hdim (.of_forall hd)
  apply tendsto_const_nhds.congr
  intro k
  rw [hX k, Nat.cast_pow, div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hp k).ne_zero))]

end CheckPoissonOccupancy
