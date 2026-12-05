import ErdosSwarm

/-! # Uniform sampling of a plane map, a slope and an intercept -/

namespace CheckParabolaConcentration

open Filter Finset ErdosSwarm.Erdos530DigitLevel ErdosSwarm.Erdos530DigitTuple
  ErdosSwarm.Erdos530ParabolaSlice ErdosSwarm.Erdos530ParabolaConcentration
open scoped BigOperators

private abbrev Maps (r p : ℕ) [Fact p.Prime] :=
  (Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p

private noncomputable local instance (r p : ℕ) [Fact p.Prime] : Fintype (Maps r p) := FunLike.fintype _

-- Every choice of r columns, a slope and an intercept occurs in the denominator.
private theorem card_samples (r p : ℕ) [Fact p.Prime] :
    Fintype.card (ParabolaSample r p) = p ^ (2 * r + 2) := by
  let e : (Fin r → ZMod p × ZMod p) ≃ Maps r p :=
    ((Pi.basisFun (ZMod p) (Fin r)).constr (ZMod p)).toEquiv
  rw [Fintype.card_prod, ← Fintype.card_congr e]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card, pow_add, pow_mul, sq]

example (r p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)) :
    let a := 1 - Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2))
    let I := fun L : Maps r p => (X.image (modRow p)).image L
    let H := fun u : ParabolaSample r p =>
      ((I u.1).filter fun z => z.2 = z.1 ^ 2 + u.2.1 * z.1 + u.2.2).card
    (∑ u : ParabolaSample r p, ((H u : ℝ) / p - a) ^ 2) / (p : ℝ) ^ (2 * r + 2) ≤
      1 / (4 * (p : ℝ)) + 𝔼 L : Maps r p, (((I L).card : ℝ) / (p : ℝ) ^ 2 - a) ^ 2 := by
  let a := 1 - Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2))
  have h := mean_sq_sliceFraction_le (p := p) X a
  rw [Fintype.expect_eq_sum_div_card, card_samples, Nat.cast_pow] at h
  exact h

example {B δ ε : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ B →
        let a := 1 - Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2))
        let f := fun u : ParabolaSample r p => ((projectedSlice X u).card : ℝ) / p - a
        (𝔼 u, f u ^ 2) < ε ∧
          ((univ.filter fun u => δ ≤ |f u|).card : ℝ) / (p : ℝ) ^ (2 * r + 2) < ε := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_sliceFraction_concentration hB hε hδ)
  refine ⟨R, fun r hr p _ X hd hρ => ?_⟩
  have h := hR r hr p X hd hρ
  dsimp only at h
  rw [card_samples, Nat.cast_pow] at h
  exact h

-- Expand the successful event, the actual slice, the digit map and the threshold.
open scoped Classical in
example {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ t : ℕ, (∀ s, (digitLevel r s).card ≤ (digitLevel r t).card) →
      ∀ (p : ℕ) [Fact p.Prime], (17 / 20 : ℝ) * Real.sqrt (digitLevel r t).card ≤ p →
        (p : ℝ) ≤ 15 / 16 * Real.sqrt (digitLevel r t).card →
        let good := univ.filter fun u : ParabolaSample r p =>
          let I := ((levelRows r t).image (modRow p)).image u.1
          let T := I.filter fun z => z.2 = z.1 ^ 2 + u.2.1 * z.1 + u.2.2
          ∃ S ⊆ digitLevel r t, IsSidon (S : Set ℕ) ∧
            Set.BijOn (fun n : ℕ => u.1 (fun i => ((n / 16 ^ (i : ℕ) % 16 : ℕ) : ZMod p)))
              (S : Set ℕ) (T : Set _) ∧ (63 / 100 : ℝ) * Real.sqrt (augmentedDigitLevel r t).card < S.card
        1 - ε < (good.card : ℝ) / (p : ℝ) ^ (2 * r + 2) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_fraction_successfulLevelSamples_gt hε)
  refine ⟨R, fun r hr t ht p _ hlo hhi => ?_⟩
  have h := hR r hr t ht p hlo hhi
  rw [card_samples, Nat.cast_pow] at h
  exact h

example : (1263 / 2000 : ℝ) ^ 2 - (63 / 100) ^ 2 * (257 / 256) = 21879 / 64000000 := by norm_num

-- For every odd prime and every sample, the chosen representatives also handle doubles.
example {r t p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (u : ParabolaSample r p) :
    ∃ S ⊆ digitLevel r t,
      Set.BijOn (projectLevelDigits u.1) (S : Set ℕ) (projectedSlice (levelRows r t) u) ∧
      S.card = (projectedSlice (levelRows r t) u).card ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + a = b + c → a = b ∧ a = c := by
  obtain ⟨S, hS, hsid, hbij, hcard⟩ := exists_sidon_representatives_digitLevel (t := t) hp u
  refine ⟨S, hS, hbij, hcard, ?_⟩
  intro a ha b hb c hc heq
  exact (hsid a ha b hb a ha c hc heq).elim id And.symm

private abbrev K := ZMod 3
private abbrev Plane := K × K

private def triangle : Finset Plane := univ.filter fun z => z.1.val + z.2.val ≤ 2

private def triangleImage (columns : Plane × Plane) : Finset Plane :=
  triangle.image fun z => z.1 • columns.1 + z.2 • columns.2

private def hits (u : (Plane × Plane) × Plane) : ℕ :=
  (graphSlice (triangleImage u.1) (fun x => x ^ 2) u.2).card

example :
    let count (h : ℕ) := (univ.filter fun u => hits u = h).card
    count 0 = 84 ∧ count 1 = 237 ∧ count 2 = 306 ∧ count 3 = 102 := by decide +kernel

-- Directly average the normalized conditional variance over all 81 matrices.
example : (𝔼 u, ((hits u : ℝ) / 3 - ((triangleImage u.1).card : ℝ) / 9) ^ 2) = 362 / 6561 := by
  have hsum : (∑ u, (3 * (hits u : ℤ) - ((triangleImage u.1).card : ℤ)) ^ 2) = 3258 := by
    decide +kernel
  have hterm (u) : ((hits u : ℝ) / 3 - ((triangleImage u.1).card : ℝ) / 9) ^ 2 =
      (((3 * (hits u : ℤ) - ((triangleImage u.1).card : ℤ)) ^ 2 : ℤ) : ℝ) / 81 := by
    push_cast
    ring
  simp only [Fintype.expect_eq_sum_div_card, hterm, ← sum_div, ← Int.cast_sum, hsum]
  norm_num [Fintype.card_prod, ZMod.card, K, Plane]

#print axioms ErdosSwarm.Erdos530ParabolaConcentration.mean_sq_sliceFraction_le
#print axioms ErdosSwarm.Erdos530ParabolaConcentration.eventually_sliceFraction_concentration
#print axioms ErdosSwarm.Erdos530DigitLevel.exists_sidon_representatives_digitLevel
#print axioms ErdosSwarm.Erdos530DigitLevel.eventually_fraction_successfulLevelSamples_gt

end CheckParabolaConcentration
