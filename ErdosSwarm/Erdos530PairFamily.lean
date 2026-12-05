import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-!
# Pair families and globally light gaps in Erdős problem 530

“Scope of pair decompositions” in §5 of `experiments/erdos530/lower-middle-energy/NOTES.md`
compares the multiplicity of a positive difference inside a chosen family with its multiplicity
among all increasing pairs. The finite Cauchy–Schwarz estimate below gives the threshold
`⌊4 * C / ρ⌋₊` for a family of density at least `ρ` and gap energy at most `C` per pair.
-/

namespace ErdosSwarm.Erdos530PairFamily

open Finset

noncomputable section

/-- Each unordered pair of distinct elements of `A`, in increasing order. -/
def increasingPairs (A : Finset ℝ) : Finset (ℝ × ℝ) :=
  (A ×ˢ A).filter fun p => p.1 < p.2

/-- The difference is positive on increasing pairs. -/
def gap (p : ℝ × ℝ) : ℝ := p.2 - p.1

/-- The number of pairs in the family with difference `d`. -/
def gapMultiplicity (P : Finset (ℝ × ℝ)) (d : ℝ) : ℕ :=
  (P.filter fun p => gap p = d).card

/-- The sum of squared gap multiplicities within the chosen family. -/
def gapEnergy (P : Finset (ℝ × ℝ)) : ℕ :=
  ∑ d ∈ P.image gap, gapMultiplicity P d ^ 2

/-- Chosen pairs whose gap occurs more than `T` times in the full set. -/
def heavyPairs (A : Finset ℝ) (P : Finset (ℝ × ℝ)) (T : ℕ) : Finset (ℝ × ℝ) :=
  P.filter fun p => T < gapMultiplicity (increasingPairs A) (gap p)

/-- Chosen pairs whose gap occurs at most `T` times in the full set. -/
def lightPairs (A : Finset ℝ) (P : Finset (ℝ × ℝ)) (T : ℕ) : Finset (ℝ × ℝ) :=
  P.filter fun p => gapMultiplicity (increasingPairs A) (gap p) ≤ T

private lemma sum_multiplicity (P : Finset (ℝ × ℝ)) :
    ∑ d ∈ P.image gap, gapMultiplicity P d = P.card := by
  calc
    _ = (P.filter fun p => gap p ∈ P.image gap).card :=
      sum_card_fiberwise_eq_card_filter P (P.image gap) gap
    _ = _ := congrArg card (filter_eq_self.mpr fun p hp => mem_image_of_mem gap hp)

/-- A squared bound for the number of chosen pairs with a globally heavy gap. -/
theorem heavy_pairs_bound (A : Finset ℝ) (P : Finset (ℝ × ℝ)) (T : ℕ) :
    (T + 1) * (heavyPairs A P T).card ^ 2 ≤ A.card.choose 2 * gapEnergy P := by
  let Q := increasingPairs A
  let D := (P.image gap).filter fun d => T < gapMultiplicity Q d
  have hmass : (heavyPairs A P T).card = ∑ d ∈ D, gapMultiplicity P d := by
    change _ = ∑ d ∈ D, (P.filter fun p => gap p = d).card
    rw [sum_card_fiberwise_eq_card_filter]
    exact congrArg card (filter_congr fun p hp => by simp [D, Q, mem_image_of_mem gap hp])
  have hcount : (T + 1) * D.card ≤ Q.card := calc
    _ = ∑ _d ∈ D, (T + 1) := by simp [Nat.mul_comm]
    _ ≤ ∑ d ∈ D, gapMultiplicity Q d :=
      sum_le_sum fun d hd => Nat.succ_le_of_lt (mem_filter.mp hd).2
    _ = (Q.filter fun p => gap p ∈ D).card := sum_card_fiberwise_eq_card_filter Q D gap
    _ ≤ _ := card_filter_le ..
  have henergy : (∑ d ∈ D, gapMultiplicity P d ^ 2) ≤ gapEnergy P :=
    sum_le_sum_of_subset (filter_subset _ _)
  have hcs : (∑ d ∈ D, gapMultiplicity P d) ^ 2 ≤ D.card * ∑ d ∈ D, gapMultiplicity P d ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hmass]
  calc
    _ ≤ (T + 1) * (D.card * ∑ d ∈ D, gapMultiplicity P d ^ 2) := Nat.mul_le_mul_left _ hcs
    _ = ((T + 1) * D.card) * ∑ d ∈ D, gapMultiplicity P d ^ 2 := (Nat.mul_assoc ..).symm
    _ ≤ Q.card * gapEnergy P := Nat.mul_le_mul hcount henergy
    _ = _ := by rw [show Q.card = A.card.choose 2 from card_product_filter_lt]

/-- Under the energy criterion, at most half of the chosen pairs are globally heavy. -/
theorem twice_card_heavyPairs_le (A : Finset ℝ) (P : Finset (ℝ × ℝ)) (T : ℕ)
    (h : 4 * A.card.choose 2 * gapEnergy P ≤ (T + 1) * P.card ^ 2) :
    2 * (heavyPairs A P T).card ≤ P.card := by
  have hsq : (2 * (heavyPairs A P T).card) ^ 2 ≤ P.card ^ 2 := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos T)
    calc
      (T + 1) * (2 * (heavyPairs A P T).card) ^ 2 =
          4 * ((T + 1) * (heavyPairs A P T).card ^ 2) := by ring
      _ ≤ 4 * (A.card.choose 2 * gapEnergy P) := Nat.mul_le_mul_left 4 (heavy_pairs_bound A P T)
      _ ≤ _ := by simpa only [Nat.mul_assoc] using h
  exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp hsq

/-- The complementary family of globally light pairs contains at least half of `P`. -/
theorem le_twice_card_lightPairs (A : Finset ℝ) (P : Finset (ℝ × ℝ)) (T : ℕ)
    (h : 4 * A.card.choose 2 * gapEnergy P ≤ (T + 1) * P.card ^ 2) :
    P.card ≤ 2 * (lightPairs A P T).card := by
  have hhalf := twice_card_heavyPairs_le A P T h
  have hsplit : (heavyPairs A P T).card + (lightPairs A P T).card = P.card := by
    simpa only [heavyPairs, lightPairs, not_lt] using
      P.card_filter_add_card_filter_not (fun p => T < gapMultiplicity (increasingPairs A) (gap p))
  omega

/-- In a family of density at least `ρ` and energy at most `C` per pair, at least half of
the pairs have global gap multiplicity at most `⌊4 * C / ρ⌋₊`. -/
theorem le_twice_card_lightPairs_of_density {A : Finset ℝ} {P : Finset (ℝ × ℝ)}
    {ρ C : ℝ} (hρ : 0 < ρ)
    (hd : ρ * (A.card.choose 2 : ℝ) ≤ P.card) (he : (gapEnergy P : ℝ) ≤ C * P.card) :
    P.card ≤ 2 * (lightPairs A P ⌊4 * C / ρ⌋₊).card := by
  let T := ⌊4 * C / ρ⌋₊
  have hcut : 4 * C ≤ ((T : ℝ) + 1) * ρ :=
    (div_le_iff₀ hρ).mp (Nat.lt_floor_add_one (4 * C / ρ)).le
  have hbound : (4 : ℝ) * (A.card.choose 2 : ℝ) * (gapEnergy P : ℝ) ≤
      ((T : ℝ) + 1) * (P.card : ℝ) ^ 2 := calc
    _ ≤ 4 * (A.card.choose 2 : ℝ) * (C * P.card) := by gcongr
    _ = (4 * C) * (A.card.choose 2 : ℝ) * P.card := by ring
    _ ≤ (((T : ℝ) + 1) * ρ) * (A.card.choose 2 : ℝ) * P.card := by gcongr
    _ = ((T : ℝ) + 1) * (ρ * (A.card.choose 2 : ℝ)) * P.card := by ring
    _ ≤ ((T : ℝ) + 1) * P.card * P.card := by gcongr
    _ = _ := by ring
  exact le_twice_card_lightPairs A P T (by exact_mod_cast hbound)

/-- Conversely, a family supported on globally light gaps has gap energy at most `T` per pair. -/
theorem gapEnergy_le_of_light {A : Finset ℝ} {P : Finset (ℝ × ℝ)} (hP : P ⊆ increasingPairs A)
    {T : ℕ} (hlight : ∀ p ∈ P, gapMultiplicity (increasingPairs A) (gap p) ≤ T) :
    gapEnergy P ≤ T * P.card := by
  calc
    _ ≤ ∑ d ∈ P.image gap, T * gapMultiplicity P d := by
      apply sum_le_sum
      intro d hd
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
      have hmono : gapMultiplicity P (gap p) ≤ gapMultiplicity (increasingPairs A) (gap p) :=
        card_le_card fun q hq => mem_filter.mpr ⟨hP (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
      simpa only [sq] using
        Nat.mul_le_mul_right (gapMultiplicity P (gap p)) (hmono.trans (hlight p hp))
    _ = _ := by rw [← mul_sum, sum_multiplicity]

/-- Both chosen gaps occur once in `P`. The gap from 0 to 1 occurs twice in `A`. -/
example :
    let A : Finset ℝ := {0, 1, 2}
    let P : Finset (ℝ × ℝ) := {(0, 1), (0, 2)}
    gapEnergy P = 2 ∧ heavyPairs A P 1 = {(0, 1)} ∧ lightPairs A P 1 = {(0, 2)} := by
  have hA : increasingPairs {0, 1, 2} = {(0, 1), (0, 2), (1, 2)} := by
    ext ⟨x, y⟩
    simp only [increasingPairs, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨(rfl | rfl | rfl), (rfl | rfl | rfl)⟩, h⟩ <;> norm_num at *
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  have hgap (x y : ℝ) : gap (x, y) = y - x := rfl
  norm_num [gapEnergy, gapMultiplicity, heavyPairs, lightPairs, hA, filter_insert,
    filter_singleton, hgap, Prod.mk.injEq]

end

end ErdosSwarm.Erdos530PairFamily
