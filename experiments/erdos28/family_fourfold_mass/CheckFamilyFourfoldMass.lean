import ErdosSwarm

/-! # Fourfold square mass in finite families of sets -/

open ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise

example {r : ℕ} (C : Fin r → Set ℕ) (L m : ℕ) :
    2 * (∑ j ∈ range (m + 1),
      (prefixCount ((⋃ i, C i) + (⋃ i, C i)) (4 ^ j * L) : ℝ) / 4 ^ j) ≤
      (12 * (r : ℝ) + m + 1) * (∑ i, (prefixCount (C i) (4 ^ m * L) : ℝ)) +
        8 * (r : ℝ) ^ 2 * ((L - 1 : ℕ) : ℝ) +
        2 * r * ∑ i, (fourfoldSquareMass (C i) (2 * (4 ^ m * L)) : ℝ) :=
  two_mul_sum_four_adic_sumset_prefix_le_family_mass C L m

example {r : ℕ} (C : Fin r → Set ℕ) {d c : ℝ}
    (hd : d < ((⋃ i, C i) + (⋃ i, C i)).lowerDensity) (m : ℕ) (hc : 0 ≤ c)
    (h : 2 * (r : ℝ) * 4 ^ m * c + 4 * (r : ℝ) ^ 2 < ((m : ℝ) + 1) * d) :
    ∀ᶠ Y : ℕ in atTop, c ≤ (∑ i, (fourfoldSquareMass (C i) Y : ℝ)) / Y :=
  eventually_le_family_fourfoldSquareMass_div C hd m hc h

example (C : Fin 0 → Set ℕ) (L m : ℕ) :
    (∑ j ∈ range (m + 1), (prefixCount ((⋃ i, C i) + (⋃ i, C i)) (4 ^ j * L) : ℝ) / 4 ^ j) =
      0 := by
  have h : 2 * (∑ j ∈ range (m + 1),
      (prefixCount ((⋃ i, C i) + (⋃ i, C i)) (4 ^ j * L) : ℝ) / 4 ^ j) ≤ 0 := by
    simpa using two_mul_sum_four_adic_sumset_prefix_le_family_mass C L m
  exact le_antisymm (by linarith only [h]) (sum_nonneg fun j _ => by positivity)

example {r : ℕ} (C : Fin r → Set ℕ) (m : ℕ) :
    (∑ j ∈ range (m + 1), (prefixCount ((⋃ i, C i) + (⋃ i, C i)) (4 ^ j * 0) : ℝ) / 4 ^ j) =
      0 ∧ (∑ i, fourfoldSquareMass (C i) (2 * (4 ^ m * 0))) = 0 := by
  simp [fourfoldSquareMass]

-- Each triple has at most three representations of every sum. Their union
-- has four representations of 3, and the two triples share 1 and 2.
private def triples (i : Fin 2) : Finset ℕ :=
  if i = 0 then {0, 1, 2} else {1, 2, 3}

example : triples 0 ∩ triples 1 = {1, 2} ∧
    (∑ i : Fin 2, fourfoldSquareMass (triples i : Set ℕ) 8) = 0 ∧
    fourfoldSquareMass (↑(triples 0 ∪ triples 1) : Set ℕ) 8 = 16 := by
  unfold fourfoldSquareMass
  simp_rw [sumRep_eq_twice_strictSumCount]
  decide

-- Two coincident classes count the same fourfold mass twice.
example (B : Set ℕ) {d c : ℝ} (hd : d < (B + B).lowerDensity) (m : ℕ) (hc : 0 ≤ c)
    (h : 4 * (4 : ℝ) ^ m * c + 16 < ((m : ℝ) + 1) * d) :
    ∀ᶠ Y : ℕ in atTop, c ≤ 2 * (fourfoldSquareMass B Y : ℝ) / Y := by
  simpa only [Fin.sum_univ_two, two_mul] using eventually_le_family_fourfoldSquareMass_div
    (fun _ : Fin 2 => B) (by simpa only [Set.iUnion_const] using hd) m hc (by norm_num; linarith only [h])

-- For one class, lower density above 1/2 allows eight four-adic steps.
example (B : Set ℕ) (hd : 1 / 2 < (B + B).lowerDensity) :
    ∀ᶠ Y : ℕ in atTop, 1 / 524288 ≤ (fourfoldSquareMass B Y : ℝ) / Y := by
  simpa using eventually_le_family_fourfoldSquareMass_div (fun _ : Fin 1 => B)
    (d := 1 / 2) (c := 1 / 524288) (by simpa only [Set.iUnion_const] using hd) 8
    (by norm_num) (by norm_num)

-- Every positive lower density gives a positive coefficient for an arbitrary finite family.
example {r : ℕ} (C : Fin r → Set ℕ)
    (hpos : 0 < ((⋃ i, C i) + (⋃ i, C i)).lowerDensity) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℕ in atTop, c ≤ (∑ i, (fourfoldSquareMass (C i) Y : ℝ)) / Y := by
  obtain ⟨d, hd, hdensity⟩ := exists_between hpos
  obtain ⟨m, hm⟩ := exists_nat_gt ((4 * (r : ℝ) ^ 2 + 1) / d)
  let c : ℝ := 1 / (2 * ((r : ℝ) + 1) * 4 ^ m)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcoef : 2 * (r : ℝ) * 4 ^ m * c ≤ 1 := by
    dsimp only [c]
    rw [mul_one_div, div_le_one (by positivity)]
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) m]
  exact ⟨c, hc, eventually_le_family_fourfoldSquareMass_div C hdensity m hc.le
    (by linarith only [hcoef, (div_lt_iff₀ hd).mp hm, hd])⟩

#print axioms eventually_le_sum_four_adic_prefixCount
#print axioms two_mul_sum_four_adic_sumset_prefix_le_family_mass
#print axioms sq_sum_prefixCount_le_family_fourfoldSquareMass
#print axioms eventually_le_family_fourfoldSquareMass_div
