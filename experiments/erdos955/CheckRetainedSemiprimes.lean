import ErdosSwarm

/-! Root-import checks for the fraction of distinct-prime products retained at a square cutoff. -/

namespace CheckRetainedSemiprimes

open Filter Finset ErdosSwarm.Erdos955
open _root_.Erdos955 (s)
open scoped Topology

example (T : ℕ) : (distinctPrimeProducts T).card = T.primeCounting.choose 2 :=
  card_distinctPrimeProducts T

example {n T : ℕ} (hn : n ∈ distinctPrimeProducts T) :
    n ∈ Ioc 0 (T ^ 2) ∧ s n ∈ Ioc 1 (2 * T + 1) :=
  bounds_of_mem_distinctPrimeProducts hn

example (T : ℕ) (U : Finset ℕ) (_hU : U ⊆ Ioc 0 (T ^ 2)) :
    (U ∩ distinctPrimeProducts T).card ^ 2 ≤ 2 * T * aliquotCollisionCount U :=
  card_inter_distinctPrimeProducts_sq_le U T

-- The same threshold works for every eligible U at every T beyond it.
example {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ U ⊆ Ioc 0 (T ^ 2),
      (aliquotCollisionCount U : ℝ) ≤ C * (T : ℝ) ^ 2 →
      ((U ∩ distinctPrimeProducts T).card : ℝ) ≤ ε * (distinctPrimeProducts T).card := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (eventually_card_inter_distinctPrimeProducts_le hC hε)
  exact ⟨T₀, fun T hT U _ hQ => hT₀ T hT U hQ⟩

example (U : ℕ → Finset ℕ) (_hU : ∀ T, U T ⊆ Ioc 0 (T ^ 2)) {C : ℝ} (hC : 0 < C)
    (hQ : ∀ᶠ T : ℕ in atTop, (aliquotCollisionCount (U T) : ℝ) ≤ C * (T : ℝ) ^ 2) :
    Tendsto (fun T : ℕ => ((U T ∩ distinctPrimeProducts T).card : ℝ) /
      (distinctPrimeProducts T).card) atTop (𝓝 0) :=
  tendsto_card_inter_distinctPrimeProducts_div U hC hQ

-- The first product uses 2 and 3. A single prime cannot contribute its square.
example : distinctPrimeProducts 0 = ∅ ∧ distinctPrimeProducts 2 = ∅ ∧
    distinctPrimeProducts 3 = {6} ∧ distinctPrimeProducts 5 = {6, 10, 15} ∧
    distinctPrimeProducts 5 ∩ {4, 9, 25} = ∅ ∧
    (distinctPrimeProducts 5).image s = {6, 8, 9} := by decide +kernel

private def sample : Finset ℕ := {2, 3, 4, 6, 10, 25}

-- The full count includes the fibre over 1 and the collision of 6 with the square 25.
example : sample ⊆ Ioc 0 (5 ^ 2) ∧ sample ∩ distinctPrimeProducts 5 = {6, 10} ∧
    (sample.filter fun n => s n = 1) = {2, 3} ∧
    (sample.filter fun n => s n = 6) = {6, 25} ∧
    aliquotCollisionCount sample = 10 ∧ aliquotCollisionCount (sample ∩ distinctPrimeProducts 5) = 2 := by
  decide +kernel

-- Two different prime pairs with sum 16 collide inside the product set itself.
example : ((distinctPrimeProducts 13).filter fun n => s n = 17) = {39, 55} ∧
    aliquotCollisionCount {39, 55} = 4 := by decide +kernel

#print axioms card_distinctPrimeProducts
#print axioms bounds_of_mem_distinctPrimeProducts
#print axioms eventually_mul_cube_le_primePairs_sq
#print axioms card_inter_distinctPrimeProducts_sq_le
#print axioms eventually_card_inter_distinctPrimeProducts_le
#print axioms tendsto_card_inter_distinctPrimeProducts_div

end CheckRetainedSemiprimes
