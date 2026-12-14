import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos388Small`

FC `388.lean`, `erdos_388`, restated token for token and checked against its `type_of%` by
`rfl`. Both theorems are then applied to the FC set, the known solution is evaluated, the scan
pieces are run on a hit and on non-hits, and the axioms are pinned.
-/

namespace Erdos388

example : (type_of% Erdos388.erdos_388) =
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)}.Finite := rfl

example :
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)} ∩
        {x | x.2.2.1 ≤ 500} = {(7, 7, 62, 4)} :=
  ErdosSwarm.Erdos388Small.erdos_388_inter_le_500

example : (type_of% Erdos388.erdos_388) ↔
    ({(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
      ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)} ∩
        {x | 500 < x.2.2.1}).Finite :=
  ErdosSwarm.Erdos388Small.erdos_388_iff_gt_500

-- The one solution: `8⋯14 = 63⋯66 = 17297280`.
example : ∏ i ∈ Finset.Icc 1 7, (7 + i) = 17297280 := by decide
example : ∏ j ∈ Finset.Icc 1 4, (62 + j) = 17297280 := by decide
example : ErdosSwarm.Erdos388Small.asc 7 7 = ErdosSwarm.Erdos388Small.asc 62 4 := by decide

-- A corollary: no other solution has `m₂ ≤ 500`, e.g. none with `m₂ = 62` and `k₂ = 5`.
example (m₁ k₁ : ℕ) (h : 3 < k₁) (hle : m₁ + k₁ ≤ 62) :
    ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) ≠ ∏ j ∈ Finset.Icc 1 5, (62 + j) := by
  intro heq
  have hmem : (m₁, k₁, 62, 5) ∈
      {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ | 3 < k₁ ∧ 3 < k₂ ∧ m₁ + k₁ ≤ m₂ ∧
        ∏ i ∈ Finset.Icc 1 k₁, (m₁ + i) = ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)} ∩
          {x | x.2.2.1 ≤ 500} := ⟨⟨h, by norm_num, hle, heq⟩, by norm_num⟩
  rw [ErdosSwarm.Erdos388Small.erdos_388_inter_le_500] at hmem
  simp at hmem

-- `checkPair` accepts the pair `(62, 4)` with its true value (the hit is the known solution) …
example : ErdosSwarm.Erdos388Small.checkPair 62 4 17297280 = true := by decide +kernel
-- … and rejects it if the solution is not recognised as known (a wrong `m₂`).
example : ErdosSwarm.Erdos388Small.checkPair 61 4 17297280 = false := by decide +kernel
-- `67` is prime, so the scan at `m₂ = 62` stops at `k₂ = 5`, and `isPrimeSmall` agrees.
example : ErdosSwarm.Erdos388Small.isPrimeSmall 67 = true := by decide
example : ErdosSwarm.Erdos388Small.isPrimeSmall 65 = false := by decide
example : ErdosSwarm.Erdos388Small.scanK2 62 64 0 1 = true := by decide +kernel

/-- info: 'ErdosSwarm.Erdos388Small.erdos_388_inter_le_500' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos388Small.erdos_388_inter_le_500

/-- info: 'ErdosSwarm.Erdos388Small.erdos_388_iff_gt_500' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos388Small.erdos_388_iff_gt_500

end Erdos388
