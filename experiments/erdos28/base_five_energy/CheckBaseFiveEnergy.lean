import ErdosSwarm

/-! Check the energy recurrence against ordered-pair counts for widths zero through three. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

private abbrev block (k : ℕ) := digitBlock 5 {0, 1, 3} k

example : (block 0).addEnergy (block 0) = 1 := baseFiveEnergy_zero

example : (∑ n ∈ range (5 ^ 0), (baseFivePair 0 n).1 * (baseFivePair 0 n).2) = 0 :=
  baseFiveOverlap_zero

example (k : ℕ) : (block (k + 1)).addEnergy (block (k + 1)) =
    15 * (block k).addEnergy (block k) +
      20 * ∑ n ∈ range (5 ^ k), (baseFivePair k n).1 * (baseFivePair k n).2 :=
  baseFiveEnergy_succ k

example (k : ℕ) :
    (∑ n ∈ range (5 ^ (k + 1)), (baseFivePair (k + 1) n).1 * (baseFivePair (k + 1) n).2) =
      2 * (block k).addEnergy (block k) +
        4 * ∑ n ∈ range (5 ^ k), (baseFivePair k n).1 * (baseFivePair k n).2 :=
  baseFiveOverlap_succ k

example (k : ℕ) :
    (block (k + 2)).addEnergy (block (k + 2)) + 20 * (block k).addEnergy (block k) =
      19 * (block (k + 1)).addEnergy (block (k + 1)) := baseFiveEnergy_recurrence k

example (k : ℕ) :
    (∑ n ∈ range (5 ^ k), sumRep (digitFamily 5 {0, 1, 3}) n ^ 2) ≤
      (block k).addEnergy (block k) ∧
    (block k).addEnergy (block k) ≤
      ∑ n ∈ range (5 ^ (k + 1)), sumRep (digitFamily 5 {0, 1, 3}) n ^ 2 :=
  baseFivePrefixSq_energy_bounds k

-- Count the ordered pairs in the digit block directly, including sums above the radix.
private def directTotals (k : ℕ) : ℕ × ℕ × ℕ :=
  let low n := cnt (block k) n
  let high n := cnt (block k) (5 ^ k + n)
  (∑ n ∈ range (5 ^ k), (low n ^ 2 + high n ^ 2),
   ∑ n ∈ range (5 ^ k), low n * high n,
   ∑ n ∈ range (5 ^ k), low n ^ 2)

private theorem eq_directTotals (k : ℕ) :
    (baseFiveEnergy k, baseFiveOverlap k, baseFivePrefixSq k) = directTotals k := by
  apply Prod.ext
  · simp only [directTotals, block, baseFiveEnergy_eq_sum_pair, baseFivePair, ← cnt_eq_sumRep]
  · apply Prod.ext
    · simp only [directTotals, block, baseFiveOverlap, baseFivePair, ← cnt_eq_sumRep]
    · change (∑ n ∈ range (5 ^ k), sumRep (digitFamily 5 {0, 1, 3}) n ^ 2) =
        ∑ n ∈ range (5 ^ k), cnt (block k) n ^ 2
      apply sum_congr rfl
      intro n hn
      rw [sumRep_digitFamily_eq_block_of_lt (k := k) (by decide) (by decide) (mem_range.mp hn),
        ← cnt_eq_sumRep]

example : (baseFiveEnergy 0, baseFiveOverlap 0, baseFivePrefixSq 0) = (1, 0, 1) :=
  (eq_directTotals 0).trans (by decide)

example : (baseFiveEnergy 1, baseFiveOverlap 1, baseFivePrefixSq 1) = (15, 2, 14) :=
  (eq_directTotals 1).trans (by decide)

example : (baseFiveEnergy 2, baseFiveOverlap 2, baseFivePrefixSq 2) = (265, 38, 246) :=
  (eq_directTotals 2).trans (by decide)

example : (baseFiveEnergy 3, baseFiveOverlap 3, baseFivePrefixSq 3) = (4735, 682, 4394) :=
  (eq_directTotals 3).trans (by decide +kernel)

/-- info: 'ErdosSwarm.Erdos28Windows.baseFiveEnergy_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baseFiveEnergy_succ

/-- info: 'ErdosSwarm.Erdos28Windows.baseFiveOverlap_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baseFiveOverlap_succ

/-- info: 'ErdosSwarm.Erdos28Windows.baseFiveEnergy_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baseFiveEnergy_recurrence

/-- info: 'ErdosSwarm.Erdos28Windows.baseFivePrefixSq_energy_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baseFivePrefixSq_energy_bounds
