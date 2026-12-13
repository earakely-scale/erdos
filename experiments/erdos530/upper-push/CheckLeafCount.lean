import ErdosSwarm

/-! Check brief T4b (`leaf_count_cost`) of the Erdős #530 marginal plan through the root. -/

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93 ErdosSwarm.Erdos530Marginal
open scoped Classical

noncomputable section

-- `Plan.lean`'s `m` and `outerCost`, copied verbatim (`Plan.lean` is not root-imported).
private abbrev m' (M : ℕ) : ℝ := Real.sqrt M
private def outerCost' (M : ℕ) : ℝ := m' M ^ (7 / 8 : ℝ) * (74 + 12 * 24 + (81 / 4 + 3 * 24 / 2) *
  Real.log (m' M))

-- The displayed conclusion of T4b at the final level `L = ⌈m^(1/8)⌉₊` of `TerminalBudget`,
-- with `Plan.lean`'s `outerCost`, `TerminalBudget`'s record bound `12 · 24 / m^(1/8) · m`
-- and the exact threshold `1/(M + 1)`.
example {M : ℕ} (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) {C : Finset ℕ} (_hCM : C ⊆ host M)
    (hC : (C.card : ℝ) ≤ 24 * m' M)
    (hrec : ∀ P ∈ leavesT C (Thresholds.final ⌈m' M ^ (1 / 8 : ℝ)⌉₊),
      (P.fixed.card : ℝ) ≤ 12 * 24 / m' M ^ (1 / 8 : ℝ) * m' M) :
    Real.exp (outerCost' M) *
        ((leavesT C (Thresholds.final ⌈m' M ^ (1 / 8 : ℝ)⌉₊)).card : ℝ) *
        Real.exp (-(3 / 400000000 : ℝ) * Real.sqrt M) < 1 / ((M : ℝ) + 1) :=
  leaf_count_cost hm hC hrec

-- The tail rate is `2 g² / A` at `g = 3/10000` and `A = 24`.
example : (3 / 400000000 : ℝ) = 2 * (3 / 10000) ^ 2 / 24 := by norm_num

-- The count alone, at any level: records of at most `F` sites in a container with
-- `r |C| ≤ F` give at most `exp(F (1 − log r))` leaves.
example {C : Finset ℕ} {L : ℕ} {F r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hCr : (C.card : ℝ) * r ≤ F)
    (hrec : ∀ P ∈ leavesT C (Thresholds.final L), (P.fixed.card : ℝ) ≤ F) :
    ((leavesT C (Thresholds.final L)).card : ℝ) ≤ Real.exp (F * (1 - Real.log r)) :=
  leaf_count_of_records hr0 hr1 hCr hrec

-- An instance at the smallest host of the plan's threshold scale, `M = 2^1024` (so
-- `m = 2^512`), with the empty container: its records are empty, so the record hypothesis
-- holds, and the product is below `1/(2^1024 + 1)`.
example : Real.exp (outerCost' (2 ^ 1024)) *
      ((leavesT ∅ (Thresholds.final ⌈m' (2 ^ 1024) ^ (1 / 8 : ℝ)⌉₊)).card : ℝ) *
      Real.exp (-(3 / 400000000 : ℝ) * Real.sqrt (2 ^ 1024 : ℕ)) <
        1 / (((2 ^ 1024 : ℕ) : ℝ) + 1) := by
  have hs : Real.sqrt ((2 ^ 1024 : ℕ) : ℝ) = 2 ^ 512 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ 1024 = (2 ^ 512) ^ 2 from pow_mul 2 512 2,
      Real.sqrt_sq (by positivity)]
  refine leaf_count_cost hs.ge (by rw [card_empty, Nat.cast_zero]; positivity) fun P hP => ?_
  obtain ⟨I, hI, rfl⟩ := mem_image.mp hP
  obtain ⟨hI, hsid⟩ := mem_filter.mp hI
  have hI0 := mem_powerset.mp hI
  have hfix := (final_rules.path (L := ⌈m' (2 ^ 1024) ^ (1 / 8 : ℝ)⌉₊) hI0 hsid).1.trans hI0
  rw [subset_empty.mp hfix, card_empty, Nat.cast_zero]
  positivity

/-- info: 'ErdosSwarm.Erdos530Marginal.leaf_count_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.leaf_count_cost

/-- info: 'ErdosSwarm.Erdos530Marginal.leaf_count_of_records' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.leaf_count_of_records

end
