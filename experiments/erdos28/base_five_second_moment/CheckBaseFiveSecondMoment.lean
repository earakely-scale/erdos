import ErdosSwarm

/-! Check the second-moment exponent and evaluate prefixes by counting ordered pairs. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Filter Finset
open scoped Topology

local notation "M" => (fun X : ℕ => ∑ n ∈ range X, sumRep (digitFamily 5 {0, 1, 3}) n ^ 2)
local notation "ρ" => ((19 + Real.sqrt 281) / 2 : ℝ)

example : Tendsto (fun X : ℕ => Real.log (M X) / Real.log X) atTop
    (𝓝 (Real.log ρ / Real.log 5)) :=
  tendsto_log_baseFiveSecondMoment_div_log

example (X : ℕ) (hX : 1 ≤ X) : (1 / 36 : ℝ) * ρ ^ Nat.log 5 X ≤ M X ∧
    (M X : ℝ) ≤ 18 * ρ ^ Nat.log 5 X :=
  baseFiveSecondMoment_bounds X hX

example : 1 < Real.log ρ / Real.log 5 ∧ Real.log ρ / Real.log 5 < 2 :=
  baseFiveSecondMoment_exponent_mem

private theorem moment_eq_block (k X : ℕ) (hX : X ≤ 5 ^ k) :
    M X = ∑ n ∈ range X, cnt (digitBlock 5 {0, 1, 3} k) n ^ 2 := by
  apply sum_congr rfl
  intro n hn
  rw [sumRep_digitFamily_eq_block_of_lt (by decide) (by decide) ((mem_range.mp hn).trans_le hX),
    ← cnt_eq_sumRep]

example : M 1 = 1 := (moment_eq_block 0 1 (by decide)).trans (by decide)
example : M 5 = 14 := (moment_eq_block 1 5 (by decide)).trans (by decide)
example : M 25 = 246 := (moment_eq_block 2 25 (by decide)).trans (by decide)
example : M 6 = 18 := (moment_eq_block 2 6 (by decide)).trans (by decide)

/-- info: 'ErdosSwarm.Erdos28Windows.baseFiveSecondMoment_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baseFiveSecondMoment_bounds

/-- info: 'ErdosSwarm.Erdos28Windows.tendsto_log_baseFiveSecondMoment_div_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_log_baseFiveSecondMoment_div_log

/-- info: 'ErdosSwarm.Erdos28Windows.baseFiveSecondMoment_exponent_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baseFiveSecondMoment_exponent_mem
