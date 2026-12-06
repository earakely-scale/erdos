import ErdosSwarm

/-! Root-import checks for contraction on invariant injective aliquot domains. -/

namespace CheckInjectiveContraction

open ErdosSwarm.Erdos955 Finset
open _root_.Erdos955 (s)
open scoped Classical

example (P : Set ℕ) (hmap : Set.MapsTo s P P) (hinj : Set.InjOn s P) :
    (P ∩ {n | s n ≤ n}).HasDensity 0 :=
  hasDensity_zero_nonincreasing_aliquot_of_injOn hmap hinj

private noncomputable def inputs (P : Set ℕ) (k X : ℕ) (c : ℝ) : Finset ℕ :=
  (range X).filter fun n => n ∈ P ∧ ∀ j < k, (s (s^[j] n) : ℝ) ≤ c * (s^[j] n : ℕ)

example {P : Set ℕ} (hmap : Set.MapsTo s P P) (hinj : Set.InjOn s P) (k X : ℕ)
    {c : ℝ} (hc : 0 < c) : (inputs P k X c).card ≤ ⌈c ^ k * X⌉₊ :=
  card_aliquot_contractions_le_of_injOn hmap hinj k X hc

example (P : Set ℕ) (k X : ℕ) (c : ℝ) :
    inputs P k 0 c = ∅ ∧ ⌈c ^ k * (0 : ℝ)⌉₊ = 0 ∧
      inputs P 0 X c = (range X).filter (· ∈ P) ∧
      ⌈c ^ 0 * X⌉₊ = X := by
  simp [inputs]

-- The non-strict comparison includes the fixed point 6.
example : 6 ∈ ({6} : Set ℕ) ∩ {n | s n ≤ n} ∧
    (({6} : Set ℕ) ∩ {n | s n ≤ n}).HasDensity 0 := by
  refine ⟨⟨rfl, _root_.Erdos955.s_six.le⟩,
    hasDensity_zero_nonincreasing_aliquot_of_injOn ?_ (Set.injOn_singleton ..)⟩
  rintro n (rfl : n = 6)
  exact _root_.Erdos955.s_six

private def pair : Set ℕ := {220, 284}

private theorem s220 : s 220 = 284 := by decide +kernel
private theorem s284 : s 284 = 220 := by decide +kernel

-- The deficient member is 284. The same density theorem applies to this pair.
example : pair ∩ {n | s n ≤ n} = {284} ∧ (pair ∩ {n | s n ≤ n}).HasDensity 0 := by
  constructor
  · ext n
    constructor
    · rintro ⟨(rfl | rfl : n = 220 ∨ n = 284), hs⟩
      · norm_num [s220] at hs
      · rfl
    · rintro (rfl : n = 284)
      exact ⟨Or.inr rfl, s284.le.trans (by decide)⟩
  · apply hasDensity_zero_nonincreasing_aliquot_of_injOn
    · rintro n (rfl | rfl : n = 220 ∨ n = 284) <;> simp [pair, s220, s284]
    · exact Set.injOn_pair.mpr (by norm_num [s220, s284])

-- The first ratio equals the contraction factor exactly. The next step expands.
example : (s 284 : ℝ) = (55 / 71) * 284 ∧
    284 ∈ inputs pair 1 285 (55 / 71) ∧ 284 ∉ inputs pair 1 284 (55 / 71) ∧
    284 ∉ inputs pair 2 285 (55 / 71) := by
  refine ⟨by norm_num [s284], mem_filter.mpr ⟨mem_range.mpr (by decide), Or.inr rfl, ?_⟩,
    fun h => (Nat.lt_irrefl 284) (mem_range.mp (mem_filter.mp h).1), ?_⟩
  · intro j hj
    obtain rfl : j = 0 := by omega
    norm_num [s284]
  · intro h
    have hs := (mem_filter.mp h).2.2 1 (by decide)
    norm_num [Function.iterate_one, s284, s220] at hs

#print axioms hasDensity_zero_aliquotRatioDeviationSet_of_injOn
#print axioms card_aliquot_contractions_le_of_injOn
#print axioms hasDensity_zero_nonincreasing_aliquot_of_injOn

end CheckInjectiveContraction
