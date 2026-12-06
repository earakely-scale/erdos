import ErdosSwarm

/-! Root-import checks for bounded-period aliquot cycles and their least members. -/

namespace CheckCycleMinima

open ErdosSwarm.Erdos955
open Erdos955 (s)
open Finset
open scoped Classical

example (k : ℕ) :
    {n : ℕ | ∃ j, 0 < j ∧ j ≤ k ∧ s^[j] n = n}.HasDensity 0 :=
  hasDensity_zero_bounded_aliquot_returns k

example (k X : ℕ) :
    ((range X).filter (· ∈ aliquotReturnSet k)).card ≤
      k * ((range X).filter (· ∈ aliquotCycleMinima k)).card :=
  card_aliquotReturnSet_le_mul_cycleMinima k X

example : aliquotReturnSet 0 = ∅ ∧ aliquotCycleMinima 0 = ∅ := by
  constructor <;> ext n <;> simp [aliquotCycleMinima, aliquotReturnSet]

example (k : ℕ) :
    ((range 0).filter (· ∈ aliquotReturnSet k)).card = 0 ∧
      ((range 0).filter (· ∈ aliquotCycleMinima k)).card = 0 := by simp

example : 0 ∈ aliquotCycleMinima 1 ∧ 6 ∈ aliquotCycleMinima 1 := by
  exact ⟨⟨⟨1, by decide, le_rfl, by decide⟩, fun _ => Nat.zero_le _⟩,
    ⟨⟨1, by decide, le_rfl, Erdos955.s_six⟩, fun i => (Function.iterate_fixed Erdos955.s_six i).ge⟩⟩

-- The positive input 25 reaches the fixed point 6 and never returns to 25.
example (k : ℕ) : 25 ∉ aliquotReturnSet k := by
  rintro ⟨j, hj, _, hret⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Function.iterate_succ_apply, show s 25 = 6 by decide,
    Function.iterate_fixed Erdos955.s_six] at hret
  contradiction

private theorem mem_return_two_iff (n : ℕ) : n ∈ aliquotReturnSet 2 ↔ s (s n) = n := by
  constructor
  · rintro ⟨j, hj, hj2, h⟩
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl
    · change s n = n at h
      rw [h, h]
    · exact h
  · exact fun h => ⟨2, by decide, le_rfl, h⟩

private theorem mem_minima_two_iff (n : ℕ) :
    n ∈ aliquotCycleMinima 2 ↔ s (s n) = n ∧ n ≤ s n := by
  constructor
  · rintro ⟨hr, hm⟩
    exact ⟨(mem_return_two_iff n).mp hr, hm 1⟩
  · rintro ⟨hret, hle⟩
    have hp : Function.IsPeriodicPt s 2 n := hret
    refine ⟨(mem_return_two_iff n).mpr hret, fun i => ?_⟩
    rw [← hp.iterate_mod_apply i]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · simp [h]
    · simpa [h] using hle

example : s 220 = 284 ∧ s 284 = 220 ∧ 220 ∈ aliquotCycleMinima 2 ∧
    284 ∈ aliquotReturnSet 2 ∧ 284 ∉ aliquotCycleMinima 2 := by
  have h220 : s 220 = 284 := by decide +kernel
  have h284 : s 284 = 220 := by decide +kernel
  simp [mem_minima_two_iff, mem_return_two_iff, h220, h284]

-- The strict cutoff first admits 220 at 221 and 284 at 285.
-- The latter adds the second member of the cycle without adding a minimum.
example : ([220, 221, 284, 285] : List ℕ).map (fun X =>
    (((range X).filter (· ∈ aliquotReturnSet 2)).card,
      ((range X).filter (· ∈ aliquotCycleMinima 2)).card)) =
    [(3, 3), (4, 4), (4, 4), (5, 4)] := by
  have hr (X : ℕ) : (range X).filter (· ∈ aliquotReturnSet 2) =
      (range X).filter (fun n => s (s n) = n) :=
    filter_congr fun n _ => mem_return_two_iff n
  have hm (X : ℕ) : (range X).filter (· ∈ aliquotCycleMinima 2) =
      (range X).filter (fun n => s (s n) = n ∧ n ≤ s n) :=
    filter_congr fun n _ => mem_minima_two_iff n
  simp only [hr, hm]
  decide +kernel

#print axioms card_aliquotReturnSet_le_mul_cycleMinima
#print axioms hasDensity_zero_bounded_aliquot_returns

end CheckCycleMinima
