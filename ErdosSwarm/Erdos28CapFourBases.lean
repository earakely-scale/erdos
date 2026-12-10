import ErdosSwarm.Erdos28DigitBases
import ErdosSwarm.Erdos28ExplicitDigitWindows

/-!
# The radices with a cap-four digit basis for Erdős Problem 28

`GoodDigits q C D` says that every `r < q` is an ordinary sum of two elements of
`D ⊆ {0, …, q - 1}`, and that each residue class modulo `q` holds at most `C` ordered pairs
from `D × D`. Then `feasible_digitBlock` gives the windows `Feasible 0 (C ^ k) (q ^ k - 1)`.

At cap four, a radix `q > 0` has such a digit set exactly when `q ≤ 15` or `q = 19`. For
`q = 19` the only one is `digits19 = {0, 1, 3, 4, 8, 10, 14}`. So the accepted radix-19
construction `feasible_nineteen` uses the largest radix this method allows at cap four, and its
digit set is forced. This is the Lean check of the offline classification from task
t-18bc0dd4d3: `experiments/erdos28/cap_four_moduli/classify.py`, with the claims listed in
`NOTE.md` there.

For `q ≥ 57`, the digits themselves form the ordinary window `Feasible 0 4 (q - 1)`, which is
`feasible_digitBlock` with one digit. This contradicts `feasible_zero_four_iff`. For
`1 ≤ q ≤ 56`, one kernel decision finds which enumerations `digitBases q 4` are empty, and
`mem_digitBases_iff` turns that into the statement about `GoodDigits`. A second decision
computes `digitBases 19 4`. Standalone `lake env lean -DwarningAsError=true` on this module
took 1.5 to 2 minutes in two runs, almost all of it replaying these two decisions.
-/

namespace ErdosSwarm.Erdos28Windows

open Finset

/-- A cap-four digit basis has radix at most `56`. -/
theorem le_fiftysix_of_goodDigits_four {q : ℕ} {D : Finset ℕ} (hq : 0 < q)
    (h : GoodDigits q 4 D) : q ≤ 56 := by
  obtain ⟨hD, hcover, hcap⟩ := h
  have hf := feasible_digitBlock hq hD hcover hcap 1
  rw [pow_one, pow_one, feasible_zero_four_iff] at hf
  omega

/-- For each radix `1 ≤ q ≤ 56`, the cap-four enumeration is empty exactly when
`q` is neither at most `15` nor `19`. -/
theorem digitBases_four_isEmpty :
    ∀ q ∈ List.range' 1 56, (digitBases q 4).isEmpty = !decide (q ≤ 15 ∨ q = 19) := by
  decide +kernel

/-- The only cap-four digit basis of radix `19`. -/
theorem digitBases_nineteen_four : digitBases 19 4 = [digits19] := by
  decide +kernel

/-- A radix `q > 0` has a cap-four digit basis exactly when `q ≤ 15` or `q = 19`. -/
theorem exists_goodDigits_four_iff {q : ℕ} (hq : 0 < q) :
    (∃ D, GoodDigits q 4 D) ↔ q ≤ 15 ∨ q = 19 := by
  by_cases h56 : q ≤ 56
  · have h := digitBases_four_isEmpty q (List.mem_range'_1.mpr ⟨hq, by omega⟩)
    simp only [← mem_digitBases_iff]
    constructor
    · rintro ⟨D, hD⟩
      by_contra hc
      rw [decide_eq_false hc, Bool.not_false, List.isEmpty_iff] at h
      simp [h] at hD
    · intro hc
      rw [decide_eq_true hc, Bool.not_true, List.isEmpty_eq_false_iff_exists_mem] at h
      exact h
  · constructor
    · rintro ⟨D, hD⟩
      exact absurd (le_fiftysix_of_goodDigits_four hq hD) h56
    · omega

/-- `digits19` is the only cap-four digit basis of radix `19`. -/
theorem goodDigits_nineteen_four_iff (D : Finset ℕ) : GoodDigits 19 4 D ↔ D = digits19 := by
  rw [← mem_digitBases_iff, digitBases_nineteen_four, List.mem_singleton]

end ErdosSwarm.Erdos28Windows
