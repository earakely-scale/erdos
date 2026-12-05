import ErdosSwarm

/-! # Even aliquot inputs representing multiples of an abundant modulus -/

namespace CheckEvenAliquotMultiples

open ErdosSwarm.Erdos955 Finset
open Erdos955 (s)
open scoped ArithmeticFunction.sigma Classical

example {m : ℕ} (hs : 0 < s m) (X : ℕ) :
    ((range X).filter (fun y => m ∣ y ∧ ∃ n, Even n ∧ s n = y)).card ≤
      ⌈(X : ℝ) / s m⌉₊ + ((range (2 * X)).filter (fun n => ¬m ∣ σ 1 n)).card := by
  convert! card_evenAliquotMultiples_lt_le hs X using 2
  exact filter_congr fun _ _ => Iff.rfl

example {m : ℕ} (hm : 0 < m) (_ : Even m) (habundant : m < s m) :
    {y : ℕ | m ∣ y ∧ ∃ n, Even n ∧ s n = y}.upperDensity ≤ 1 / (s m : ℝ) :=
  upperDensity_evenAliquotMultiples_le hm (hm.trans habundant)

example : (evenAliquotMultiples 12).upperDensity ≤ 1 / 16 := by
  simpa only [Erdos955.s_twelve, Nat.cast_ofNat] using
    upperDensity_evenAliquotMultiples_le (m := 12) (by decide) (by decide +kernel)

example : s 12 = 16 ∧ s 24 = 36 ∧ s 60 = 108 ∧ s 90 = 144 ∧
    σ 1 90 = 234 ∧ ¬12 ∣ 90 ∧ ¬12 ∣ σ 1 90 := by decide +kernel

example (m : ℕ) : (range 0).filter (· ∈ evenAliquotMultiples m) = ∅ := by simp

example (m : ℕ) : (range 1).filter (· ∈ evenAliquotMultiples m) = {0} := by
  rw [evenAliquotMultiples_lt_eq]
  simp [range_one, Erdos955.s]

example : (range 144).filter (· ∈ evenAliquotMultiples 12) = {0, 36, 108} := by
  rw [evenAliquotMultiples_lt_eq]
  decide +kernel

example : (range 145).filter (· ∈ evenAliquotMultiples 12) = {0, 36, 108, 144} := by
  rw [evenAliquotMultiples_lt_eq]
  decide +kernel

#print axioms le_two_mul_s_of_even
#print axioms evenAliquotMultiples_lt_eq
#print axioms card_evenAliquotMultiples_lt_le
#print axioms upperDensity_evenAliquotMultiples_le

end CheckEvenAliquotMultiples
