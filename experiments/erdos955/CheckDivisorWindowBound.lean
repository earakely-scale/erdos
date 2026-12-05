import ErdosSwarm

/-! Root-import checks for the window estimate and the target-growth variant of Erdős 955. -/

namespace CheckDivisorWindowBound

open Finset Filter ErdosSwarm.Erdos955
open _root_.Erdos955 (s)
open scoped Classical Topology

example : DivisorWindowHypothesis := divisorWindowHypothesis

example : type_of% @_root_.Erdos955.erdos_955.variants.pollack_pomerance_thompson_bound :=
  ErdosSwarm.Results.erdos_955_variants_pollack_pomerance_thompson_bound

-- At X = 256 and θ = 1/8 the window is (8,16]. The input 16 witnesses
-- the inclusive upper endpoint, and every divisor of the input 8 is too small.
example :
    let W := divisorWindowInputs 256 ⌊(256 : ℝ) ^ ((1 / 2 : ℝ) - 1 / 8)⌋₊ (Nat.sqrt 256)
    16 ∈ W ∧ 8 ∉ W := by
  have hlow : (256 : ℝ) ^ ((1 / 2 : ℝ) - 1 / 8) = 8 := by
    rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  dsimp only
  rw [hlow, show ⌊(8 : ℝ)⌋₊ = 8 by norm_num, show Nat.sqrt 256 = 16 from Nat.sqrt_eq' 16]
  refine ⟨mem_divisorWindowInputs.mpr ⟨by decide, 16, dvd_rfl, by decide⟩, ?_⟩
  intro h
  obtain ⟨_, d, hd, hwin⟩ := mem_divisorWindowInputs.mp h
  exact (not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 8) hd)) (mem_Ioc.mp hwin).1

-- Specialize the vanishing excess exponent to the constant zero function.
example (A : Set ℕ) (hA : ∀ᶠ t : ℕ in atTop, (Nat.count (· ∈ A) t : ℝ) ≤ Real.sqrt t) :
    {n : ℕ | s n ∈ A}.HasDensity 0 := by
  apply pollack_pomerance_thompson_bound A (fun _ => 0) tendsto_const_nhds
  simpa only [add_zero, ← Real.sqrt_eq_rpow] using hA

#print axioms divisorWindowHypothesis
#print axioms pollack_pomerance_thompson_bound
#print axioms ErdosSwarm.Results.erdos_955_variants_pollack_pomerance_thompson_bound

end CheckDivisorWindowBound
